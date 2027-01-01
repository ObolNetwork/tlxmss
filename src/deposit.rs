//! The deposit proof of possession of EIP-8394, as ethereum/EIPs#12968 revises it (1917feab, an open draft). A key
//! signs it once, at [`crate::layout::DEPOSIT_PROOF_LEAF`]: the same proof serves a direct deposit (calldata tag
//! `0x07`) and a validator preregistration (`0x0b`), and a top-up needs none.
//!
//! ```text
//! configuration = pubkey (40) | vrf_root (40) | execution_address (20) | max_effective_balance (8, little-endian)
//! digest        = keccak256(keccak256("PQ validator deposit v1") | uint256_be(chain_id) | configuration)
//! message       = digest | zero_bytes(8)
//! ```
//!
//! `configuration` is the SSZ `ValidatorDepositRequest` without its final `amount`, so the amount is not signed. The
//! message binds the chain and the configuration, not a contract address. A threshold key is a validator's: the
//! builder domain is not used.

use crate::keystore::Public;
use crate::wots::{MESSAGE_LEN, Message, PublicKey};

/// The tag of `VALIDATOR_PROOF_DOMAIN = keccak256("PQ validator deposit v1")`.
pub const VALIDATOR_PROOF_DOMAIN_TAG: &[u8] = b"PQ validator deposit v1";

/// The length of a validator's `configuration`.
pub const CONFIGURATION_LEN: usize = 108;

/// What a validator's deposit proof binds: the SSZ `ValidatorDepositRequest` without `amount`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatorConfig {
    pub pubkey: PublicKey,
    pub vrf_root: [u8; lean_vrf::VRF_VALUE_LEN],
    pub execution_address: [u8; 20],
    /// In gwei.
    pub max_effective_balance: u64,
}

impl ValidatorConfig {
    /// The configuration of the key of a keystore's clear fields. A key without a VRF tree is refused: the deposit
    /// carries its VRF root, and a zero root would bind a key that can never reveal.
    pub fn of(public: &Public, execution_address: [u8; 20], max_effective_balance: u64) -> Result<Self, String> {
        let vrf = public.vrf.ok_or("the key has no VRF tree, so no vrf_root to deposit")?;
        Ok(ValidatorConfig {
            pubkey: public.pubkey,
            vrf_root: vrf.root,
            execution_address,
            max_effective_balance,
        })
    }

    /// The SSZ bytes, `pubkey | vrf_root | execution_address | max_effective_balance` (little-endian).
    pub fn bytes(&self) -> [u8; CONFIGURATION_LEN] {
        let mut out = [0; CONFIGURATION_LEN];
        out[..40].copy_from_slice(&self.pubkey);
        out[40..80].copy_from_slice(&self.vrf_root);
        out[80..100].copy_from_slice(&self.execution_address);
        out[100..].copy_from_slice(&self.max_effective_balance.to_le_bytes());
        out
    }
}

/// The 40-byte message of the deposit proof of `config` on the chain `chain_id`, which the key signs at leaf 1.
pub fn message(chain_id: u64, config: &ValidatorConfig) -> Message {
    let mut chain = [0; 32];
    chain[24..].copy_from_slice(&chain_id.to_be_bytes());
    let mut hasher = keccak256::Hasher::new();
    hasher
        .update(&keccak256::hash(VALIDATOR_PROOF_DOMAIN_TAG))
        .update(&chain)
        .update(&config.bytes());
    let mut out = [0; MESSAGE_LEN];
    out[..32].copy_from_slice(&hasher.finalize());
    out
}

/// The message of the deposit proof of a keystore's key, on its `chain_id`.
pub fn message_of(public: &Public, execution_address: [u8; 20], max_effective_balance: u64) -> Result<Message, String> {
    let config = ValidatorConfig::of(public, execution_address, max_effective_balance)?;
    Ok(message(u64::from(public.chain_id), &config))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The inputs of `demo/prereg.py --deposit-vector`, an independent implementation (pycryptodome's Keccak-256).
    fn vector() -> ValidatorConfig {
        ValidatorConfig {
            pubkey: std::array::from_fn(|i| i as u8 + 1),
            vrf_root: std::array::from_fn(|i| i as u8 + 41),
            execution_address: hex::decode("8394".repeat(10)).unwrap().try_into().unwrap(),
            max_effective_balance: 2048 * 1_000_000_000,
        }
    }

    #[test]
    fn the_deposit_message_matches_the_independent_vector() {
        assert_eq!(
            hex::encode(keccak256::hash(b"")),
            "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
            "Ethereum's keccak256"
        );
        let config = vector();
        assert_eq!(
            hex::encode(config.bytes()),
            "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f30313233343536\
             3738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f508394839483948394839483948394839483948394000050d6dc010000"
        );
        assert_eq!(
            hex::encode(message(1, &config)),
            "9f67715ef33d0d1d639e71bd5d69b32ccd466acb33e1110d0f639bbe5b0214dd0000000000000000"
        );
        // Every field and the chain are bound.
        let base = message(1, &config);
        assert_ne!(message(2, &config), base);
        for change in [
            &(|c: &mut ValidatorConfig| c.pubkey[0] ^= 1) as &dyn Fn(&mut ValidatorConfig),
            &|c| c.vrf_root[39] ^= 1,
            &|c| c.execution_address[0] ^= 1,
            &|c| c.max_effective_balance += 1,
        ] {
            let mut changed = config;
            change(&mut changed);
            assert_ne!(message(1, &changed), base);
        }
    }
}

//! This module holds the keystore of an operator, as the threshold keystore ERC specifies it
//! (`ethereum/ERCs`, `ERCS/erc-0000.md`, "Threshold Post-Quantum Validator Keystore"): a JSON file in the shape of
//! ERC-2335 and ERC-8519, version 5, with the scheme `leanxmss-threshold-prawns-v0` ([`SCHEME`]).
//!
//! - The scheme names the format: a key share of threshold leanXMSS at leanVM bindings-v0.26.0, the pinned revision
//!   (`N = 20`, `V = 80` as since bindings-v0.24.0-beta.1, 40-byte public key, 2,264-byte signatures; the XMSS and
//!   VRF code is identical in v0.27.1), signed with PRAWNS. The formats are v0: they change without
//!   migration until a key runs on a public devnet, and are versioned from then on.
//! - The `crypto` section is that of ERC-8519: a `kdf` module (`scrypt` or `pbkdf2` with `hmac-sha256`, `dklen` 64) and
//!   AES-256-CTR under the first half of the decryption key. Its checksum is ERC-8519's, extended to every clear field
//!   a signer pins from ([`Public::checksum_fields`]): changing the key, the cache, the leaves or the shape needs the
//!   password, as changing `pubkey` does in ERC-8519.
//! - The secret is the SSZ `ThresholdShare` of the ERC ([`Share`]): `t`, `n`, the operator number, `P`, the term seeds
//!   in canonical term order, the pair keys and the VRF seed, if the key has one. It never holds the MPC keys of a
//!   ceremony.
//! - The clear fields name the key: `pubkey`, `chain_id`, `role` (0, a validator, as in ERC-8519), `threshold`,
//!   `operators`, `index`, `leaves` (the ranges, `[{"first": 0, "last": 7}, ...]`), the optional `layout`, `vrf`
//!   (`{"root", "slots": {"first", "last"}}`) if the key has a VRF tree, `cache` (`{"sha256", "size",
//!   "hash_tree_root"}` of the public cache) and the optional `origin`.
//! - The checksum covers the ciphertext and those clear fields. A loader still checks the secret against the clear
//!   fields and the cache against both, in the order of the ERC's Loading section, as
//!   [`crate::signer::KeyShare::from_keystore`] does: the checksum proves who wrote the fields, not that they are the
//!   key's.

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

use aes::Aes256;
use ctr::cipher::{KeyIvInit, StreamCipher};
use rand::Rng;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use unicode_normalization::UnicodeNormalization;
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use lean_vrf::VrfValue;

use crate::prawns::{Group, Key, Operator};
pub use crate::ranges::MAX_RANGES;
use crate::ranges::Ranges;
use crate::wots::{self, Digest, N, PublicKey};

/// The keystore version of ERC-8519.
pub const VERSION: u64 = 5;

/// The ERC-8519 role of a validator, the only role of a threshold key.
pub const ROLE_VALIDATOR: u32 = 0;

/// The largest `chain_id` of ERC-8519, `2^31 - 1`.
pub const MAX_CHAIN_ID: u32 = (1 << 31) - 1;

/// The scheme of a threshold leanXMSS key share: leanXMSS at leanVM bindings-v0.26.0 (`N = 20`, `V = 80`; the XMSS and VRF
/// code is identical in v0.27.1), signed with PRAWNS. The public cache names it in its header too. The formats are v0: they change without migration until a key
/// runs on a public devnet, and are versioned from then on.
pub const SCHEME: &str = "leanxmss-threshold-prawns-v0";

/// The error for a keystore of another scheme than [`SCHEME`].
fn other_scheme(scheme: Option<&str>) -> String {
    format!("the keystore scheme {scheme:?} is not {SCHEME:?}")
}

/// The length of the decryption key, as ERC-8519 sets it.
const DKLEN: usize = 64;

type Aes256Ctr = ctr::Ctr128BE<Aes256>;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Module {
    pub function: String,
    pub params: Value,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Crypto {
    pub kdf: Module,
    pub checksum: Module,
    pub cipher: Module,
}

/// The keystore, with its fields in the order of the ERC's table after those of ERC-8519.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Keystore {
    pub crypto: Crypto,
    /// Free text; the schema does not require it.
    #[serde(default)]
    pub description: String,
    pub scheme: String,
    /// The group public key `P || root` in hex, 40 bytes.
    pub pubkey: String,
    /// No ERC-8517 path derives a key share, so it is empty.
    pub path: String,
    pub uuid: String,
    pub version: u64,
    /// The chain the key is for, as in ERC-8519: `1 <= chain_id < 2^31`.
    pub chain_id: u32,
    /// The ERC-8519 role, always [`ROLE_VALIDATOR`]: a threshold key is a validator's.
    pub role: u32,
    pub threshold: u32,
    pub operators: u32,
    /// The operator number, `0 <= index < operators`.
    pub index: u32,
    /// The leaves of the key.
    pub leaves: Leaves,
    /// The name and version of the leaf layout the key was made for, if known.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub layout: Option<String>,
    /// The VRF tree, if the key has one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vrf: Option<VrfField>,
    /// The SHA-256, the size and the SSZ root of the public cache.
    pub cache: CacheField,
    /// Who made the key: absent for a key ceremony (the DKG), `"dealer"` for a trusted dealer ([`Origin`]). A load
    /// states the origin it expects and refuses any other.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub origin: Option<String>,
}

/// Who made a key. The keystore's `origin` field names it: absent for [`Origin::Ceremony`], `"dealer"` for
/// [`Origin::Dealer`]. A dealer saw every secret of the key and can sign alone for as long as it keeps them; nothing
/// after the fact shows that it erased them. So the key of a dealer is never loaded where a ceremony's is expected,
/// nor the other way round: every load states the origin it expects ([`Public::check_origin`]), and the opens that do
/// not name one expect a ceremony. The field is not authenticated by the keystore: a DV client binds the origin in its
/// operator-signed cluster lock and passes it in its pin.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Origin {
    /// The dealerless key ceremony of [`crate::dkg`].
    #[default]
    Ceremony,
    /// The trusted dealer of [`crate::dealer`].
    Dealer,
}

/// The `origin` of a keystore made by a dealer.
pub const DEALER_ORIGIN: &str = "dealer";

impl Origin {
    /// The origin of a keystore's `origin` field.
    pub fn parse(field: Option<&str>) -> Result<Origin, String> {
        match field {
            None => Ok(Origin::Ceremony),
            Some(DEALER_ORIGIN) => Ok(Origin::Dealer),
            Some(other) => Err(format!("the keystore origin {other:?} is not {DEALER_ORIGIN:?}")),
        }
    }

    /// The keystore's `origin` field of this origin.
    pub fn field(self) -> Option<&'static str> {
        match self {
            Origin::Ceremony => None,
            Origin::Dealer => Some(DEALER_ORIGIN),
        }
    }

    /// The name of the origin in messages and manifests: `dkg` or `dealer`.
    pub fn name(self) -> &'static str {
        match self {
            Origin::Ceremony => "dkg",
            Origin::Dealer => DEALER_ORIGIN,
        }
    }

    /// Fails unless the key's origin is `expected`.
    pub fn check(self, expected: Origin) -> Result<(), String> {
        match (self, expected) {
            (held, expected) if held == expected => Ok(()),
            (Origin::Dealer, _) => Err(format!(
                "the keystore was made by a dealer (origin {DEALER_ORIGIN:?}), which can sign alone with the key: load \
                 it only with the expected origin {DEALER_ORIGIN}"
            )),
            (_, _) => Err(format!(
                "the keystore was made by a key ceremony, not by the expected dealer (origin {DEALER_ORIGIN:?})"
            )),
        }
    }
}

/// The `vrf` of a keystore: the root of the VRF tree in hex (`lean_vrf::VRF_VALUE_LEN` = 40 bytes) and its slots.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct VrfField {
    pub root: String,
    pub slots: LeafRange,
}

/// The `cache` of a keystore: the SHA-256 of the public cache in hex, its size in bytes and, if known, its SSZ
/// `hash_tree_root` in hex (the ERC's proposed field, which a signer-only open requires).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CacheField {
    pub sha256: String,
    pub size: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hash_tree_root: Option<String>,
}

impl CacheField {
    fn id(&self) -> Result<CacheId, String> {
        Ok(CacheId {
            sha256: hex_bytes(&self.sha256, "cache.sha256")?,
            size: self.size,
            hash_tree_root: self
                .hash_tree_root
                .as_deref()
                .map(|root| hex_bytes(root, "cache.hash_tree_root"))
                .transpose()?,
        })
    }
}

/// The `leaves` of a keystore: its ranges.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Leaves(pub Vec<LeafRange>);

/// A range of leaves of a keystore, inclusive.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct LeafRange {
    pub first: u32,
    pub last: u32,
}

impl Leaves {
    pub fn of(ranges: &Ranges) -> Leaves {
        let ranges = ranges.as_slice().iter();
        Leaves(ranges.map(|&(first, last)| LeafRange { first, last }).collect())
    }

    /// Loading, step 3: between 1 and [`MAX_RANGES`] ranges, each with `first <= last` (and `last < 2^32`, as a `u32`),
    /// sorted and disjoint. tlxmss also refuses adjacent ranges that are not merged, so that each set of leaves has one
    /// encoding, and more than `wots::MAX_KEYS` leaves ([`Ranges::canonical`]).
    pub fn ranges(&self) -> Result<Ranges, String> {
        let ranges = self.0.iter().map(|range| (range.first, range.last)).collect();
        Ranges::canonical(ranges).map_err(|error| format!("the keystore leaves: {error}"))
    }
}

/// The most operators of a key, `MAX_OPERATORS` of the ERC. tlxmss itself supports at most 31.
pub const MAX_OPERATORS: usize = 32;

/// The most terms that one operator holds, `MAX_TERMS` of the ERC: a key needs `C(n - 1, t - 1) <= MAX_TERMS`.
pub const MAX_TERMS: usize = 1 << 16;

/// The size of the fixed part of the SSZ `ThresholdShare`: `t`, `n`, `index`, `P` and the offsets of its three lists.
const SHARE_FIXED_SIZE: usize = 3 + N + 3 * 4;

/// The secret of a keystore, the SSZ `ThresholdShare` of the ERC, zeroed on drop. Its `Debug` shows only its lengths.
///
/// ```text
/// class ThresholdShare(Container):
///     threshold: uint8
///     operators: uint8
///     index: uint8
///     public_parameter: Bytes20
///     term_seeds: List[Bytes32, MAX_TERMS]     # k_T of each held term T, in canonical term order
///     pair_keys: List[Bytes32, MAX_OPERATORS]  # k_{index,j} for each j, zero at j = index
///     vrf_seed: List[Bytes32, 1]               # the group's VRF seed, if the key has a VRF tree
/// ```
///
/// A term is a set of `t - 1` operators; operator `i` holds every term without `i`. The canonical term order is the
/// lexicographic order of the sorted member lists, which differs from the order of [`Group::terms`] (by bit set)
/// from 3-of-5 on: [`Share::of`] and [`Share::operator`] convert.
#[derive(PartialEq, Zeroize, ZeroizeOnDrop)]
pub struct Share {
    pub threshold: u8,
    pub operators: u8,
    pub index: u8,
    pub public_parameter: Digest,
    pub term_seeds: Vec<Key>,
    pub pair_keys: Vec<Key>,
    pub vrf_seed: Option<Key>,
}

impl std::fmt::Debug for Share {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_struct("Share")
            .field("threshold", &self.threshold)
            .field("operators", &self.operators)
            .field("index", &self.index)
            .field("term_seeds", &format_args!("[{} redacted keys]", self.term_seeds.len()))
            .field("pair_keys", &format_args!("[{} redacted keys]", self.pair_keys.len()))
            .field("vrf_seed", &self.vrf_seed.as_ref().map(|_| "[redacted]"))
            .finish()
    }
}

/// The terms that operator `id` of `group` holds, as indices of [`Group::terms`], in canonical term order: the
/// lexicographic order of their sorted member lists.
pub fn canonical_terms(group: &Group, id: usize) -> Vec<usize> {
    let members = |k: usize| {
        (0..group.n)
            .filter(|&i| group.terms[k] >> i & 1 == 1)
            .collect::<Vec<usize>>()
    };
    let mut held = group.held(id);
    held.sort_by_key(|&k| members(k));
    held
}

/// `C(n, k)`, saturating at `u64::MAX`.
pub fn binomial(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut c: u128 = 1;
    for i in 0..k as u128 {
        c = c * (n as u128 - i) / (i + 1);
        if c > u64::MAX as u128 {
            return u64::MAX;
        }
    }
    c as u64
}

impl Share {
    /// The share of `operator` of `group`, with the VRF seed if the key has one.
    pub fn of(group: &Group, operator: &Operator, vrf_seed: Option<&Key>) -> Share {
        let held = group.held(operator.id);
        let seed = |k: usize| operator.sk[held.iter().position(|&h| h == k).unwrap()];
        Share {
            threshold: group.t as u8,
            operators: group.n as u8,
            index: operator.id as u8,
            public_parameter: operator.public_parameter,
            term_seeds: canonical_terms(group, operator.id).into_iter().map(seed).collect(),
            pair_keys: operator.k_ij.clone(),
            vrf_seed: vrf_seed.copied(),
        }
    }

    /// The group and the operator of the share, which must have passed [`Public::check_share`]. It refuses a shape
    /// that the DKG of tlxmss does not support ([`Group::shape`]).
    pub fn operator(&self) -> Result<(Group, Operator), String> {
        let group = Group::shape(self.operators as usize, self.threshold as usize)?;
        let id = self.index as usize;
        let canonical = canonical_terms(&group, id);
        let seed = |k: &usize| self.term_seeds[canonical.iter().position(|c| c == k).unwrap()];
        let operator = Operator {
            id,
            public_parameter: self.public_parameter,
            sk: group.held(id).iter().map(seed).collect(),
            k_ij: self.pair_keys.clone(),
        };
        Ok((group, operator))
    }

    /// The SSZ serialization.
    pub fn bytes(&self) -> Zeroizing<Vec<u8>> {
        let terms_at = SHARE_FIXED_SIZE;
        let pairs_at = terms_at + 32 * self.term_seeds.len();
        let vrf_at = pairs_at + 32 * self.pair_keys.len();
        let mut bytes = Zeroizing::new(Vec::with_capacity(vrf_at + 32 * self.vrf_seed.iter().len()));
        bytes.extend_from_slice(&[self.threshold, self.operators, self.index]);
        bytes.extend_from_slice(&self.public_parameter);
        for at in [terms_at, pairs_at, vrf_at] {
            bytes.extend_from_slice(&(at as u32).to_le_bytes());
        }
        for key in self.term_seeds.iter().chain(&self.pair_keys).chain(&self.vrf_seed) {
            bytes.extend_from_slice(key);
        }
        bytes
    }

    /// The share of the SSZ serialization `bytes`, which must be canonical: the first offset at the end of the fixed
    /// part, the offsets in order, whole keys, the list limits and no bytes after the last list.
    pub fn parse(bytes: &[u8]) -> Result<Share, String> {
        let damaged = || "the secret of the keystore is not an SSZ ThresholdShare".to_string();
        if bytes.len() < SHARE_FIXED_SIZE {
            return Err(damaged());
        }
        let offset = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        let at = [3 + N, 3 + N + 4, 3 + N + 8].map(offset);
        let ends = [at[1], at[2], bytes.len()];
        if at[0] != SHARE_FIXED_SIZE || at[0] > at[1] || at[1] > at[2] || at[2] > bytes.len() {
            return Err(damaged());
        }
        let lists: Vec<Vec<Key>> = (0..3)
            .map(|k| {
                let list = &bytes[at[k]..ends[k]];
                match list.len() % 32 {
                    0 => Ok(list.chunks(32).map(|key| key.try_into().unwrap()).collect()),
                    _ => Err(damaged()),
                }
            })
            .collect::<Result<_, _>>()?;
        let [mut terms, mut pairs, mut vrf]: [Vec<Key>; 3] = lists.try_into().unwrap();
        let fits = terms.len() <= MAX_TERMS && pairs.len() <= MAX_OPERATORS && vrf.len() <= 1;
        let share = fits.then(|| Share {
            threshold: bytes[0],
            operators: bytes[1],
            index: bytes[2],
            public_parameter: bytes[3..3 + N].try_into().unwrap(),
            term_seeds: std::mem::take(&mut terms),
            pair_keys: std::mem::take(&mut pairs),
            vrf_seed: vrf.first().copied(),
        });
        terms.zeroize();
        pairs.zeroize();
        vrf.zeroize();
        share.ok_or_else(damaged)
    }
}

/// The VRF tree of a keystore: its root and its slots, inclusive.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Vrf {
    pub root: VrfValue,
    pub slots: (u32, u32),
}

/// The public cache that a keystore names: its SHA-256, its size and, if the keystore has it, its SSZ
/// `hash_tree_root`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CacheId {
    pub sha256: [u8; 32],
    pub size: u64,
    pub hash_tree_root: Option<[u8; 32]>,
}

/// The clear fields of a keystore, decoded. The leaves are checked only by [`Leaves::ranges`], step 3 of Loading.
#[derive(Clone, Debug, PartialEq)]
pub struct Public {
    pub pubkey: PublicKey,
    /// The chain the key is for, `1 <= chain_id <= MAX_CHAIN_ID`.
    pub chain_id: u32,
    pub threshold: u32,
    pub operators: u32,
    pub index: u32,
    pub leaves: Leaves,
    pub layout: Option<String>,
    pub vrf: Option<Vrf>,
    pub cache: CacheId,
    pub origin: Origin,
}

impl Public {
    /// The clear fields under the checksum, which follow the ciphertext in its pre-image. The checksum is ERC-8519's,
    /// extended to the clear fields of a share:
    ///
    /// ```text
    /// SHA256(DK_slice (32) | iv (16) | BE32(len(cipher_message)) | cipher_message | fields)
    ///
    /// fields = pubkey (40) | vrf_root (40, zero without a VRF tree) | BE32(chain_id) | BE32(role)
    ///   | BE32(threshold) | BE32(operators) | BE32(index) | BE32(vrf_first) | BE32(vrf_last) (zero without a VRF tree)
    ///   | cache_sha256 (32) | cache_hash_tree_root (32, zero if absent) | BE64(cache_size)
    ///   | BE32(range_count) | (BE32(first) | BE32(last)) per range
    ///   | BE32(len(layout)) | layout | BE32(len(origin)) | origin  (UTF-8; an absent field has length 0)
    /// ```
    ///
    /// with `DK_slice = decryption_key[32..64]`. The first fields follow ERC-8519's order (`DK_slice | iv |
    /// cipher_message | pubkey | vrf_root | BE32(chain_id) | BE32(role)`). The ciphertext carries its length because a
    /// share's length depends on `t` and `n`; ERC-8519's log lifetimes are replaced by the share's leaf ranges and VRF
    /// slots, which a threshold key uses in their place.
    pub fn checksum_fields(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(256);
        out.extend_from_slice(&self.pubkey);
        out.extend_from_slice(&self.vrf.map_or([0; lean_vrf::VRF_VALUE_LEN], |vrf| vrf.root));
        out.extend_from_slice(&self.chain_id.to_be_bytes());
        out.extend_from_slice(&ROLE_VALIDATOR.to_be_bytes());
        for value in [self.threshold, self.operators, self.index] {
            out.extend_from_slice(&value.to_be_bytes());
        }
        let (first, last) = self.vrf.map_or((0, 0), |vrf| vrf.slots);
        out.extend_from_slice(&first.to_be_bytes());
        out.extend_from_slice(&last.to_be_bytes());
        out.extend_from_slice(&self.cache.sha256);
        out.extend_from_slice(&self.cache.hash_tree_root.unwrap_or([0; 32]));
        out.extend_from_slice(&self.cache.size.to_be_bytes());
        out.extend_from_slice(&(self.leaves.0.len() as u32).to_be_bytes());
        for range in &self.leaves.0 {
            out.extend_from_slice(&range.first.to_be_bytes());
            out.extend_from_slice(&range.last.to_be_bytes());
        }
        for text in [self.layout.as_deref().unwrap_or(""), self.origin.field().unwrap_or("")] {
            out.extend_from_slice(&(text.len() as u32).to_be_bytes());
            out.extend_from_slice(text.as_bytes());
        }
        out
    }

    /// Fails unless the keystore's origin is `expected` ([`Origin::check`]).
    pub fn check_origin(&self, expected: Origin) -> Result<(), String> {
        self.origin.check(expected)
    }

    /// Loading, step 2: the decrypted share against the clear fields, in the ERC's order. tlxmss first checks the
    /// shape of the clear fields, `1 <= t <= n <= MAX_OPERATORS`, `index < n` and `C(n - 1, t - 1) <= MAX_TERMS`.
    pub fn check_share(&self, share: &Share) -> Result<(), String> {
        let (t, n, index) = (self.threshold as usize, self.operators as usize, self.index as usize);
        if !(1..=MAX_OPERATORS).contains(&n) || !(1..=n).contains(&t) || index >= n {
            return Err(format!(
                "the keystore shape {t}-of-{n} with index {index} is not in 1 <= t <= n <= {MAX_OPERATORS}, index < n"
            ));
        }
        let terms = binomial(n as u64 - 1, t as u64 - 1);
        if terms > MAX_TERMS as u64 {
            return Err(format!(
                "the keystore shape {t}-of-{n} needs C({}, {}) = {terms} terms, more than MAX_TERMS",
                n - 1,
                t - 1
            ));
        }
        if (share.threshold as usize, share.operators as usize, share.index as usize) != (t, n, index) {
            return Err("the share does not match the threshold, operators or index of the keystore".into());
        }
        if share.public_parameter != wots::pk_parameter(&self.pubkey) {
            return Err("the public parameter of the share is not the first half of pubkey".into());
        }
        if share.term_seeds.len() as u64 != terms {
            return Err(format!(
                "the share has {} term seeds, not C({}, {}) = {terms}",
                share.term_seeds.len(),
                n - 1,
                t - 1
            ));
        }
        if share.pair_keys.len() != n {
            return Err(format!("the share has {} pair keys, not {n}", share.pair_keys.len()));
        }
        if share.pair_keys[index] != [0; 32] {
            return Err(format!("the pair key of the share at its index {index} is not zero"));
        }
        match (share.vrf_seed.is_some(), self.vrf.is_some()) {
            (true, false) => Err("the share has a VRF seed and the keystore no vrf".into()),
            (false, true) => Err("the keystore has a vrf and the share no VRF seed".into()),
            _ => Ok(()),
        }
    }

    /// Loading, step 5: the VRF root recomputed from the seed over the slots, if the key has a VRF tree.
    pub fn check_vrf(&self, share: &Share) -> Result<(), String> {
        let (Some(vrf), Some(seed)) = (self.vrf, share.vrf_seed) else {
            return Ok(());
        };
        let (first, last) = vrf.slots;
        let key = (first <= last)
            .then(|| lean_vrf::VrfKey::pruned(seed, first..=last))
            .flatten()
            .ok_or("the vrf slots are not valid")?;
        match key.root() == vrf.root {
            true => Ok(()),
            false => Err("the VRF seed over vrf.slots does not give vrf.root".into()),
        }
    }
}

/// The clear fields of a keystore that combining reads, all public. Serde ignores every other field, `crypto` among
/// them.
#[derive(Deserialize)]
struct ClearFields {
    pubkey: String,
    threshold: u32,
    operators: u32,
    leaves: Leaves,
    cache: CacheField,
    #[serde(default)]
    origin: Option<String>,
}

/// The public fields of a keystore that a combiner takes, [`Keystore::combine_fields`]. Its leaves are checked
/// (step 3).
#[derive(Clone, Debug, PartialEq)]
pub struct CombineFields {
    pub pubkey: PublicKey,
    pub threshold: u32,
    pub operators: u32,
    pub leaves: Ranges,
    pub cache: CacheId,
    pub origin: Origin,
}

/// The salt and IV of the `crypto` section and the `uuid` of a new keystore, random but for test vectors.
#[derive(Clone, Copy, Debug)]
pub struct Fixed {
    pub salt: [u8; 32],
    pub iv: [u8; 16],
    pub uuid: [u8; 16],
}

impl Fixed {
    pub fn random() -> Fixed {
        let rng = &mut rand::rng();
        Fixed {
            salt: rng.random(),
            iv: rng.random(),
            uuid: rng.random(),
        }
    }
}

/// The key derivation of a new keystore.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kdf {
    Scrypt { log_n: u8, r: u32, p: u32 },
    Pbkdf2 { c: u32 },
}

impl Default for Kdf {
    /// The parameters of the ERC-8519 test vectors, which it calls a minimum.
    fn default() -> Kdf {
        Kdf::Scrypt { log_n: 18, r: 8, p: 1 }
    }
}

/// The password as bytes, as ERC-2335 encodes it: NFKD, without the C0, Delete and C1 control codes.
///
/// The buffer is sized before it is filled, so it never grows: a growing buffer would leave copies of the password in
/// freed memory that nothing zeroes.
pub fn encode_password(password: &str) -> Zeroizing<Vec<u8>> {
    let kept = || password.nfkd().filter(|&c| !matches!(c as u32, 0..=0x1f | 0x7f..=0x9f));
    let mut bytes = Zeroizing::new(Vec::with_capacity(kept().map(char::len_utf8).sum()));
    let mut buffer = [0; 4];
    for c in kept() {
        bytes.extend_from_slice(c.encode_utf8(&mut buffer).as_bytes());
    }
    buffer.zeroize();
    bytes
}

/// The decryption key, zeroed on drop. The scrypt and PBKDF2 crates do not zero their own working memory.
fn decryption_key(password: &[u8], kdf: &Module) -> Result<Zeroizing<[u8; DKLEN]>, String> {
    let params = &kdf.params;
    let number = |name: &str| {
        let value = params[name].as_u64().ok_or(format!("the kdf has no number {name}"))?;
        u32::try_from(value).map_err(|_| format!("the kdf has a large {name}"))
    };
    if params["dklen"].as_u64() != Some(DKLEN as u64) {
        return Err(format!("the kdf dklen must be {DKLEN}"));
    }
    let salt = params["salt"].as_str().ok_or("the kdf has no salt")?;
    let salt = hex::decode(salt).map_err(|_| "the kdf salt is not hex")?;
    let mut key = Zeroizing::new([0; DKLEN]);
    match kdf.function.as_str() {
        "scrypt" => {
            let n = number("n")?;
            if !n.is_power_of_two() || n < 2 {
                return Err("the scrypt n must be a power of two".into());
            }
            let params = scrypt::Params::new(n.trailing_zeros() as u8, number("r")?, number("p")?)
                .map_err(|error| format!("the scrypt parameters: {error}"))?;
            scrypt::scrypt(password, &salt, &params, &mut key[..]).map_err(|error| error.to_string())?;
        }
        "pbkdf2" if params["prf"] == "hmac-sha256" => {
            pbkdf2::pbkdf2_hmac::<Sha256>(password, &salt, number("c")?, &mut key[..]);
        }
        "pbkdf2" => return Err("the pbkdf2 prf must be hmac-sha256".into()),
        function => return Err(format!("unknown kdf {function}")),
    }
    Ok(key)
}

/// The checksum's pre-image: `DK_slice | iv | BE32(len(ciphertext)) | ciphertext | fields`, with the `fields` of
/// [`Public::checksum_fields`].
pub(crate) fn checksum_pre_image(
    key: &[u8; DKLEN],
    iv: &[u8; 16],
    ciphertext: &[u8],
    fields: &[u8],
) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(32 + 16 + 4 + ciphertext.len() + fields.len()));
    out.extend_from_slice(&key[32..]);
    out.extend_from_slice(iv);
    out.extend_from_slice(&(ciphertext.len() as u32).to_be_bytes());
    out.extend_from_slice(ciphertext);
    out.extend_from_slice(fields);
    out
}

fn checksum(key: &[u8; DKLEN], iv: &[u8; 16], ciphertext: &[u8], fields: &[u8]) -> [u8; 32] {
    Sha256::digest(&*checksum_pre_image(key, iv, ciphertext, fields)).into()
}

fn apply_keystream(key: &[u8; DKLEN], iv: &[u8; 16], bytes: &mut [u8]) {
    let mut cipher = Aes256Ctr::new(key[..32].try_into().unwrap(), iv.into());
    cipher.apply_keystream(bytes);
}

/// The `crypto` section for `secret` with the clear `fields` under its checksum ([`Public::checksum_fields`]), with a
/// fresh random salt and IV: no two keystores share them.
pub fn encrypt(secret: &[u8], fields: &[u8], password: &[u8], kdf: Kdf) -> Crypto {
    let fixed = Fixed::random();
    encrypt_with(secret, fields, password, kdf, &fixed.salt, &fixed.iv)
}

/// [`encrypt`], with this salt and IV. Private: a reused salt or IV weakens every keystore that shares it, so only
/// [`encrypt`] (fresh random values) and the test vectors (`Keystore::new_with`, test builds only) reach it.
fn encrypt_with(secret: &[u8], fields: &[u8], password: &[u8], kdf: Kdf, salt: &[u8; 32], iv: &[u8; 16]) -> Crypto {
    let kdf = match kdf {
        Kdf::Scrypt { log_n, r, p } => Module {
            function: "scrypt".into(),
            params: json!({"dklen": DKLEN, "n": 1u64 << log_n, "p": p, "r": r, "salt": hex::encode(salt)}),
            message: String::new(),
        },
        Kdf::Pbkdf2 { c } => Module {
            function: "pbkdf2".into(),
            params: json!({"dklen": DKLEN, "c": c, "prf": "hmac-sha256", "salt": hex::encode(salt)}),
            message: String::new(),
        },
    };
    let key = decryption_key(password, &kdf).expect("valid kdf parameters");
    let mut ciphertext = secret.to_vec();
    apply_keystream(&key, iv, &mut ciphertext);
    Crypto {
        kdf,
        checksum: Module {
            function: "sha256".into(),
            params: json!({}),
            message: hex::encode(checksum(&key, iv, &ciphertext, fields)),
        },
        cipher: Module {
            function: "aes-256-ctr".into(),
            params: json!({"iv": hex::encode(iv)}),
            message: hex::encode(ciphertext),
        },
    }
}

/// The secret of a `crypto` section whose checksum covers the clear `fields`, zeroed on drop. A wrong password, a
/// changed ciphertext, IV or checksum, and a changed clear field fail the checksum.
pub fn decrypt(crypto: &Crypto, fields: &[u8], password: &[u8]) -> Result<Zeroizing<Vec<u8>>, String> {
    if crypto.cipher.function != "aes-256-ctr" {
        return Err(format!("unknown cipher {}", crypto.cipher.function));
    }
    if crypto.checksum.function != "sha256" {
        return Err(format!("unknown checksum {}", crypto.checksum.function));
    }
    let iv = crypto.cipher.params["iv"].as_str().and_then(|iv| hex::decode(iv).ok());
    let iv: [u8; 16] = iv
        .and_then(|iv| iv.try_into().ok())
        .ok_or("the iv is not 16 bytes of hex")?;
    let mut bytes = Zeroizing::new(hex::decode(&crypto.cipher.message).map_err(|_| "the ciphertext is not hex")?);
    let key = decryption_key(password, &crypto.kdf)?;
    if hex::encode(checksum(&key, &iv, &bytes, fields)) != crypto.checksum.message.to_lowercase() {
        return Err("the password is wrong or the keystore is damaged".into());
    }
    apply_keystream(&key, &iv, &mut bytes);
    Ok(bytes)
}

/// The UUID of version 4 of 16 random bytes.
fn uuid(mut bytes: [u8; 16]) -> String {
    bytes[6] = bytes[6] & 0x0f | 0x40;
    bytes[8] = bytes[8] & 0x3f | 0x80;
    let hex = hex::encode(bytes);
    format!(
        "{}-{}-{}-{}-{}",
        &hex[..8],
        &hex[8..12],
        &hex[12..16],
        &hex[16..20],
        &hex[20..]
    )
}

/// The `N` bytes of the lowercase hex `text`, without `0x`, as the ERC's schema has them.
fn hex_bytes<const N: usize>(text: &str, name: &str) -> Result<[u8; N], String> {
    let lower = text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
    let bytes = lower.then(|| hex::decode(text).ok()).flatten();
    bytes
        .and_then(|bytes| bytes.try_into().ok())
        .ok_or(format!("the {name} is not {N} bytes of lowercase hex"))
}

/// Loading, step 1: the version and the scheme, before the KDF.
fn check_version_scheme(version: Option<u64>, scheme: Option<&str>) -> Result<(), String> {
    match (version, scheme) {
        (Some(VERSION), Some(SCHEME)) => Ok(()),
        (Some(VERSION), scheme) => Err(other_scheme(scheme)),
        (version, _) => Err(format!("the keystore version {version:?} is not {VERSION}")),
    }
}

impl Keystore {
    /// A new keystore of `share` under `password`, with a random salt, IV and UUID.
    pub fn new(share: &Share, public: &Public, password: &str, kdf: Kdf) -> Keystore {
        Keystore::with_fixed(share, public, password, kdf, &Fixed::random())
    }

    /// A new keystore of `share` under `password`, with the salt, IV and UUID of `fixed`: for the test vectors only, so
    /// it exists in test builds alone.
    #[cfg(test)]
    pub(crate) fn new_with(share: &Share, public: &Public, password: &str, kdf: Kdf, fixed: &Fixed) -> Keystore {
        Keystore::with_fixed(share, public, password, kdf, fixed)
    }

    fn with_fixed(share: &Share, public: &Public, password: &str, kdf: Kdf, fixed: &Fixed) -> Keystore {
        Keystore {
            crypto: encrypt_with(
                &share.bytes(),
                &public.checksum_fields(),
                &encode_password(password),
                kdf,
                &fixed.salt,
                &fixed.iv,
            ),
            description: format!(
                "operator {} of a {}-of-{} threshold leanXMSS key",
                public.index, public.threshold, public.operators
            ),
            scheme: SCHEME.into(),
            pubkey: hex::encode(public.pubkey),
            path: String::new(),
            uuid: uuid(fixed.uuid),
            version: VERSION,
            chain_id: public.chain_id,
            role: ROLE_VALIDATOR,
            threshold: public.threshold,
            operators: public.operators,
            index: public.index,
            leaves: public.leaves.clone(),
            layout: public.layout.clone(),
            vrf: public.vrf.map(|vrf| VrfField {
                root: hex::encode(vrf.root),
                slots: LeafRange {
                    first: vrf.slots.0,
                    last: vrf.slots.1,
                },
            }),
            cache: CacheField {
                sha256: hex::encode(public.cache.sha256),
                size: public.cache.size,
                hash_tree_root: public.cache.hash_tree_root.map(hex::encode),
            },
            origin: public.origin.field().map(str::to_string),
        }
    }

    /// Parses a keystore, and refuses another version or scheme before it reads the other fields.
    pub fn parse(json: &str) -> Result<Keystore, String> {
        let value: Value = serde_json::from_str(json).map_err(|error| format!("the keystore is not JSON: {error}"))?;
        check_version_scheme(value["version"].as_u64(), value["scheme"].as_str())?;
        serde_json::from_value(value).map_err(|error| format!("the keystore is damaged: {error}"))
    }

    pub fn read(path: &Path) -> Result<Keystore, String> {
        let json = fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
        Keystore::parse(&json)
    }

    pub fn to_json(&self) -> String {
        serde_json::to_string_pretty(self).unwrap()
    }

    /// Writes the keystore to the new file `path`, readable only by its owner.
    pub fn write(&self, path: &Path) -> Result<(), String> {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(path)
            .map_err(|error| format!("{}: {error}", path.display()))?;
        file.write_all(self.to_json().as_bytes())
            .and_then(|()| file.sync_all())
            .map_err(|error| error.to_string())
    }

    /// The clear fields, decoded. It does not check the leaves, which is step 3 of Loading ([`Leaves::ranges`]).
    pub fn public(&self) -> Result<Public, String> {
        let vrf = match &self.vrf {
            Some(vrf) => Some(Vrf {
                root: hex_bytes(&vrf.root, "vrf.root")?,
                slots: (vrf.slots.first, vrf.slots.last),
            }),
            None => None,
        };
        if !(1..=MAX_CHAIN_ID).contains(&self.chain_id) {
            return Err(format!(
                "the keystore chain_id {} is not in 1..={MAX_CHAIN_ID}",
                self.chain_id
            ));
        }
        if self.role != ROLE_VALIDATOR {
            return Err(format!(
                "the keystore role {} is not {ROLE_VALIDATOR}, a validator",
                self.role
            ));
        }
        Ok(Public {
            pubkey: hex_bytes(&self.pubkey, "pubkey")?,
            chain_id: self.chain_id,
            threshold: self.threshold,
            operators: self.operators,
            index: self.index,
            leaves: self.leaves.clone(),
            layout: self.layout.clone(),
            vrf,
            cache: self.cache.id()?,
            origin: Origin::parse(self.origin.as_deref())?,
        })
    }

    /// The clear fields that a combiner needs from a keystore or from its public part (a keystore without `crypto`),
    /// with the checks of the version and the scheme (step 1) and of the leaves (step 3). It never reads `crypto`,
    /// which may be absent or anything.
    pub fn combine_fields(json: &str) -> Result<CombineFields, String> {
        let value: Value = serde_json::from_str(json).map_err(|error| format!("the keystore is not JSON: {error}"))?;
        check_version_scheme(value["version"].as_u64(), value["scheme"].as_str())?;
        let fields: ClearFields =
            serde_json::from_value(value).map_err(|error| format!("the keystore clear fields are damaged: {error}"))?;
        Ok(CombineFields {
            pubkey: hex_bytes(&fields.pubkey, "pubkey")?,
            threshold: fields.threshold,
            operators: fields.operators,
            leaves: fields.leaves.ranges()?,
            cache: fields.cache.id()?,
            origin: Origin::parse(fields.origin.as_deref())?,
        })
    }

    /// Loading, step 1: the version and the scheme.
    pub fn check_version_scheme(&self) -> Result<(), String> {
        check_version_scheme(Some(self.version), Some(&self.scheme))
    }

    /// The share, after the checks of the version and the scheme (step 1) and of the password, whose checksum covers
    /// the clear fields: a changed field fails as a wrong password does. It does not check the share against the clear
    /// fields, which is step 2 ([`Public::check_share`]).
    pub fn decrypt(&self, password: &str) -> Result<Share, String> {
        check_version_scheme(Some(self.version), Some(&self.scheme))?;
        let fields = self.public()?.checksum_fields();
        Share::parse(&decrypt(&self.crypto, &fields, &encode_password(password))?)
    }

    /// The checksum recomputed over the clear fields as they now are, as a writer that knows the password would seal
    /// fields it changed: for tests of the loading checks behind the checksum. Unchanged if the fields don't parse or
    /// the KDF doesn't run.
    #[cfg(test)]
    pub(crate) fn reseal(&mut self, password: &str) {
        let Ok(public) = self.public() else { return };
        let crypto = &mut self.crypto;
        let Ok(key) = decryption_key(&encode_password(password), &crypto.kdf) else {
            return;
        };
        let iv = crypto.cipher.params["iv"].as_str().and_then(|iv| hex::decode(iv).ok());
        let (Some(Ok(iv)), Ok(bytes)) = (iv.map(<[u8; 16]>::try_from), hex::decode(&crypto.cipher.message)) else {
            return;
        };
        crypto.checksum.message = hex::encode(checksum(&key, &iv, &bytes, &public.checksum_fields()));
    }
}

#[cfg(test)]
pub mod schema;

#[cfg(test)]
mod tests {
    use crate::keystore::*;
    use crate::node::store::tests::temp_dir;

    /// The scrypt, PBKDF2 and builder test vectors of ERC-8519 (merged text, `ERCS/erc-8519.md`, "Test Cases"). The
    /// validators encrypt the account seed of ERC-8517 test case 0 (`m/5326/3600/1/0/0/0`), the builder that of test
    /// case 2 (`m/5326/3600/1/1/0/0`).
    const SCRYPT: &str = r#"{"crypto":{"kdf":{"function":"scrypt","params":{"dklen":64,"n":262144,"p":1,"r":8,"salt":"cf891b609508bcbb105fd9147f881d9c9e195e1bbd5817b7185be614015de811"},"message":""},"checksum":{"function":"sha256","params":{},"message":"65b3997a19b966955ccbcbc6ceacb60c8cd0aaddb85d3bc9b19de0d5f4c74bbb"},"cipher":{"function":"aes-256-ctr","params":{"iv":"757fb40f98a9654c92ac2497f32d3e46"},"message":"1eff6e1449779c95f5d2c99d3eb9d6a9a741fdbb8b0cb5a8cec360a4ebf343e1"}},"description":"This is a test keystore that uses scrypt to secure the secret.","scheme":"leanxmss","chain_id":1,"role":0,"pubkey":"a0269a5e0a6e89aa7d01e5b71fa2d2b1796734a007d57ef201f937965ddd48441e9ab761923d6b4f","vrf_root":"52ab4f181f3a989d155dbe786814ad2be2f74e5321ce908cc2ab1c5df996f3f2dc01c333f8dffd3f","path":"m/5326/3600/1/0/0/0","uuid":"8c5b9f4a-2f0e-4b6d-9a3c-1e7d5f2b8a60","version":5}"#;
    const PBKDF2: &str = r#"{"crypto":{"kdf":{"function":"pbkdf2","params":{"dklen":64,"c":262144,"prf":"hmac-sha256","salt":"794c69e6325692f74cfa6c9c5ec9c9675e5d6027a02acf6152fffc5924cec4eb"},"message":""},"checksum":{"function":"sha256","params":{},"message":"ad26a4489b8010e3bfe4f102e2686fe16f6a4a9e3efdcbc4a26836723e8cb30f"},"cipher":{"function":"aes-256-ctr","params":{"iv":"9e52c11a7896584fcb7adced787c1b07"},"message":"1351dd9ec0b3b38451fb2873e62caea09e200ec01c9f2fb8243dd27c6ada90bb"}},"description":"This is a test keystore that uses PBKDF2 to secure the secret.","scheme":"leanxmss","chain_id":1,"role":0,"pubkey":"a0269a5e0a6e89aa7d01e5b71fa2d2b1796734a007d57ef201f937965ddd48441e9ab761923d6b4f","vrf_root":"52ab4f181f3a989d155dbe786814ad2be2f74e5321ce908cc2ab1c5df996f3f2dc01c333f8dffd3f","path":"m/5326/3600/1/0/0/0","uuid":"3e1f7a92-6c4d-4b8e-b5a1-9d2c0f6e7b34","version":5}"#;
    const BUILDER: &str = r#"{"crypto":{"kdf":{"function":"pbkdf2","params":{"dklen":64,"c":262144,"prf":"hmac-sha256","salt":"e1c1abd3a7d8834ed4cbc2a3fc06c25c069b436d8ec3245ced8ebba9c2ba7288"},"message":""},"checksum":{"function":"sha256","params":{},"message":"ac27fcb66a942c3a144363b55a168e6cb68b0e98c70a24d930eb87f18df44190"},"cipher":{"function":"aes-256-ctr","params":{"iv":"8464b4ab65957a6ff69e6f86664e876f"},"message":"67d50f570d7397a9248f459ec6fedc95befca08af74fa59bc73bdddf09dcaa7a"}},"description":"This is a test keystore for a builder that uses PBKDF2 to secure the secret.","scheme":"leanxmss","chain_id":1,"role":1,"pubkey":"ab64f6242ab6f940b5aef800a76804a47858437b985486d0f4e0a1d95a0e2042faa5c5693cd3702c","path":"m/5326/3600/1/1/0/0","uuid":"4cd4b4de-6875-4032-95e6-0c0920d4ea32","version":5}"#;
    static PASSWORD: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| crate::test_passwords::password("erc"));
    const SEED: &str = "ee1d40066f53bd0d20a88ab57c1280de92664310e9d761cbbdaeca74a4f423ee";
    const BUILDER_SEED: &str = "470b58a1f4c83393bb23a1624580572e97498ee71db90638020242ba5e32dfb8";

    /// A cheap KDF for the tests.
    const FAST: Kdf = Kdf::Scrypt { log_n: 4, r: 8, p: 1 };

    /// ERC-8519's password verification for a whole key, for its test vectors only (this crate reads threshold shares,
    /// whose checksum adds the ciphertext's length and the share's fields): `SHA256(DK_slice | iv | cipher_message |
    /// pubkey | vrf_root | BE32(chain_id) | BE32(role) | BE32(xmss_log_lifetime) | BE32(vrf_log_lifetime))`, where a
    /// builder has no `vrf_root` and no VRF lifetime, and an omitted lifetime counts as 32.
    fn erc_8519_checksum(value: &Value, key: &[u8; DKLEN]) -> [u8; 32] {
        let bytes = |field: &str| hex::decode(value[field].as_str().unwrap()).unwrap();
        let be32 = |field: &str, default: u64| (value[field].as_u64().unwrap_or(default) as u32).to_be_bytes();
        let crypto = &value["crypto"];
        let mut pre_image = key[32..].to_vec();
        pre_image.extend(hex::decode(crypto["cipher"]["params"]["iv"].as_str().unwrap()).unwrap());
        pre_image.extend(hex::decode(crypto["cipher"]["message"].as_str().unwrap()).unwrap());
        pre_image.extend(bytes("pubkey"));
        let validator = value["role"] == 0;
        if validator {
            pre_image.extend(bytes("vrf_root"));
        }
        pre_image.extend(be32("chain_id", 0));
        pre_image.extend(be32("role", 0));
        pre_image.extend(be32("xmss_log_lifetime", 32));
        if validator {
            pre_image.extend(be32("vrf_log_lifetime", 32));
        }
        Sha256::digest(&pre_image).into()
    }

    /// ERC-8519's three test vectors: the password, the KDF and AES-256-CTR give each vector's account seed, and its
    /// password verification (the checksum) holds. Changing the IV, the VRF root or the network fails it.
    #[test]
    fn the_erc_8519_test_vectors_decrypt_and_verify() {
        let password = encode_password(&PASSWORD);
        assert_eq!(hex::encode(&password), "7465737470617373776f7264f09f9491");
        for (json, seed) in [(SCRYPT, SEED), (PBKDF2, SEED), (BUILDER, BUILDER_SEED)] {
            let value: Value = serde_json::from_str(json).unwrap();
            let crypto: Crypto = serde_json::from_value(value["crypto"].clone()).unwrap();
            let key = decryption_key(&password, &crypto.kdf).unwrap();
            assert_eq!(hex::encode(erc_8519_checksum(&value, &key)), crypto.checksum.message);
            let iv: [u8; 16] = hex::decode(crypto.cipher.params["iv"].as_str().unwrap())
                .unwrap()
                .try_into()
                .unwrap();
            let mut bytes = hex::decode(&crypto.cipher.message).unwrap();
            apply_keystream(&key, &iv, &mut bytes);
            assert_eq!(hex::encode(bytes), seed);

            let changed = |edit: &dyn Fn(&mut Value)| {
                let mut value = value.clone();
                edit(&mut value);
                hex::encode(erc_8519_checksum(&value, &key)) != crypto.checksum.message
            };
            assert!(changed(&|v| {
                let iv = v["crypto"]["cipher"]["params"]["iv"].as_str().unwrap().to_owned();
                let last = u8::from_str_radix(&iv[30..], 16).unwrap() ^ 1;
                v["crypto"]["cipher"]["params"]["iv"] = json!(format!("{}{last:02x}", &iv[..30]));
            }));
            assert!(changed(&|v| v["chain_id"] = json!(2)));
            assert!(!changed(&|v| v["xmss_log_lifetime"] = json!(32)));
            if value["role"] == 0 {
                assert!(changed(&|v| {
                    let root = v["vrf_root"].as_str().unwrap().to_owned();
                    v["vrf_root"] = json!(format!("53{}", &root[2..]));
                }));
            }
        }
    }

    /// The checksum's pre-image, laid out by hand: ERC-8519's leading fields, the ciphertext's length, then the share's
    /// clear fields in order.
    #[test]
    fn the_checksum_pre_image_is_erc_8519_extended_to_the_clear_fields() {
        let public = public();
        let fields = public.checksum_fields();
        let mut expected = vec![];
        expected.extend_from_slice(&public.pubkey);
        expected.extend_from_slice(&[4; 40]);
        expected.extend_from_slice(&1u32.to_be_bytes());
        expected.extend_from_slice(&0u32.to_be_bytes());
        for value in [2u32, 3, 1, 0, 63] {
            expected.extend_from_slice(&value.to_be_bytes());
        }
        expected.extend_from_slice(&[5; 32]);
        expected.extend_from_slice(&[0; 32]);
        expected.extend_from_slice(&(1u64 << 20).to_be_bytes());
        expected.extend_from_slice(&2u32.to_be_bytes());
        for value in [0u32, 7, 1 << 30, (1 << 30) + 7] {
            expected.extend_from_slice(&value.to_be_bytes());
        }
        expected.extend_from_slice(&0u32.to_be_bytes());
        expected.extend_from_slice(&0u32.to_be_bytes());
        assert_eq!(fields, expected);
        let key = [7u8; DKLEN];
        let pre_image = checksum_pre_image(&key, &[8; 16], &[9; 3], &fields);
        assert_eq!(&pre_image[..32], &[7; 32]);
        assert_eq!(&pre_image[32..48], &[8; 16]);
        assert_eq!(&pre_image[48..52], &3u32.to_be_bytes());
        assert_eq!(&pre_image[52..55], &[9; 3]);
        assert_eq!(&pre_image[55..], &fields[..]);
    }

    #[test]
    fn the_key_of_the_kdf_and_the_decrypted_secret_are_zeroed_on_drop() {
        // The types are the check: a test cannot read freed memory without undefined behaviour.
        type Derive = fn(&[u8], &Module) -> Result<Zeroizing<[u8; DKLEN]>, String>;
        let _: Derive = decryption_key;
        let _: fn(&str) -> Zeroizing<Vec<u8>> = encode_password;
        let _: fn(&Share) -> Zeroizing<Vec<u8>> = Share::bytes;
    }

    /// Operator 1 of a 2-of-3 key: 2 term seeds and 3 pair keys, zero at its index.
    fn share(vrf_seed: Option<[u8; 32]>) -> Share {
        Share {
            threshold: 2,
            operators: 3,
            index: 1,
            public_parameter: [7; N],
            term_seeds: vec![[8; 32], [9; 32]],
            pair_keys: vec![[10; 32], [0; 32], [11; 32]],
            vrf_seed,
        }
    }

    fn public() -> Public {
        Public {
            pubkey: wots::public_key(&[3; N], &[7; N]),
            chain_id: 1,
            threshold: 2,
            operators: 3,
            index: 1,
            leaves: Leaves::of(&Ranges::new(vec![(0, 7), (1 << 30, (1 << 30) + 7)]).unwrap()),
            layout: None,
            vrf: Some(Vrf {
                root: [4; lean_vrf::VRF_VALUE_LEN],
                slots: (0, 63),
            }),
            cache: CacheId {
                sha256: [5; 32],
                size: 1 << 20,
                hash_tree_root: None,
            },
            origin: Origin::Ceremony,
        }
    }

    /// The SSZ `ThresholdShare` against bytes laid out by hand (an independent Python script with `struct` and
    /// `hashlib`): `[2, 3, 1]`, `P`, the offsets 35, 99 and 195, then the keys.
    #[test]
    fn the_share_is_the_ssz_threshold_share_of_the_erc() {
        let bytes = share(Some([12; 32])).bytes();
        assert_eq!(bytes.len(), 227);
        assert_eq!(
            hex::encode(&bytes[..SHARE_FIXED_SIZE]),
            "02030107070707070707070707070707070707070707072300000063000000c3000000"
        );
        let sha = |bytes: &[u8]| hex::encode(Sha256::digest(bytes));
        assert_eq!(
            sha(&bytes),
            "f8957bcc453895e25c430443714a8c3c9c9319dd9d6f3aa0f8529f6088b16432"
        );
        assert_eq!(Share::parse(&bytes).unwrap(), share(Some([12; 32])));
        let bytes = share(None).bytes();
        assert_eq!(
            sha(&bytes),
            "265df9250b5feb5cf336141728c1b29e2fa00673e4e4e0535f3d49d82f262b14"
        );
        assert_eq!(Share::parse(&bytes).unwrap(), share(None));

        // A noncanonical encoding is refused: a first offset past the fixed part, offsets out of order, a partial key,
        // a trailing byte, two VRF seeds, or a short fixed part.
        let full = share(Some([12; 32])).bytes().to_vec();
        let with_offset = |k: usize, value: u32| {
            let mut bytes = full.clone();
            bytes[3 + N + 4 * k..3 + N + 4 * k + 4].copy_from_slice(&value.to_le_bytes());
            bytes
        };
        let damaged = Err("the secret of the keystore is not an SSZ ThresholdShare".to_string());
        assert_eq!(Share::parse(&with_offset(0, 36)), damaged);
        assert_eq!(Share::parse(&with_offset(1, 200)), damaged);
        assert_eq!(Share::parse(&with_offset(2, 190)), damaged);
        assert_eq!(Share::parse(&[&full[..], &[0]].concat()), damaged);
        assert_eq!(Share::parse(&[&full[..], &[0; 32]].concat()), damaged);
        assert_eq!(Share::parse(&full[..32]), damaged);
    }

    /// The canonical term order is lexicographic on the sorted members, and differs from the order of the bit sets
    /// from 3-of-5 on: operator 4 of 3-of-5 holds the pairs of 0..4, `{0,1} {0,2} {0,3} {1,2} {1,3} {2,3}`, while
    /// their bit sets 3, 5, 9, 6, 10, 12 sort `{0,1} {0,2} {1,2} {0,3} {1,3} {2,3}`.
    #[test]
    fn the_term_seeds_are_in_canonical_term_order() {
        let group = Group::shape(5, 3).unwrap();
        let members = |k: usize| (0..5).filter(|&i| group.terms[k] >> i & 1 == 1).collect::<Vec<_>>();
        let canonical: Vec<Vec<usize>> = canonical_terms(&group, 4).into_iter().map(members).collect();
        assert_eq!(canonical, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]);
        let by_bit_set: Vec<Vec<usize>> = group.held(4).into_iter().map(members).collect();
        assert_eq!(by_bit_set, [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3]]);

        // The seed of each term goes to its place in canonical order, and back.
        let operator = Operator {
            id: 4,
            public_parameter: [1; N],
            sk: group.held(4).iter().map(|&k| [k as u8; 32]).collect(),
            k_ij: (0..5).map(|j| [(j != 4) as u8 * 50 + j as u8; 32]).collect(),
        };
        let share = Share::of(&group, &operator, None);
        let firsts: Vec<u8> = share.term_seeds.iter().map(|seed| seed[0]).collect();
        let expected: Vec<u8> = canonical_terms(&group, 4).iter().map(|&k| k as u8).collect();
        assert_eq!(firsts, expected);
        assert_ne!(firsts, operator.sk.iter().map(|seed| seed[0]).collect::<Vec<_>>());
        let (back_group, back) = share.operator().unwrap();
        assert_eq!(
            (back_group, back.id, back.sk.clone(), back.k_ij.clone()),
            (group, 4, operator.sk.clone(), operator.k_ij.clone())
        );
        // At 2-of-3 and 3-of-4 the two orders agree.
        for (n, t) in [(3, 2), (4, 3)] {
            let group = Group::shape(n, t).unwrap();
            assert!((0..n).all(|i| canonical_terms(&group, i) == group.held(i)));
        }
        assert_eq!((binomial(4, 2), binomial(30, 15), binomial(3, 4)), (6, 155_117_520, 0));
    }

    #[test]
    fn a_keystore_round_trips_through_its_file_with_scrypt_and_pbkdf2() {
        let dir = temp_dir();
        for (k, kdf) in [FAST, Kdf::Pbkdf2 { c: 1000 }].into_iter().enumerate() {
            for (share, public) in [
                (share(Some([6; 32])), public()),
                (
                    share(None),
                    Public {
                        vrf: None,
                        layout: Some("gasper-v0".into()),
                        origin: Origin::Dealer,
                        ..public()
                    },
                ),
            ] {
                assert_eq!(share.bytes().len(), 195 + 32 * share.vrf_seed.is_some() as usize);
                let keystore = Keystore::new(&share, &public, &crate::test_passwords::password("default"), kdf);
                let path = dir.join(format!("keystore{k}{}.json", share.vrf_seed.is_some()));
                keystore.write(&path).unwrap();
                let read = Keystore::read(&path).unwrap();
                assert_eq!(read, keystore);
                assert_eq!(read.public().unwrap(), public);
                assert_eq!(
                    read.decrypt(&crate::test_passwords::password("default")).unwrap(),
                    share
                );
                assert_eq!(public.check_share(&share), Ok(()));
                // A second write does not replace the file.
                assert!(keystore.write(&path).is_err());
            }
        }
    }

    /// The fields and their shapes are those of the ERC's table; the optional ones are absent unless set.
    #[test]
    fn the_keystore_json_has_the_fields_of_the_erc() {
        let keystore = Keystore::new(
            &share(Some([6; 32])),
            &public(),
            &crate::test_passwords::password("default"),
            FAST,
        );
        let value = serde_json::to_value(&keystore).unwrap();
        let keys: Vec<&str> = value.as_object().unwrap().keys().map(String::as_str).collect();
        let mut expected = [
            "crypto",
            "description",
            "scheme",
            "pubkey",
            "path",
            "uuid",
            "version",
            "chain_id",
            "role",
            "threshold",
            "operators",
            "index",
            "leaves",
            "vrf",
            "cache",
        ];
        expected.sort();
        assert_eq!(keys, expected);
        assert_eq!(
            value["vrf"],
            json!({"root": hex::encode([4; 40]), "slots": {"first": 0, "last": 63}})
        );
        assert_eq!(value["cache"], json!({"sha256": hex::encode([5; 32]), "size": 1 << 20}));
        assert_eq!(
            (&value["path"], &value["version"], &value["scheme"]),
            (&json!(""), &json!(5), &json!(SCHEME))
        );
        let text = keystore.to_json();
        let order: Vec<usize> = [
            "\"crypto\"",
            "\"scheme\"",
            "\"version\"",
            "\"leaves\"",
            "\"vrf\"",
            "\"cache\"",
        ]
        .iter()
        .map(|key| text.find(key).unwrap())
        .collect();
        assert!(order.is_sorted(), "the fields are in the ERC's order");
    }

    /// The keystore satisfies the ERC's JSON schema, but for the two patterns of 64 hex characters that the ERC gives
    /// the 40-byte `pubkey` and `vrf.root`; with those fixed it satisfies it whole.
    #[test]
    fn the_keystore_satisfies_the_json_schema_of_the_erc() {
        use crate::keystore::schema::{ERC_SCHEMA_3DAB0A8A, fixed_schema, validate};
        let erc: Value = serde_json::from_str(ERC_SCHEMA_3DAB0A8A).unwrap();
        let with_vrf = Keystore::new(
            &share(Some([6; 32])),
            &public(),
            &crate::test_passwords::password("default"),
            FAST,
        );
        let optional = Public {
            vrf: None,
            layout: Some("gasper-v0".into()),
            ..public()
        };
        let without_vrf = Keystore::new(
            &share(None),
            &optional,
            &crate::test_passwords::password("default"),
            Kdf::Pbkdf2 { c: 1000 },
        );
        let (with_vrf, without_vrf) = (
            serde_json::to_value(with_vrf).unwrap(),
            serde_json::to_value(without_vrf).unwrap(),
        );
        assert_eq!(validate(&erc, &with_vrf), ["/pubkey: pattern", "/vrf/root: pattern"]);
        assert_eq!(validate(&erc, &without_vrf), ["/pubkey: pattern"]);
        assert_eq!(validate(&fixed_schema(), &with_vrf), Vec::<String>::new());
        assert_eq!(validate(&fixed_schema(), &without_vrf), Vec::<String>::new());
        // The validator does reject: a missing field, another scheme, a count of leaves, chain 0.
        let mut changed = with_vrf.clone();
        changed.as_object_mut().unwrap().remove("cache");
        changed["scheme"] = json!("leanxmss");
        changed["leaves"] = json!(16);
        changed["chain_id"] = json!(0);
        assert_eq!(
            validate(&fixed_schema(), &changed),
            [
                "/cache: required",
                "/chain_id: minimum",
                "/leaves: type",
                "/scheme: enum"
            ]
        );
    }

    #[test]
    fn a_keystore_refuses_a_wrong_password_a_changed_ciphertext_or_checksum_another_scheme_or_version() {
        let keystore = Keystore::new(
            &share(Some([6; 32])),
            &public(),
            &crate::test_passwords::password("default"),
            FAST,
        );
        let wrong = Err("the password is wrong or the keystore is damaged".to_string());
        assert_eq!(keystore.decrypt("another password"), wrong);
        // The control codes and the NFKD form do not change the password.
        assert!(keystore.decrypt("a\u{7f} password\u{1}").is_ok());
        let mut changed = keystore.clone();
        let mut ciphertext = hex::decode(&changed.crypto.cipher.message).unwrap();
        ciphertext[17] ^= 1;
        changed.crypto.cipher.message = hex::encode(ciphertext);
        assert_eq!(changed.decrypt(&crate::test_passwords::password("default")), wrong);
        let mut changed = keystore.clone();
        changed.crypto.checksum.message = hex::encode([0; 32]);
        assert_eq!(changed.decrypt(&crate::test_passwords::password("default")), wrong);
        let mut changed = keystore.clone();
        changed.crypto.kdf.params["dklen"] = json!(32);
        assert_eq!(
            changed.decrypt(&crate::test_passwords::password("default")),
            Err("the kdf dklen must be 64".into())
        );

        let json = |change: &dyn Fn(&mut Value)| {
            let mut value = serde_json::to_value(&keystore).unwrap();
            change(&mut value);
            Keystore::parse(&value.to_string())
        };
        assert_eq!(json(&|_| {}), Ok(keystore.clone()));
        let other = "the keystore scheme Some(\"leanxmss\") is not \"leanxmss-threshold-prawns-v0\"";
        assert_eq!(json(&|value| value["scheme"] = json!("leanxmss")), Err(other.into()));
        assert_eq!(
            json(&|value| value["version"] = json!(4)),
            Err("the keystore version Some(4) is not 5".into())
        );
        // An ERC-8519 keystore of a single key has another scheme.
        assert_eq!(Keystore::parse(SCRYPT), Err(other.into()));
        // Loading, step 1: the version and the scheme are checked before the KDF, which here could not run.
        let mut changed = keystore.clone();
        changed.crypto.kdf.function = "no such kdf".into();
        assert_eq!(
            changed.decrypt(&crate::test_passwords::password("default")),
            Err("unknown kdf no such kdf".into())
        );
        changed.scheme = "leanxmss".into();
        assert_eq!(
            changed.decrypt(&crate::test_passwords::password("default")),
            Err(other.into())
        );
        changed.scheme = SCHEME.into();
        changed.version = 4;
        assert_eq!(
            changed.decrypt(&crate::test_passwords::password("default")),
            Err("the keystore version Some(4) is not 5".into())
        );
        // The hex fields are lowercase, without 0x.
        let mut changed = keystore;
        changed.pubkey = format!("0x{}", changed.pubkey);
        assert_eq!(
            changed.public().err(),
            Some("the pubkey is not 40 bytes of lowercase hex".into())
        );
    }

    /// Loading, step 2: each check of the share against the clear fields.
    #[test]
    fn a_share_that_does_not_match_the_clear_fields_is_refused() {
        let public = public();
        let check = |change: &dyn Fn(&mut Share)| {
            let mut share = share(Some([6; 32]));
            change(&mut share);
            public.check_share(&share).err()
        };
        assert_eq!(check(&|_| {}), None);
        let shape = Some("the share does not match the threshold, operators or index of the keystore".to_string());
        assert_eq!(check(&|share| share.threshold = 3), shape);
        assert_eq!(check(&|share| share.operators = 4), shape);
        assert_eq!(check(&|share| share.index = 2), shape);
        assert_eq!(
            check(&|share| share.public_parameter[0] ^= 1),
            Some("the public parameter of the share is not the first half of pubkey".into())
        );
        assert_eq!(
            check(&|share| share.term_seeds.push([1; 32])),
            Some("the share has 3 term seeds, not C(2, 1) = 2".into())
        );
        assert_eq!(
            check(&|share| share.pair_keys.pop().map(drop).unwrap()),
            Some("the share has 2 pair keys, not 3".into())
        );
        assert_eq!(
            check(&|share| share.pair_keys[1] = [1; 32]),
            Some("the pair key of the share at its index 1 is not zero".into())
        );
        assert_eq!(
            check(&|share| share.vrf_seed = None),
            Some("the keystore has a vrf and the share no VRF seed".into())
        );
        let without = Public {
            vrf: None,
            ..public.clone()
        };
        assert_eq!(
            without.check_share(&share(Some([6; 32]))).err(),
            Some("the share has a VRF seed and the keystore no vrf".into())
        );
        let bad_shape = Public {
            index: 3,
            ..public.clone()
        };
        assert!(bad_shape.check_share(&share(None)).unwrap_err().contains("index < n"));
        let big = Public {
            threshold: 16,
            operators: 31,
            index: 0,
            ..public.clone()
        };
        assert!(
            big.check_share(&share(None))
                .unwrap_err()
                .contains("more than MAX_TERMS")
        );
        let bad_shape = Public { threshold: 4, ..public };
        assert!(bad_shape.check_share(&share(None)).unwrap_err().contains("t <= n"));
    }

    /// Loading, step 3: the leaves are 1 to 16 sorted, disjoint ranges with `first <= last < 2^32`.
    #[test]
    fn the_leaves_are_a_list_of_valid_ranges() {
        let keystore = Keystore::new(
            &share(None),
            &Public { vrf: None, ..public() },
            &crate::test_passwords::password("default"),
            FAST,
        );
        let value = serde_json::to_value(&keystore).unwrap();
        let ranges = json!([{"first": 0, "last": 7}, {"first": 1 << 30, "last": (1 << 30) + 7}]);
        assert_eq!(value["leaves"], ranges);
        let with = |leaves: Value| {
            let mut value = value.clone();
            value["leaves"] = leaves;
            Keystore::parse(&value.to_string()).and_then(|keystore| keystore.leaves.ranges())
        };
        assert!(with(ranges).is_ok());
        assert!(with(json!(16)).is_err());
        assert!(with(json!("16")).is_err());
        assert!(with(json!([])).unwrap_err().contains("at least one range"));
        assert!(with(json!([{"first": 9, "last": 8}])).unwrap_err().contains("empty"));
        assert!(
            with(json!([{"first": 8, "last": 9}, {"first": 0, "last": 3}]))
                .unwrap_err()
                .contains("not sorted")
        );
        assert!(
            with(json!([{"first": 0, "last": 9}, {"first": 9, "last": 12}]))
                .unwrap_err()
                .contains("overlap")
        );
        assert!(
            with(json!([{"first": 0, "last": 1u64 << 32}]))
                .unwrap_err()
                .contains("damaged")
        );
        let many: Vec<Value> = (0..17).map(|k| json!({"first": 4 * k, "last": 4 * k + 1})).collect();
        assert!(with(json!(many)).unwrap_err().contains("at most 16"));
        // tlxmss also refuses adjacent ranges that are not merged.
        assert!(
            with(json!([{"first": 0, "last": 7}, {"first": 8, "last": 9}]))
                .unwrap_err()
                .contains("merged")
        );
    }

    #[test]
    fn a_uuid_has_version_4() {
        let uuid = uuid(rand::random());
        assert_eq!((uuid.len(), &uuid[14..15], &uuid[8..9]), (36, "4", "-"));
        assert!(matches!(&uuid[19..20], "8" | "9" | "a" | "b"));
    }
}

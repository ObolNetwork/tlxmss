//! This module implements the leanXMSS signature of [EIP-8450], from leanVM [`lean_xmss`]: one XMSS tree of height
//! `LOG_LIFETIME = 32` over WOTS+C keys of `V = 80` chains of `N = 20`-byte values (160-bit leanXMSS).
//!
//! - `pp` is the public parameter `P`, and `e` is the leaf index of a one-time key.
//! - [`Levels`] builds a tree of the keys of a few ranges of leaves only, with a public surrogate node beside each node
//!   whose sibling subtree has no key; `levels` is its prefix `0..2^k`. `doc/dkg.md`, Section 3.1, describes this
//!   addition. leanVM's pruned key (`keygen S b` of the lean-xmss spec at `3b90ffe`) covers only the leaves `0..2^b`,
//!   and its surrogates derive from the secret seed; a threshold key covers any ranges and has no such seed, so its
//!   surrogates are hashes of `P` alone. Only `lean_xmss::verify` under `P || root` has to accept the signatures.
//! - The bytes are those of the lean-xmss spec at `627950c`, which leanVM follows from bindings-v0.25.0: the public key
//!   `P || root` ([`public_key`]), the signature's leaf index big-endian ([`signature`]) and the signed context
//!   `leanXMSS:160-v1` and 3 zero bytes.
//! - The randomizer search of `wots_sign` takes a value of the threshold PRF that a quorum opens, in place of `SK.prf`.
//! - Every hash of this crate that `Th` keys by an address uses an address type of its own, [`ADRS_SURROGATE`] to
//!   [`ADRS_PRF_RANDOMIZER`], which neither leanXMSS (0, 1, 2, 5, 8, 9) nor leanSPHINCS (3, 4, 6, 7, 8) uses. A test
//!   checks this.
//!
//! [EIP-8450]: https://eips.ethereum.org/EIPS/eip-8450
//! [`lean_xmss`]: https://github.com/leanEthereum/leanVM/tree/5693a0f899bf77f02e59c567e88c8ac22302555a/crates/lean_xmss

use std::array::from_fn;

use ::lean_xmss::internals::digest_input;
pub use ::lean_xmss::internals::{
    CHAIN_LEN, Digest, N, PREFIX_LEN, PublicParam, RANDOMIZER_LEN, V, adrs, chain, chain_adrs, node, th, wots_pk,
};
pub use ::lean_xmss::{LOG_LIFETIME, MESSAGE_LEN, Message, PUB_KEY_SIZE, Randomizer, SIG_SIZE};
use ::lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
pub use keccak256::{ADRS_LEN, Adrs};
use tracing::instrument;

use crate::ranges::{self, Ranges, Spans};

use self::lean_xmss::{least_trial, randomizer_plus};

mod lean_xmss;

/// The most keys of a ceremony, the largest power of two in a `u32`. The tree has `2^32` leaf indices.
pub const MAX_KEYS: u32 = 1 << 31;

/// The address type of a surrogate node of a threshold key, `Th(P, ADRSc(ADRS_SURROGATE, 0, level, j), empty)`.
/// leanVM's own surrogates (type 8) derive from the secret seed, which no operator holds.
pub const ADRS_SURROGATE: u8 = 16;

/// The address type of the commitment `c_e = Th(P, ADRSc(ADRS_COMMITMENT, e, 0, 0), F(A_rnd(e)))`.
pub const ADRS_COMMITMENT: u8 = 17;

/// The address type of the start of the randomizer search, `R_0 = Trunc_n(H(P || ADRSc(ADRS_GRIND_BASE, e, 0, 0) ||
/// F(A_rnd(e)) || m))`, 102 bytes. Its address type separates it from every `Th` input of leanXMSS (62, 82 or 1,642
/// bytes, an address of an upstream type after `P`), and its length from the first randomizer and the message digest
/// (116 and 124 bytes).
pub const ADRS_GRIND_BASE: u8 = 18;

/// The address type of the input of the threshold PRF at position `j` of chain `i` of key `e`, `ADRSc(ADRS_PRF_CHAIN,
/// e, i, j)`. It is an input of `F` under its own tag block, never of `Th`.
pub const ADRS_PRF_CHAIN: u8 = 19;

/// The address type of `A_rnd(e) = ADRSc(ADRS_PRF_RANDOMIZER, e, 0, 0)`, the input of the threshold PRF for the
/// randomizer of key `e`. It is an input of `F`, never of `Th`.
pub const ADRS_PRF_RANDOMIZER: u8 = 20;

/// The leanXMSS parameter set of this crate, which the cache header names: the signed context of the lean-xmss spec
/// (`leanXMSS:160-v1`, without its padding) and `h`, `w` and `T`. It is not the context of leanVM before
/// bindings-v0.25.0 (`leanXMSS:h32w4T160`), so a cache of that format, whose keys sign in another format, is refused.
pub const PARAMETER_SET: &[u8] = b"leanXMSS:160-v1:h32w4T160";
const _: () = assert!(::lean_xmss::internals::CONTEXT.len() == 18 && PARAMETER_SET.len() <= 32);

/// An input of the threshold PRF: a compressed address of one of this crate's types.
pub type PrfInput = Adrs;

/// A public key `P || root`, as leanVM and the lean-xmss spec encode it.
pub type PublicKey = [u8; PUB_KEY_SIZE];

/// The Merkle root of a public key, its second half.
pub fn pk_root(public_key: &PublicKey) -> Digest {
    public_key[N..].try_into().unwrap()
}

/// The public parameter `P` of a public key, its first half.
pub fn pk_parameter(public_key: &PublicKey) -> Digest {
    public_key[..N].try_into().unwrap()
}

/// The public key `P || root`.
pub fn public_key(root: &Digest, public_parameter: &Digest) -> PublicKey {
    let mut out = [0; PUB_KEY_SIZE];
    out[..N].copy_from_slice(public_parameter);
    out[N..].copy_from_slice(root);
    out
}
const _: () = assert!(PUB_KEY_SIZE == 2 * N);

/// The full signature of key `e`: its leaf index, 4 bytes big-endian, then the randomizer and the chain values
/// (`wots`), then the path.
pub fn signature(e: u32, wots: &[u8], path: &[u8]) -> Vec<u8> {
    [&e.to_be_bytes()[..], wots, path].concat()
}

/// The leaf index of a signature, its first 4 bytes, big-endian; none for a signature of fewer bytes.
pub fn signature_leaf(signature: &[u8]) -> Option<u32> {
    Some(u32::from_be_bytes(signature.get(..4)?.try_into().unwrap()))
}

pub fn xor(a: Digest, b: Digest) -> Digest {
    from_fn(|i| a[i] ^ b[i])
}

/// The input of the threshold PRF for position `position` of chain `chain` of key `e`.
pub fn prf_address(e: u32, chain: usize, position: usize) -> PrfInput {
    adrs(ADRS_PRF_CHAIN, e, chain as u32, position as u32)
}

/// The input `A_rnd(e)` of the threshold PRF for the randomizer of key `e`.
pub fn randomizer_address(e: u32) -> PrfInput {
    adrs(ADRS_PRF_RANDOMIZER, e, 0, 0)
}

/// The address of the commitment `c_e` of key `e`.
pub fn commitment_adrs(e: u32) -> Adrs {
    adrs(ADRS_COMMITMENT, e, 0, 0)
}

/// The commitment `c_e` of key `e` to the randomizer value `F(A_rnd(e))`: `Th` under [`commitment_adrs`], an input
/// of the same shape as a chain step.
pub fn commitment(pp: &Digest, e: u32, value: Digest) -> Digest {
    th(pp, &commitment_adrs(e), &value)
}

/// Verifies with the unmodified leanVM verifier, from the bytes of the public key and of the signature.
#[instrument(skip_all)]
pub fn verify(public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let (Ok(public_key), Ok(message), Ok(signature)) =
        (public_key.try_into(), message.try_into(), signature.try_into())
    else {
        return false;
    };
    let (public_key, signature) = (
        LeanXmssPublicKey::from_bytes(public_key),
        LeanXmssSignature::from_bytes(signature),
    );
    ::lean_xmss::verify(&public_key, message, &signature)
}

/// The surrogate of node `j` at `level`, which takes the place of a subtree with no keys: `Th(P, ADRSc(ADRS_SURROGATE,
/// 0, level, j), empty)`. It is public, a hash of `P` alone.
///
/// It follows the surrogate nodes of leanVM in [`tree.rs`], with these differences.
///
/// - leanVM reads SHAKE256 of `P`, the address and the secret seed, which no operator holds. This function hashes no
///   secret.
/// - leanVM uses the address type 8. This function uses [`ADRS_SURROGATE`].
/// - leanVM keeps the prefix `0..2^b` of a key pruned at `b`. [`Levels`] keeps the ranges of the key, up to
///   `ranges::MAX_RANGES`.
///
/// [`tree.rs`]: https://github.com/leanEthereum/leanVM/blob/5693a0f899bf77f02e59c567e88c8ac22302555a/crates/lean_xmss/src/tree.rs
pub fn surrogate(pp: &Digest, level: usize, j: u32) -> Digest {
    th(pp, &adrs(ADRS_SURROGATE, 0, level as u32, j), &[])
}

/// The Merkle levels of the tree of the first keys, a power of two, from the leaves to the root: [`Levels::new`] for the
/// prefix `[(0, leaves.len() - 1)]`, whose levels hold the nodes `0..` of each level.
///
/// A level above the keys holds its node and then the surrogate beside it, so `path` reads each level in one way.
pub fn levels(pp: &Digest, leaves: Vec<Digest>) -> Vec<Vec<Digest>> {
    assert!(leaves.len().is_power_of_two() && leaves.len() <= MAX_KEYS as usize);
    let ranges = Ranges::prefix(leaves.len() as u32).unwrap();
    Levels::new(pp, &ranges, leaves).nodes
}

/// The authentication path of key `k` in the levels of a prefix, as [`levels`] gives them: the sibling at each level
/// from the leaf up. It follows `Tree::path` of [`tree.rs`].
///
/// [`tree.rs`]: https://github.com/leanEthereum/leanVM/blob/5693a0f899bf77f02e59c567e88c8ac22302555a/crates/lean_xmss/src/tree.rs
pub fn path(levels: &[Vec<Digest>], k: usize) -> Vec<u8> {
    (0..LOG_LIFETIME)
        .flat_map(|level| levels[level][(k >> level) ^ 1])
        .collect()
}

/// The Merkle levels of the tree of a key with the leaves `ranges`, from the leaves to the root. It follows `levels`
/// of [`tree.rs`], which also keeps any range of leaves.
///
/// - Level `l` holds the nodes of the runs `spans[l]` of [`Ranges::spans`], in order: each node whose subtree has a
///   leaf of the key, and its sibling. A sibling whose subtree has none is `surrogate(P, l, j)`, also at level 0 beside
///   the edge of a range that does not start or end on an even leaf.
/// - For the prefix of `2^k` leaves, the levels are those of the first keys: `nodes[l]` is the dense level `0..`.
///
/// [`tree.rs`]: https://github.com/leanEthereum/leanVM/blob/5693a0f899bf77f02e59c567e88c8ac22302555a/crates/lean_xmss/src/tree.rs
pub struct Levels {
    pub nodes: Vec<Vec<Digest>>,
    pub spans: Spans,
}

impl Levels {
    /// The levels over `leaves`, the leaf hashes of the keys of `ranges` in the order of [`Ranges::leaves`].
    pub fn new(pp: &Digest, ranges: &Ranges, leaves: Vec<Digest>) -> Levels {
        assert_eq!(leaves.len() as u64, ranges.count());
        let spans = ranges.spans();
        let mut nodes: Vec<Vec<Digest>> = Vec::with_capacity(LOG_LIFETIME + 1);
        let (mut built, mut built_runs) = (leaves, ranges.as_slice().to_vec());
        for (level, span) in spans[..LOG_LIFETIME].iter().enumerate() {
            // The level with the surrogates beside the built nodes.
            let mut stored = Vec::with_capacity(ranges::count(span));
            let (mut values, mut run) = (built.into_iter(), 0);
            for &(first, last) in span {
                for j in first..=last {
                    while run < built_runs.len() && built_runs[run].1 < j {
                        run += 1;
                    }
                    match run < built_runs.len() && built_runs[run].0 <= j {
                        true => stored.push(values.next().unwrap()),
                        false => stored.push(surrogate(pp, level, j)),
                    }
                }
            }
            // The parents of the pairs, each run of the stored level being whole pairs.
            let mut parents = Vec::with_capacity(stored.len() / 2);
            let mut pairs = stored.as_chunks::<2>().0.iter();
            for &(first, last) in span {
                for j in first / 2..=last / 2 {
                    parents.push(node(pp, level + 1, j, pairs.next().unwrap()));
                }
            }
            built = parents;
            built_runs = span.iter().map(|&(first, last)| (first / 2, last / 2)).collect();
            nodes.push(stored);
        }
        nodes.push(built);
        Levels { nodes, spans }
    }

    pub fn root(&self) -> Digest {
        self.nodes[LOG_LIFETIME][0]
    }

    /// The authentication path of `leaf`, which the key must cover.
    pub fn path(&self, leaf: u32) -> Vec<u8> {
        (0..LOG_LIFETIME)
            .flat_map(|level| {
                let position = ranges::offset(&self.spans[level], (leaf >> level) ^ 1);
                self.nodes[level][position.expect("the leaf is one of the key")]
            })
            .collect()
    }
}

/// The version of [`grind`]: the codeword that a signer opens for `(ρ_e, m)` at a leaf is a function of this search, so
/// a leaf guard records it and refuses records of another version, as a changed search could open a second codeword for
/// a message that a record already holds.
pub const GRIND_VERSION: u32 = 0;

/// The randomizer search of `wots_sign` of [`wots.rs`], with the secret value `secret` in place of `SK.prf`: the
/// randomizer and the position of each chain. It is a function of `secret`, `P`, the root, `e` and `message` alone, so
/// each signer finds the same randomizer. The digest it grinds is leanVM's, `H(R | P | root | FRAME | M | BE32(e))`.
///
/// [`wots.rs`]: https://github.com/leanEthereum/leanVM/blob/5693a0f899bf77f02e59c567e88c8ac22302555a/crates/lean_xmss/src/wots.rs
pub fn grind(
    pp: &Digest,
    root: &Digest,
    secret: &Digest,
    e: u32,
    message: &Message,
) -> Result<(Randomizer, [usize; V]), String> {
    let base: Randomizer = keccak256::truncate(grind_base_input(pp, e, secret, message).finalize());
    let input = digest_input(&[0; RANDOMIZER_LEN], pp, root, e, message);
    let (c, x) = least_trial(&input, &base).ok_or_else(no_codeword)?;
    Ok((randomizer_plus(&base, c), x.map(usize::from)))
}

/// A hasher that has absorbed the input of `R_0`, `P || ADRSc(ADRS_GRIND_BASE, e, 0, 0) || secret || m`.
fn grind_base_input(pp: &Digest, e: u32, secret: &Digest, message: &Message) -> keccak256::Hasher {
    let mut hasher = keccak256::Hasher::new();
    hasher
        .update(pp)
        .update(&adrs(ADRS_GRIND_BASE, e, 0, 0))
        .update(secret)
        .update(message);
    hasher
}
const _: () = assert!(PREFIX_LEN + N + MESSAGE_LEN == 102);

/// This function follows `wots_sign` of [`wots.rs`]. It gives the randomizer and the chain values, the bytes of a
/// signature between the leaf index and the path.
///
/// [`wots.rs`]: https://github.com/leanEthereum/leanVM/blob/5693a0f899bf77f02e59c567e88c8ac22302555a/crates/lean_xmss/src/wots.rs
pub async fn wots_sign(
    pp: &Digest,
    root: &Digest,
    secret: &Digest,
    e: u32,
    message: &Message,
    reveal: impl AsyncFnOnce(&[usize; V]) -> Result<Vec<Digest>, String>,
) -> Result<Vec<u8>, String> {
    let (randomizer, digits) = grind(pp, root, secret, e, message)?;
    let values = reveal(&digits).await?;
    Ok([randomizer.to_vec(), values.concat()].concat())
}

fn no_codeword() -> String {
    "no admissible codeword".to_string()
}

#[cfg(test)]
pub mod tests {
    use ::lean_xmss::internals::{ADRS_SURROGATE as UPSTREAM_SURROGATE, codeword, message_digest};
    use keccak256::{ADRS_CHAIN, ADRS_KEYS, ADRS_TREE, ADRS_WOTS_PK, ADRS_WOTS_PRF};

    use crate::ranges::{self, Ranges};
    use crate::wots::*;

    /// The address types of this crate are none of the types of leanXMSS and leanSPHINCS at the pinned revision, and
    /// distinct.
    #[test]
    fn the_address_types_of_this_crate_are_no_upstream_address_type() {
        let upstream = [
            ADRS_CHAIN,
            ADRS_WOTS_PK,
            ADRS_TREE,
            3,
            4,
            ADRS_WOTS_PRF,
            6,
            7,
            UPSTREAM_SURROGATE,
            ADRS_KEYS,
        ];
        assert_eq!(upstream, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
        let own = [
            ADRS_SURROGATE,
            ADRS_COMMITMENT,
            ADRS_GRIND_BASE,
            ADRS_PRF_CHAIN,
            ADRS_PRF_RANDOMIZER,
        ];
        let mut sorted = own.to_vec();
        sorted.dedup();
        assert_eq!(sorted.len(), own.len());
        assert!(own.iter().all(|t| !upstream.contains(t)));
    }

    /// The tag blocks of `prawns::tag` rely on this layout of leanVM: bytes 18 to 26 of each `Th` input `P || ADRSc ||
    /// x` are the layer and the tree of the address, zero.
    #[test]
    fn the_layer_and_tree_bytes_of_every_th_input_are_zero() {
        let pp = [0xff; N];
        for typ in [
            ADRS_CHAIN,
            ADRS_WOTS_PK,
            ADRS_TREE,
            ADRS_SURROGATE,
            ADRS_COMMITMENT,
            ADRS_GRIND_BASE,
        ] {
            let input = [&pp[..], &adrs(typ, u32::MAX, u32::MAX, u32::MAX)].concat();
            assert_eq!(input[N..N + 9], [0; 9]);
            assert_eq!(input.len(), PREFIX_LEN);
        }
    }

    /// The path of each key of a small tree, and of 16 keys of a larger one, folds to its root through the surrogates,
    /// as leanVM's `node` computes it.
    #[test]
    fn the_paths_of_a_tree_of_the_first_keys_fold_to_its_root_through_the_surrogates() {
        let pp = [5; N];
        let mut all = vec![];
        for height in [0, 1, 4, 10] {
            let leaves: Vec<Digest> = (0..1u32 << height).map(|k| [k as u8; N]).collect();
            let levels = levels(&pp, leaves.clone());
            assert_eq!(levels.len(), LOG_LIFETIME + 1);
            for (level, nodes) in levels[..LOG_LIFETIME].iter().enumerate() {
                assert_eq!(nodes.len(), (leaves.len() >> level).max(2));
                if level >= height {
                    assert_eq!(nodes[1], surrogate(&pp, level, 1));
                }
            }
            if height == 0 {
                all.extend(levels[..LOG_LIFETIME].iter().map(|nodes| nodes[1]));
            }
            for k in (0..leaves.len()).step_by((leaves.len() / 16).max(1)) {
                let path = path(&levels, k);
                let node = |level, j, children: &_| node(&pp, level, j as u32, children);
                let root = keccak256::path_fold(leaves[k], k, path.as_chunks().0, node);
                assert_eq!(vec![root], levels[LOG_LIFETIME]);
            }
        }
        // The surrogates of the levels differ.
        all.sort();
        all.dedup();
        assert_eq!(all.len(), LOG_LIFETIME);
    }

    /// The levels of the first keys before the ranges, as a reference for the prefix of [`Levels`].
    fn dense_levels(pp: &Digest, leaves: Vec<Digest>) -> Vec<Vec<Digest>> {
        let mut levels: Vec<Vec<Digest>> = vec![leaves];
        for level in 1..=LOG_LIFETIME {
            let below = &mut levels[level - 1];
            if below.len() == 1 {
                below.push(surrogate(pp, level - 1, 1));
            }
            let up = below.as_chunks().0.iter().zip(0..);
            let up = up.map(|(children, j)| node(pp, level, j, children)).collect();
            levels.push(up);
        }
        levels
    }

    /// The levels of a power-of-two prefix are byte for byte the dense levels of the first keys.
    #[test]
    fn the_levels_of_a_prefix_are_the_dense_levels_of_the_first_keys() {
        let pp = [6; N];
        for count in [1u32, 2, 16, 1024] {
            let leaves: Vec<Digest> = (0..count)
                .map(|k| from_fn(|i| (k as u8) ^ (i as u8) ^ (k >> 8) as u8))
                .collect();
            let ranges = Ranges::prefix(count).unwrap();
            let sparse = Levels::new(&pp, &ranges, leaves.clone());
            let dense = dense_levels(&pp, leaves);
            assert!(sparse.nodes == dense);
            for k in [0, count - 1] {
                assert_eq!(sparse.path(k), path(&dense, k as usize));
            }
        }
    }

    /// The path of each key of several ranges, aligned or not, and of a range at the end of the tree, folds to the root
    /// through the surrogates, and the root differs from that of other ranges with the same leaf hashes.
    #[test]
    fn the_paths_of_the_keys_of_several_ranges_fold_to_the_root_through_the_surrogates() {
        let pp = [5; N];
        let cases = [
            vec![(0, 7), ((1 << 24) + 100, (1 << 24) + 107), (1 << 30, (1 << 30) + 7)],
            vec![(3, 3), (5, 12), (1 << 20, (1 << 20) + 2)],
            vec![(0, 255), (u32::MAX - 2, u32::MAX)],
        ];
        let mut roots = vec![];
        for case in cases {
            let ranges = Ranges::new(case).unwrap();
            let leaves: Vec<Digest> = ranges.leaves().map(|e| from_fn(|i| (e as u8) ^ (i as u8))).collect();
            let levels = Levels::new(&pp, &ranges, leaves.clone());
            for (level, spans) in levels.spans.iter().enumerate() {
                assert_eq!(levels.nodes[level].len(), ranges::count(spans));
            }
            for (k, e) in ranges.leaves().enumerate() {
                let path = levels.path(e);
                let node = |level, j, children: &_| node(&pp, level, j as u32, children);
                let root = keccak256::path_fold(leaves[k], e as usize, path.as_chunks().0, node);
                assert_eq!(root, levels.root());
            }
            roots.push(levels.root());
        }
        roots.dedup();
        assert_eq!(roots.len(), 3);
    }

    /// The valid vectors of ethereum/lean-xmss at `3b90ffe` that its EVM verifier's tests accept, at leaf indices `0`,
    /// `0x2a5`, `0xffffffff`, `0xfffffd59` and `0x04030201`.
    const LEAN_XMSS_VECTORS: &str = include_str!("../vectors/lean-xmss/3b90ffe.json");

    /// [`verify`] accepts the spec's own vectors, reads their leaf index big-endian, and refuses them under a flipped
    /// bit, the halves of the public key swapped and the leaf index's bytes reversed.
    #[test]
    fn verify_accepts_the_vectors_of_lean_xmss_and_refuses_their_variants() {
        let vectors: serde_json::Value = serde_json::from_str(LEAN_XMSS_VECTORS).unwrap();
        let cases = vectors["cases"].as_array().unwrap();
        assert_eq!(cases.len(), 6);
        let flip = |bytes: &[u8], at: usize| {
            let mut out = bytes.to_vec();
            out[at] ^= 1;
            out
        };
        for case in cases {
            let field = |name: &str| hex::decode(case[name].as_str().unwrap()).unwrap();
            let (pk, message, signature) = (field("pubkey"), field("message"), field("signature"));
            let name = case["name"].as_str().unwrap();
            assert!(verify(&pk, &message, &signature), "{name}");
            let leaf =
                ::lean_xmss::LeanXmssSignature::from_bytes(signature.as_slice().try_into().unwrap()).leaf_index();
            assert_eq!(signature_leaf(&signature), Some(leaf), "{name}");
            let pk: PublicKey = pk.try_into().unwrap();
            assert_eq!(public_key(&pk_root(&pk), &pk_parameter(&pk)), pk, "{name}");
            let swapped = public_key(&pk_parameter(&pk), &pk_root(&pk));
            assert!(!verify(&swapped, &message, &signature), "{name}");
            let mut reversed = signature.clone();
            reversed[..4].reverse();
            if reversed != signature {
                assert!(!verify(&pk, &message, &reversed), "{name}");
            }
            for at in [0, 3, 4, 4 + RANDOMIZER_LEN, SIG_SIZE - 1] {
                assert!(!verify(&pk, &message, &flip(&signature, at)), "{name} at {at}");
            }
            assert!(!verify(&flip(&pk, 0), &message, &signature), "{name}");
            assert!(!verify(&flip(&pk, N), &message, &signature), "{name}");
            assert!(!verify(&pk, &flip(&message, 0), &signature), "{name}");
        }
    }

    /// A one-time signature of a key in the clear, with the path of a tree of 4 keys, passes the leanVM verifier under
    /// `P || root` at 2,264 bytes, and fails for another message, and the digits that `grind` gives are the codeword of
    /// leanVM's digest.
    #[tokio::test]
    async fn a_signature_of_a_tree_of_the_first_keys_passes_the_upstream_verifier() {
        let pp = [5; N];
        let start = |e: u32, i: usize| [e as u8 ^ i as u8; N];
        let ends = |e: u32| from_fn(|i| chain(&pp, e, i, 0, CHAIN_LEN - 1, start(e, i)));
        let leaves: Vec<Digest> = (0..4).map(|e| wots_pk(&pp, e, &ends(e))).collect();
        let levels = levels(&pp, leaves);
        let root = levels[LOG_LIFETIME][0];
        let pk = public_key(&root, &pp);
        for (e, message) in [(0, [3; MESSAGE_LEN]), (3, [4; MESSAGE_LEN])] {
            let (randomizer, digits) = grind(&pp, &root, &[7; N], e, &message).unwrap();
            let x = codeword(&message_digest(&randomizer, &pp, &root, e, &message)).unwrap();
            assert_eq!(x.map(usize::from), digits);
            let reveal =
                async |digits: &[usize; V]| Ok((0..V).map(|i| chain(&pp, e, i, 0, digits[i], start(e, i))).collect());
            let wots = wots_sign(&pp, &root, &[7; N], e, &message, reveal).await.unwrap();
            let signature = signature(e, &wots, &path(&levels, e as usize));
            assert_eq!((pk.len(), signature.len()), (PUB_KEY_SIZE, SIG_SIZE));
            assert_eq!((PUB_KEY_SIZE, SIG_SIZE), (40, 2264));
            assert!(verify(&pk, &message, &signature));
            assert!(!verify(&pk, &[9; MESSAGE_LEN], &signature));
        }
    }
}

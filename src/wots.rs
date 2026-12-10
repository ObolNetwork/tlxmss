//! This module implements the leanXMSS signature of [EIP-8450], from leanVM [`lean_xmss`]: one XMSS tree of height
//! `LOG_LIFETIME = 32` over WOTS+C keys of `V = 64` chains.
//!
//! - `pp` is the public parameter `P`, and `e` is the leaf index of a one-time key.
//! - [`Levels`] builds a tree of the keys of a few ranges of leaves only, with a public surrogate node beside each node
//!   whose sibling subtree has no key; `levels` is its prefix `0..2^k`. `doc/dkg.md`, Section 3.1, describes this
//!   addition. leanVM has its own pruned keys, whose `P` and surrogates are
//!   hashes of the secret seed; a threshold key has no such seed, so its surrogates are hashes of `P` alone. Only
//!   `lean_xmss::verify` under `root || P` has to accept the signatures.
//! - The randomizer search of `wots_sign` takes a value of the threshold PRF that a quorum opens, in place of the seed.
//!
//! [EIP-8450]: https://eips.ethereum.org/EIPS/eip-8450
//! [`lean_xmss`]: https://github.com/leanEthereum/leanVM/tree/2af6d8f490ec198bed25d87948c89bd896b87832/crates/lean_xmss

use std::array::from_fn;

pub use ::lean_xmss::internals::{CHAIN_LEN, Digest, TWEAK_CHAIN, V, address, chain, tweak};
use ::lean_xmss::internals::{RANDOMIZER_LEN, TWEAK_MSG, codeword, hasher, message_digest};
pub use ::lean_xmss::{LOG_LIFETIME, Message};
use ::lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use tracing::instrument;

use crate::ranges::{self, Ranges, Spans};

pub(crate) use self::lean_xmss::{TWEAK_PRF, TWEAK_RANDOMIZER, wots_leaf_hash};
use self::lean_xmss::{least_trial, node, th_digests};

mod lean_xmss;

/// The most keys of a ceremony, the largest power of two in a `u32`. The tree has `2^32` leaf indices.
pub const MAX_KEYS: u32 = 1 << 31;

/// The tweak kind of a surrogate node of a threshold key. No leanXMSS hash of leanVM uses it: upstream uses 0, 1, 2, 3,
/// 5, 6 (its own surrogates, a hash of the secret seed), 7 and 12. A test checks this.
pub const TWEAK_SURROGATE: u8 = 13;

/// The tweak kind of the start of the randomizer search, `R_0 = H(P || (TWEAK_GRIND_BASE, 0, e) || F(A_rnd(e)) || m)`.
/// No leanXMSS hash of leanVM uses it, so the base is separated from upstream's `first_randomizer` (kind 7) by its
/// address, not only by the length of its payload. A test checks this.
pub const TWEAK_GRIND_BASE: u8 = 14;

pub fn xor(a: Digest, b: Digest) -> Digest {
    from_fn(|i| a[i] ^ b[i])
}

/// The input of the threshold PRF for position `position` of chain `chain` of key `e`. It is an input of `F`, under its
/// own tag block, and no input of `Th`.
pub fn prf_address(e: u32, chain: usize, position: usize) -> Digest {
    address(&tweak(TWEAK_PRF, chain as u32, e).step(position))
}

/// The input `A_rnd(e)` of the threshold PRF for the randomizer of key `e`, at step 0, or the address of its
/// commitment at step 1.
pub fn randomizer_address(e: u32, step: usize) -> Digest {
    address(&tweak(TWEAK_RANDOMIZER, 0, e).step(step))
}

/// The commitment `c_e` of key `e` to the randomizer value `F(A_rnd(e))`. It hashes the value at `A_rnd(e)` with step
/// 1, which no leanXMSS hash uses: upstream hashes `TWEAK_RANDOMIZER` only at step 0.
pub fn commitment(pp: &Digest, e: u32, value: Digest) -> Digest {
    let address = tweak(TWEAK_RANDOMIZER, 0, e).step(1);
    th_digests(pp, &address, &[value, 0u128.to_le_bytes()])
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

/// The surrogate of node `j` at `level`, which takes the place of a subtree with no keys: `Th(P, (TWEAK_SURROGATE,
/// level, j), empty)`. It is public, a hash of `P` alone.
///
/// It follows the surrogate nodes of leanVM in [`tree.rs`], with these differences.
///
/// - leanVM hashes the scheme seed, which no operator holds. This function hashes no input.
/// - leanVM uses the tweak kind 6. This function uses `TWEAK_SURROGATE`.
/// - leanVM keeps one range of leaves. [`Levels`] keeps the ranges of the key, up to `ranges::MAX_RANGES`.
///
/// [`tree.rs`]: https://github.com/leanEthereum/leanVM/blob/2af6d8f490ec198bed25d87948c89bd896b87832/crates/lean_xmss/src/tree.rs
pub fn surrogate(pp: &Digest, level: usize, j: u32) -> Digest {
    th_digests(pp, &tweak(TWEAK_SURROGATE, level as u32, j), &[])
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
/// [`tree.rs`]: https://github.com/leanEthereum/leanVM/blob/2af6d8f490ec198bed25d87948c89bd896b87832/crates/lean_xmss/src/tree.rs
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
/// [`tree.rs`]: https://github.com/leanEthereum/leanVM/blob/2af6d8f490ec198bed25d87948c89bd896b87832/crates/lean_xmss/src/tree.rs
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

/// The randomizer search of `wots_sign` of [`wots.rs`], with the secret value `secret` in place of the seed: the
/// randomizer and the position of each chain. It is a function of `secret`, `e` and `message` alone, so each signer
/// finds the same randomizer.
///
/// [`wots.rs`]: https://github.com/leanEthereum/leanVM/blob/2af6d8f490ec198bed25d87948c89bd896b87832/crates/lean_xmss/src/wots.rs
pub fn grind(
    pp: &Digest,
    secret: &[u8],
    e: u32,
    message: &Message,
) -> Result<([u8; RANDOMIZER_LEN], [usize; V]), String> {
    let base = {
        let mut hasher = hasher(pp, &tweak(TWEAK_GRIND_BASE, 0, e));
        hasher.update(secret).update(message);
        u128::from_le_bytes(hasher.finalize()[..RANDOMIZER_LEN].try_into().unwrap())
    };
    let address = address(&tweak(TWEAK_MSG, 0, e));
    let input = [pp.as_slice(), &address, message, &[0; RANDOMIZER_LEN]].concat();
    let randomizer = base
        .wrapping_add(u128::from(least_trial(&input, base).ok_or_else(no_codeword)?))
        .to_le_bytes();
    let x = codeword(&message_digest(pp, e, &randomizer, message)).ok_or_else(no_codeword)?;
    Ok((randomizer, x.map(usize::from)))
}

/// This function follows `wots_sign` of [`wots.rs`]. It gives the randomizer and the chain values, the bytes of a
/// signature between the leaf index and the path.
///
/// [`wots.rs`]: https://github.com/leanEthereum/leanVM/blob/2af6d8f490ec198bed25d87948c89bd896b87832/crates/lean_xmss/src/wots.rs
pub async fn wots_sign(
    pp: &Digest,
    secret: &[u8],
    e: u32,
    message: &Message,
    reveal: impl AsyncFnOnce(&[usize; V]) -> Result<Vec<Digest>, String>,
) -> Result<Vec<u8>, String> {
    let (randomizer, digits) = grind(pp, secret, e, message)?;
    let values = reveal(&digits).await?;
    Ok([randomizer.to_vec(), values.concat()].concat())
}

fn no_codeword() -> String {
    "no admissible codeword".to_string()
}

#[cfg(test)]
pub mod tests {
    use ::lean_xmss::internals::{TWEAK_LEAF, TWEAK_NODE};
    use ::lean_xmss::{PUB_KEY_SIZE, SIG_SIZE};

    use super::lean_xmss::{TWEAK_PARAMETER, TWEAK_SURROGATE as UPSTREAM_SURROGATE};
    use crate::ranges::{self, Ranges};
    use crate::wots::*;

    /// The full signature bytes in the layout of leanVM: the leaf index, then the randomizer and the chain values, then
    /// the path.
    pub fn signature(e: u32, wots: &[u8], path: &[u8]) -> Vec<u8> {
        [&e.to_le_bytes()[..], wots, path].concat()
    }

    /// The tag blocks of `prawns::tag` rely on this layout of leanVM.
    #[test]
    fn the_last_8_bytes_of_an_address_are_zero_for_each_tweak_kind() {
        let kinds = [
            TWEAK_PRF,
            TWEAK_CHAIN,
            TWEAK_LEAF,
            TWEAK_NODE,
            TWEAK_RANDOMIZER,
            TWEAK_MSG,
            TWEAK_SURROGATE,
            TWEAK_GRIND_BASE,
        ];
        for (kind, step) in kinds.into_iter().flat_map(|kind| (0..8).map(move |step| (kind, step))) {
            let address = address(&tweak(kind, (1 << 24) - 1, u32::MAX).step(step));
            assert_eq!(address[8..], [0; 8]);
        }
    }

    /// The surrogate tweak kind is none of the kinds of leanVM, and the commitment address `(TWEAK_RANDOMIZER, step 1)`
    /// is none of the addresses of leanVM, which hashes `TWEAK_RANDOMIZER` only at step 0.
    #[test]
    fn the_surrogate_and_commitment_addresses_are_no_upstream_th_address() {
        let upstream = [
            TWEAK_PRF,
            TWEAK_CHAIN,
            TWEAK_LEAF,
            TWEAK_NODE,
            TWEAK_PARAMETER,
            UPSTREAM_SURROGATE,
            TWEAK_RANDOMIZER,
            TWEAK_MSG,
        ];
        assert_eq!(upstream, [0, 1, 2, 3, 5, 6, 7, 12]);
        assert!(!upstream.contains(&TWEAK_SURROGATE) && TWEAK_SURROGATE < 32);
        assert!(!upstream.contains(&TWEAK_GRIND_BASE) && TWEAK_GRIND_BASE < 32 && TWEAK_GRIND_BASE != TWEAK_SURROGATE);
        // The kind byte holds the step in its top 3 bits, so the commitment's address byte 7 differs from upstream's.
        let (commitment, upstream) = (randomizer_address(9, 1), address(&tweak(TWEAK_RANDOMIZER, 0, 9)));
        assert_eq!(
            (commitment[..7] == upstream[..7], commitment[7] != upstream[7]),
            (true, true)
        );
    }

    /// The path of each key of a small tree, and of 16 keys of a larger one, folds to its root through the surrogates,
    /// as the copied `node` of leanVM computes it.
    #[test]
    fn the_paths_of_a_tree_of_the_first_keys_fold_to_its_root_through_the_surrogates() {
        let pp = [5; 16];
        let mut all = vec![];
        for height in [0, 1, 4, 10] {
            let leaves: Vec<Digest> = (0..1u32 << height).map(|k| [k as u8; 16]).collect();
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
                let root = keccak256::path_fold(leaves[k], k, path.as_chunks().0, |_| {}, node);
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

    /// The levels of a power-of-two prefix are byte for byte the levels of the first keys before the ranges.
    #[test]
    fn the_levels_of_a_prefix_are_the_dense_levels_of_the_first_keys() {
        let pp = [6; 16];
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
        let pp = [5; 16];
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
                let root = keccak256::path_fold(leaves[k], e as usize, path.as_chunks().0, |_| {}, node);
                assert_eq!(root, levels.root());
            }
            roots.push(levels.root());
        }
        roots.dedup();
        assert_eq!(roots.len(), 3);
    }

    /// A one-time signature of a key in the clear, with the path of a tree of 4 keys, passes the leanVM verifier under
    /// `root || P`, and fails for another message.
    #[tokio::test]
    async fn a_signature_of_a_tree_of_the_first_keys_passes_the_upstream_verifier() {
        let pp = [5; 16];
        let start = |e: u32, i: usize| [e as u8 ^ i as u8; 16];
        let ends = |e: u32| from_fn(|i| chain(&pp, e, i, 0, CHAIN_LEN - 1, start(e, i)));
        let leaves: Vec<Digest> = (0..4).map(|e| wots_leaf_hash(&pp, e, &ends(e))).collect();
        let levels = levels(&pp, leaves);
        let pk = [levels[LOG_LIFETIME][0], pp].concat();
        for (e, message) in [(0, [3; 32]), (3, [4; 32])] {
            let reveal =
                async |digits: &[usize; V]| Ok((0..V).map(|i| chain(&pp, e, i, 0, digits[i], start(e, i))).collect());
            let wots = wots_sign(&pp, &[7; 16], e, &message, reveal).await.unwrap();
            let signature = signature(e, &wots, &path(&levels, e as usize));
            assert_eq!((pk.len(), signature.len()), (PUB_KEY_SIZE, SIG_SIZE));
            assert!(verify(&pk, &message, &signature));
            assert!(!verify(&pk, &[9; 32], &signature));
        }
    }
}

//! This module implements the setup of the keys. It is the commit-reveal of the keygen of the leanXMSS note (Section
//! 2.1), and then the echo of `setup.rs` of the leanSPHINCS [prototype].
//!
//! - Each operator deals a fresh part of each term that it holds and a part for each other operator. The key of a term
//!   derives from the parts of all its holders, and a pair key derives from the parts of both operators.
//! - A commitment hashes its sender, its receiver and the reveal. The two names are an addition to the note, so an
//!   operator cannot copy the commitment of another, as in [CF01].
//! - The echo carries a hash of the term keys that the two operators share, and an operator aborts on a mismatch.
//! - `dkg::seed_gen` uses the setup for `P`, the seeds and the pair keys. The ceremonies use the seeds and the pair
//!   keys as their PRSS keys.
//! - Each hash has the byte 0 of the seed generation phase after its tag, as `Layouts.lean` of the DKG proofs fixes the
//!   bytes.
//!
//! The keygen of the prototype sends the parts in one round with no commitments.
//!
//! [CF01]: https://eprint.iacr.org/2001/055
//! [prototype]: https://github.com/TomWambsgans/sphincs.art/tree/df77d5671f70ba4959264183296777bdddec778d/crates/rss

use std::iter;

use rand::{CryptoRng, Rng};

use crate::node::net::Channel;
use crate::prawns::{Group, Key, Tag, tag, tagged_hash};

/// The tags of the setup hashes. Each input has the phase byte 0 first after the tag block.
pub const COMMIT: &Tag = &tag(b"thlxmss-commit");
pub const DERIVE: &Tag = &tag(b"thlxmss-derive");
pub const SHARED_KEYS: &Tag = &tag(b"thlxmss-shared-keys");

/// The kind of a key that a setup derives.
#[derive(Clone, Copy, Debug)]
pub enum KeyKind {
    Parameter = 0,
    Term = 1,
    Pair = 2,
}

/// The commitment `H("thlxmss-commit" || 0 || u8(i) || u8(j) || reveal)` of operator `i` to its reveal to operator
/// `j`. It names the sender and the receiver, so an operator cannot copy the commitment of another, as in
/// [CF01].
///
/// [CF01]: https://eprint.iacr.org/2001/055
pub fn commitment(i: usize, j: usize, reveal: &[u8]) -> Key {
    tagged_hash(COMMIT, &[&[0, i as u8, j as u8], reveal])
}

/// The key `H("thlxmss-derive" || 0 || u8(kind) || parts)` from its parts.
pub fn derive(kind: KeyKind, parts: &[&[u8]]) -> Key {
    tagged_hash(DERIVE, &[&[&[0, kind as u8][..]], parts].concat())
}

/// Commits to `outgoing[j]` for each operator `j` in one round and reveals in the next round.
pub async fn commit_reveal(channel: &mut Channel, id: usize, outgoing: Vec<Vec<u8>>) -> Result<Vec<Vec<u8>>, String> {
    let commitments: Vec<Vec<u8>> = (0..outgoing.len())
        .map(|j| match j == id {
            true => vec![],
            false => commitment(id, j, &outgoing[j]).to_vec(),
        })
        .collect();
    let commitments = channel.exchange_bytes(commitments).await?;
    reveal(channel, id, &commitments, outgoing).await
}

/// Reveals `outgoing[j]` to each operator `j` in one round. It accepts the reveal `r` of `j` only
/// if `r` has the length of `outgoing[j]` and `commitment(j, id, r)` is the commitment of `j`.
async fn reveal(
    channel: &mut Channel,
    id: usize,
    commitments: &[Vec<u8>],
    outgoing: Vec<Vec<u8>>,
) -> Result<Vec<Vec<u8>>, String> {
    let revealed = channel.exchange_bytes(outgoing.clone()).await?;
    let honest =
        |j: usize| revealed[j].len() == outgoing[j].len() && commitment(j, id, &revealed[j])[..] == commitments[j];
    match (0..outgoing.len()).find(|&j| j != id && !honest(j)) {
        Some(j) => Err(format!("operator {j} reveals a value that differs from its commitment")),
        None => Ok(revealed),
    }
}

/// The fresh parts that one operator deals in a setup, one for each term and one for each other
/// operator.
pub struct Parts {
    terms: Vec<Key>,
    pairs: Vec<Key>,
}

impl Parts {
    pub fn random(group: &Group, rng: &mut impl CryptoRng) -> Parts {
        Parts {
            terms: (0..group.terms.len()).map(|_| rng.random()).collect(),
            pairs: (0..group.n).map(|_| rng.random()).collect(),
        }
    }

    /// The reveal of operator `i` to operator `j`, the parts of the terms that both hold in term
    /// order and then the pair part for `j`.
    pub fn reveal(&self, group: &Group, i: usize, j: usize) -> Vec<u8> {
        let shared = shared(group, i, j).into_iter().map(|k| &self.terms[k][..]);
        shared.chain([&self.pairs[j][..]]).collect::<Vec<_>>().concat()
    }

    /// The term keys and the pair keys of operator `id` from its own parts and the reveal of each
    /// other operator.
    ///
    /// - The key of a held term derives from the parts of all its holders in operator order.
    /// - The pair key with `j` derives from the part of the lower operator and then the part of the higher operator. It
    ///   is zero at `j = id`.
    pub fn keys(&self, group: &Group, id: usize, revealed: &[&[u8]]) -> (Vec<Key>, Vec<Key>) {
        let term_part = |j: usize, k: usize| -> &[u8] {
            match j == id {
                true => &self.terms[k],
                false => {
                    let position = shared(group, id, j).iter().position(|&s| s == k).unwrap();
                    &revealed[j][32 * position..][..32]
                }
            }
        };
        let terms = group
            .held(id)
            .into_iter()
            .map(|k| {
                let holders = (0..group.n).filter(|&j| group.holds(j, k));
                derive(KeyKind::Term, &holders.map(|j| term_part(j, k)).collect::<Vec<_>>())
            })
            .collect();
        let pairs = (0..group.n)
            .map(|j| match j == id {
                true => [0; 32],
                false => {
                    let theirs = &revealed[j][revealed[j].len() - 32..];
                    let (low, high) = match id < j {
                        true => (&self.pairs[j][..], theirs),
                        false => (theirs, &self.pairs[j][..]),
                    };
                    derive(KeyKind::Pair, &[low, high])
                }
            })
            .collect();
        (terms, pairs)
    }
}

/// The terms that operators `i` and `j` both hold, in term order.
fn shared(group: &Group, i: usize, j: usize) -> Vec<usize> {
    let held = group.held(i).into_iter();
    held.filter(|&k| group.holds(j, k)).collect()
}

/// The echo of operator `id` to operator `j`, the hash of the phase byte 0 and the keys of the terms that both hold.
/// `keys` holds the keys of the held terms of `id`, in the order of `held`.
pub fn shared_keys_hash(group: &Group, id: usize, j: usize, keys: &[Key]) -> Key {
    let held = group.held(id).into_iter().zip(keys);
    let shared = held.filter(|&(k, _)| group.holds(j, k)).map(|(_, key)| &key[..]);
    tagged_hash(SHARED_KEYS, &iter::once(&[0][..]).chain(shared).collect::<Vec<_>>())
}

#[cfg(test)]
mod tests {
    use crate::dkg::mpc::setup::*;

    #[test]
    fn the_setup_hashes_of_each_kind_differ_pairwise() {
        let group = Group::new(2);
        let keys = vec![[5; 32]; group.held(0).len()];
        let derived = [KeyKind::Parameter, KeyKind::Term, KeyKind::Pair].map(|kind| derive(kind, &[&[5; 32]]));
        let hashes: Vec<Key> = derived
            .into_iter()
            .chain([commitment(0, 1, &[5; 32]), shared_keys_hash(&group, 0, 1, &keys)])
            .collect();
        for (i, hash) in hashes.iter().enumerate() {
            assert!(!hashes[..i].contains(hash), "hash {i}");
        }
        let tags = [COMMIT, DERIVE, SHARED_KEYS];
        assert!((0..tags.len()).all(|i| !tags[..i].contains(&tags[i])));
    }
}

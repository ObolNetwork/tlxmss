//! This module implements the setup of the keys. It is the commit-reveal of the keygen of the leanXMSS note (Section
//! 2.1), and then the echo of `setup.rs` of the leanSPHINCS [prototype].
//!
//! - Each operator deals a fresh part of each term that it holds and a part for each other operator. The key of a term
//!   derives from the parts of all its holders, and a pair key derives from the parts of both operators.
//! - When the MPC runs on its own sharing (`n != 2t - 1`), each operator also deals a part of each MPC term that it
//!   holds. An MPC key derives with its own kind byte, so it never equals a signing seed, even where two holder sets
//!   coincide. At `n = 2t - 1` there are no such parts, and the messages keep their bytes.
//! - A commitment hashes its sender, its receiver and the reveal. The two names are an addition to the note, so an
//!   operator cannot copy the commitment of another, as in [CF01].
//! - The echo carries a hash of the term keys that the two operators share, then the kind byte 3 and the MPC keys that
//!   they share if there are any, and an operator aborts on a mismatch.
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
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::dkg::mpc::MpcGroup;
use crate::node::net::Channel;
use crate::prawns::{Group, Key, Tag, tag, tagged_hash};

/// The tags of the setup hashes. Each input has the phase byte 0 first after the tag block.
pub const COMMIT: &Tag = &tag(b"tlxmss-commit");
pub const DERIVE: &Tag = &tag(b"tlxmss-derive");
pub const SHARED_KEYS: &Tag = &tag(b"tlxmss-shared-keys");

/// The kind of a key that a setup derives.
#[derive(Clone, Copy, Debug)]
pub enum KeyKind {
    Parameter = 0,
    Term = 1,
    Pair = 2,
    /// The PRSS key of an MPC term, when the MPC runs on its own sharing.
    MpcTerm = 3,
}

/// The commitment `H("tlxmss-commit" || 0 || u8(i) || u8(j) || reveal)` of operator `i` to its reveal to operator
/// `j`. It names the sender and the receiver, so an operator cannot copy the commitment of another, as in
/// [CF01].
///
/// [CF01]: https://eprint.iacr.org/2001/055
pub fn commitment(i: usize, j: usize, reveal: &[u8]) -> Key {
    tagged_hash(COMMIT, &[&[0, i as u8, j as u8], reveal])
}

/// The key `H("tlxmss-derive" || 0 || u8(kind) || parts)` from its parts.
pub fn derive(kind: KeyKind, parts: &[&[u8]]) -> Key {
    tagged_hash(DERIVE, &[&[&[0, kind as u8][..]], parts].concat())
}

/// Commits to `outgoing[j]` for each operator `j` in one round and reveals in the next round.
pub async fn commit_reveal(channel: &mut Channel, id: usize, outgoing: Vec<Vec<u8>>) -> Result<Vec<Vec<u8>>, String> {
    // The reveals carry parts of the keys of the others, so they are zeroed when the round ends.
    let outgoing = Zeroizing::new(outgoing);
    let commitments: Vec<Vec<u8>> = (0..outgoing.len())
        .map(|j| match j == id {
            true => vec![],
            false => commitment(id, j, &outgoing[j]).to_vec(),
        })
        .collect();
    let commitments = channel.exchange_bytes(commitments).await?;
    reveal(channel, id, &commitments, &outgoing).await
}

/// Reveals `outgoing[j]` to each operator `j` in one round. It accepts the reveal `r` of `j` only
/// if `r` has the length of `outgoing[j]` and `commitment(j, id, r)` is the commitment of `j`.
async fn reveal(
    channel: &mut Channel,
    id: usize,
    commitments: &[Vec<u8>],
    outgoing: &[Vec<u8>],
) -> Result<Vec<Vec<u8>>, String> {
    // The copy that the channel takes is not zeroed: the frames and their buffers are outside this function.
    let revealed = channel.exchange_bytes(outgoing.to_vec()).await?;
    let honest =
        |j: usize| revealed[j].len() == outgoing[j].len() && commitment(j, id, &revealed[j])[..] == commitments[j];
    match (0..outgoing.len()).find(|&j| j != id && !honest(j)) {
        Some(j) => Err(format!("operator {j} reveals a value that differs from its commitment")),
        None => Ok(revealed),
    }
}

/// The fresh parts that one operator deals in a setup, one for each signing term, one for each MPC term if the MPC
/// has its own sharing, and one for each other operator.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct Parts {
    terms: Vec<Key>,
    mpc: Vec<Key>,
    pairs: Vec<Key>,
}

/// The keys of one operator from a setup, zeroed on drop.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct Keys {
    /// The seeds of the held signing terms, in term order.
    pub sk: Vec<Key>,
    /// The PRSS keys of the held MPC terms, in term order. At `n = 2t - 1` they are `sk`.
    pub mpc: Vec<Key>,
    /// The pair key with each operator, zero at the operator itself.
    pub pairs: Vec<Key>,
}

impl Parts {
    pub fn random(group: &MpcGroup, rng: &mut impl CryptoRng) -> Parts {
        let mpc = match group.coincides() {
            true => 0,
            false => group.terms.len(),
        };
        Parts {
            terms: (0..group.sign.terms.len()).map(|_| rng.random()).collect(),
            mpc: (0..mpc).map(|_| rng.random()).collect(),
            pairs: (0..group.n).map(|_| rng.random()).collect(),
        }
    }

    /// The reveal of operator `i` to operator `j`: the parts of the signing terms that both hold in term order, then
    /// the parts of the MPC terms that both hold if the MPC has its own sharing, and then the pair part for `j`.
    pub fn reveal(&self, group: &MpcGroup, i: usize, j: usize) -> Vec<u8> {
        let signing = shared(&group.sign, i, j).into_iter().map(|k| &self.terms[k][..]);
        let mpc = match group.coincides() {
            true => vec![],
            false => shared(group, i, j),
        };
        let mpc = mpc.into_iter().map(|k| &self.mpc[k][..]);
        signing
            .chain(mpc)
            .chain([&self.pairs[j][..]])
            .collect::<Vec<_>>()
            .concat()
    }

    /// The keys of operator `id` from its own parts and the reveal of each other operator.
    ///
    /// - The key of a held term derives from the parts of all its holders in operator order.
    /// - The pair key with `j` derives from the part of the lower operator and then the part of the higher operator. It
    ///   is zero at `j = id`.
    pub fn keys(&self, group: &MpcGroup, id: usize, revealed: &[&[u8]]) -> Keys {
        let sign = &group.sign;
        // The part of term `k` of `access` from operator `j`. In a reveal, the MPC parts follow the signing parts.
        let part = |access: &Group, own: &[Key], mpc: bool, j: usize, k: usize| -> Vec<u8> {
            if j == id {
                return own[k].to_vec();
            }
            let start = if mpc { 32 * shared(sign, id, j).len() } else { 0 };
            let position = shared(access, id, j).iter().position(|&s| s == k).unwrap();
            revealed[j][start + 32 * position..][..32].to_vec()
        };
        let derived = |access: &Group, kind: KeyKind, own: &[Key], mpc: bool| -> Vec<Key> {
            let keys = access.held(id).into_iter().map(|k| {
                let parts: Zeroizing<Vec<Vec<u8>>> = access
                    .holders(k)
                    .into_iter()
                    .map(|j| part(access, own, mpc, j, k))
                    .collect::<Vec<_>>()
                    .into();
                derive(kind, &parts.iter().map(Vec::as_slice).collect::<Vec<_>>())
            });
            keys.collect()
        };
        let sk = derived(sign, KeyKind::Term, &self.terms, false);
        let mpc = match group.coincides() {
            true => sk.clone(),
            false => derived(group, KeyKind::MpcTerm, &self.mpc, true),
        };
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
        Keys { sk, mpc, pairs }
    }
}

/// The terms that operators `i` and `j` both hold, in term order.
fn shared(group: &Group, i: usize, j: usize) -> Vec<usize> {
    let held = group.held(i).into_iter();
    held.filter(|&k| group.holds(j, k)).collect()
}

/// The echo of operator `id` to operator `j`: the hash of the phase byte 0 and the keys of the signing terms that both
/// hold, and then, if the MPC has its own sharing, the kind byte 3 and the keys of the MPC terms that both hold.
pub fn shared_keys_hash(group: &MpcGroup, id: usize, j: usize, keys: &Keys) -> Key {
    let shared = |access: &Group, keys: &[Key]| -> Vec<Key> {
        let held = access.held(id).into_iter().zip(keys);
        held.filter(|&(k, _)| access.holds(j, k)).map(|(_, key)| *key).collect()
    };
    let signing = shared(&group.sign, &keys.sk);
    let mpc = match group.coincides() {
        true => vec![],
        false => shared(group, &keys.mpc),
    };
    let kind = [KeyKind::MpcTerm as u8];
    let mut parts: Vec<&[u8]> = iter::once(&[0][..]).chain(signing.iter().map(|key| &key[..])).collect();
    if !group.coincides() {
        parts.extend(iter::once(&kind[..]).chain(mpc.iter().map(|key| &key[..])));
    }
    tagged_hash(SHARED_KEYS, &parts)
}

#[cfg(test)]
mod tests {
    use crate::dkg::mpc::setup::*;

    #[test]
    fn the_setup_hashes_of_each_kind_differ_pairwise() {
        let group = MpcGroup::new(Group::new(2));
        let wide = MpcGroup::new(Group::with_shape(4, 3));
        let keys = |group: &MpcGroup| Keys {
            sk: vec![[5; 32]; group.sign.held(0).len()],
            mpc: vec![[5; 32]; group.held(0).len()],
            pairs: vec![],
        };
        let kinds = [KeyKind::Parameter, KeyKind::Term, KeyKind::Pair, KeyKind::MpcTerm];
        let derived = kinds.map(|kind| derive(kind, &[&[5; 32]]));
        let hashes: Vec<Key> = derived
            .into_iter()
            .chain([
                commitment(0, 1, &[5; 32]),
                shared_keys_hash(&group, 0, 1, &keys(&group)),
                shared_keys_hash(&wide, 0, 1, &keys(&wide)),
            ])
            .collect();
        for (i, hash) in hashes.iter().enumerate() {
            assert!(!hashes[..i].contains(hash), "hash {i}");
        }
        let tags = [COMMIT, DERIVE, SHARED_KEYS];
        assert!((0..tags.len()).all(|i| !tags[..i].contains(&tags[i])));
    }
}

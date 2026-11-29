//! This module implements the setup of the keys. It is the commit-reveal of the keygen of the leanXMSS note (Section
//! 2.1), and then the echo of `setup.rs` of the leanSPHINCS [prototype].
//!
//! - Each operator deals a fresh part of each term that it holds and a part for each other operator. The key of a term
//!   derives from the parts of all its holders, and a pair key derives from the parts of both operators.
//! - A commitment hashes its phase, its sender, its receiver and the reveal. The two names are an addition to the note,
//!   so an operator cannot copy the commitment of another, as in [CF01].
//! - The echo carries a hash of the term keys that the two operators share, and an operator aborts on a mismatch.
//! - `dkg::seed_gen` uses the setup for the seeds and the pair keys of signing, and `establish` uses it for the PRSS
//!   keys of one ceremony. The phase in each hash keeps the two setups apart.
//!
//! The module differs from the prototype in these points.
//!
//! - The keygen of the prototype sends the parts in one round with no commitments.
//! - The prototype derives its PRSS keys once, in its keygen. Here each ceremony derives fresh PRSS keys in its first
//!   three rounds.
//! - At the end of each ceremony, a production implementation erases its private ceremony state, as `doc/dkg.md`,
//!   Section 3.3, states.
//! - The first message of `establish` also carries the reshare mode and the batch size, so operators with different
//!   values abort before the first gate.
//!
//! [CF01]: https://eprint.iacr.org/2001/055
//! [prototype]: https://github.com/TomWambsgans/sphincs.art/tree/df77d5671f70ba4959264183296777bdddec778d/crates/rss

use std::fmt::Debug;
use std::iter;
use std::sync::Arc;

use clap::ValueEnum;
use primitives::{cast_slice, load_at};
use rand::{CryptoRng, Rng};

use crate::dkg::mpc::reshare::Reshare;
use crate::node::net::{Channel, Network};
use crate::prawns::{Group, Key, Tag, tag, tagged_hash};

/// The tags of the setup hashes. Each input has the phase in its first byte after the tag block.
pub const COMMIT: &Tag = &tag(b"thlxmss-commit");
pub const DERIVE: &Tag = &tag(b"thlxmss-derive");
pub const SHARED_KEYS: &Tag = &tag(b"thlxmss-shared-keys");

/// A setup with commit, reveal and echo.
#[derive(Clone, Copy, Debug)]
pub enum Phase {
    SeedGen = 0,
    Prss = 1,
}

/// The kind of a key that a setup derives.
#[derive(Clone, Copy, Debug)]
pub enum KeyKind {
    Parameter = 0,
    Term = 1,
    Pair = 2,
}

/// The commitment `H("thlxmss-commit" || u8(phase) || u8(i) || u8(j) || reveal)` of operator `i` to its reveal to
/// operator `j`. It names the sender and the receiver, so an operator cannot copy the commitment of another, as in
/// [CF01].
///
/// [CF01]: https://eprint.iacr.org/2001/055
pub fn commitment(phase: Phase, i: usize, j: usize, reveal: &[u8]) -> Key {
    tagged_hash(COMMIT, &[&[phase as u8, i as u8, j as u8], reveal])
}

/// The key `H("thlxmss-derive" || u8(phase) || u8(kind) || parts)` from its parts.
pub fn derive(phase: Phase, kind: KeyKind, parts: &[&[u8]]) -> Key {
    tagged_hash(DERIVE, &[&[&[phase as u8, kind as u8][..]], parts].concat())
}

/// Commits to `outgoing[j]` for each operator `j` in one round and reveals in the next round.
pub async fn commit_reveal(
    channel: &mut Channel,
    id: usize,
    phase: Phase,
    outgoing: Vec<Vec<u8>>,
) -> Result<Vec<Vec<u8>>, String> {
    let commitments: Vec<Vec<u8>> = (0..outgoing.len())
        .map(|j| match j == id {
            true => vec![],
            false => commitment(phase, id, j, &outgoing[j]).to_vec(),
        })
        .collect();
    let commitments = channel.exchange_bytes(commitments).await?;
    reveal(channel, id, phase, &commitments, outgoing).await
}

/// Reveals `outgoing[j]` to each operator `j` in one round. It accepts the reveal `r` of `j` only
/// if `r` has the length of `outgoing[j]` and `commitment(phase, j, id, r)` is the commitment of `j`.
async fn reveal(
    channel: &mut Channel,
    id: usize,
    phase: Phase,
    commitments: &[Vec<u8>],
    outgoing: Vec<Vec<u8>>,
) -> Result<Vec<Vec<u8>>, String> {
    let revealed = channel.exchange_bytes(outgoing.clone()).await?;
    let honest = |j: usize| {
        revealed[j].len() == outgoing[j].len() && commitment(phase, j, id, &revealed[j])[..] == commitments[j]
    };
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
    pub fn keys(&self, group: &Group, id: usize, revealed: &[&[u8]], phase: Phase) -> (Vec<Key>, Vec<Key>) {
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
                derive(
                    phase,
                    KeyKind::Term,
                    &holders.map(|j| term_part(j, k)).collect::<Vec<_>>(),
                )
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
                    derive(phase, KeyKind::Pair, &[low, high])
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

/// The echo of operator `id` to operator `j`, the hash of the phase and the keys of the terms that both hold. `keys`
/// holds the keys of the held terms of `id`, in the order of `held`.
pub fn shared_keys_hash(group: &Group, phase: Phase, id: usize, j: usize, keys: &[Key]) -> Key {
    let held = group.held(id).into_iter().zip(keys);
    let shared = held.filter(|&(k, _)| group.holds(j, k)).map(|(_, key)| &key[..]);
    tagged_hash(
        SHARED_KEYS,
        &iter::once(&[phase as u8][..]).chain(shared).collect::<Vec<_>>(),
    )
}

/// `establish` in three rounds, with the PRSS setup of the ceremony. It returns the PRSS keys of
/// the held terms and the PRSS pair keys.
///
/// 1. Each operator sends `[mode || batch_size]` and its PRSS commitment to `j` to each operator `j`.
/// 2. Each operator reveals its fresh PRSS parts.
/// 3. Each operator echoes the hash of the PRSS term keys that it shares with the receiver.
///
/// An operator aborts unless every mode and batch size equals its own, every reveal matches its
/// commitment and every echo equals its own.
pub async fn establish(
    network: &Arc<Network>,
    group: &Group,
    mode: Reshare,
    batch_size: usize,
    rng: &mut impl CryptoRng,
) -> Result<(Vec<Key>, Vec<Key>), String> {
    let (id, n) = (network.id, network.n);
    let parameters = [mode as u64, batch_size as u64];
    let parts = Parts::random(group, rng);
    let reveals: Vec<Vec<u8>> = (0..n)
        .map(|j| match j == id {
            true => vec![],
            false => parts.reveal(group, id, j),
        })
        .collect();
    let message = |j: usize| -> Vec<u64> {
        let committed: [u64; 4] = load_at(&commitment(Phase::Prss, id, j, &reveals[j]), 0);
        [&parameters[..], &committed].concat()
    };
    let mut channel = network.channel();
    let outgoing = (0..n).map(|j| match j == id {
        true => vec![],
        false => message(j),
    });
    let mut received = channel.exchange(outgoing.collect()).await?;
    // No commitment goes to the operator itself, so zeros fill its place.
    received[id] = [&parameters[..], &[0; 4]].concat();
    let parse = |words: &[u64]| -> Option<(Reshare, usize)> {
        let [mode, size, ..]: [u64; 6] = words.try_into().ok()?;
        let variants = Reshare::value_variants().iter();
        let mode = variants.copied().find(|&variant| variant as u64 == mode)?;
        Some((mode, size as usize))
    };
    let (modes, batch_sizes): (Vec<Reshare>, Vec<usize>) = (0..n)
        .map(|j| parse(&received[j]).ok_or_else(|| format!("operator {j} sends malformed parameters")))
        .collect::<Result<_, _>>()?;
    same("reshare modes", &modes)?;
    same("batch sizes", &batch_sizes)?;
    let commitments: Vec<Vec<u8>> = received.iter().map(|words| cast_slice(&words[2..]).to_vec()).collect();
    let revealed = reveal(&mut channel, id, Phase::Prss, &commitments, reveals).await?;
    let revealed: Vec<&[u8]> = revealed.iter().map(Vec::as_slice).collect();
    let (terms, pairs) = parts.keys(group, id, &revealed, Phase::Prss);
    let echo = |j: usize| shared_keys_hash(group, Phase::Prss, id, j, &terms).to_vec();
    let echoes = channel.exchange_bytes((0..n).map(echo).collect()).await?;
    match (0..n).find(|&j| j != id && echoes[j] != echo(j)) {
        Some(j) => Err(format!("operator {j} holds other PRSS keys")),
        None => Ok((terms, pairs)),
    }
}

/// Fails unless all operators use the same value of the parameter `name`.
fn same<T: Debug + PartialEq>(name: &str, values: &[T]) -> Result<(), String> {
    match values.iter().all(|value| *value == values[0]) {
        true => Ok(()),
        false => Err(format!("the operators use the {name} {values:?}")),
    }
}

#[cfg(test)]
mod tests {
    use crate::dkg::mpc::setup::*;
    use crate::dkg::mpc::tests::local_operators;

    #[test]
    fn the_setup_hashes_of_each_phase_and_kind_differ_pairwise() {
        let group = Group::new(2);
        let keys = vec![[5; 32]; group.held(0).len()];
        let hashes: Vec<Key> = [Phase::SeedGen, Phase::Prss]
            .into_iter()
            .flat_map(|phase| {
                let derived =
                    [KeyKind::Parameter, KeyKind::Term, KeyKind::Pair].map(|kind| derive(phase, kind, &[&[5; 32]]));
                let shared = shared_keys_hash(&group, phase, 0, 1, &keys);
                derived.into_iter().chain([commitment(phase, 0, 1, &[5; 32]), shared])
            })
            .collect();
        for (i, hash) in hashes.iter().enumerate() {
            assert!(!hashes[..i].contains(hash), "hash {i}");
        }
    }

    #[test]
    fn operators_with_different_reshare_modes_or_batch_sizes_abort_before_the_first_and_gate() {
        let (collector, peer) = (Reshare::Collector, Reshare::Peer);
        for (parameters, error) in [
            (
                [(collector, 128), (collector, 128), (peer, 128)],
                "the operators use the reshare modes [Collector, Collector, Peer]",
            ),
            (
                [(peer, 128), (peer, 64), (peer, 128)],
                "the operators use the batch sizes [128, 64, 128]",
            ),
        ] {
            let errors = local_operators(2, &parameters, async |party, _| party.err());
            assert_eq!(errors, vec![Some(error.to_string()); 3]);
        }
    }
}

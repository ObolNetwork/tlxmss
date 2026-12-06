//! This module implements `reshare`, which turns the additive sharing of `mul` into a replicated sharing. The two
//! together are the semi-honest AND gate. It follows `engine.rs` of the leanSPHINCS [prototype].
//!
//! - Operator `i` adds the share `zeta_i` of a pairwise zero sharing to its share `v_i`. It also adds the value `r_T`
//!   of each term that it owns and that the reshare does not fill, and such a term is `z_T = r_T`.
//! - Collector mode takes two rounds. A rotation gives each gate a term `T*` and a collector `kappa` in `Hold(T*)`.
//!   Each operator sends its contribution `u_i` to `kappa`, and `kappa` sends `z_T* = XOR_i u_i` to the other holders
//!   of `T*`.
//! - Peer mode takes one round. Operator `i` sends `u_i` to the other holders of its term `T_i`, and `z_T_i = u_i`.
//!   - For `n = 3` it is the multiplication of [Araki et al. CCS'16]. The generalization to `n > 3` comes from this
//!     code, and `doc/dkg.md`, Section 1.6, gives its privacy argument.
//! - Each holder of a filled term appends its new values to the view `h_T` of the term.
//!
//! The module differs from the prototype in these points.
//!
//! - The AND gates of the prototype have only collector mode.
//! - `reshare` pads a short message with zeros and truncates a long message, which is an additive error. The prototype
//!   aborts.
//!
//! [Araki et al. CCS'16]: https://eprint.iacr.org/2016/768
//! [prototype]: https://github.com/TomWambsgans/sphincs.art/tree/df77d5671f70ba4959264183296777bdddec778d/crates/rss

use std::mem;
use std::ops::Range;

use clap::ValueEnum;

use crate::dkg::mpc::{Additive, Party, Terms, xor_into};
use crate::node::net::Channel;

/// The resharing of the AND gates.
#[derive(Clone, Copy, Debug, PartialEq, ValueEnum)]
pub enum Reshare {
    Collector,
    Peer,
}

impl Party {
    /// The masks `rand(0)` of a reshare of `additive` that fills the held terms of `filled` at each
    /// gate. A held term that the reshare fills at every gate, as each held term of `C` in peer
    /// mode, draws no stream.
    pub fn reshare_masks(&self, channel: &Channel, filled: &[Vec<usize>], additive: &Additive) -> Terms {
        let drawn = |k: usize| !filled.iter().all(|terms| terms.contains(&k));
        let keys = self.seeds.iter().enumerate();
        let words = keys.map(|(k, key)| match drawn(k) {
            true => self.stream(key, channel, 0, additive.words.len()),
            false => vec![],
        });
        Terms {
            words: words.collect(),
            length: additive.length,
        }
    }

    /// `reshare` of the additive columns of `gates` in `mode`, with the masks of `reshare_masks`.
    ///
    /// It returns the new held terms and the masks with the filled columns in place. In peer mode the
    /// frame to each operator `j` starts with `extra[j]` if `extra` is not empty, and the reshare also
    /// returns the start of each received frame.
    pub async fn reshare(
        &self,
        channel: &mut Channel,
        mode: Reshare,
        gates: Range<usize>,
        mut additive: Additive,
        masks: Terms,
        extra: &[Vec<u64>],
    ) -> Result<(Terms, Vec<Vec<u64>>), String> {
        let (group, collectors, mut terms) = (&self.group, &self.group.collectors, masks);
        let filled = self.exchanged(mode, gates.clone());
        self.zero_sharing(channel, &mut additive.words);
        for (c, filled) in filled.iter().enumerate() {
            let owned = |&k: &usize| !filled.contains(&k) && group.owner[self.held[k]] == self.id;
            for k in (0..self.held.len()).filter(owned) {
                xor_into(additive.column_mut(c), terms.column(k, c));
            }
        }
        let received = match mode {
            Reshare::Collector => {
                assert!(extra.is_empty());
                let stars: Vec<(usize, usize)> = gates.map(|gate| collectors[gate % collectors.len()]).collect();
                self.collect(channel, &stars, additive, &mut terms).await?;
                vec![]
            }
            Reshare::Peer => {
                self.send_to_co_holders(channel, additive.words, extra, &mut terms)
                    .await?
            }
        };
        Ok((terms, received))
    }

    /// The held terms, by local index, that a reshare in `mode` fills at each gate. These are `T*`
    /// in collector mode and the held terms of `C` in peer mode.
    pub fn exchanged(&self, mode: Reshare, gates: Range<usize>) -> Vec<Vec<usize>> {
        let local = |terms: &[usize]| terms.iter().filter_map(|&term| self.local(term)).collect();
        let collectors = &self.group.collectors;
        match mode {
            Reshare::Collector => gates
                .map(|gate| local(&[collectors[gate % collectors.len()].0]))
                .collect(),
            Reshare::Peer => vec![local(&self.group.peer_terms); gates.len()],
        }
    }

    /// Round 1 sends `extra[j]` to each operator `j`, and the contribution `u_i` of each gate to the
    /// other holders of `T_i`. Each held term of `C` takes the own or the received contribution.
    /// It returns the received starts, each of the length of `extra[j]`.
    async fn send_to_co_holders(
        &self,
        channel: &mut Channel,
        message: Vec<u64>,
        extra: &[Vec<u64>],
        terms: &mut Terms,
    ) -> Result<Vec<Vec<u64>>, String> {
        let (group, id, n) = (&self.group, self.id, self.group.n);
        let length = message.len();
        let extra = |j: usize| extra.get(j).map_or(&[][..], Vec::as_slice);
        let mut outgoing: Vec<Vec<u64>> = (0..n)
            .map(|j| match j != id && group.holds(j, group.peer_terms[id]) {
                true => [extra(j), &message].concat(),
                false => extra(j).to_vec(),
            })
            .collect();
        outgoing[id] = message;
        #[cfg(test)]
        let mut outgoing = (self.tamper)(channel, outgoing);
        let kept = mem::take(&mut outgoing[id]);
        let mut received = channel.exchange(outgoing).await?;
        received[id] = kept;
        let starts = received.into_iter().enumerate().map(|(j, mut words)| {
            words.resize(words.len().max(extra(j).len()), 0);
            let start = words.drain(..extra(j).len()).collect();
            if let Some(k) = self.local(group.peer_terms[j]) {
                words.resize(length, 0);
                terms.words[k] = words;
            }
            start
        });
        Ok(starts.collect())
    }

    /// Round 1 sends each contribution to the collector of its gate. Round 2 forwards each
    /// collected term to its other holders, which write it into the term of the gate.
    async fn collect(
        &self,
        channel: &mut Channel,
        stars: &[(usize, usize)],
        mut additive: Additive,
        terms: &mut Terms,
    ) -> Result<(), String> {
        let (group, id, n, length) = (&self.group, self.id, self.group.n, additive.length);
        let collected_by =
            |collector: usize| -> Vec<usize> { (0..stars.len()).filter(|&c| stars[c].1 == collector).collect() };
        let held_by = |j: usize, gates: &[usize]| -> Vec<usize> {
            let gates = gates.iter().copied();
            gates.filter(|&c| group.holds(j, stars[c].0)).collect()
        };
        let message = |additive: &Additive, gates: Vec<usize>| -> Vec<u64> {
            let columns = gates.iter().flat_map(|&c| additive.column(c));
            columns.copied().collect()
        };
        let own = collected_by(id);
        let outgoing: Vec<Vec<u64>> = (0..n)
            .map(|j| match j == id {
                true => vec![],
                false => message(&additive, collected_by(j)),
            })
            .collect();
        #[cfg(test)]
        let outgoing = (self.tamper)(channel, outgoing);
        let received = channel.exchange(outgoing).await?;
        for (_, mut sent) in received.into_iter().enumerate().filter(|&(j, _)| j != id) {
            sent.resize(own.len() * length, 0);
            for (position, &c) in own.iter().enumerate() {
                xor_into(additive.column_mut(c), &sent[position * length..]);
            }
        }
        let outgoing: Vec<Vec<u64>> = (0..n)
            .map(|j| match j == id {
                true => vec![],
                false => message(&additive, held_by(j, &own)),
            })
            .collect();
        #[cfg(test)]
        let outgoing = (self.tamper)(channel, outgoing);
        let received = channel.exchange(outgoing).await?;
        let mut place = |c: usize, column: &[u64]| {
            let k = self.local(stars[c].0).unwrap();
            terms.words[k].resize(stars.len() * length, 0);
            terms.column_mut(k, c).copy_from_slice(&column[..length]);
        };
        for (j, mut forwarded) in received.into_iter().enumerate().filter(|&(j, _)| j != id) {
            let gates = held_by(id, &collected_by(j));
            forwarded.resize(gates.len() * length, 0);
            for (position, c) in gates.into_iter().enumerate() {
                place(c, &forwarded[position * length..]);
            }
        }
        for c in own {
            place(c, additive.column(c));
        }
        Ok(())
    }
}

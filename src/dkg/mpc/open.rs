//! This module implements the openings with abort, and the coin of the check.
//!
//! - `rerand` reshares each output before it opens, and the check verifies the reshare. So `open` reveals only a fresh
//!   sharing of the output value, as BBY23 (ePrint 2020/1577, Section 4.3) asks.
//! - `open` is the one-round opening of MPClan (ePrint 2022/675, App. B). The owner of a term sends its copy, each
//!   other holder sends the hash of its copy, and a receiver aborts on a mismatch.
//! - `open_shamir` opens Shamir shares robustly. `coin` opens pseudorandom sharings in this way, in the round after the
//!   messages that it checks, as `Coin` of Goyal and Song (Protocol 6). This assumes synchronous rounds.
//!
//! The module differs from `engine.rs` of the leanSPHINCS [prototype] in these points.
//!
//! - The prototype opens an output through a king, a coin with digests, a random linear combination and a vote, in 5
//!   rounds. Here `rerand` takes 1 round before the check, and `open` takes 1 round after it with no vote. Each
//!   operator decides alone, as in Goyal and Song.
//! - The caller checks the tuples before it opens outputs, and it stops at the first error. The prototype enforces both
//!   with the provenance of the shares and a failed state.
//! - `open` pads or truncates a message of a wrong length, and the hashes then decide. The prototype aborts.
//!
//! [prototype]: https://github.com/TomWambsgans/sphincs.art/tree/df77d5671f70ba4959264183296777bdddec778d/crates/rss

use std::array::from_fn;
use std::iter;
use std::ops::Range;

use primitives::field::F192;
use primitives::{cast_slice, hash, load_at};

use crate::dkg::mpc::reshare::Reshare;
use crate::dkg::mpc::{Additive, LANES, LIMBS, Party, Replicated, Shamir, Tuples, Word, xor_into};
use crate::node::net::Channel;
use crate::prawns::{Tag, tag, tagged_hash};

pub const COPY: &Tag = &tag(b"tlxmss-copy");

/// The words of a hash.
const HASH_WORDS: usize = hash::OUT_LEN / size_of::<u64>();

fn words(values: impl IntoIterator<Item = Word>) -> Vec<u64> {
    values.into_iter().flat_map(|value| value.0).collect()
}

impl Party {
    /// `Rerand` of the outputs `[[out]]`, one peer `reshare` of their additive form, as in
    /// [BBY23] (Section 4.3).
    ///
    /// - Each operator reshares the sum of the held terms that it owns. The public part moves into term 0, so the owner
    ///   of term 0 also adds it.
    /// - The tuple `([[out]], [[1]], [[out']])` joins `tuples`, so the check verifies the reshare as a multiplication
    ///   by the public constant 1, as in Protocol 19 of Goyal and Song.
    /// - It returns `[[out']]`, which has no public part.
    ///
    /// [BBY23]: https://eprint.iacr.org/2020/1577
    pub async fn rerand<const W: usize>(
        &self,
        channel: &mut Channel,
        outputs: &Replicated<W>,
        tuples: &mut Tuples,
    ) -> Result<Replicated<W>, String> {
        let length = outputs.blocks().len() * W * LANES;
        let public = words(outputs.blocks().flat_map(|block| block[0]));
        let x: Vec<Vec<u64>> = (1..=self.held.len())
            .map(|part| {
                let mut copy = words(outputs.blocks().flat_map(|block| block[part]));
                if self.held[part - 1] == 0 {
                    xor_into(&mut copy, &public);
                }
                copy
            })
            .collect();
        let mut additive = Additive::new(1, length);
        let owned = x.iter().zip(&self.held);
        let owned = owned.filter(|&(_, &term)| self.group.owner[term] == self.id);
        owned.for_each(|(copy, _)| xor_into(additive.column_mut(0), copy));
        let filled = self.exchanged(Reshare::Peer, 0..1);
        let masks = self.reshare_masks(channel, &filled, &additive);
        let terms = self.reshare(channel, Reshare::Peer, 0..1, additive, masks, &[]);
        let (terms, _) = terms.await?;
        tuples.append_views(&filled, tuples.z[0].len(), length / LANES);
        let mut reshared = Replicated::new(self, outputs.blocks().len());
        for (k, copy) in x.into_iter().enumerate() {
            let column = terms.column(k, 0);
            for (block, words) in reshared.blocks_mut().zip(column.chunks(W * LANES)) {
                for (l, lane) in block[k + 1].iter_mut().enumerate() {
                    *lane = Word::load(&words[l * LANES..]);
                }
            }
            let one = if self.held[k] == 0 { !0 } else { 0 };
            tuples.x[k].extend_from_slice(&copy);
            tuples.y[k].extend(iter::repeat_n(one, length));
            tuples.z[k].extend_from_slice(column);
        }
        Ok(reshared)
    }

    /// `open` of a replicated sharing in one round, as in [MPClan] (App. B).
    ///
    /// 1. For each term `T` and each operator `j` in `T`, `owner(T)` sends `v_T` to `j` and each other holder sends
    ///    `H(v_T)`.
    /// 2. The receiver aborts unless the hash of each copy equals every received hash.
    /// 3. The value is the public part plus all terms.
    ///
    /// [MPClan]: https://eprint.iacr.org/2022/675
    pub async fn open<const W: usize>(
        &self,
        channel: &mut Channel,
        shares: &Replicated<W>,
    ) -> Result<Vec<[Word; W]>, String> {
        let (group, id, n) = (&self.group, self.id, self.group.n);
        let length = shares.blocks().len() * W * LANES;
        let copies: Vec<Vec<u64>> = (1..=self.held.len())
            .map(|part| words(shares.blocks().flat_map(|block| block[part])))
            .collect();
        // The message from `i` to `j` has a segment for each term that `i` holds and `j` lacks, in
        // term order. The segment is the copy if `i` owns the term and its hash otherwise.
        let segments = |i: usize, j: usize| -> Vec<(usize, Range<usize>)> {
            let sent = group.held(i).into_iter().filter(|&term| !group.holds(j, term));
            let next = |end: &mut usize, term: usize| {
                let start = *end;
                *end += if group.owner[term] == i { length } else { HASH_WORDS };
                Some((term, start..*end))
            };
            sent.scan(0, next).collect()
        };
        let copy_hash = |copy: &[u64]| -> [u64; HASH_WORDS] { load_at(&tagged_hash(COPY, &[cast_slice(copy)]), 0) };
        let hash = |(copy, &term): (&Vec<u64>, &usize)| match group.owner[term] == id {
            true => [0; HASH_WORDS],
            false => copy_hash(copy),
        };
        let hashes: Vec<[u64; HASH_WORDS]> = copies.iter().zip(&self.held).map(hash).collect();
        let encode = |j: usize| -> Vec<u64> {
            let segments = segments(id, j).into_iter();
            let segment = segments.flat_map(|(term, _)| {
                let k = self.local(term).unwrap();
                match group.owner[term] == id {
                    true => &copies[k][..],
                    false => &hashes[k][..],
                }
            });
            segment.copied().collect()
        };
        let outgoing = (0..n).map(|j| match j == id {
            true => vec![],
            false => encode(j),
        });
        let mut received = channel.exchange(outgoing.collect()).await?;
        let incoming: Vec<Vec<(usize, Range<usize>)>> = (0..n).map(|i| segments(i, id)).collect();
        for (words, segments) in received.iter_mut().zip(&incoming) {
            words.resize(segments.last().map_or(0, |(_, range)| range.end), 0);
        }
        let segment = |i: usize, term: usize| {
            let (_, range) = incoming[i].iter().find(|&&(k, _)| k == term).unwrap();
            &received[i][range.clone()]
        };
        let lacked: Vec<usize> = (0..group.terms.len()).filter(|&term| !group.holds(id, term)).collect();
        let consistent = |term: usize| {
            let copy = copy_hash(segment(group.owner[term], term));
            let mut others = (0..n).filter(|&i| i != group.owner[term] && group.holds(i, term));
            others.all(|i| segment(i, term) == &copy[..])
        };
        if let Some(term) = lacked.iter().copied().find(|&term| !consistent(term)) {
            return Err(format!("the holders of term {term} send different copies"));
        }
        let mut values: Vec<[Word; W]> = shares
            .blocks()
            .map(|block| {
                let add = |sum: [Word; W], part: &[Word; W]| from_fn(|l| sum[l] ^ part[l]);
                block.iter().fold([Word::ZERO; W], add)
            })
            .collect();
        for &term in &lacked {
            let copy = segment(group.owner[term], term);
            for (value, words) in values.iter_mut().zip(copy.chunks(W * LANES)) {
                for (l, lane) in value.iter_mut().enumerate() {
                    *lane ^= Word::load(&words[l * LANES..]);
                }
            }
        }
        Ok(values)
    }

    /// Opens Shamir shares robustly. Each operator sends its shares to all.
    pub async fn open_shamir(&self, channel: &mut Channel, shares: &[Shamir]) -> Result<Vec<F192>, String> {
        let (n, id, length) = (self.group.n, self.id, 2 * shares.len());
        let received = channel.exchange(vec![cast_slice(shares).to_vec(); n]).await?;
        if let Some(j) = (0..n).find(|&j| j != id && received[j].len() < length) {
            return Err(format!("operator {j} sends a short share"));
        }
        let column = |v: usize| -> Vec<F192> {
            let share = |j: usize| {
                if j == id {
                    shares[v]
                } else {
                    load_at(&received[j], LIMBS * v)
                }
            };
            (0..n).map(share).collect()
        };
        (0..shares.len())
            .map(|v| self.group.reconstruct(&column(v)))
            .collect::<Option<Vec<F192>>>()
            .ok_or("an opened value has shares off one polynomial".into())
    }

    /// `Coin` of `count` values, `open_shamir(conv(rand(1)))` (Goyal and Song, Protocol 6).
    pub async fn coin(&self, channel: &mut Channel, count: usize) -> Result<Vec<F192>, String> {
        let random = self.rand(channel, 1, LIMBS * count);
        let shares: Vec<Shamir> = (0..count).map(|v| self.conv(random.value(v))).collect();
        let opened = self.open_shamir(channel, &shares).await?;
        #[cfg(test)]
        let opened = (self.coins)(opened);
        Ok(opened)
    }
}

#[cfg(test)]
mod tests {
    use crate::dkg::BATCH_SIZE;
    use crate::dkg::check;
    use crate::dkg::circuit::{Keccak, evaluate};
    use crate::dkg::mpc::MpcGroup;
    use crate::dkg::mpc::open::*;
    use crate::dkg::mpc::tests::{group_operators, local_parties};
    use crate::prawns::Group;

    #[test]
    fn an_operator_with_another_seed_another_session_or_a_short_share_aborts_the_others_at_the_first_coin() {
        // With another seed or another session id, the coin shares of operator 1 come from other streams. So the
        // shares of the first coin after the 24 layers lie off one polynomial.
        // A short share has 2 of the words of the values of the first coin.
        let off = "an opened value has shares off one polynomial";
        for (corruption, error) in [(0, off), (1, off), (2, "operator 1 sends a short share")] {
            let short = corruption == 2;
            for group in [Group::new(2), Group::new(3), Group::shape(4, 3).unwrap()] {
                let t = group.t;
                let outcomes = group_operators(&group, Reshare::Peer, BATCH_SIZE, async |mut party, _| {
                    let corrupt = party.id == 1;
                    if corrupt {
                        match corruption {
                            0 => party.seeds[0][0] ^= 1,
                            1 => party.session = [1; 32],
                            _ => {}
                        }
                    }
                    let mut channel = party.network.channel();
                    let (mut blocks, mut tuples) = (Replicated::new(&party, 1), Tuples::new(&party, 0));
                    let circuit = Keccak { outputs: 25 };
                    let evaluation = evaluate(&party, &circuit, &mut channel, &mut blocks, [true; 25], &mut tuples);
                    evaluation.await.unwrap();
                    let outcome = match corrupt && short {
                        true => channel.exchange(vec![vec![0; 2]; party.group.n]).await.map(|_| ()),
                        false => check::mult_verification(&party, &mut channel, tuples).await,
                    };
                    (outcome, channel.rounds)
                });
                for (id, outcome) in outcomes.into_iter().enumerate().filter(|&(id, _)| !short || id != 1) {
                    assert_eq!(
                        outcome,
                        (Err(error.to_string()), 25),
                        "operator {id} at {t}-of-{}",
                        group.n
                    );
                }
            }
        }
    }

    #[test]
    fn a_coin_of_many_values_and_a_later_coin_of_one_value_give_the_sums_of_the_terms_of_their_rand_values() {
        let outcomes = local_parties(2, Reshare::Peer, async |party, _| {
            let mut channel = party.network.channel();
            let mut coins = vec![];
            for count in [3, 1] {
                let random = party.rand(&channel, 1, LIMBS * count);
                let terms: Vec<(usize, Vec<F192>)> = (party.held.iter().enumerate())
                    .map(|(k, &term)| (term, (0..count).map(|v| random.value(v).nth(k).unwrap()).collect()))
                    .collect();
                coins.push((terms, party.coin(&mut channel, count).await.unwrap()));
            }
            coins
        });
        let terms = MpcGroup::new(Group::new(2)).terms.len();
        for (c, count) in [3, 1].into_iter().enumerate() {
            let held = |term: usize| {
                outcomes
                    .iter()
                    .flat_map(|coins| &coins[c].0)
                    .find(|(k, _)| *k == term)
                    .unwrap()
            };
            let sums: Vec<F192> = (0..count)
                .map(|v| (0..terms).map(|term| held(term).1[v]).sum())
                .collect();
            assert!(outcomes.iter().all(|coins| coins[c].1 == sums), "coin {c}");
        }
    }

    #[test]
    fn an_opening_gives_the_public_part_plus_all_terms_and_a_wrong_copy_or_hash_aborts_its_receivers() {
        // The public part is part 0, and term `k` is part `k + 1`.
        let part = |part: usize, word: usize| -> [Word; 2] {
            from_fn(|l| Word(from_fn(|s| (part * 1000 + word * 100 + l * 10 + s) as u64)))
        };
        for t in [2, 3] {
            let group = MpcGroup::new(Group::new(t));
            let (terms, owner) = (group.terms.len(), group.owner[0]);
            let holder = (0..group.n).find(|&i| i != owner && group.holds(i, 0));
            let expected: Vec<[Word; 2]> = (0..3)
                .map(|word| {
                    let add = |sum: [Word; 2], part: [Word; 2]| from_fn(|l| sum[l] ^ part[l]);
                    (0..=terms).map(|p| part(p, word)).fold([Word::ZERO; 2], add)
                })
                .collect();
            // Operator `flipped` changes its copy of term 0, so the owner sends a wrong copy and
            // another holder a wrong hash.
            for flipped in [None, Some(owner), holder] {
                let outcomes = local_parties(t, Reshare::Peer, async |party, _| {
                    let mut shares = Replicated::<2>::new(&party, 3);
                    for (word, block) in shares.blocks_mut().enumerate() {
                        block[0] = part(0, word);
                        for (k, &term) in party.held.iter().enumerate() {
                            block[k + 1] = part(term + 1, word);
                        }
                    }
                    if flipped == Some(party.id) {
                        shares.parts[1 + party.local(0).unwrap()][1].0[2] ^= 1;
                    }
                    let mut channel = party.network.channel();
                    party.open(&mut channel, &shares).await
                });
                for (id, outcome) in outcomes.into_iter().enumerate() {
                    let expected = match (flipped, group.holds(id, 0)) {
                        (Some(j), _) if j == id => continue,
                        (Some(_), false) => Err("the holders of term 0 send different copies".into()),
                        _ => Ok(expected.clone()),
                    };
                    assert_eq!(outcome, expected, "operator {id} at t = {t}, flipped {flipped:?}");
                }
            }
        }
    }
}

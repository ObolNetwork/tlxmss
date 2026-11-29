//! This module implements the openings with abort, and the coin and the digests of the check.
//!
//! - `rerand` reshares each output before it opens, and the check verifies the reshare. So `open` reveals only a fresh
//!   sharing of the output value, as BBY23 (ePrint 2020/1577, Section 4.3) asks.
//! - `open` is the one-round opening of MPClan (ePrint 2022/675, App. B). The owner of a term sends its copy, each
//!   other holder sends the hash of its copy, and a receiver aborts on a mismatch.
//! - `open_shamir` opens Shamir shares robustly. `coin` opens a pseudorandom sharing in this way, in the round after
//!   the messages that it checks. As in Goyal and Song and the prototype, this assumes synchronous rounds.
//! - `digests` salts the running hash `h_T` of each held term (GRW18, ePrint 2018/216, Section 5). `compare_digests`
//!   aborts on different digests of a term (CGH+18, ePrint 2018/570, Prot. 3.3).
//!
//! The module differs from `engine.rs` of the leanSPHINCS [prototype] in these points.
//!
//! - The prototype opens an output through a king, a coin with digests, a random linear combination and a vote, in 5
//!   rounds. Here `rerand` takes 1 round before the check, and `open` takes 1 round after it with no vote. Each
//!   operator decides alone, as in Goyal and Song.
//! - The prototype sends the digest of a term only to its other holders. Here every operator receives the salted digest
//!   of every term, so honest holders with different copies stop every honest operator.
//! - The caller checks the tuples before it opens outputs, and it stops at the first error. The prototype enforces both
//!   with the provenance of the shares and a failed state.
//! - A coin key hashes the channel tag, the round and two opened values.
//! - `open` pads or truncates a message of a wrong length, and the hashes then decide. The prototype aborts.
//!
//! [prototype]: https://github.com/TomWambsgans/sphincs.art/tree/df77d5671f70ba4959264183296777bdddec778d/crates/rss

use std::array::from_fn;
use std::iter;
use std::ops::Range;

use primitives::field::F128;
use primitives::hash::{self, Hasher};
use primitives::{cast_slice, load_at};

use crate::dkg::mpc::reshare::Reshare;
use crate::dkg::mpc::{Additive, LANES, Party, Replicated, Shamir, Tuples, Word, xor_into};
use crate::node::net::Channel;
use crate::prawns::{Key, Tag, tag, tagged_hash};

pub const EXPAND: &Tag = &tag(b"thlxmss-expand");
pub const COPY: &Tag = &tag(b"thlxmss-copy");
pub const COIN: &Tag = &tag(b"thlxmss-coin");
pub const DIGEST: &Tag = &tag(b"thlxmss-digest");

/// The words of a hash.
const HASH_WORDS: usize = hash::OUT_LEN / size_of::<u64>();

fn digest(tag: &Tag, parts: &[&[u8]]) -> [u64; HASH_WORDS] {
    load_at(&tagged_hash(tag, parts), 0)
}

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
        let hashes = &mut tuples.hashes;
        let terms = self.reshare(channel, Reshare::Peer, 0..1, additive, masks, hashes);
        let terms = terms.await?;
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
        let copy_hash = |copy: &[u64]| digest(COPY, &[cast_slice(copy)]);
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

    /// Opens Shamir shares robustly. Each operator sends its shares and `payload` to all, and the
    /// opening also returns the payload of each operator.
    pub async fn open_shamir(
        &self,
        channel: &mut Channel,
        shares: &[Shamir],
        payload: &[u64],
    ) -> Result<(Vec<F128>, Vec<Vec<u64>>), String> {
        let (n, id, length) = (self.group.n, self.id, 2 * shares.len());
        let own: &[u64] = cast_slice(shares);
        let received = channel.exchange(vec![[own, payload].concat(); n]).await?;
        if let Some(j) = (0..n).find(|&j| j != id && received[j].len() < length) {
            return Err(format!("operator {j} sends a short share"));
        }
        let column = |v: usize| -> Vec<F128> {
            let share = |j: usize| {
                if j == id {
                    shares[v]
                } else {
                    load_at(&received[j], 2 * v)
                }
            };
            (0..n).map(share).collect()
        };
        let opened = (0..shares.len())
            .map(|v| self.group.reconstruct(&column(v)))
            .collect::<Option<Vec<F128>>>()
            .ok_or("an opened value has shares off one polynomial")?;
        let payloads = received.iter().map(|words| words[length.min(words.len())..].to_vec());
        Ok((opened, payloads.collect()))
    }

    /// `coin(payload)`, the hash of the channel tag, the round and `open_shamir(conv(rand(1)),
    /// payload)` of two values of `rand(1)`. It also returns the payload of each operator.
    pub async fn coin(&self, channel: &mut Channel, payload: &[u64]) -> Result<(Key, Vec<Vec<u64>>), String> {
        let position = [channel.tag, channel.rounds];
        let random = self.rand(channel, 1, 4);
        let shares = [0, 1].map(|v| self.conv(random.value(v)));
        let (opened, payloads) = self.open_shamir(channel, &shares, payload).await?;
        let key = tagged_hash(COIN, &[cast_slice(&position), cast_slice(&opened)]);
        Ok((key, payloads))
    }

    /// Values `index` to `index + count - 1` of the expansion of a coin key. Value `k` is the first 128 bits of
    /// `H(EXPAND || key || k)`.
    pub fn expand(&self, key: &Key, index: u64, count: usize) -> Vec<F128> {
        let value = |k: u64| cast_slice(&digest(EXPAND, &[key, &k.to_le_bytes()])[..2])[0];
        (0..count as u64).map(|offset| value(index + offset)).collect()
    }

    /// The digest `d_T = H(s_T || h_T)` of each held term, with the salt `s_T` of `rand(2)` in this round and the
    /// running hash `h_T`. The salt hides `h_T` from the operators that lack `T`, as in [GRW18] (Section 5).
    ///
    /// [GRW18]: https://eprint.iacr.org/2018/216
    pub fn digests(&self, channel: &Channel, hashes: &[Hasher]) -> Vec<u64> {
        let salts = self.rand(channel, 2, HASH_WORDS);
        let salted = |(salt, running): (&Vec<u64>, &Hasher)| digest(DIGEST, &[cast_slice(salt), &running.finalize()]);
        salts.words.iter().zip(hashes).flat_map(salted).collect()
    }

    /// Fails unless all holders of each term send the same digest, as in [CGH+18] (Prot. 3.3) and MPClan. `own` holds
    /// the digests of this operator and `received` the digests of each other operator.
    ///
    /// [CGH+18]: https://eprint.iacr.org/2018/570
    pub fn compare_digests(&self, own: &[u64], received: &[Vec<u64>]) -> Result<(), String> {
        #[cfg(test)]
        if self.ignores_digests {
            return Ok(());
        }
        let (group, id) = (&self.group, self.id);
        let held: Vec<Vec<usize>> = (0..group.n).map(|j| group.held(j)).collect();
        let digest = |j: usize, term: usize| {
            let words = if j == id { own } else { &received[j][..] };
            let position = held[j].iter().position(|&k| k == term).unwrap();
            words.as_chunks::<HASH_WORDS>().0.get(position)
        };
        let consistent = |term: usize| {
            let mut digests = (0..group.n).filter(|&j| group.holds(j, term)).map(|j| digest(j, term));
            let first = digests.next().unwrap();
            first.is_some() && digests.all(|other| other == first)
        };
        match (0..group.terms.len()).find(|&term| !consistent(term)) {
            Some(term) => Err(format!("the holders of term {term} send different digests")),
            None => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::dkg::check;
    use crate::dkg::circuit::{Keccak, evaluate};
    use crate::dkg::mpc::MpcGroup;
    use crate::dkg::mpc::open::*;
    use crate::dkg::mpc::tests::local_parties;
    use crate::prawns::Group;

    #[test]
    fn an_operator_with_another_prss_key_or_a_short_share_aborts_the_others_at_the_first_coin() {
        // With another PRSS key, the coin shares of operator 1 come from other streams.
        // So the shares of the first coin after the 24 layers lie off one polynomial.
        // A short share has 2 of the 4 words of the two elements.
        for (short, error) in [
            (false, "an opened value has shares off one polynomial"),
            (true, "operator 1 sends a short share"),
        ] {
            for t in [2, 3] {
                let outcomes = local_parties(t, Reshare::Peer, async |mut party, _| {
                    let corrupt = party.id == 1;
                    if corrupt && !short {
                        party.prss_terms[0][0] ^= 1;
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
                    assert_eq!(outcome, (Err(error.to_string()), 25), "operator {id} at t = {t}");
                }
            }
        }
    }

    #[test]
    fn the_salted_digests_agree_in_one_session_and_differ_at_an_operator_with_another_prss_key() {
        for t in [2, 3] {
            // Operator 1 and another holder of its first held term draw different salts for it.
            let other = Err(format!(
                "the holders of term {} send different digests",
                Group::new(t).held(1)[0]
            ));
            for flipped in [false, true] {
                let outcomes = local_parties(t, Reshare::Peer, async |mut party, _| {
                    if flipped && party.id == 1 {
                        party.prss_terms[0][0] ^= 1;
                    }
                    let mut channel = party.network.channel();
                    let own = party.digests(&channel, &Tuples::new(&party, 0).hashes);
                    let received = channel.exchange(vec![own.clone(); party.group.n]).await;
                    party.compare_digests(&own, &received.unwrap())
                });
                let expected = if flipped { other.clone() } else { Ok(()) };
                assert_eq!(outcomes, vec![expected; 2 * t - 1], "t = {t}");
            }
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

//! This module implements the replicated secret sharing of [CDI05] among `n = 2t - 1` operators, with its pseudorandom
//! sharings (PRSS). It follows `structure.rs` and `engine.rs` of the leanSPHINCS [prototype].
//!
//! - The terms are the sets of `t - 1` operators, and an operator holds each term that does not contain it.
//! - `rand`, `mul` and `conv` send nothing. `rand` gives each holder of a term `T` its pseudorandom value `r_T`, `mul`
//!   gives an additive share of a product, and `conv` gives the Shamir share of a replicated value.
//! - The PRSS key of a term is its seed `seed_T`, and the PRSS key of a pair is its pair key `K_ij`, as in CDI05 with
//!   one key for each term. The tag `rss-prss` keeps the streams apart from the PRF and the masks of the signing.
//! - The key of a stream hashes the PRSS key and the session id of the ceremony, so each ceremony draws new streams.
//! - `reshare` turns an additive sharing into a replicated sharing, and `open` opens the outputs and the coins.
//!
//! The module differs from the prototype in these points.
//!
//! - The Shamir shares use GF(2^192) as the leanVM field `F192 = F64[y]/(y^3 + y + 1)`.
//! - A gate covers one 64-bit lane of a circuit layer for all instances of the batch.
//! - The streams use AES-128 in place of Keccak-256 with labeled tags. The AES key hashes the tag `rss-prss`, a PRSS
//!   key and the session id, and a stream depends on the channel, its round and an index.
//! - The prototype gives each pair to the least loaded holder in one pass and each term to its first holder. Here
//!   `balance` adds a local search, and a test checks that the loads of the operators differ by at most one.
//!
//! [CDI05]: https://doi.org/10.1007/978-3-540-30576-7_19
//! [prototype]: https://github.com/TomWambsgans/sphincs.art/tree/df77d5671f70ba4959264183296777bdddec778d/crates/rss

use std::array::from_fn;
use std::iter::StepBy;
use std::ops::{BitAnd, BitXor, BitXorAssign, Deref, Range};
use std::slice::{Chunks, ChunksMut};
use std::sync::Arc;

use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};
use aes::{Aes128, Block};
use primitives::field::F192;
use primitives::load_at;
use zeroize::Zeroizing;

use crate::dkg::mpc::reshare::Reshare;
use crate::node::net::{Channel, Network};
use crate::prawns::{Group, Key, Operator, Tag, tag, tagged_hash};

pub mod open;
pub mod reshare;
pub mod setup;

pub const LANES: usize = 4;

const RSS_PRSS: &Tag = &tag(b"rss-prss");

/// The tag of the conversion masks of `dkg::convert`.
pub const CONVERT: &Tag = &tag(b"tlxmss-convert");

pub trait Lane: Copy + BitXor<Output = Self> {
    fn rotate_left(self, n: u32) -> Self;
    fn splat(word: u64) -> Self;
}

/// The same 64-bit lane of `LANES` instances.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Word(pub [u64; LANES]);

impl Word {
    pub const ZERO: Word = Word([0; LANES]);

    pub fn load(words: &[u64]) -> Word {
        Word(words[..LANES].try_into().unwrap())
    }
}

impl BitXor for Word {
    type Output = Word;

    fn bitxor(self, other: Word) -> Word {
        Word(from_fn(|s| self.0[s] ^ other.0[s]))
    }
}

impl BitAnd for Word {
    type Output = Word;

    fn bitand(self, other: Word) -> Word {
        Word(from_fn(|s| self.0[s] & other.0[s]))
    }
}

impl BitXorAssign for Word {
    fn bitxor_assign(&mut self, other: Word) {
        *self = *self ^ other;
    }
}

impl Lane for Word {
    fn rotate_left(self, n: u32) -> Word {
        Word(self.0.map(|word| word.rotate_left(n)))
    }

    fn splat(word: u64) -> Word {
        Word([word; LANES])
    }
}

/// The conversion of one signing term `S` into the MPC sharing, `dkg::convert`.
#[derive(Clone, Debug, PartialEq)]
pub struct Conversion {
    /// `T*_S`, the MPC term in `S` that takes the correction `c_S`.
    pub star: usize,
    /// `d_S`, the holder of `S` that sends `c_S`.
    pub sender: usize,
    /// `S \ T*_S`, the holders of `T*_S` that do not hold `S` and receive `c_S`. None at `n = 2t - 1`.
    pub receivers: Vec<usize>,
    /// The other MPC terms in `S`, each of which takes a fresh mask of its own key.
    pub masked: Vec<usize>,
}

/// The MPC access structure with the tables of the MPC (`doc/dkg.md`, Section 4.1).
///
/// - It derefs to the replicated sharing of the MPC, whose terms are all sets of `m = (n - 1) / 2` operators. So
///   `t` of the deref is `m + 1`, the Shamir degree plus one.
/// - `sign` is the signing group of the key. At `n = 2t - 1` it is the same sharing, the MPC keys are the signing
///   seeds and the conversion has no messages, as upstream.
#[derive(Clone)]
pub struct MpcGroup {
    pub group: Group,
    pub sign: Group,
    /// The conversion of each signing term, in term order.
    pub conversion: Vec<Conversion>,
    /// The pairs of terms whose products each operator adds. `balance` gives each pair to one
    /// holder of both terms.
    pub product_pairs: Vec<Vec<(usize, usize)>>,
    /// The holder that adds the pseudorandom value of each term into its gate contributions, and
    /// that sends its copy in `open`. `balance` gives each term to one of its holders.
    pub owner: Vec<usize>,
    /// The collected term and the collector of each gate, in rotation over the `n - m` holders of each term.
    pub collectors: Vec<(usize, usize)>,
    /// The term `T_i` that each operator `i` fills in peer mode. It contains the operators `i + 1`
    /// to `i + m` modulo `n`.
    pub peer_terms: Vec<usize>,
    /// `phi[i][k]` weights held term `k` of operator `i` in its Shamir share. It is the value at
    /// `alpha(i)` of the polynomial of degree `m` that is one at zero and zero at the
    /// operators of the term.
    pub phi: Vec<Vec<F192>>,
    /// `lambda[i]` weights the share of operator `i`. The weighted shares of a polynomial of
    /// degree at most `n - 1`, and so of a product of degree `2m`, add up to its value at zero.
    pub lambda: Vec<F192>,
    /// The rows that give the shares of operators `m + 1` to `n - 1`, and last the secret, from the
    /// shares of operators 0 to `m`.
    interpolation: Vec<Vec<F192>>,
}
fn alpha(i: usize) -> F192 {
    F192::new(i as u64 + 1, 0, 0)
}

fn lagrange(node: F192, others: impl Iterator<Item = F192>, at: F192) -> F192 {
    others.fold(F192::ONE, |product, other| {
        product * (at + other) * (node + other).inv()
    })
}

/// Gives each item to one of its eligible operators, and returns the operator of each item.
fn balance(n: usize, eligible: &[Vec<usize>]) -> Vec<usize> {
    let least_loaded = |load: &[usize], operators: &[usize]| *operators.iter().min_by_key(|&&i| (load[i], i)).unwrap();
    let mut load = vec![0; n];
    // The first pass gives each item to its least loaded eligible operator, and the lowest index on
    // a tie.
    let mut owner: Vec<usize> = eligible
        .iter()
        .map(|operators| {
            let i = least_loaded(&load, operators);
            load[i] += 1;
            i
        })
        .collect();
    // Then each scan moves an item to its least loaded eligible operator if this lowers the larger
    // of the two loads. A move lowers the sum of the squared loads, so the scans end.
    let mut moved = true;
    while moved {
        moved = false;
        for (item, operators) in eligible.iter().enumerate() {
            let (i, j) = (owner[item], least_loaded(&load, operators));
            if load[j] + 1 < load[i] {
                load[i] -= 1;
                load[j] += 1;
                owner[item] = j;
                moved = true;
            }
        }
    }
    owner
}

/// The conversion of each signing term of `sign` into the MPC sharing `mpc` (`doc/dkg.md`, Section 4.3).
///
/// - At `n = 2t - 1` each signing term is an MPC term, so `T*_S = S` and nothing moves.
/// - Else `T*_S` is `S` less one receiver: a supported shape has `t <= n - m`, so `t - 1 - m <= n - 2m - 1 <= 1`.
///   `balance` gives each term its receiver among the members of `S`, and its sender among the holders of `S`.
fn conversion(sign: &Group, mpc: &Group) -> Vec<Conversion> {
    assert!(
        sign.t >= mpc.t && sign.t - mpc.t <= 1,
        "an MPC term and at most one receiver in each signing term"
    );
    let moves = sign.t > mpc.t;
    let members = |set: u32| -> Vec<usize> { (0..sign.n).filter(|&i| set >> i & 1 == 1).collect() };
    let receivers = match moves {
        true => balance(sign.n, &sign.terms.iter().map(|&set| members(set)).collect::<Vec<_>>()),
        false => vec![],
    };
    let senders = balance(
        sign.n,
        &(0..sign.terms.len()).map(|s| sign.holders(s)).collect::<Vec<_>>(),
    );
    let position = |set: u32| mpc.terms.iter().position(|&term| term == set);
    sign.terms
        .iter()
        .enumerate()
        .map(|(s, &set)| {
            let receivers = receivers.get(s).map_or(vec![], |&r| vec![r]);
            let star_set = receivers.iter().fold(set, |star, &i| star & !(1 << i));
            let star = position(star_set).expect("an MPC term in each signing term");
            let masked = (0..mpc.terms.len())
                .filter(|&k| k != star && mpc.terms[k] & !set == 0)
                .collect();
            Conversion {
                star,
                sender: senders[s],
                receivers,
                masked,
            }
        })
        .collect()
}

impl Deref for MpcGroup {
    type Target = Group;

    fn deref(&self) -> &Group {
        &self.group
    }
}

impl MpcGroup {
    /// The tables of the MPC of the signing group `sign`.
    pub fn new(sign: Group) -> MpcGroup {
        let m = (sign.n - 1) / 2;
        let group = match sign.t == m + 1 {
            true => sign.clone(),
            false => Group::with_shape(sign.n, m + 1),
        };
        let (n, terms) = (group.n, &group.terms);
        let holds = |i: usize, k: usize| group.holds(i, k);
        let holders = |k: usize| (0..n).filter(move |&i| holds(i, k));
        let pairs: Vec<(usize, usize)> = (0..terms.len())
            .flat_map(|a| (0..terms.len()).map(move |b| (a, b)))
            .collect();
        // Two terms contain at most `2m` of the `n >= 2m + 1` operators, so some operator holds
        // both.
        let pair_holders: Vec<Vec<usize>> = pairs
            .iter()
            .map(|&(a, b)| holders(a).filter(|&i| holds(i, b)).collect())
            .collect();
        let multipliers = balance(n, &pair_holders);
        let product_pairs = (0..n)
            .map(|i| {
                let assigned = pairs.iter().zip(&multipliers).filter(|&(_, &j)| j == i);
                assigned.map(|(&pair, _)| pair).collect()
            })
            .collect();
        let term_holders: Vec<Vec<usize>> = (0..terms.len()).map(|k| holders(k).collect()).collect();
        let owner = balance(n, &term_holders);
        let count = n - m;
        let collectors = (0..count)
            .flat_map(|round| (0..terms.len()).map(move |k| (k, holders(k).nth((round + k) % count).unwrap())))
            .collect();
        let peer_terms = (0..n)
            .map(|i| {
                let term = (1..=m).fold(0, |term, d| term | 1 << ((i + d) % n));
                terms.iter().position(|&k| k == term).unwrap()
            })
            .collect();
        let others = |count: usize, node: usize| (0..count).filter(move |&j| j != node).map(alpha);
        let phi = (0..n)
            .map(|i| {
                let members = |k: usize| (0..n).filter(move |&j| !holds(j, k)).map(alpha);
                let held = (0..terms.len()).filter(|&k| holds(i, k));
                held.map(|k| lagrange(F192::ZERO, members(k), alpha(i))).collect()
            })
            .collect();
        let lambda = (0..n).map(|i| lagrange(alpha(i), others(n, i), F192::ZERO)).collect();
        let points = m + 1;
        let basis =
            |at: F192| -> Vec<F192> { (0..points).map(|k| lagrange(alpha(k), others(points, k), at)).collect() };
        MpcGroup {
            conversion: conversion(&sign, &group),
            product_pairs,
            owner,
            collectors,
            peer_terms,
            phi,
            lambda,
            interpolation: (points..n).map(alpha).chain([F192::ZERO]).map(basis).collect(),
            group,
            sign,
        }
    }

    /// `m`, the size of an MPC term, the Shamir degree and the most corrupt operators that the MPC tolerates.
    pub fn m(&self) -> usize {
        self.group.t - 1
    }

    /// Whether the MPC runs on the signing sharing itself, as at `n = 2t - 1`.
    pub fn coincides(&self) -> bool {
        self.group.terms == self.sign.terms
    }

    /// The secret of the shares, if all shares lie on the polynomial of degree `m` of the first `m + 1` shares.
    fn reconstruct(&self, shares: &[F192]) -> Option<F192> {
        let at = |basis: &[F192]| basis.iter().zip(shares).fold(F192::ZERO, |sum, (&b, &s)| sum + b * s);
        let (secret, others) = self.interpolation.split_last().unwrap();
        let consistent = others
            .iter()
            .zip(&shares[self.m() + 1..])
            .all(|(basis, &share)| at(basis) == share);
        consistent.then(|| at(secret))
    }
}

/// A replicated sharing `[[v]]` of `W` lanes in each word of `LANES` instances.
pub struct Replicated<const W: usize> {
    /// The parts of all words. The block of a word holds the public part first and then one part
    /// for each held term, in the order of `held`.
    pub parts: Vec<[Word; W]>,
    held: usize,
}

impl<const W: usize> Replicated<W> {
    /// The sharing of zero in `words` words.
    pub fn new(party: &Party, words: usize) -> Replicated<W> {
        let held = party.held.len();
        let parts = vec![[Word::ZERO; W]; words * (held + 1)];
        Replicated { parts, held }
    }

    /// The block of each word.
    pub fn blocks(&self) -> Chunks<'_, [Word; W]> {
        self.parts.chunks(self.held + 1)
    }

    pub fn blocks_mut(&mut self) -> ChunksMut<'_, [Word; W]> {
        self.parts.chunks_mut(self.held + 1)
    }
}

/// The held terms of a replicated sharing with no public part, in the order of `held`. Each held
/// term has one column of `length` words for each gate, and a term that no column needs is empty.
#[derive(Default)]
pub struct Terms {
    words: Vec<Vec<u64>>,
    length: usize,
}

impl Terms {
    /// Column `c` of held term `k`.
    pub fn column(&self, k: usize, c: usize) -> &[u64] {
        &self.words[k][c * self.length..][..self.length]
    }

    fn column_mut(&mut self, k: usize, c: usize) -> &mut [u64] {
        &mut self.words[k][c * self.length..][..self.length]
    }

    /// The element `v` of `F192` in each held term.
    pub fn value(&self, v: usize) -> impl Iterator<Item = F192> + '_ {
        self.words.iter().map(move |term| load_at(term, LIMBS * v))
    }
}

/// The additive share `{v}` of this operator, in one column of `length` words for each gate.
pub struct Additive {
    words: Vec<u64>,
    length: usize,
}

impl Additive {
    /// Zero shares in `gates` columns of `length` words.
    pub fn new(gates: usize, length: usize) -> Additive {
        let words = vec![0; gates * length];
        Additive { words, length }
    }

    fn column(&self, c: usize) -> &[u64] {
        &self.words[c * self.length..][..self.length]
    }

    /// Column `c`, the shares of gate `c`.
    pub fn column_mut(&mut self, c: usize) -> &mut [u64] {
        &mut self.words[c * self.length..][..self.length]
    }

    /// The additive shares of elements of `F192`, in one column.
    pub fn values(values: impl ExactSizeIterator<Item = F192>) -> Additive {
        let length = LIMBS * values.len();
        let words = values.flat_map(|value| value.to_limbs());
        Additive {
            words: words.collect(),
            length,
        }
    }
}

/// A Shamir share `<v>` of this operator.
pub type Shamir = F192;

/// The words of an element of `F192`.
pub const LIMBS: usize = size_of::<F192>() / 8;
const _: () = assert!(LIMBS == 3);

/// The AND tuples of a batch with one copy for each held term, and the view `h_T` of each held
/// term, the packed bits of its values from each reshare. A filled term has these values in `z`, so a view is the
/// list of the starts of its pieces of `LANES` words in `z`.
pub struct Tuples {
    pub x: Vec<Vec<u64>>,
    pub y: Vec<Vec<u64>>,
    pub z: Vec<Vec<u64>>,
    pub views: Vec<Vec<StepBy<Range<usize>>>>,
    /// The corrections `c_S` of `dkg::convert` that each held term `T*_S` takes, one after the other. They are not
    /// tuples, so they join only the view of the term, after its values in `z`.
    pub inputs: Vec<Vec<u64>>,
    /// The most words of corrections that any MPC term of the group takes, a public count. The check sizes its view
    /// weights with it, so all operators draw the same coins.
    pub input_words: usize,
}

impl Tuples {
    /// Empty tuples with room for `words` tuple words in each copy.
    pub fn new(party: &Party, words: usize) -> Tuples {
        let copies = || -> Vec<Vec<u64>> { (0..party.held.len()).map(|_| Vec::with_capacity(words)).collect() };
        Tuples {
            x: copies(),
            y: copies(),
            z: copies(),
            views: vec![vec![]; party.held.len()],
            inputs: vec![vec![]; party.held.len()],
            input_words: 0,
        }
    }

    /// Appends the columns that a reshare fills at each gate to the views of their terms. The tuples of the reshare
    /// start at word `start` of `z`, with the piece of gate `c` of block `b` at `start + (b * gates + c) * LANES`.
    pub fn append_views(&mut self, filled: &[Vec<usize>], start: usize, blocks: usize) {
        let stride = filled.len() * LANES;
        for (c, filled) in filled.iter().enumerate() {
            let first = start + c * LANES;
            for &k in filled {
                self.views[k].push((first..first + blocks * stride).step_by(stride));
            }
        }
    }
}

/// `mul` of replicated sharings, the additive share of this operator. It XORs `x_A & y_B` over the
/// pairs `(A, B)` of `pairs`.
pub fn mul(pairs: &[(usize, usize)], x: impl Fn(usize) -> Word, y: impl Fn(usize) -> Word) -> Word {
    pairs.iter().fold(Word::ZERO, |sum, &(a, b)| sum ^ (x(a) & y(b)))
}

#[cfg(test)]
pub type Tamper = fn(&Channel, Vec<Vec<u64>>) -> Vec<Vec<u64>>;
#[cfg(test)]
pub type Coins = fn(Vec<F192>) -> Vec<F192>;
#[cfg(test)]
pub type Corrections = fn(usize, usize, usize, usize, usize, crate::wots::Digest) -> crate::wots::Digest;

pub struct Party {
    pub group: MpcGroup,
    pub id: usize,
    pub held: Vec<usize>,
    pub network: Arc<Network>,
    /// The reshare mode of the AND gates.
    pub mode: Reshare,
    /// The batch size that all operators of the ceremony use.
    pub batch_size: usize,
    /// The PRSS keys of the held MPC terms, which key the streams of `rand`, the reshares, the coins and the masks of
    /// `dkg::convert`. At `n = 2t - 1` they are the signing seeds, else the MPC keys of `dkg::seed_gen`.
    pub seeds: Zeroizing<Vec<Key>>,
    /// The signing terms that this operator holds, in term order.
    pub sign_held: Vec<usize>,
    /// The seeds `k_S` of the held signing terms, which key only the PRF of `dkg::convert`.
    pub prf_seeds: Zeroizing<Vec<Key>>,
    /// The pair key `K_ij` with each operator `j`, which keys the streams of the pairwise zero sharing.
    pairs: Zeroizing<Vec<Key>>,
    /// The session id of the ceremony, `dkg::session`, which each stream key hashes.
    pub session: Key,
    /// A test changes the messages of a reshare with this function, as a corrupt operator can. The
    /// function gets the channel and the messages, and in peer mode index `id` holds the copy that
    /// the operator keeps.
    #[cfg(test)]
    pub tamper: Tamper,
    /// A test changes each correction `c_S` of `dkg::convert` with this function, as a corrupt holder can. It gets the
    /// operator, the signing term, the receiver (the operator itself for its own copy), the position, the instance and
    /// the value.
    #[cfg(test)]
    pub corrections: Corrections,
    /// A test makes a corrupt operator accept all view values with this flag.
    #[cfg(test)]
    pub ignores_views: bool,
    /// A test changes the opened values of each coin with this function, as if the coalition chose the values of
    /// `F_coin`.
    #[cfg(test)]
    pub coins: Coins,
}

impl Party {
    /// The party of `operator` with the PRSS keys `mpc_keys` of its held MPC terms.
    pub fn new(
        group: MpcGroup,
        operator: &Operator,
        mpc_keys: &[Key],
        network: Arc<Network>,
        mode: Reshare,
        batch_size: usize,
        session: Key,
    ) -> Party {
        let held = group.held(network.id);
        assert_eq!(mpc_keys.len(), held.len(), "a PRSS key for each held MPC term");
        Party {
            held,
            sign_held: group.sign.held(network.id),
            prf_seeds: Zeroizing::new(operator.sk.clone()),
            group,
            id: network.id,
            network,
            mode,
            batch_size,
            seeds: Zeroizing::new(mpc_keys.to_vec()),
            pairs: Zeroizing::new(operator.k_ij.clone()),
            session,
            #[cfg(test)]
            tamper: |_, outgoing| outgoing,
            #[cfg(test)]
            corrections: |_, _, _, _, _, value| value,
            #[cfg(test)]
            ignores_views: false,
            #[cfg(test)]
            coins: |values| values,
        }
    }

    pub fn local(&self, term: usize) -> Option<usize> {
        self.held.iter().position(|&k| k == term)
    }

    pub fn product_pairs(&self) -> Vec<(usize, usize)> {
        let local = |term| self.local(term).unwrap();
        self.group.product_pairs[self.id]
            .iter()
            .map(|&(a, b)| (local(a), local(b)))
            .collect()
    }

    fn stream(&self, key: &Key, channel: &Channel, index: u64, length: usize) -> Vec<u64> {
        assert!(channel.rounds < 1 << 24 && index < 1 << 8);
        let mut words = vec![0; length];
        // The label holds the channel number, which is the low 32 bits of the tag, the round and the index.
        let number = channel.tag as u32 as u64;
        let label = (number << 32 | channel.rounds << 8 | index) as u128;
        prg(RSS_PRSS, key, &self.session, label, &mut words);
        words
    }

    /// The conversion mask stream of `key` in `length` words for signing term `s` at position `position` of the batch
    /// on `channel`. It has its own tag, so it shares no AES key with the streams of `stream`, and its label holds the
    /// channel number, `s` and the position. So two signing terms that mask the same MPC term draw two streams.
    pub fn conversion_mask(&self, key: &Key, channel: &Channel, s: usize, position: usize, length: usize) -> Vec<u64> {
        assert!(s < 1 << 24 && position < 1 << 8);
        let mut words = vec![0; length];
        let number = channel.tag as u32 as u64;
        let label = (number << 32 | (s as u64) << 8 | position as u64) as u128;
        prg(CONVERT, key, &self.session, label, &mut words);
        words
    }

    /// `rand(index)` in this round, the term `r_T` of each held term in `length` words.
    pub fn rand(&self, channel: &Channel, index: u64, length: usize) -> Terms {
        let keys = self.seeds.iter();
        let words = keys.map(|key| self.stream(key, channel, index, length));
        Terms {
            words: words.collect(),
            length,
        }
    }

    /// Adds the share `zeta_i` of a pairwise zero sharing to `words`. Each pair of operators adds
    /// the stream of its pair key, so the shares of all operators add up to zero.
    fn zero_sharing(&self, channel: &Channel, words: &mut [u64]) {
        let others = (0..self.group.n).filter(|&j| j != self.id);
        let length = words.len();
        let stream = |j: usize| self.stream(&self.pairs[j], channel, 0, length);
        others.for_each(|j| xor_into(words, &stream(j)));
    }

    /// `conv`, the Shamir share of a value from the held terms of its replicated sharing.
    pub fn conv(&self, terms: impl IntoIterator<Item = F192>) -> Shamir {
        let phi = &self.group.phi[self.id];
        let terms = terms.into_iter().zip(phi);
        terms.fold(F192::ZERO, |share, (term, &phi)| share + phi * term)
    }

    /// `mul` of Shamir shares, `lambda_i` times each local product `x_i y_i`. On vectors a local
    /// product is the inner product.
    pub fn mul_shamir(&self, products: &[F192]) -> Additive {
        let lambda = self.group.lambda[self.id];
        Additive::values(products.iter().map(|&product| lambda * product))
    }
}

/// The stream of `seed` under `tag` in session `session` at `label`. An AES block holds the label in its high 97 bits
/// and the block counter in its low 31 bits.
fn prg(tag: &Tag, seed: &Key, session: &Key, label: u128, target: &mut [u64]) {
    assert!(label < 1 << 97 && target.len() <= 2 << 31);
    let key = tagged_hash(tag, &[seed, session]);
    let cipher = Aes128::new(&Array(key[..16].try_into().unwrap()));
    for (counter, words) in target.chunks_mut(16).enumerate() {
        let mut blocks: [Block; 8] =
            from_fn(|block| Array((label << 31 | (8 * counter + block) as u128).to_le_bytes()));
        cipher.encrypt_blocks(&mut blocks);
        for (w, word) in words.iter_mut().enumerate() {
            *word = u64::from_le_bytes(blocks[w / 2][8 * (w % 2)..][..8].try_into().unwrap());
        }
    }
}

pub fn xor_into(target: &mut [u64], source: &[u64]) {
    target.iter_mut().zip(source).for_each(|(t, s)| *t ^= s);
}

#[cfg(test)]
pub mod tests {
    use rand::rngs::StdRng;
    use rand::{Rng, SeedableRng};

    use crate::dkg::mpc::open::COPY;
    use crate::dkg::mpc::setup::{COMMIT, DERIVE, SHARED_KEYS};
    use crate::dkg::mpc::*;
    use crate::dkg::{self, BATCH_SIZE};
    use crate::prawns::tests::local_group;
    use crate::{dealer, prawns};

    pub fn local_parties<T: Send>(
        t: usize,
        reshare: Reshare,
        run: impl AsyncFn(Party, Vec<Key>) -> T + Sync,
    ) -> Vec<T> {
        local_operators(t, reshare, BATCH_SIZE, run)
    }

    /// Each operator runs `run` with its `Party` in the zero session at the reshare mode and the batch size.
    pub fn local_operators<T: Send>(
        t: usize,
        reshare: Reshare,
        batch_size: usize,
        run: impl AsyncFn(Party, Vec<Key>) -> T + Sync,
    ) -> Vec<T> {
        group_operators(&Group::new(t), reshare, batch_size, run)
    }

    /// [`local_operators`] for any signing group, with dealt MPC keys.
    pub fn group_operators<T: Send>(
        group: &Group,
        reshare: Reshare,
        batch_size: usize,
        run: impl AsyncFn(Party, Vec<Key>) -> T + Sync,
    ) -> Vec<T> {
        group_keys(group, async |group, operator, mpc_keys, network, all_seeds| {
            let party = Party::new(group, &operator, &mpc_keys, network, reshare, batch_size, [0; 32]);
            run(party, all_seeds).await
        })
    }

    /// Each operator runs `run` with its group, its keys from the dealer and its network.
    pub fn local_keys<T: Send>(
        t: usize,
        run: impl AsyncFn(MpcGroup, Operator, Arc<Network>, Vec<Key>) -> T + Sync,
    ) -> Vec<T> {
        group_keys(&Group::new(t), async |group, operator, _, network, all_seeds| {
            run(group, operator, network, all_seeds).await
        })
    }

    /// [`local_keys`] for any signing group. `run` also gets the PRSS keys of the held MPC terms.
    pub fn group_keys<T: Send>(
        group: &Group,
        run: impl AsyncFn(MpcGroup, Operator, Vec<Key>, Arc<Network>, Vec<Key>) -> T + Sync,
    ) -> Vec<T> {
        let rng = &mut StdRng::from_os_rng();
        let (_, k_ij) = dealer::secrets(group, rng);
        let mpc = MpcGroup::new(group.clone());
        let all_mpc_keys = dealer::mpc_keys(&mpc, &[], rng);
        local_group(group, async |network, all_seeds| {
            let group = MpcGroup::new(group.clone());
            let operator = dealer::operator(&group.sign, network.id, [0; crate::wots::N], &all_seeds, &k_ij);
            let mpc_keys: Vec<Key> = match group.coincides() {
                true => operator.sk.clone(),
                false => group.held(network.id).iter().map(|&k| all_mpc_keys[k]).collect(),
            };
            run(group, operator, mpc_keys, network, all_seeds).await
        })
    }

    #[test]
    fn the_tag_blocks_have_no_zero_byte_and_differ_pairwise() {
        let tags = [
            COPY,
            RSS_PRSS,
            CONVERT,
            COMMIT,
            DERIVE,
            SHARED_KEYS,
            prawns::PRF,
            prawns::MASK,
            prawns::MASK_ROUND1,
            dkg::VOTE,
            dkg::SESSION,
        ];
        for (i, tag) in tags.iter().enumerate() {
            assert!(!tag.contains(&0));
            assert!(!tags[..i].contains(tag));
        }
    }

    #[test]
    fn prg_streams_extend_and_depend_on_seed_and_stream() {
        let words = |halves: [u8; 2], stream: u128, length: usize| {
            let seed: Key = from_fn(|byte| halves[byte / 16]);
            let mut words = vec![0; length];
            prg(RSS_PRSS, &seed, &[7; 32], stream, &mut words);
            words
        };
        let whole = words([2, 3], 4, 40);
        assert_eq!(words([2, 3], 4, 17), whole[..17]);
        for other in [words([5, 3], 4, 40), words([2, 5], 4, 40), words([2, 3], 5, 40)] {
            assert!(other.iter().zip(&whole).all(|(a, b)| a != b));
        }
    }

    #[test]
    fn a_stream_is_aes_under_the_rss_prss_hash_of_its_key_and_its_session_at_its_label_and_two_sessions_differ() {
        let streams = local_parties(2, Reshare::Peer, async |mut party, _| {
            let channel = party.network.channel();
            let streams: Vec<Vec<u64>> = [[0; 32], [1; 32], [2; 32]]
                .map(|session| {
                    party.session = session;
                    party.rand(&channel, 1, 2).column(0, 0).to_vec()
                })
                .into();
            // The first block of the last session, by hand.
            let key = tagged_hash(RSS_PRSS, &[&party.seeds[0], &[2; 32]]);
            let label = (channel.tag << 32 | channel.rounds << 8 | 1) as u128;
            let mut block = Array((label << 31).to_le_bytes());
            Aes128::new(&Array(key[..16].try_into().unwrap())).encrypt_block(&mut block);
            let words: [u64; 2] = load_at(&block.0[..], 0);
            assert_eq!(words.to_vec(), streams[2]);
            streams
        });
        for (i, stream) in streams[0].iter().enumerate() {
            assert!(!streams[0][..i].contains(stream));
        }
    }

    #[test]
    fn each_pair_and_each_term_goes_to_a_holder_and_the_loads_differ_by_at_most_one() {
        let shapes = (1..=6).map(|t| (2 * t - 1, t)).chain(SHAPES);
        for (n, t) in shapes {
            let group = MpcGroup::new(Group::shape(n, t).unwrap());
            let terms = group.terms.len();
            let mut assigned = group.product_pairs.concat();
            assigned.sort();
            let all_pairs = (0..terms).flat_map(|a| (0..terms).map(move |b| (a, b)));
            assert_eq!(assigned, all_pairs.collect::<Vec<_>>());
            for (i, pairs) in group.product_pairs.iter().enumerate() {
                let held = |&(a, b): &(usize, usize)| group.holds(i, a) && group.holds(i, b);
                assert!(pairs.iter().all(held));
            }
            assert!((0..terms).all(|k| group.holds(group.owner[k], k)));
            let pair_loads: Vec<usize> = group.product_pairs.iter().map(Vec::len).collect();
            let owner_loads = (0..group.n)
                .map(|i| group.owner.iter().filter(|&&owner| owner == i).count())
                .collect();
            for loads in [pair_loads, owner_loads] {
                let spread = loads.iter().max().unwrap() - loads.iter().min().unwrap();
                assert!(spread <= 1, "the loads {loads:?} at {t}-of-{n}");
            }
        }
    }

    /// The shapes with an MPC sharing of their own, and 2-of-4, whose two sharings coincide at another `n`.
    const SHAPES: [(usize, usize); 5] = [(4, 3), (4, 2), (6, 4), (6, 3), (7, 5)];

    #[test]
    fn the_mpc_sharing_has_the_terms_of_m_operators_with_n_minus_m_holders_and_distinct_peer_terms() {
        for (n, t) in [(3, 2), (5, 3), (7, 4)].into_iter().chain(SHAPES) {
            let group = MpcGroup::new(Group::shape(n, t).unwrap());
            let m = (n - 1) / 2;
            assert_eq!(group.m(), m);
            assert_eq!(group.coincides(), t - 1 == m);
            let binomial = |n: usize, k: usize| (0..k).fold(1, |c, i| c * (n - i) / (i + 1));
            assert_eq!(group.terms.len(), binomial(n, m));
            assert_eq!(group.sign.terms.len(), binomial(n, t - 1));
            assert!(group.terms.iter().all(|term| term.count_ones() as usize == m));
            // Each pair of terms has a common holder, and more than `m` operators hold each term.
            for a in 0..group.terms.len() {
                assert!(group.holders(a).len() == n - m && n - m > m);
                assert!((0..group.terms.len()).all(|b| (0..n).any(|i| group.holds(i, a) && group.holds(i, b))));
            }
            // `T_i` holds `i + 1` to `i + m`, so the peer terms are distinct and `i` lacks none of its own.
            let mut peer_terms = group.peer_terms.clone();
            peer_terms.sort();
            peer_terms.dedup();
            assert_eq!(peer_terms.len(), n);
            assert!((0..n).all(|i| group.holds(i, group.peer_terms[i])));
            // Each collector holds its term, and the rotation reaches every holder.
            for k in 0..group.terms.len() {
                let mut collectors: Vec<usize> = group.collectors.iter().filter(|c| c.0 == k).map(|c| c.1).collect();
                collectors.sort();
                assert_eq!(collectors, group.holders(k), "{t}-of-{n}");
            }
        }
    }

    #[test]
    fn each_signing_term_converts_into_its_mpc_terms_with_the_correction_on_a_term_whose_holders_add_the_receivers() {
        for (n, t) in [(3, 2), (5, 3)].into_iter().chain(SHAPES) {
            let group = MpcGroup::new(Group::shape(n, t).unwrap());
            let (sign, m) = (&group.sign, group.m());
            let (mut received, mut sent) = (vec![0; n], vec![0; n]);
            for (s, conversion) in group.conversion.iter().enumerate() {
                let set = sign.terms[s];
                let star = group.terms[conversion.star];
                // `T*_S` is in `S`, the receivers are `S \ T*_S`, and the sender holds `S`.
                assert_eq!(star & !set, 0);
                let receivers: Vec<usize> = (0..n).filter(|&i| set >> i & 1 == 1 && star >> i & 1 == 0).collect();
                assert_eq!(conversion.receivers, receivers);
                assert_eq!(receivers.len(), t - 1 - m);
                assert!(sign.holds(conversion.sender, s));
                let mut holders = [sign.holders(s), receivers.clone()].concat();
                holders.sort();
                assert_eq!(group.holders(conversion.star), holders);
                // The masked terms are the other MPC terms in `S`. Each holder of `S` holds them, and each receiver
                // lacks the key of one of them, so `c_S` reaches it masked.
                let inside = (0..group.terms.len()).filter(|&k| group.terms[k] & !set == 0 && k != conversion.star);
                assert_eq!(conversion.masked, inside.collect::<Vec<_>>());
                for &k in &conversion.masked {
                    assert!(sign.holders(s).iter().all(|&i| group.holds(i, k)));
                }
                for &r in &receivers {
                    assert!(
                        conversion.masked.iter().any(|&k| !group.holds(r, k)),
                        "{t}-of-{n}, S {set:b}"
                    );
                }
                receivers.iter().for_each(|&r| received[r] += 1);
                sent[conversion.sender] += usize::from(!receivers.is_empty());
            }
            for loads in [received, sent] {
                assert!(
                    loads.iter().max().unwrap() - loads.iter().min().unwrap() <= 1,
                    "{t}-of-{n}: {loads:?}"
                );
            }
        }
    }

    #[test]
    fn a_shamir_sharing_of_degree_m_opens_from_all_shares_and_any_single_wrong_share_fails_the_opening() {
        let element = |rng: &mut StdRng| F192::new(rng.random(), rng.random(), rng.random());
        let rng = &mut StdRng::seed_from_u64(5);
        for (n, t) in [(3, 2), (5, 3)].into_iter().chain(SHAPES) {
            let group = MpcGroup::new(Group::shape(n, t).unwrap());
            // `conv` of random terms gives a sharing of their sum, and `lambda` opens the product of two sharings.
            let [x, y]: [Vec<F192>; 2] = from_fn(|_| (0..group.terms.len()).map(|_| element(rng)).collect());
            let share = |terms: &[F192], i: usize| {
                let held = group.held(i).into_iter().map(|k| terms[k]);
                held.zip(&group.phi[i])
                    .fold(F192::ZERO, |sum, (term, &phi)| sum + phi * term)
            };
            let [xs, ys]: [Vec<F192>; 2] = [&x, &y].map(|terms| (0..n).map(|i| share(terms, i)).collect());
            let sum = |terms: &[F192]| terms.iter().fold(F192::ZERO, |sum, &term| sum + term);
            assert_eq!(group.reconstruct(&xs), Some(sum(&x)));
            let product = (0..n).fold(F192::ZERO, |p, i| p + group.lambda[i] * xs[i] * ys[i]);
            assert_eq!(product, sum(&x) * sum(&y), "{t}-of-{n}");
            for i in 0..n {
                let mut wrong = xs.clone();
                wrong[i] += F192::ONE;
                assert_eq!(group.reconstruct(&wrong), None, "{t}-of-{n}, share {i}");
            }
        }
    }
}

//! This module implements the replicated secret sharing of [CDI05] among `n = 2t - 1` operators, with its pseudorandom
//! sharings (PRSS). It follows `structure.rs` and `engine.rs` of the leanSPHINCS [prototype].
//!
//! - The terms are the sets of `t - 1` operators, and an operator holds each term that does not contain it.
//! - `rand`, `mul` and `conv` send nothing. `rand` gives each holder of a term `T` its pseudorandom value `r_T`, `mul`
//!   gives an additive share of a product, and `conv` gives the Shamir share of a replicated value.
//! - All streams use only the PRSS keys of the ceremony. So no stream depends on the seeds `seed_T` or the pair keys
//!   `K_ij` that the ceremony outputs to signing.
//! - `setup` derives the PRSS keys, `reshare` turns an additive sharing into a replicated sharing, and `open` opens the
//!   outputs and the coins.
//!
//! The module differs from the prototype in these points.
//!
//! - The Shamir shares use GF(2^128) as the leanVM field `F128 = F64[y]/(y^2 + x y + 1)`.
//! - A gate covers one 64-bit lane of a circuit layer for all instances of the batch.
//! - The streams use AES-128 in place of Keccak-256 with labeled tags. The AES key hashes the tag `rss-prss` and a PRSS
//!   key, and a stream depends on the channel, its round and an index.
//! - The prototype gives each pair to the least loaded holder in one pass and each term to its first holder. Here
//!   `balance` adds a local search, and a test checks that the loads of the operators differ by at most one.
//!
//! [CDI05]: https://doi.org/10.1007/978-3-540-30576-7_19
//! [prototype]: https://github.com/TomWambsgans/sphincs.art/tree/df77d5671f70ba4959264183296777bdddec778d/crates/rss

use std::array::from_fn;
use std::ops::{BitAnd, BitXor, BitXorAssign, Deref};
use std::slice::{Chunks, ChunksMut};
use std::sync::Arc;

use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};
use aes::{Aes128, Block};
use primitives::field::F128;
use primitives::hash::Hasher;
use primitives::load_at;
use rand::CryptoRng;

use crate::dkg::mpc::reshare::Reshare;
use crate::dkg::mpc::setup::establish;
use crate::node::net::{Channel, Network};
use crate::prawns::{Group, Key, Tag, tag, tagged_hash};

pub mod open;
pub mod reshare;
pub mod setup;

pub const LANES: usize = 4;

const HISTORY: &Tag = &tag(b"thlxmss-history");
const RSS_PRSS: &Tag = &tag(b"rss-prss");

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

/// A group with the tables of the MPC.
#[derive(Clone)]
pub struct MpcGroup {
    pub group: Group,
    /// The pairs of terms whose products each operator adds. `balance` gives each pair to one
    /// holder of both terms.
    pub product_pairs: Vec<Vec<(usize, usize)>>,
    /// The holder that adds the pseudorandom value of each term into its gate contributions, and
    /// that sends its copy in `open`. `balance` gives each term to one of its holders.
    pub owner: Vec<usize>,
    /// The collected term and the collector of each gate, in rotation.
    pub collectors: Vec<(usize, usize)>,
    /// The term `T_i` that each operator `i` fills in peer mode. It contains the operators `i + 1`
    /// to `i + t - 1` modulo `n`.
    pub peer_terms: Vec<usize>,
    /// `phi[i][k]` weights held term `k` of operator `i` in its Shamir share. It is the value at
    /// `alpha(i)` of the polynomial of degree `t - 1` that is one at zero and zero at the
    /// operators of the term.
    pub phi: Vec<Vec<F128>>,
    /// `lambda[i]` weights the share of operator `i`. The weighted shares of a polynomial of
    /// degree at most `2t - 2` add up to its value at zero.
    pub lambda: Vec<F128>,
    /// The rows that give the shares of operators `t` to `n - 1`, and last the secret, from the
    /// shares of operators 0 to `t - 1`.
    interpolation: Vec<Vec<F128>>,
}

fn alpha(i: usize) -> F128 {
    F128::new(i as u64 + 1, 0)
}

fn lagrange(node: F128, others: impl Iterator<Item = F128>, at: F128) -> F128 {
    others.fold(F128::ONE, |product, other| {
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

impl Deref for MpcGroup {
    type Target = Group;

    fn deref(&self) -> &Group {
        &self.group
    }
}

impl MpcGroup {
    pub fn new(group: Group) -> MpcGroup {
        let (n, t, terms) = (group.n, group.t, &group.terms);
        let holds = |i: usize, k: usize| group.holds(i, k);
        let holders = |k: usize| (0..n).filter(move |&i| holds(i, k));
        let pairs: Vec<(usize, usize)> = (0..terms.len())
            .flat_map(|a| (0..terms.len()).map(move |b| (a, b)))
            .collect();
        // Two terms contain at most `2t - 2` of the `2t - 1` operators, so some operator holds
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
        let collectors = (0..t)
            .flat_map(|round| (0..terms.len()).map(move |k| (k, holders(k).nth((round + k) % t).unwrap())))
            .collect();
        let peer_terms = (0..n)
            .map(|i| {
                let term = (1..t).fold(0, |term, d| term | 1 << ((i + d) % n));
                terms.iter().position(|&k| k == term).unwrap()
            })
            .collect();
        let others = |count: usize, node: usize| (0..count).filter(move |&j| j != node).map(alpha);
        let phi = (0..n)
            .map(|i| {
                let members = |k: usize| (0..n).filter(move |&j| !holds(j, k)).map(alpha);
                let held = (0..terms.len()).filter(|&k| holds(i, k));
                held.map(|k| lagrange(F128::ZERO, members(k), alpha(i))).collect()
            })
            .collect();
        let lambda = (0..n).map(|i| lagrange(alpha(i), others(n, i), F128::ZERO)).collect();
        let basis = |at: F128| -> Vec<F128> { (0..t).map(|k| lagrange(alpha(k), others(t, k), at)).collect() };
        MpcGroup {
            product_pairs,
            owner,
            collectors,
            peer_terms,
            phi,
            lambda,
            interpolation: (t..n).map(alpha).chain([F128::ZERO]).map(basis).collect(),
            group,
        }
    }

    /// The secret of the shares, if all shares lie on the polynomial of the first `t` shares.
    fn reconstruct(&self, shares: &[F128]) -> Option<F128> {
        let at = |basis: &[F128]| basis.iter().zip(shares).fold(F128::ZERO, |sum, (&b, &s)| sum + b * s);
        let (secret, others) = self.interpolation.split_last().unwrap();
        let consistent = others
            .iter()
            .zip(&shares[self.t..])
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

    /// The element `v` of `F128` in each held term.
    pub fn value(&self, v: usize) -> impl Iterator<Item = F128> + '_ {
        self.words.iter().map(move |term| load_at(term, 2 * v))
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

    /// The additive shares of elements of `F128`, in one column.
    pub fn values(values: impl ExactSizeIterator<Item = F128>) -> Additive {
        let length = 2 * values.len();
        let words = values.flat_map(|value| load_at::<F128, [u64; 2]>(&[value], 0));
        Additive {
            words: words.collect(),
            length,
        }
    }
}

/// A Shamir share `<v>` of this operator.
pub type Shamir = F128;

/// The AND tuples of a batch with one copy for each held term, and the running hash `h_T` of each
/// held term.
pub struct Tuples {
    pub x: Vec<Vec<u64>>,
    pub y: Vec<Vec<u64>>,
    pub z: Vec<Vec<u64>>,
    pub hashes: Vec<Hasher>,
}

impl Tuples {
    /// Empty tuples with room for `words` tuple words in each copy.
    pub fn new(party: &Party, words: usize) -> Tuples {
        let copies = || -> Vec<Vec<u64>> { (0..party.held.len()).map(|_| Vec::with_capacity(words)).collect() };
        Tuples {
            x: copies(),
            y: copies(),
            z: copies(),
            hashes: vec![Hasher::new().update(HISTORY).clone(); party.held.len()],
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

pub struct Party {
    pub group: MpcGroup,
    pub id: usize,
    pub held: Vec<usize>,
    pub network: Arc<Network>,
    /// The reshare mode of the AND gates.
    pub mode: Reshare,
    /// The batch size that all operators of the ceremony use.
    pub batch_size: usize,
    /// The PRF seeds `seed_T` of the held terms, which only `dkg::prf_inputs` uses.
    pub seeds: Vec<Key>,
    /// The PRSS keys `prss_T` of the held terms, which key the streams of `rand`.
    prss_terms: Vec<Key>,
    /// The PRSS key `prss_ij` with each operator `j`, which keys the streams of the pairwise zero
    /// sharing.
    prss_pairs: Vec<Key>,
    /// A test changes the messages of a reshare with this function, as a corrupt operator can. The
    /// function gets the channel and the messages, and in peer mode index `id` holds the copy that
    /// the operator keeps.
    #[cfg(test)]
    pub tamper: Tamper,
    /// A test makes a corrupt operator accept all digests with this flag.
    #[cfg(test)]
    pub ignores_digests: bool,
}

impl Party {
    pub async fn new(
        group: MpcGroup,
        seeds: Vec<Key>,
        network: Arc<Network>,
        mode: Reshare,
        batch_size: usize,
        rng: &mut impl CryptoRng,
    ) -> Result<Party, String> {
        let (prss_terms, prss_pairs) = establish(&network, &group, mode, batch_size, rng).await?;
        Ok(Party {
            held: group.held(network.id),
            group,
            id: network.id,
            network,
            mode,
            batch_size,
            seeds,
            prss_terms,
            prss_pairs,
            #[cfg(test)]
            tamper: |_, outgoing| outgoing,
            #[cfg(test)]
            ignores_digests: false,
        })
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
        assert!(channel.rounds < 1 << 24);
        let mut words = vec![0; length];
        // The stream number holds the channel number, the round and an 8-bit index. Each party has
        // fresh PRSS keys, so the number leaves out the session part of the tag.
        let stream = (channel.tag as u32 as u64) << 32 | channel.rounds << 8 | index;
        prg(key, stream, &mut words);
        words
    }

    /// `rand(index)` in this round, the term `r_T` of each held term in `length` words.
    pub fn rand(&self, channel: &Channel, index: u64, length: usize) -> Terms {
        let keys = self.prss_terms.iter();
        let words = keys.map(|key| self.stream(key, channel, index, length));
        Terms {
            words: words.collect(),
            length,
        }
    }

    /// Adds the share `zeta_i` of a pairwise zero sharing to `words`. Each pair of operators adds
    /// the stream of its PRSS pair key, so the shares of all operators add up to zero.
    fn zero_sharing(&self, channel: &Channel, words: &mut [u64]) {
        let others = (0..self.group.n).filter(|&j| j != self.id);
        let length = words.len();
        let stream = |j: usize| self.stream(&self.prss_pairs[j], channel, 0, length);
        others.for_each(|j| xor_into(words, &stream(j)));
    }

    /// `conv`, the Shamir share of a value from the held terms of its replicated sharing.
    pub fn conv(&self, terms: impl IntoIterator<Item = F128>) -> Shamir {
        let phi = &self.group.phi[self.id];
        let terms = terms.into_iter().zip(phi);
        terms.fold(F128::ZERO, |share, (term, &phi)| share + phi * term)
    }

    /// `mul` of Shamir shares, `lambda_i` times each local product `x_i y_i`. On vectors a local
    /// product is the inner product.
    pub fn mul_shamir(&self, products: &[F128]) -> Additive {
        let lambda = self.group.lambda[self.id];
        Additive::values(products.iter().map(|&product| lambda * product))
    }
}

fn prg(seed: &Key, stream: u64, target: &mut [u64]) {
    let key = tagged_hash(RSS_PRSS, &[seed]);
    let cipher = Aes128::new(&Array(key[..16].try_into().unwrap()));
    for (counter, words) in target.chunks_mut(16).enumerate() {
        let mut blocks: [Block; 8] =
            from_fn(|block| Array(((stream as u128) << 64 | (8 * counter + block) as u128).to_le_bytes()));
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
    use rand::SeedableRng;
    use rand::rngs::StdRng;

    use crate::dkg::mpc::open::{COIN, COPY, DIGEST, EXPAND};
    use crate::dkg::mpc::setup::{COMMIT, DERIVE, SHARED_KEYS};
    use crate::dkg::mpc::*;
    use crate::dkg::{self, BATCH_SIZE};
    use crate::prawns;
    use crate::prawns::tests::local_networks;

    pub fn local_parties<T: Send>(
        t: usize,
        reshare: Reshare,
        run: impl AsyncFn(Party, Vec<Key>) -> T + Sync,
    ) -> Vec<T> {
        let parameters = vec![(reshare, BATCH_SIZE); 2 * t - 1];
        local_operators(t, &parameters, async |party, all_seeds| {
            run(party.unwrap(), all_seeds).await
        })
    }

    /// Each operator runs `run` with the outcome of `Party::new` at its reshare mode and batch size
    /// of `parameters`.
    pub fn local_operators<T: Send>(
        t: usize,
        parameters: &[(Reshare, usize)],
        run: impl AsyncFn(Result<Party, String>, Vec<Key>) -> T + Sync,
    ) -> Vec<T> {
        local_networks(t, async |network, all_seeds| {
            let group = MpcGroup::new(Group::new(t));
            let seeds = group.held(network.id).iter().map(|&k| all_seeds[k]).collect();
            let (reshare, batch_size) = parameters[network.id];
            let rng = &mut StdRng::from_os_rng();
            let party = Party::new(group, seeds, network, reshare, batch_size, rng);
            run(party.await, all_seeds).await
        })
    }

    #[test]
    fn the_tag_blocks_have_no_zero_byte_and_differ_pairwise() {
        let tags = [
            HISTORY,
            EXPAND,
            COPY,
            COIN,
            DIGEST,
            RSS_PRSS,
            COMMIT,
            DERIVE,
            SHARED_KEYS,
            prawns::PRF,
            prawns::MASK,
            dkg::VOTE,
        ];
        for (i, tag) in tags.iter().enumerate() {
            assert!(!tag.contains(&0));
            assert!(!tags[..i].contains(tag));
        }
    }

    #[test]
    fn prg_streams_extend_and_depend_on_seed_and_stream() {
        let words = |halves: [u8; 2], stream: u64, length: usize| {
            let seed: Key = from_fn(|byte| halves[byte / 16]);
            let mut words = vec![0; length];
            prg(&seed, stream, &mut words);
            words
        };
        let whole = words([2, 3], 4, 40);
        assert_eq!(words([2, 3], 4, 17), whole[..17]);
        for other in [words([5, 3], 4, 40), words([2, 5], 4, 40), words([2, 3], 5, 40)] {
            assert!(other.iter().zip(&whole).all(|(a, b)| a != b));
        }
    }

    #[test]
    fn each_pair_and_each_term_goes_to_a_holder_and_the_loads_differ_by_at_most_one() {
        for t in 1..=6 {
            let group = MpcGroup::new(Group::new(t));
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
                assert!(spread <= 1, "the loads {loads:?} at t = {t}");
            }
        }
    }
}

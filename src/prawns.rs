//! This module implements the quorum signing of the leanXMSS note, with the threshold PRF of [PRAWNS].
//!
//! - `F(x)` is the XOR of `H18(PRF || k_T || x)` over all terms `T`, `x` a compressed address of one of the crate's types, so the holders of the terms share `F(x)` with no
//!   messages.
//! - `seed_T` keys the PRF, and `k_ij` keys the signing masks. The ceremonies also use them as PRSS keys under the tag
//!   `rss-prss`, which keeps the streams apart.
//! - A quorum of `t` operators holds every term, because a term contains only `t - 1` operators. Each term goes to its
//!   first holder in the quorum.
//! - A signer masks its part with `H18(MASK || k_ij || x || m || J)` for each co-signer `j`.
//!   - The masks cancel only among parts with the same `x`, `m` and `J`.
//!   - So parts of signings that differ in one of them do not combine.
//! - The tag blocks `PRF` and `MASK` are a difference from the note, which hashes the key first. They keep the PRF and
//!   the masks apart from the other uses of `H`.
//! - Before it grinds, a signer checks the opened `F(A_rnd(e))` against the commitment `c_e` that the tree of `e`
//!   stores.
//!   - So a corrupt signer cannot change the value and steer the codeword.
//!   - The commitment is an addition to the note.
//!   - In PRAWNS terms, `F(A_rnd(e))` starts one more chain of length one, as for FORS, and `c_e` is its end in `cpk`.
//! - As the note asks, each pair of operators has one key `k_ij`, and a signer adds one mask for each co-signer.
//!   - PRAWNS uses the keys `k_{i,j}`, `k_{j,i}` and the masks `mask_{i,1}`, `mask_{i,2}`.
//!
//! [PRAWNS]: https://eprint.iacr.org/2026/2142

use primitives::hash::Hasher;
use tracing::instrument;
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::node::net::Channel;
use crate::wots::{
    self, CHAIN_LEN, Digest, MESSAGE_LEN, Message, N, PrfInput, V, prf_address, randomizer_address, xor,
};

/// The tag of the threshold PRF.
pub const PRF: &Tag = &tag(b"tlxmss-prf");

/// The tag of the signing masks.
pub const MASK: &Tag = &tag(b"tlxmss-mask");

/// The tag of the masks of a round-1 part that is released before the message is final, as in [`crate::steps`]. Its
/// evaluation context is not the message, so it has a tag of its own, apart from the masks of round 2.
pub const MASK_ROUND1: &Tag = &tag(b"tlxmss-mask-round1");

pub type Key = [u8; 32];

/// One row of `cpk`, the published values of one chain, `y_1 XOR F(X_1)`, `y_2 XOR F(X_2)` and the
/// chain end `y_3`.
pub type ChainRow = [Digest; 3];

/// The key share of one operator. Its seeds and pair keys are zeroed on drop, it is neither `Clone` nor `Copy`, and its
/// `Debug` shows no key.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct Operator {
    pub id: usize,
    pub public_parameter: Digest,
    /// `sk_i` of PRAWNS, the seeds `k_T` of the terms that this operator holds, in term number
    /// order.
    pub sk: Vec<Key>,
    /// The pair key `k_ij` with each operator `j`, which is zero at `j = i`.
    pub k_ij: Vec<Key>,
}

impl std::fmt::Debug for Operator {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_struct("Operator")
            .field("id", &self.id)
            .field("public_parameter", &hex::encode(self.public_parameter))
            .field("sk", &format_args!("[{} redacted keys]", self.sk.len()))
            .field("k_ij", &format_args!("[{} redacted keys]", self.k_ij.len()))
            .finish()
    }
}

/// The signing group of PRAWNS, `SignGroup`: `t`-of-`n` with the replicated sharing whose terms are
/// all sets of `t - 1` operators. A term is held by the `n - t + 1` operators outside it.
///
/// The MPC of the DKG builds a second structure of this type, [`crate::dkg::mpc::MpcGroup`], with the terms of size
/// `m = (n - 1) / 2`. At `n = 2t - 1` the two are the same.
#[derive(Clone, Debug, PartialEq)]
pub struct Group {
    pub n: usize,
    pub t: usize,
    /// The operators of each term, as a bit set.
    pub terms: Vec<u32>,
}

/// The signing group, by the name of the design note.
pub type SignGroup = Group;

/// The shapes `(n, t)` that the DKG supports although they fail its integrity condition `n - t + 1 > m`
/// (`doc/dkg.md`, Section 4.7): only 5-of-7.
///
/// At 5-of-7 a coalition of exactly `m = 3` operators holds every copy of one signing term, so during the ceremony it
/// can feed the MPC a value of that term's PRF that no honest operator checks. The leaves it plants this way fail to
/// sign, or sign only with its help. It cannot forge: three operators already exceed what 5-of-7 tolerates (two
/// Byzantine, two offline), since they sit in every signing quorum and can already make any signature fail. So the
/// gap changes no claim of the shape, and closing it would cost the PRF inside the MPC. 5-of-6 is not listed: it
/// tolerates one Byzantine operator, as 4-of-6 does without a gap, and its conversion would need two receivers.
pub const ACCEPTED_GAP_SHAPES: [(usize, usize); 1] = [(7, 5)];

impl Group {
    /// The `t`-of-`(2t - 1)` group of upstream.
    pub fn new(t: usize) -> Group {
        assert!((1..=16).contains(&t), "the threshold t must be in 1..=16");
        Group::with_shape(2 * t - 1, t)
    }

    /// The replicated sharing of `t`-of-`n`, with all sets of `t - 1` operators as terms, in the order of their bit
    /// sets. It does not check that the DKG supports the shape, as [`Group::shape`] does.
    pub fn with_shape(n: usize, t: usize) -> Group {
        assert!(
            (1..=31).contains(&n) && (1..=n).contains(&t),
            "the shape {t}-of-{n} is not in 1 <= t <= n <= 31"
        );
        let terms = (0..1u32 << n)
            .filter(|set| set.count_ones() as usize + 1 == t)
            .collect();
        Group { n, t, terms }
    }

    /// The `t`-of-`n` signing group of a key that the DKG supports.
    ///
    /// - The MPC of the DKG runs on the terms of size `m = (n - 1) / 2`, so it keeps its secrets against `m`.
    /// - The conversion of `dkg::convert` from the signing sharing needs `t - 1 >= m`, so each signing term contains an
    ///   MPC term.
    /// - Its consistency needs an honest holder of each signing term, `n - t + 1 > m`. The DKG refuses the shapes that
    ///   fail this, the integrity gap of `doc/dkg.md`, Section 4.1, except those in [`ACCEPTED_GAP_SHAPES`].
    pub fn shape(n: usize, t: usize) -> Result<Group, String> {
        let m = n.saturating_sub(1) / 2;
        if !(1..=31).contains(&n) || !(1..=n).contains(&t) {
            return Err(format!("the shape {t}-of-{n} is not in 1 <= t <= n <= 31"));
        }
        if ACCEPTED_GAP_SHAPES.contains(&(n, t)) {
            return Ok(Group::with_shape(n, t));
        }
        if t - 1 < m || n - t < m {
            let range = (m + 1, n - m);
            return Err(format!(
                "the DKG supports {t}-of-{n} only for t in {}..={} at n = {n}",
                range.0, range.1
            ));
        }
        Ok(Group::with_shape(n, t))
    }

    /// The default threshold for `n` operators, `(n + 1) / 2` for odd `n` as upstream. An even `n` has no default.
    pub fn default_threshold(n: usize) -> Result<usize, String> {
        match n % 2 {
            1 => Ok(n.div_ceil(2)),
            _ => Err(format!("{n} operators need an explicit threshold")),
        }
    }

    /// Whether this is the `t`-of-`(2t - 1)` group of upstream, whose files and messages keep their bytes.
    pub fn native(&self) -> bool {
        self.n == 2 * self.t - 1
    }

    pub fn holds(&self, i: usize, k: usize) -> bool {
        self.terms[k] >> i & 1 == 0
    }

    pub fn held(&self, i: usize) -> Vec<usize> {
        (0..self.terms.len()).filter(|&k| self.holds(i, k)).collect()
    }

    pub fn holders(&self, k: usize) -> Vec<usize> {
        (0..self.n).filter(|&i| self.holds(i, k)).collect()
    }
}

/// A tag block, the first 32 bytes of each input of `H` except `Th`.
pub type Tag = [u8; 32];

/// The tag block of `name`, the ASCII name padded on the right with `_` to 32 bytes.
///
/// - Bytes 20 to 28 of each `Th` input `P || ADRSc || x` are the layer and the tree of the compressed address, zero
///   at layer 0 and tree 0, as leanXMSS has them. A tag block has no zero byte, so no `Th` input starts with a tag
///   block. A tag of 20 bytes or fewer could equal the start of a `Th` input, so a tag block is longer.
/// - leanXMSS hashes two inputs that `Th` does not frame, both of a fixed length: the first randomizer (116 bytes,
///   starting with the secret `SK.prf`) and the message digest (124 bytes, starting with the randomizer). The inputs
///   of the threshold PRF (86 bytes) and of the masks (130 bytes) have neither length.
pub const fn tag(name: &[u8]) -> Tag {
    assert!(name.len() <= 32, "a tag name has more than 32 bytes");
    let mut block = [b'_'; 32];
    let mut i = 0;
    while i < name.len() {
        assert!(name[i] != 0, "a tag name has a zero byte");
        block[i] = name[i];
        i += 1;
    }
    block
}

/// `H(tag || parts)`. Each domain of `H` except `Th` has its own tag block, or for a setup its own tag block and phase
/// byte, so no two domains share an input.
pub fn tagged_hash(tag: &Tag, parts: &[&[u8]]) -> Key {
    let mut hasher = Hasher::new();
    let hasher = parts
        .iter()
        .fold(hasher.update(tag), |hasher, part| hasher.update(part));
    hasher.finalize()
}

pub fn truncated_hash(tag: &Tag, parts: &[&[u8]]) -> Digest {
    keccak256::truncate(tagged_hash(tag, parts))
}

/// The bytes of an input of the threshold PRF, `PRF || k_T || x`.
const PRF_INPUT_LEN: usize = 32 + 32 + wots::ADRS_LEN;
const _: () = assert!(PRF_INPUT_LEN == 86 && 32 + 32 + wots::ADRS_LEN + MESSAGE_LEN + 4 == 130);

/// The XOR of `H18(PRF || k_T || x)` over the seeds `k_T`. With the seeds of all terms, it is the threshold PRF `F(x)`.
pub fn prf(seeds: &[Key], x: PrfInput) -> Digest {
    let mut inputs = Zeroizing::new([&PRF[..], &[0; 32], &x].concat().repeat(seeds.len()));
    inputs
        .chunks_mut(PRF_INPUT_LEN)
        .zip(seeds)
        .for_each(|(input, seed)| input[32..64].copy_from_slice(seed));
    let mut digests = vec![0; 32 * seeds.len()];
    keccak256::hash_many(&inputs, PRF_INPUT_LEN, &mut digests);
    digests
        .chunks(32)
        .map(|digest| digest[..N].try_into().unwrap())
        .fold([0; N], xor)
}

/// `Eval` of PRAWNS at each `x`. It gives the part of this operator for `F(x)` in the quorum `J`, with the masks of
/// the evaluation context `ec`. The context is the signed message of `MESSAGE_LEN` bytes, so the mask input has one
/// layout. The
/// pool of leanVM hashes each chunk of seeds at each `x` as one task.
pub fn eval(group: &Group, operator: &Operator, quorum: &[usize], xs: &[PrfInput], ec: &[u8]) -> Vec<Digest> {
    eval_masked(group, operator, quorum, xs, MASK, ec)
}

/// [`eval`] with the masks under `mask_tag`, [`MASK`] or [`MASK_ROUND1`].
pub fn eval_masked(
    group: &Group,
    operator: &Operator,
    quorum: &[usize],
    xs: &[PrfInput],
    mask_tag: &Tag,
    ec: &[u8],
) -> Vec<Digest> {
    assert_eq!(ec.len(), MESSAGE_LEN);
    let quorum_bits = quorum.iter().map(|&j| 1u32 << j).sum::<u32>().to_le_bytes();
    // The capacity is set first, so the copies of the seeds never move to a larger buffer and leave the old one behind.
    let mut seeds = Zeroizing::new(Vec::with_capacity(operator.sk.len()));
    let held = group.held(operator.id).into_iter().zip(&operator.sk);
    seeds.extend(
        held.filter(|&(k, _)| quorum.iter().find(|&&j| group.holds(j, k)) == Some(&operator.id))
            .map(|(_, seed)| *seed),
    );
    let chunks: Vec<&[Key]> = seeds.chunks(parallel::recommended_chunk_size(seeds.len())).collect();
    let sums = parallel::map_collect(xs.len() * chunks.len(), |task| {
        prf(chunks[task % chunks.len()], xs[task / chunks.len()])
    });
    xs.iter()
        .zip(sums.chunks(chunks.len()))
        .map(|(x, sums)| {
            quorum
                .iter()
                .filter(|&&j| j != operator.id)
                .map(|&j| truncated_hash(mask_tag, &[&operator.k_ij[j], x, ec, &quorum_bits]))
                .chain(sums.iter().copied())
                .fold([0; N], xor)
        })
        .collect()
}

/// Opens `F` at each `x` among the quorum in one round. Each signer sends its `eval` part to the
/// others and runs `Combine` itself, because the note has no separate combiner. An operator outside
/// the quorum only combines.
#[instrument(skip_all, fields(values = xs.len()))]
pub async fn combine(
    channel: &mut Channel,
    group: &Group,
    operator: &Operator,
    quorum: &[usize],
    xs: &[PrfInput],
    ec: &[u8],
) -> Result<Vec<Digest>, String> {
    let own = match quorum.contains(&operator.id) {
        true => eval(group, operator, quorum, xs, ec),
        false => vec![],
    };
    let received = channel.exchange_bytes(vec![own.concat(); group.n]).await?;
    let short = |&&j: &&usize| j != operator.id && received[j].len() < N * xs.len();
    if let Some(j) = quorum.iter().find(short) {
        return Err(format!("operator {j} sends a short part"));
    }
    Ok((0..xs.len())
        .map(|k| {
            quorum.iter().fold([0; N], |value, &j| {
                let part = if j == operator.id {
                    own[k]
                } else {
                    received[j][N * k..N * k + N].try_into().unwrap()
                };
                xor(value, part)
            })
        })
        .collect())
}

/// Signs the message `m` at key `e` with a quorum, in two rounds and with no MPC.
///
/// - It runs PRAWNS `Sign` and `Combine` at each signer and returns the randomizer and the chain values, the part of
///   the leanXMSS signature between the leaf index and the path.
/// - `cpk` holds the published rows of the chains of key `e`, `c_e` is the commitment of `F(A_rnd(e))`, and `root` is
///   the Merkle root of the key, which leanXMSS's message digest hashes.
/// - The evaluation context of the masks is `m`.
pub async fn sign(
    channel: &mut Channel,
    group: &Group,
    operator: &Operator,
    quorum: &[usize],
    e: u32,
    m: &Message,
    (cpk, c_e, root): (&[ChainRow], &Digest, &Digest),
) -> Result<Vec<u8>, String> {
    let secret = combine(channel, group, operator, quorum, &[randomizer_address(e)], m).await?[0];
    if wots::commitment(&operator.public_parameter, e, secret) != *c_e {
        return Err("the randomizer value does not match its commitment".into());
    }
    let reveal = async |digits: &[usize; V]| {
        let xs: Vec<PrfInput> = (0..V)
            .filter(|&chain| digits[chain] < 3)
            .map(|chain| prf_address(e, chain, digits[chain]))
            .collect();
        let mut opened = combine(channel, group, operator, quorum, &xs, m).await?.into_iter();
        // `sigma` holds the WOTS signature, one chain value for each chain. Position 3 is the
        // public chain end, position 0 is `F(X_0)` itself, and positions 1 and 2 unmask the
        // published row.
        let sigma: Vec<Digest> = (0..V)
            .map(|chain| match digits[chain] {
                3 => cpk[chain][2],
                0 => opened.next().unwrap(),
                position => xor(cpk[chain][position - 1], opened.next().unwrap()),
            })
            .collect();
        let public_parameter = &operator.public_parameter;
        match (0..V).find(|&chain| {
            let steps = CHAIN_LEN - 1 - digits[chain];
            wots::chain(public_parameter, e, chain, digits[chain], steps, sigma[chain]) != cpk[chain][2]
        }) {
            Some(chain) => Err(format!("chain {chain} does not lead to its end")),
            None => Ok(sigma),
        }
    };
    wots::wots_sign(&operator.public_parameter, root, &secret, e, m, reveal).await
}

#[cfg(test)]
pub mod tests {
    use std::net::TcpListener;
    use std::sync::Arc;
    use std::sync::atomic::Ordering;
    use std::thread;

    use lean_xmss::internals::{codeword, message_digest};
    use rand::SeedableRng;
    use rand::rngs::StdRng;
    use tokio::runtime::Runtime;

    use crate::dealer;
    use crate::node::net::{Network, pack};
    use crate::prawns::*;
    use crate::wots::LOG_LIFETIME;
    use crate::wots::signature;

    /// Runs `run` at each operator of a `t`-of-`(2t - 1)` group in memory, with the [`crate::node::net::memory`]
    /// transport in place of TCP. Each operator gets its network and the random seeds of all terms.
    pub fn memory_networks<T: Send>(t: usize, run: impl AsyncFn(Arc<Network>, Vec<Key>) -> T + Sync) -> Vec<T> {
        memory_group(&Group::new(t), run)
    }

    /// [`memory_networks`] for any group.
    pub fn memory_group<T: Send>(group: &Group, run: impl AsyncFn(Arc<Network>, Vec<Key>) -> T + Sync) -> Vec<T> {
        let (all_seeds, _) = dealer::secrets(group, &mut StdRng::from_os_rng());
        let networks = crate::node::net::memory(group.n);
        thread::scope(|s| {
            let handles: Vec<_> = networks
                .into_iter()
                .map(|network| {
                    let (all_seeds, run) = (&all_seeds, &run);
                    s.spawn(move || Runtime::new().unwrap().block_on(run(network, all_seeds.clone())))
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        })
    }

    /// [`memory_networks`] or [`local_networks`].
    pub fn networks<T: Send>(
        in_memory: bool,
        t: usize,
        run: impl AsyncFn(Arc<Network>, Vec<Key>) -> T + Sync,
    ) -> Vec<T> {
        if in_memory {
            memory_networks(t, run)
        } else {
            local_networks(t, run)
        }
    }

    pub fn local_networks<T: Send>(t: usize, run: impl AsyncFn(Arc<Network>, Vec<Key>) -> T + Sync) -> Vec<T> {
        local_group(&Group::new(t), run)
    }

    /// [`local_networks`] for any group.
    pub fn local_group<T: Send>(group: &Group, run: impl AsyncFn(Arc<Network>, Vec<Key>) -> T + Sync) -> Vec<T> {
        let (all_seeds, _) = dealer::secrets(group, &mut StdRng::from_os_rng());
        let listeners: Vec<TcpListener> = (0..group.n)
            .map(|_| TcpListener::bind("127.0.0.1:0").unwrap())
            .collect();
        let addresses: Vec<String> = listeners.iter().map(|l| l.local_addr().unwrap().to_string()).collect();
        thread::scope(|s| {
            let handles: Vec<_> = listeners
                .into_iter()
                .enumerate()
                .map(|(id, listener)| {
                    let (addresses, all_seeds, run) = (&addresses, &all_seeds, &run);
                    s.spawn(move || {
                        Runtime::new().unwrap().block_on(async {
                            let network = crate::node::net::connect(id, listener, addresses.clone());
                            run(network, all_seeds.clone()).await
                        })
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        })
    }

    /// The public key and the Merkle levels of a tree of the first `count` keys that the dealer computes in the clear,
    /// with its rows and commitments.
    pub fn dealt_tree(
        all_seeds: &[Key],
        public_parameter: Digest,
        count: u32,
    ) -> (Vec<u8>, Vec<Vec<Digest>>, Vec<ChainRow>, Vec<Digest>) {
        let keys: Vec<u32> = (0..count).collect();
        let (leaves, cpk, commitments) = dealer::keygen_wots(all_seeds, public_parameter, &keys);
        let levels = wots::levels(&public_parameter, leaves);
        let pk = wots::public_key(&levels[LOG_LIFETIME][0], &public_parameter).to_vec();
        (pk, levels, cpk, commitments)
    }

    #[test]
    fn quorum_parts_combine_into_the_prf() {
        let shapes = [(3, 2), (5, 3), (7, 4), (4, 3), (4, 2), (6, 4), (7, 5), (6, 5)];
        for group in shapes.map(|(n, t)| Group::with_shape(n, t)) {
            let t = group.t;
            let rng = &mut StdRng::from_os_rng();
            let (all_seeds, all_pairs) = dealer::secrets(&group, rng);
            let operators: Vec<Operator> = (0..group.n)
                .map(|id| dealer::operator(&group, id, [9; N], &all_seeds, &all_pairs))
                .collect();
            let x = prf_address(3, 2, 1);
            let expected = all_seeds
                .iter()
                .map(|seed| truncated_hash(PRF, &[seed, &x]))
                .fold([0; N], xor);
            for set in (0..1u32 << group.n).filter(|s| s.count_ones() as usize == t) {
                let quorum: Vec<usize> = (0..group.n).filter(|id| set >> id & 1 == 1).collect();
                let combined = quorum
                    .iter()
                    .map(|&id| eval(&group, &operators[id], &quorum, &[x], &[0; MESSAGE_LEN])[0])
                    .fold([0; N], xor);
                assert_eq!(combined, expected, "{t}-of-{}", group.n);
            }
        }
    }

    #[test]
    fn the_dkg_supports_the_shapes_with_an_honest_holder_of_each_signing_term_and_an_mpc_term_in_it_and_5_of_7() {
        for (n, t) in [
            (1, 1),
            (3, 2),
            (5, 3),
            (7, 4),
            (9, 5),
            (4, 3),
            (4, 2),
            (6, 4),
            (6, 3),
            (7, 4),
            (7, 5),
        ] {
            let group = Group::shape(n, t).unwrap();
            assert_eq!(group.native(), n == 2 * t - 1);
        }
        for (n, t) in [
            (6, 5),
            (5, 2),
            (5, 4),
            (4, 4),
            (4, 1),
            (7, 3),
            (7, 6),
            (9, 6),
            (33, 17),
            (3, 4),
        ] {
            assert!(Group::shape(n, t).is_err(), "{t}-of-{n}");
        }
        assert_eq!(Group::default_threshold(5), Ok(3));
        assert!(Group::default_threshold(4).is_err());
    }

    #[test]
    fn a_quorum_signature_passes_the_upstream_verifier_and_a_tampered_row_or_commitment_aborts_it() {
        let (public_parameter, message, quorum, e) = ([9; N], [3; MESSAGE_LEN], [1, 2], 9);
        let group = Group::new(2);
        let (_, k_ij) = dealer::secrets(&group, &mut StdRng::from_os_rng());
        local_networks(2, async |network, all_seeds| {
            if !quorum.contains(&network.id) {
                return;
            }
            let (pk, levels, cpk, commitments) = dealt_tree(&all_seeds, public_parameter, 16);
            let (cpk, c_e) = (&cpk[V * e as usize..V * (e as usize + 1)], commitments[e as usize]);
            let root: Digest = wots::pk_root(pk.as_slice().try_into().unwrap());
            let operator = dealer::operator(&group, network.id, public_parameter, &all_seeds, &k_ij);
            let sign = async |cpk: &[ChainRow], c_e: &Digest| {
                let sent = network.sent.load(Ordering::Relaxed);
                let mut channel = network.channel_among(&quorum);
                let outcome = sign(&mut channel, &group, &operator, &quorum, e, &message, (cpk, c_e, &root)).await;
                (outcome, network.sent.load(Ordering::Relaxed) - sent)
            };
            let wots = sign(cpk, &c_e).await.0.unwrap();
            let full = signature(e, &wots, &wots::path(&levels, e as usize));
            assert!(wots::verify(&pk, &message, &full));
            assert!(!wots::verify(&pk, &[4; MESSAGE_LEN], &full));
            assert_eq!(full.len(), wots::SIG_SIZE);
            let randomizer = wots[..wots::RANDOMIZER_LEN].try_into().unwrap();
            let digits = codeword(&message_digest(&randomizer, &public_parameter, &root, e, &message));
            // The signing grinds to the same digits again. Only the row of the last chain below position 3 changes,
            // so every chain must be checked.
            let chain = digits.unwrap().iter().rposition(|&digit| digit < 3).unwrap();
            let mut tampered_rows = cpk.to_vec();
            tampered_rows[chain] = tampered_rows[chain].map(|digest| xor(digest, [1; N]));
            let outcome = sign(&tampered_rows, &c_e).await.0;
            assert_eq!(outcome, Err(format!("chain {chain} does not lead to its end")));
            // Each signer sends only its part of `F(A_rnd(e))` to its co-signer, so `reveal` never runs.
            let no_reveal = 8 * pack(&[0; N]).len() as u64;
            let outcome = sign(cpk, &xor(c_e, [1; N])).await;
            assert_eq!(
                outcome,
                (
                    Err("the randomizer value does not match its commitment".to_string()),
                    no_reveal
                )
            );
        });
    }

    #[test]
    fn each_operator_combines_the_same_signature_that_passes_the_upstream_verifier_and_a_tampered_commitment_aborts_it()
    {
        let (public_parameter, message, quorum, e) = ([9; N], [3; MESSAGE_LEN], [0, 1], 1);
        let group = Group::new(2);
        let (_, k_ij) = dealer::secrets(&group, &mut StdRng::from_os_rng());
        let outcomes = local_networks(2, async |network, all_seeds| {
            let (pk, levels, cpk, commitments) = dealt_tree(&all_seeds, public_parameter, 2);
            let operator = dealer::operator(&group, network.id, public_parameter, &all_seeds, &k_ij);
            let root: Digest = wots::pk_root(pk.as_slice().try_into().unwrap());
            let sign = async |c_e: &Digest| {
                let mut channel = network.channel();
                sign(
                    &mut channel,
                    &group,
                    &operator,
                    &quorum,
                    e,
                    &message,
                    (&cpk[V..], c_e, &root),
                )
                .await
            };
            // Operator 2 is outside the quorum. It sends no part and combines the parts of the quorum.
            let full = signature(e, &sign(&commitments[1]).await.unwrap(), &wots::path(&levels, 1));
            assert!(wots::verify(&pk, &message, &full));
            (full, sign(&xor(commitments[1], [1; N])).await)
        });
        let tampered = Err("the randomizer value does not match its commitment".to_string());
        assert!(
            outcomes
                .iter()
                .all(|outcome| *outcome == (outcomes[0].0.clone(), tampered.clone()))
        );
    }

    #[test]
    fn a_quorum_member_that_encodes_its_parts_itself_passes_and_a_short_part_in_round_1_or_2_aborts_each_other_operator()
     {
        let (public_parameter, message, quorum) = ([9; N], [3; MESSAGE_LEN], [0, 1]);
        let group = Group::new(2);
        let (_, k_ij) = dealer::secrets(&group, &mut StdRng::from_os_rng());
        for short_round in [0, 1, 2] {
            let outcomes = local_networks(2, async |network, all_seeds| {
                let (leaves, cpk, commitments) = dealer::keygen_wots(&all_seeds, public_parameter, &[0]);
                let root = wots::levels(&public_parameter, leaves)[LOG_LIFETIME][0];
                let operator = dealer::operator(&group, network.id, public_parameter, &all_seeds, &k_ij);
                let mut channel = network.channel();
                if network.id != 1 {
                    let key = (&cpk[..], &commitments[0], &root);
                    return sign(&mut channel, &group, &operator, &quorum, 0, &message, key).await;
                }
                // Operator 1 encodes its parts with the mask context of the message. Its part of round `short_round`
                // has one byte less.
                let parts = |xs: &[PrfInput], round: usize| {
                    let mut part = eval(&group, &operator, &quorum, xs, &message).concat();
                    part.truncate(part.len() - usize::from(round == short_round));
                    vec![part; group.n]
                };
                let x = randomizer_address(0);
                channel.exchange_bytes(parts(&[x], 1)).await?;
                if short_round == 1 {
                    return Ok(vec![]);
                }
                let reveal = async |digits: &[usize; V]| {
                    let xs: Vec<PrfInput> = (0..V)
                        .filter(|&chain| digits[chain] < 3)
                        .map(|chain| prf_address(0, chain, digits[chain]))
                        .collect();
                    channel.exchange_bytes(parts(&xs, 2)).await.map(|_| vec![])
                };
                wots::wots_sign(&public_parameter, &root, &prf(&all_seeds, x), 0, &message, reveal).await
            });
            if short_round == 0 {
                assert!(outcomes[0].is_ok() && outcomes[2] == outcomes[0]);
                continue;
            }
            assert_eq!(outcomes[0], Err("operator 1 sends a short part".to_string()));
            assert_eq!(outcomes[2], outcomes[0], "round {short_round}");
        }
    }
}

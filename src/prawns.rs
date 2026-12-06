//! This module implements the quorum signing of the leanXMSS note, with the threshold PRF of [PRAWNS].
//!
//! - `F(x)` is the XOR of `H16(PRF || k_T || x)` over all terms `T`, so the holders of the terms share `F(x)` with no
//!   messages.
//! - `seed_T` keys the PRF, and `k_ij` keys the signing masks. The ceremonies also use them as PRSS keys under the tag
//!   `rss-prss`, which keeps the streams apart.
//! - A quorum of `t` operators holds every term, because a term contains only `t - 1` operators. Each term goes to its
//!   first holder in the quorum.
//! - A signer masks its part with `H16(MASK || k_ij || x || m || J)` for each co-signer `j`.
//!   - The masks cancel only among parts with the same `x`, `m` and `J`.
//!   - So parts of signings that differ in one of them do not combine.
//! - The tag blocks `PRF` and `MASK` are a difference from the note, which hashes the key first. They keep the PRF and
//!   the masks apart from the other uses of `H`.
//! - Before it grinds, a signer checks the opened `F(A_rnd(e))` against the commitment `c_e` that the tree of `e`
//!   stores.
//!   - So a corrupt signer cannot change the value and steer the codeword.
//!   - The commitment is an addition to the note.
//!   - In PRAWNS terms, `F(A_rnd(e))` starts one more chain of length one, as for FORS, and `c_e` is its end in `cpk`.
//! - A top key signs the root of a bottom tree in the same way. The note, Section 2.1, signs it in MPC.
//! - As the note asks, each pair of operators has one key `k_ij`, and a signer adds one mask for each co-signer.
//!   - PRAWNS uses the keys `k_{i,j}`, `k_{j,i}` and the masks `mask_{i,1}`, `mask_{i,2}`.
//!
//! [PRAWNS]: https://eprint.iacr.org/2026/2142

use primitives::hash::Hasher;
use tracing::instrument;

use crate::node::net::Channel;
use crate::wots::{self, CHAIN_LEN, Digest, Layer, TWEAK_RANDOMIZER, V, layer_address, prf_address, xor};

/// The tag of the threshold PRF.
pub const PRF: &Tag = &tag(b"thlxmss-prf");

/// The tag of the signing masks.
pub const MASK: &Tag = &tag(b"thlxmss-mask");

pub type Key = [u8; 32];

/// One row of `cpk`, the published values of one chain, `y_1 XOR F(X_1)`, `y_2 XOR F(X_2)` and the
/// chain end `y_3`.
pub type ChainRow = [Digest; 3];

pub struct Operator {
    pub id: usize,
    pub public_parameter: Digest,
    /// `sk_i` of PRAWNS, the seeds `k_T` of the terms that this operator holds, in term number
    /// order.
    pub sk: Vec<Key>,
    /// The pair key `k_ij` with each operator `j`, which is zero at `j = i`.
    pub k_ij: Vec<Key>,
}

#[derive(Clone)]
pub struct Group {
    pub n: usize,
    pub t: usize,
    /// The operators of each term, as a bit set.
    pub terms: Vec<u32>,
}

impl Group {
    pub fn new(t: usize) -> Group {
        assert!((1..=16).contains(&t), "the threshold t must be in 1..=16");
        let n = 2 * t - 1;
        let terms = (0..1u32 << n)
            .filter(|set| set.count_ones() as usize + 1 == t)
            .collect();
        Group { n, t, terms }
    }

    pub fn holds(&self, i: usize, k: usize) -> bool {
        self.terms[k] >> i & 1 == 0
    }

    pub fn held(&self, i: usize) -> Vec<usize> {
        (0..self.terms.len()).filter(|&k| self.holds(i, k)).collect()
    }
}

/// A tag block, the first 32 bytes of each input of `H` except `Th`.
pub type Tag = [u8; 32];

/// The tag block of `name`, the ASCII name padded on the right with `_` to 32 bytes. Bytes 24 to 31 of each `Th` input
/// `P || A || payload` are the zero bytes of the address `A`. A tag block has no zero byte, so no `Th` input starts
/// with a tag block. A tag of 24 bytes or fewer can be equal to the start of a `Th` input, so a tag block is as long as
/// `P || A`.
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
    tagged_hash(tag, parts)[..16].try_into().unwrap()
}

/// The XOR of `H16(PRF || k_T || x)` over the seeds `k_T`. With the seeds of all terms, it is the threshold PRF `F(x)`.
pub fn prf(seeds: &[Key], x: Digest) -> Digest {
    let mut inputs = [&PRF[..], &[0; 32], &x].concat().repeat(seeds.len());
    inputs
        .chunks_mut(80)
        .zip(seeds)
        .for_each(|(input, seed)| input[32..64].copy_from_slice(seed));
    let mut digests = vec![0; 32 * seeds.len()];
    keccak256::hash_many(&inputs, 80, &mut digests);
    digests
        .chunks(32)
        .map(|digest| digest[..16].try_into().unwrap())
        .fold([0; 16], xor)
}

/// `Eval` of PRAWNS at each `x`. It gives the part of this operator for `F(x)` in the quorum `J`, with the masks of
/// the evaluation context `ec`. The context is the signed message of 32 bytes, so the mask input has one layout. The
/// pool of leanVM hashes each chunk of seeds at each `x` as one task.
pub fn eval(group: &Group, operator: &Operator, quorum: &[usize], xs: &[Digest], ec: &[u8]) -> Vec<Digest> {
    assert_eq!(ec.len(), 32);
    let quorum_bits = quorum.iter().map(|&j| 1u32 << j).sum::<u32>().to_le_bytes();
    let seeds: Vec<Key> = group
        .held(operator.id)
        .into_iter()
        .zip(&operator.sk)
        .filter(|&(k, _)| quorum.iter().find(|&&j| group.holds(j, k)) == Some(&operator.id))
        .map(|(_, seed)| *seed)
        .collect();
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
                .map(|&j| truncated_hash(MASK, &[&operator.k_ij[j], x, ec, &quorum_bits]))
                .chain(sums.iter().copied())
                .fold([0; 16], xor)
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
    xs: &[Digest],
    ec: &[u8],
) -> Result<Vec<Digest>, String> {
    let own = match quorum.contains(&operator.id) {
        true => eval(group, operator, quorum, xs, ec),
        false => vec![],
    };
    let received = channel.exchange_bytes(vec![own.concat(); group.n]).await?;
    let short = |&&j: &&usize| j != operator.id && received[j].len() < 16 * xs.len();
    if let Some(j) = quorum.iter().find(short) {
        return Err(format!("operator {j} sends a short part"));
    }
    Ok((0..xs.len())
        .map(|k| {
            quorum.iter().fold([0; 16], |value, &j| {
                let part = if j == operator.id {
                    own[k]
                } else {
                    received[j][16 * k..16 * k + 16].try_into().unwrap()
                };
                xor(value, part)
            })
        })
        .collect())
}

/// Signs the message `m` at key `e` of `layer` with a quorum, in two rounds and with no MPC.
///
/// - It runs PRAWNS `Sign` and `Combine` at each signer and returns the full signature, not a share.
/// - `cpk` holds the published rows of the chains of key `e`, and `c_e` is the commitment of `F(A_rnd(e))`.
/// - The evaluation context is `m` with zero bytes up to 32 bytes, because the root of a bottom tree has 16 bytes.
pub async fn sign(
    channel: &mut Channel,
    group: &Group,
    operator: &Operator,
    quorum: &[usize],
    (layer, e): (Layer, u32),
    m: &[u8],
    (cpk, c_e): (&[ChainRow], &Digest),
) -> Result<Vec<u8>, String> {
    let mut ec = [0; 32];
    ec[..m.len()].copy_from_slice(m);
    let secret = combine(
        channel,
        group,
        operator,
        quorum,
        &[layer_address(TWEAK_RANDOMIZER, layer, 0, e, 0)],
        &ec,
    )
    .await?[0];
    if wots::commitment(&operator.public_parameter, layer, e, secret) != *c_e {
        return Err("the randomizer value does not match its commitment".into());
    }
    let reveal = async |digits: &[usize; V]| {
        let xs: Vec<Digest> = (0..V)
            .filter(|&chain| digits[chain] < 3)
            .map(|chain| prf_address(layer, e, chain, digits[chain]))
            .collect();
        let mut opened = combine(channel, group, operator, quorum, &xs, &ec).await?.into_iter();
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
            wots::chain(
                public_parameter,
                layer as usize,
                e,
                chain,
                digits[chain],
                steps,
                sigma[chain],
            ) != cpk[chain][2]
        }) {
            Some(chain) => Err(format!("chain {chain} does not lead to its end")),
            None => Ok(sigma),
        }
    };
    wots::wots_sign(&operator.public_parameter, &secret, layer, e, m, reveal).await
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
    use crate::wots::{LAYER_HEIGHT, address, tweak};

    /// Each operator runs `run` with its network and random seeds of all terms.
    pub fn local_networks<T: Send>(t: usize, run: impl AsyncFn(Arc<Network>, Vec<Key>) -> T + Sync) -> Vec<T> {
        let group = Group::new(t);
        let (all_seeds, _) = dealer::secrets(&group, &mut StdRng::from_os_rng());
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

    #[test]
    fn quorum_parts_combine_into_the_prf() {
        for t in [2, 3, 4] {
            let group = Group::new(t);
            let rng = &mut StdRng::from_os_rng();
            let (all_seeds, all_pairs) = dealer::secrets(&group, rng);
            let operators: Vec<Operator> = (0..group.n)
                .map(|id| dealer::operator(&group, id, [9; 16], &all_seeds, &all_pairs))
                .collect();
            let x = address(&tweak(0, 2, 3).step(1));
            let expected = all_seeds
                .iter()
                .map(|seed| truncated_hash(PRF, &[seed, &x]))
                .fold([0; 16], xor);
            for set in (0..1u32 << group.n).filter(|s| s.count_ones() as usize == t) {
                let quorum: Vec<usize> = (0..group.n).filter(|id| set >> id & 1 == 1).collect();
                let combined = quorum
                    .iter()
                    .map(|&id| eval(&group, &operators[id], &quorum, &[x], &[0; 32])[0])
                    .fold([0; 16], xor);
                assert_eq!(combined, expected);
            }
        }
    }

    #[test]
    fn a_quorum_signs_a_layer_that_leads_to_the_root_of_its_path_and_a_tampered_row_or_commitment_aborts_it() {
        let (public_parameter, message, quorum) = ([9; 16], [3; 32], [1, 2]);
        let path: Vec<u8> = (0..LAYER_HEIGHT * 16).map(|byte| byte as u8).collect();
        let group = Group::new(2);
        let (_, k_ij) = dealer::secrets(&group, &mut StdRng::from_os_rng());
        local_networks(2, async |network, all_seeds| {
            if !quorum.contains(&network.id) {
                return;
            }
            let (leaves, cpk, commitments) = dealer::keygen_wots(&all_seeds, public_parameter, Layer::Bottom, &[9]);
            let operator = dealer::operator(&group, network.id, public_parameter, &all_seeds, &k_ij);
            let sign = async |cpk: &[ChainRow], c_e: &Digest| {
                let sent = network.sent.load(Ordering::Relaxed);
                let mut channel = network.channel_among(&quorum);
                let key = (Layer::Bottom, 9);
                let outcome = sign(&mut channel, &group, &operator, &quorum, key, &message, (cpk, c_e)).await;
                (outcome, network.sent.load(Ordering::Relaxed) - sent)
            };
            let signature = sign(&cpk, &commitments[0]).await.0.unwrap();
            let randomizer = signature[..16].try_into().unwrap();
            let digits = codeword(&message_digest(&public_parameter, 0, 9, &randomizer, &message));
            let root = wots::tests::layer_root(
                &public_parameter,
                Layer::Bottom,
                9,
                &message,
                &[signature, path.clone()].concat(),
            );
            assert_eq!(
                root,
                Some(wots::tests::fold(&public_parameter, Layer::Bottom, 9, leaves[0], &path))
            );
            // The signing grinds to the same digits again. Only the row of the last chain below position 3 changes,
            // so every chain must be checked.
            let chain = digits.unwrap().iter().rposition(|&digit| digit < 3).unwrap();
            let mut tampered_rows = cpk.clone();
            tampered_rows[chain] = tampered_rows[chain].map(|digest| xor(digest, [1; 16]));
            let outcome = sign(&tampered_rows, &commitments[0]).await.0;
            assert_eq!(outcome, Err(format!("chain {chain} does not lead to its end")));
            // Each signer sends only its part of `F(A_rnd(e))` to its co-signer, so `reveal` never runs.
            let no_reveal = 8 * pack(&[0; 16]).len() as u64;
            let outcome = sign(&cpk, &xor(commitments[0], [1; 16])).await;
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
    fn each_operator_combines_the_top_signature_of_a_root_that_leads_to_the_top_root_and_a_tampered_commitment_aborts_it()
     {
        let (public_parameter, root, quorum) = ([9; 16], [3; 16], [0, 1]);
        let group = Group::new(2);
        let (_, k_ij) = dealer::secrets(&group, &mut StdRng::from_os_rng());
        let outcomes = local_networks(2, async |network, all_seeds| {
            let (leaves, cpk, commitments) = dealer::keygen_wots(&all_seeds, public_parameter, Layer::Top, &[0, 1]);
            let levels = wots::levels(&public_parameter, Layer::Top, 0, leaves);
            let operator = dealer::operator(&group, network.id, public_parameter, &all_seeds, &k_ij);
            let sign = async |c_e: &Digest| {
                let mut channel = network.channel();
                let key = (Layer::Top, 1);
                sign(&mut channel, &group, &operator, &quorum, key, &root, (&cpk[V..], c_e)).await
            };
            // Operator 2 is outside the quorum. It sends no part and combines the parts of the quorum.
            let signature = [sign(&commitments[1]).await.unwrap(), wots::path(&levels, 1)].concat();
            let top_root = wots::tests::layer_root(&public_parameter, Layer::Top, 1, &root, &signature);
            assert_eq!(top_root, Some(levels[LAYER_HEIGHT][0]));
            (signature, sign(&xor(commitments[1], [1; 16])).await)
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
        let (public_parameter, root, quorum) = ([9; 16], [3; 16], [0, 1]);
        let group = Group::new(2);
        let (_, k_ij) = dealer::secrets(&group, &mut StdRng::from_os_rng());
        for short_round in [0, 1, 2] {
            let outcomes = local_networks(2, async |network, all_seeds| {
                let (_, cpk, commitments) = dealer::keygen_wots(&all_seeds, public_parameter, Layer::Top, &[0]);
                let operator = dealer::operator(&group, network.id, public_parameter, &all_seeds, &k_ij);
                let mut channel = network.channel();
                if network.id != 1 {
                    let (key, top_key) = ((Layer::Top, 0), (&cpk[..], &commitments[0]));
                    return sign(&mut channel, &group, &operator, &quorum, key, &root, top_key).await;
                }
                // Operator 1 encodes its parts with the mask context of `rootMessage`, the root and 16 zero bytes. Its
                // part of round `short_round` has one byte less.
                let ec = [&root[..], &[0; 16]].concat();
                let parts = |xs: &[Digest], round: usize| {
                    let mut part = eval(&group, &operator, &quorum, xs, &ec).concat();
                    part.truncate(part.len() - usize::from(round == short_round));
                    vec![part; group.n]
                };
                let x = layer_address(TWEAK_RANDOMIZER, Layer::Top, 0, 0, 0);
                channel.exchange_bytes(parts(&[x], 1)).await?;
                if short_round == 1 {
                    return Ok(vec![]);
                }
                let reveal = async |digits: &[usize; V]| {
                    let xs: Vec<Digest> = (0..V)
                        .filter(|&chain| digits[chain] < 3)
                        .map(|chain| prf_address(Layer::Top, 0, chain, digits[chain]))
                        .collect();
                    channel.exchange_bytes(parts(&xs, 2)).await.map(|_| vec![])
                };
                wots::wots_sign(&public_parameter, &prf(&all_seeds, x), Layer::Top, 0, &root, reveal).await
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

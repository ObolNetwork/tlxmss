//! This module runs the seed generation and the tree of the leanXMSS note in MPC. The tree is the single XMSS tree of
//! height 32 of leanXMSS at leanVM 5693a0f (bindings-v0.26.0, `N = 20`, `V = 80`), over the leaves of its ranges.
//!
//! - `seed_gen` gives the public parameter `P`, the term seeds of the threshold PRF and the pair keys of the signing
//!   masks. It uses one commit-reveal, as Section 2.1 of the note asks, and an echo.
//! - A ceremony splits its chains into batches. A batch takes its inputs from the threshold PRF and hashes its chain
//!   steps in MPC. Then `rerand` reshares its outputs, `mult_verification` checks its AND tuples, and `open` opens the
//!   outputs.
//! - The tree opens the rows of `cpk` of PRAWNS, with the masked middle values, so that a quorum signs with no MPC.
//! - A `Party` takes the seeds and the pair keys as its PRSS keys (CDI05). Each stream key also hashes the session id.
//! - A ceremony starts with the session round of `init` of Barak, Lindell and Rabin (ePrint 2004/006, Section 2.2).
//!   Each operator sends a fresh value and the descriptor of the ceremony, and each operator acts as the initiator.
//!
//! The module adds these points to the note, and `doc/dkg.md`, Section 3, describes them.
//!
//! - The seed generation and the tree end with one vote on the public result, in `unanimous`. So all honest operators
//!   keep the result or none keeps it. The vote assumes a broadcast channel, as in Goldwasser and Lindell (ePrint
//!   2002/040, Section 1.5). In GS20 (ePrint 2020/134) each party aborts alone.
//! - A tree also opens the commitment `c_e` to `F(A_rnd(e))` of each key `e`, which a signer checks before it grinds.
//! - The note has two layers. This key has one tree, as leanXMSS has since leanVM #1019, so no key signs a root.
//! - A ceremony generates only the first keys of the tree, a power of two, with a public surrogate node in the place
//!   of each subtree with no keys. No proof covers a tree with fewer keys.

use std::array::from_fn;
use std::path::{Path, PathBuf};
use std::pin::pin;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};
use std::{fs, iter};

use futures::stream::{self, StreamExt, TryStreamExt};
use primitives::field::F192;
use rand::{CryptoRng, Rng};
use tokio::time::sleep;
use tracing::info;
use zeroize::Zeroizing;

use crate::dkg::circuit::{DIGEST_LANES, HashPublic, PREFIX_LANES};
use crate::dkg::mpc::reshare::Reshare;
use crate::dkg::mpc::setup::{self, KeyKind};
use crate::dkg::mpc::{LANES, MpcGroup, Party, Replicated, Tuples, Word};
use crate::node::net::{Channel, Network, pack};
use crate::node::store;
use crate::prawns::{ChainRow, Group, Key, Operator, PRF, Tag, tag, tagged_hash, truncated_hash};
use crate::ranges::Ranges;
use crate::wots::{
    self, Digest, N, PREFIX_LEN, PrfInput, V, chain_adrs, commitment_adrs, prf_address, randomizer_address,
};

pub mod check;
pub mod circuit;
pub mod dry_run;
pub mod mpc;

/// The default chains or keys of a batch, in 32 words of `LANES` instances.
pub const BATCH_SIZE: usize = 32 * LANES;

/// The tag of the vote of a ceremony.
pub const VOTE: &Tag = &tag(b"tlxmss-vote");

/// The tag of the VRF seed. A validator's VRF secrets are known to all its operators: the seed is a hash of the
/// contributions that each operator reveals to all in `seed_gen`, so no operator alone chooses it, and its tree needs
/// no MPC.
pub const VRF_SEED: &Tag = &tag(b"tlxmss-vrf-seed");

/// The tag of the session id of a ceremony.
pub const SESSION: &Tag = &tag(b"tlxmss-session");

/// The settings of the key ceremonies of an operator.
#[derive(Clone, Copy)]
pub struct Settings {
    /// The threshold `t` of a new key, by default `(n + 1) / 2` for odd `n`.
    pub threshold: Option<usize>,
    pub reshare: Reshare,
    pub batch_size: usize,
    pub concurrency: usize,
    pub time_limit: Duration,
}

/// The public lanes of the step of chain `chain` of key `e` that leaves position `step`: `P || ADRSc(CHAIN, e, chain,
/// step)`, as `chain_step` of leanVM `wots.rs` lays out `P || A || value`.
fn hash_public(public_parameter: &Digest, e: u32, chain: usize, step: usize) -> HashPublic {
    prefix_lanes(public_parameter, &chain_adrs(e, chain, step))
}

/// The little-endian lanes of `P || A`, the last one zero past `PREFIX_LEN` bytes.
fn prefix_lanes(public_parameter: &Digest, adrs: &wots::Adrs) -> HashPublic {
    let mut bytes = [0; 8 * PREFIX_LANES];
    bytes[..N].copy_from_slice(public_parameter);
    bytes[N..PREFIX_LEN].copy_from_slice(adrs);
    from_fn(|l| u64::from_le_bytes(bytes[8 * l..8 * l + 8].try_into().unwrap()))
}

/// The lanes of the rows of a chain, `DIGEST_LANES` for each of its three positions.
const ROW_LANES: usize = 3 * DIGEST_LANES;

/// Reshares the outputs with `rerand`, checks the AND tuples of the batch and opens the reshared
/// outputs.
async fn checked_open<const W: usize>(
    party: &Party,
    channel: &mut Channel,
    outputs: &Replicated<W>,
    mut tuples: Tuples,
) -> Result<Vec<[Word; W]>, String> {
    let reshared = party.rerand(channel, outputs, &mut tuples).await?;
    check::mult_verification(party, channel, tuples).await?;
    party.open(channel, &reshared).await
}

/// Hashes three chain steps in MPC and opens the row of each chain. The `ROW_LANES` lanes of
/// `published` hold the three positions, `DIGEST_LANES` lanes each.
async fn masked_batch(
    party: &Party,
    channel: &mut Channel,
    addresses: impl Fn(usize) -> Vec<PrfInput>,
    public: impl Fn(usize, usize) -> Option<HashPublic>,
) -> Result<(Vec<ChainRow>, u64), String> {
    let xs = [addresses(0), addresses(1), addresses(2)];
    let mut tuples = Tuples::new(party, padded_words(xs[0].len(), 3, ROW_LANES));
    let inputs = convert(party, channel, &xs, &mut tuples).await?;
    let words = xs[0].len().div_ceil(LANES);
    let mut state = Replicated::new(party, words);
    add_inputs(&inputs[0], &mut state, 0);
    let mut published = Replicated::<ROW_LANES>::new(party, words);
    let mut ands = 0;
    for step in 0..3 {
        ands += circuit::hash(
            party,
            channel,
            &mut state,
            |instance| public(step, instance),
            &mut tuples,
        )
        .await?;
        let at = DIGEST_LANES * step;
        for (published, lanes) in published.blocks_mut().zip(state.blocks()) {
            for (published, lanes) in published.iter_mut().zip(lanes) {
                published[at..at + DIGEST_LANES].copy_from_slice(&lanes[..DIGEST_LANES]);
            }
        }
        if step < 2 {
            add_inputs(&inputs[step + 1], &mut published, at);
        }
    }
    let cpk = checked_open(party, channel, &published, tuples)
        .await?
        .iter()
        .flat_map(|opened| {
            (0..LANES)
                .map(move |slot| [0, 1, 2].map(|p| lanes_digest(&from_fn(|l| opened[DIGEST_LANES * p + l].0[slot]))))
        })
        .take(xs[0].len())
        .collect();
    Ok((cpk, ands))
}

/// Hashes `F(A_rnd(e))` of each key `e` once in MPC and opens its commitment `c_e`.
async fn commitment_batch(
    party: &Party,
    channel: &mut Channel,
    public_parameter: &Digest,
    keys: &[u32],
) -> Result<(Vec<Digest>, u64), String> {
    let x_0: Vec<PrfInput> = keys.iter().map(|&e| randomizer_address(e)).collect();
    let words = keys.len().div_ceil(LANES);
    let mut tuples = Tuples::new(party, padded_words(keys.len(), 1, DIGEST_LANES));
    let inputs = convert(party, channel, &[x_0], &mut tuples).await?;
    let mut state = Replicated::new(party, words);
    add_inputs(&inputs[0], &mut state, 0);
    let public = |instance: usize| Some(prefix_lanes(public_parameter, &commitment_adrs(*keys.get(instance)?)));
    let ands = circuit::hash(party, channel, &mut state, public, &mut tuples).await?;
    let mut outputs = Replicated::<DIGEST_LANES>::new(party, words);
    for (outputs, lanes) in outputs.blocks_mut().zip(state.blocks()) {
        for (outputs, lanes) in outputs.iter_mut().zip(lanes) {
            outputs.copy_from_slice(&lanes[..DIGEST_LANES]);
        }
    }
    let commitments = checked_open(party, channel, &outputs, tuples)
        .await?
        .iter()
        .flat_map(|opened| (0..LANES).map(move |slot| lanes_digest(&from_fn(|l| opened[l].0[slot]))))
        .take(keys.len())
        .collect();
    Ok((commitments, ands))
}

/// The tuple words of each held term in a batch of `instances` instances that hash `hashes` times
/// and reshare `outputs` lanes in `rerand`.
fn tuple_words(instances: usize, hashes: usize, outputs: usize) -> usize {
    instances * (hashes * circuit::gates() + outputs)
}

/// The tuple words of `tuple_words` for full words of `LANES` instances, with the padding of the
/// check.
fn padded_words(instances: usize, hashes: usize, outputs: usize) -> usize {
    let words = tuple_words(instances.next_multiple_of(LANES), hashes, outputs);
    check::SLICES * check::slice_length(words)
}

/// The estimated bytes of a full chain batch and the padding of its check. A chain hashes 3 times
/// and reshares `ROW_LANES` output lanes, and the tuples of all held terms coexist with the check vectors `x`
/// and `y` in `Slices::materialize`.
fn chain_batch_estimate(party: &Party) -> (usize, f64) {
    let words = tuple_words(party.batch_size, 3, ROW_LANES);
    let padded = padded_words(party.batch_size, 3, ROW_LANES);
    // `lift` gives `x` and `y` one element for each bit of a slice word.
    let vector = 64 * (padded / check::SLICES);
    let bytes = padded * 3 * party.held.len() * size_of::<u64>() + 2 * vector * size_of::<F192>();
    (bytes, padded as f64 / words as f64)
}

/// The peak resident set size of this process, `VmHWM`, in bytes.
fn peak_rss() -> u64 {
    let status = fs::read_to_string("/proc/self/status").unwrap();
    let line = status.lines().find_map(|line| line.strip_prefix("VmHWM:"));
    let kilobytes = line.unwrap().trim().strip_suffix(" kB").unwrap();
    1024 * kilobytes.parse::<u64>().unwrap()
}

/// Runs the MPC for all chains of `keys`, with at most `concurrency` batches in flight.
///
/// - The commitment batches of the keys follow the chain batches.
/// - The rounds are the most rounds of a chain batch and of a commitment batch.
async fn ceremony(
    party: &Arc<Party>,
    public_parameter: Digest,
    keys: &[u32],
    concurrency: usize,
) -> Result<(Vec<Digest>, Vec<ChainRow>, Vec<Digest>, u64, [u64; 2]), String> {
    let tree = "tree";
    let chains: Arc<Vec<(u32, usize)>> =
        Arc::new(keys.iter().flat_map(|&e| (0..V).map(move |chain| (e, chain))).collect());
    let committed: Arc<Vec<u32>> = Arc::new(keys.to_vec());
    let (sent, start) = (party.network.sent.load(Ordering::Relaxed), Instant::now());
    let batch_size = party.batch_size;
    let chain_batches = chains.len().div_ceil(batch_size);
    // The channels open in batch order before any batch runs, so all operators give each batch the
    // same tag. The commitment batches follow the chain batches.
    let channels: Vec<Channel> = (0..chain_batches + committed.len().div_ceil(batch_size))
        .map(|_| party.network.channel())
        .collect();
    let progress = party.network.progress.clone();
    progress
        .batches_total
        .fetch_add(channels.len() as u64, Ordering::Relaxed);
    let (bytes, padding) = chain_batch_estimate(party);
    info!(
        "{tree}: {chain_batches} batches of {batch_size} chains and {} batches of {batch_size} keys, {concurrency} in flight, about {bytes} bytes of tuples and check vectors for each chain batch and {} bytes in flight, check padding {padding:.3}",
        channels.len() - chain_batches,
        concurrency * bytes
    );
    let mut batches: Vec<_> = stream::iter(channels.into_iter().enumerate())
        .map(|(b, mut channel)| {
            let (party, chains, committed) = (party.clone(), chains.clone(), committed.clone());
            let progress = progress.clone();
            let done = move |rounds: u64| {
                progress.batches_done.fetch_add(1, Ordering::Relaxed);
                progress.rounds.fetch_max(rounds, Ordering::Relaxed);
            };
            tokio::spawn(async move {
                if let Some(k) = b.checked_sub(chain_batches) {
                    let keys = &committed[k * batch_size..committed.len().min((k + 1) * batch_size)];
                    let (commitments, ands) = commitment_batch(&party, &mut channel, &public_parameter, keys).await?;
                    done(channel.rounds);
                    return Ok((b, commitments, vec![], ands, channel.rounds));
                }
                let chains = &chains[b * batch_size..chains.len().min((b + 1) * batch_size)];
                let addresses = |position| -> Vec<PrfInput> {
                    chains
                        .iter()
                        .map(|&(e, chain)| prf_address(e, chain, position))
                        .collect()
                };
                let public = |step, instance: usize| {
                    let &(e, chain) = chains.get(instance)?;
                    Some(hash_public(&public_parameter, e, chain, step))
                };
                let (cpk, ands) = masked_batch(&party, &mut channel, addresses, public).await?;
                done(channel.rounds);
                Ok::<_, String>((b, vec![], cpk, ands, channel.rounds))
            })
        })
        .buffer_unordered(concurrency)
        .map(Result::unwrap)
        .try_collect()
        .await?;
    batches.sort_by_key(|batch| batch.0);
    let ands = batches.iter().map(|batch| batch.3).sum();
    let commitment_batches = batches.split_off(chain_batches);
    let rounds = [&batches, &commitment_batches].map(|batches| batches.iter().map(|batch| batch.4).max().unwrap_or(0));
    let elapsed = start.elapsed();
    info!(
        "{tree}: {} keys in {elapsed:.1?} at {:.1} batches per second, {} batches of {batch_size} chains in {} rounds, {} batches of {batch_size} keys in {} rounds, {ands} ANDs, {} bytes sent, {} bytes of peak RSS",
        keys.len(),
        (batches.len() + commitment_batches.len()) as f64 / elapsed.as_secs_f64(),
        batches.len(),
        rounds[0],
        commitment_batches.len(),
        rounds[1],
        party.network.sent.load(Ordering::Relaxed) - sent,
        peak_rss()
    );
    let cpk: Vec<ChainRow> = batches.into_iter().flat_map(|batch| batch.2).collect();
    let commitments: Vec<Digest> = commitment_batches.into_iter().flat_map(|batch| batch.1).collect();
    let leaves = cpk
        .chunks(V)
        .zip(keys)
        .map(|(cpk, &e)| wots::wots_pk(&public_parameter, e, &from_fn(|chain| cpk[chain][2])))
        .collect();
    Ok((leaves, cpk, commitments, ands, rounds))
}

/// Runs `ceremony` and then the vote on its public result, so that all operators commit its output or all abort.
///
/// - `ceremony` gives its output and its vote, the hash of its public result.
/// - Each operator broadcasts its vote. The vote is empty if its ceremony fails or does not end in `time_limit`.
/// - An empty vote of another operator stops the ceremony of this operator, as the abort message of GS20 (ePrint
///   2020/134), Protocol 6. An operator that left the ceremony cannot make the others wait for it.
/// - The operator commits only if its ceremony gives an output and the vote of each operator equals its own vote. This
///   is the broadcast at the end of a protocol with abort of Goldwasser and Lindell (ePrint 2002/040), Section 1.5,
///   with the hash of the public result in the place of one bit.
/// - The vote assumes a broadcast channel, on which all operators receive the same vote of an operator. The proof of
///   concept sends the vote on the channels between the operators.
/// - `doc/dkg.md`, Section 3.1, names each adaptation of the two sources.
async fn unanimous<T>(
    network: &Arc<Network>,
    time_limit: Duration,
    ceremony: impl AsyncFnOnce() -> Result<(T, Key), String>,
) -> Result<T, String> {
    // The vote channel opens before the channels of the ceremony, so all operators give it the same tag.
    let mut channel = network.channel();
    let mut waiting: Vec<bool> = (0..network.n).map(|j| j != network.id).collect();
    let mut votes = vec![vec![]; network.n];
    let outcome = {
        let (mut ceremony, mut expiry) = (pin!(ceremony()), pin!(sleep(time_limit)));
        loop {
            tokio::select! {
                outcome = &mut ceremony => break outcome,
                () = &mut expiry => break Err(format!("the ceremony takes more than {time_limit:?}")),
                (j, vote) = channel.receive(&waiting), if waiting.contains(&true) => {
                    (waiting[j], votes[j]) = (false, vote.unwrap_or_default());
                    if votes[j].is_empty() {
                        break Err(format!("operator {j} aborts"));
                    }
                }
            }
        }
    };
    let vote = outcome.as_ref().map_or(vec![], |(_, vote)| pack(vote));
    channel.send(vec![vote.clone(); network.n]);
    let (output, _) = outcome?;
    while waiting.contains(&true) {
        let (j, received) = channel.receive(&waiting).await;
        (waiting[j], votes[j]) = (false, received.unwrap_or_default());
        if votes[j].is_empty() {
            return Err(format!("operator {j} aborts"));
        }
    }
    match (0..network.n).find(|&j| j != network.id && votes[j] != vote) {
        Some(j) => Err(format!("operator {j} has another result")),
        None => Ok(output),
    }
}

/// `seed_gen` in three rounds. Each operator commits to and reveals `[contribution to P || parts of the signing terms
/// shared with j || parts of the MPC terms shared with j || pair part for j]` for each `j`. Then it echoes `[H(all P
/// contributions) || hash of the keys shared with j]`, and it aborts on a mismatch.
///
/// - At `n = 2t - 1` there are no MPC parts, and the MPC keys are the signing seeds, as upstream.
/// - It also returns the VRF seed, `H(VRF_SEED || contributions)`, which every operator knows.
pub async fn seed_gen(
    group: &MpcGroup,
    network: &Arc<Network>,
    rng: &mut impl CryptoRng,
) -> Result<(Operator, Zeroizing<Vec<Key>>, Zeroizing<Key>), String> {
    let id = network.id;
    // The contributions are the preimage of the VRF seed, and the reveals carry parts of the keys of the others.
    let contribution: Zeroizing<Key> = Zeroizing::new(rng.random());
    let parts = setup::Parts::random(group, rng);
    let outgoing = (0..group.n)
        .map(|j| [&contribution[..], &Zeroizing::new(parts.reveal(group, id, j))].concat())
        .collect();
    let mut channel = network.channel();
    // The reveals of the others hold their parts of this operator's keys.
    let received = Zeroizing::new(setup::commit_reveal(&mut channel, id, outgoing).await?);
    let mut contributions = Zeroizing::new(Vec::with_capacity(32 * group.n));
    for j in 0..group.n {
        contributions.extend_from_slice(match j == id {
            true => &contribution[..],
            false => &received[j][..32],
        });
    }
    let contributions_hash = setup::derive(KeyKind::Parameter, &[&contributions]);
    let revealed: Vec<&[u8]> = received.iter().map(|bytes| &bytes[32.min(bytes.len())..]).collect();
    let mut keys = parts.keys(group, id, &revealed);
    let seed_digest = |j: usize| setup::shared_keys_hash(group, id, j, &keys);
    let echo = |j: usize| [&contributions_hash[..], &seed_digest(j)].concat();
    let echoes = channel.exchange_bytes((0..group.n).map(echo).collect()).await?;
    let others = || (0..group.n).filter(|&j| j != id);
    if let Some(j) = others().find(|&j| !echoes[j].starts_with(&contributions_hash)) {
        return Err(format!("operator {j} received other contributions"));
    }
    if let Some(j) = others().find(|&j| echoes[j][32..] != seed_digest(j)) {
        return Err(format!("operator {j} holds other seeds"));
    }
    let vrf_seed = Zeroizing::new(tagged_hash(VRF_SEED, &[&contributions]));
    let operator = Operator {
        id,
        public_parameter: contributions_hash[..N].try_into().unwrap(),
        sk: std::mem::take(&mut keys.sk),
        k_ij: std::mem::take(&mut keys.pairs),
    };
    Ok((operator, Zeroizing::new(std::mem::take(&mut keys.mpc)), vrf_seed))
}

/// The vote of the seed generation, on `P`, and on `n` and `t` if the group is not `t`-of-`(2t - 1)`.
fn seed_vote(group: &Group, public_parameter: &Digest) -> Key {
    match group.native() {
        true => tagged_hash(VOTE, &[&[0], public_parameter]),
        false => tagged_hash(VOTE, &[&[0], public_parameter, &[group.n as u8, group.t as u8]]),
    }
}

/// The little-endian lanes of a value, the last one zero past `N` bytes.
fn digest_lanes(digest: &Digest) -> [u64; DIGEST_LANES] {
    let mut bytes = [0; 8 * DIGEST_LANES];
    bytes[..N].copy_from_slice(digest);
    from_fn(|l| u64::from_le_bytes(bytes[8 * l..8 * l + 8].try_into().unwrap()))
}

/// The value of its little-endian lanes, truncated to `N` bytes.
fn lanes_digest(lanes: &[u64; DIGEST_LANES]) -> Digest {
    let bytes: Vec<u8> = lanes.iter().flat_map(|lane| lane.to_le_bytes()).collect();
    bytes[..N].try_into().unwrap()
}

/// The MPC sharing of the PRF inputs of a batch: for each position, the value of each held MPC term at each instance.
type Inputs = Vec<Vec<Vec<Digest>>>;

/// The conversion of `F(x)` from the signing sharing into the MPC sharing, at each address `x` of each position, as
/// `doc/dkg.md`, Section 4.3, gives it.
///
/// - Each holder of a signing term `S` computes `f_S(x) = H18(PRF || k_S || x)` in the clear.
/// - At `n = 2t - 1` the term `S` is an MPC term and takes `f_S(x)`, as upstream. Nothing moves.
/// - Else each MPC term `T` in `S` other than `T*_S` takes a fresh mask `r_T` of its own key, and `T*_S` takes the
///   correction `c_S = f_S(x) + sum r_T`. The holders of `S` hold every such `T`, so they know all masks.
/// - The sender `d_S` sends `c_S` to the receivers `S \ T*_S` in one round for the whole batch, and each holder of
///   `T*_S` appends its copy of `c_S` to the view of `T*_S`. So the view comparison of the check aborts before
///   anything opens if two honest copies differ.
/// - A mask stream has its own tag and a label with the channel of the batch, `S` and the position, and its words at
///   the instance. So each mask is fresh for each `(S, x, session)`, and two signing terms with a common masked term do
///   not share a mask. The pitfall of Section 2.4 of the note is that a shared mask gives the receiver a sum of PRF
///   terms.
/// - A receiver aborts on a frame of the wrong length.
async fn convert(
    party: &Party,
    channel: &mut Channel,
    positions: &[Vec<PrfInput>],
    tuples: &mut Tuples,
) -> Result<Inputs, String> {
    let (group, id) = (&party.group, party.id);
    // `f[ls][p][instance]`, the PRF value of held signing term `ls`.
    let f: Vec<Vec<Vec<Digest>>> = party
        .prf_seeds
        .iter()
        .map(|seed| {
            let values = |xs: &Vec<PrfInput>| xs.iter().map(|x| truncated_hash(PRF, &[seed, x])).collect();
            positions.iter().map(values).collect()
        })
        .collect();
    if group.coincides() {
        return Ok((0..positions.len())
            .map(|p| f.iter().map(|f| f[p].clone()).collect())
            .collect());
    }
    let conversion = &group.conversion;
    let digests = |words: &[u64]| -> Vec<Digest> {
        let values = words.as_chunks::<DIGEST_LANES>().0.iter();
        values.map(lanes_digest).collect()
    };
    // The mask of held MPC term `k` for signing term `s` at each position.
    let masks: Vec<Vec<Option<Vec<Vec<Digest>>>>> = (0..party.held.len())
        .map(|k| {
            let masks = |s: usize| {
                let draw = |p: usize| {
                    let words =
                        party.conversion_mask(&party.seeds[k], channel, s, p, DIGEST_LANES * positions[p].len());
                    digests(&words)
                };
                (0..positions.len()).map(draw).collect()
            };
            let masked = |s: usize| conversion[s].masked.contains(&party.held[k]);
            (0..conversion.len()).map(|s| masked(s).then(|| masks(s))).collect()
        })
        .collect();
    // `c[s][p][instance]` of each held signing term `s`.
    let mut own: Vec<Option<Vec<Vec<Digest>>>> = vec![None; conversion.len()];
    for (ls, &s) in party.sign_held.iter().enumerate() {
        let corrections = (0..positions.len()).map(|p| {
            let held_masks = conversion[s].masked.iter().map(|&term| {
                let k = party.local(term).expect("a holder of S holds each MPC term in S");
                &masks[k][s].as_ref().unwrap()[p]
            });
            held_masks.fold(f[ls][p].clone(), |c, mask| {
                c.iter().zip(mask).map(|(&c, &r)| wots::xor(c, r)).collect()
            })
        });
        own[s] = Some(corrections.collect());
    }
    let words = |s: usize, to: usize| -> Vec<u64> {
        let c = own[s].as_ref().unwrap();
        let values = c
            .iter()
            .enumerate()
            .flat_map(|(p, c)| c.iter().enumerate().map(move |(i, &c)| (p, i, c)));
        #[cfg(test)]
        let values = values.map(|(p, i, c)| (p, i, (party.corrections)(id, s, to, p, i, c)));
        #[cfg(not(test))]
        let _ = to;
        values.flat_map(|(_, _, c)| digest_lanes(&c)).collect()
    };
    // The signing terms whose corrections go from `i` to `j`, in term order.
    let sent = |i: usize, j: usize| -> Vec<usize> {
        let goes = |s: &usize| conversion[*s].sender == i && conversion[*s].receivers.contains(&j);
        (0..conversion.len()).filter(goes).collect()
    };
    let outgoing: Vec<Vec<u64>> = (0..group.n)
        .map(|j| match j == id {
            true => vec![],
            false => sent(id, j).into_iter().flat_map(|s| words(s, j)).collect(),
        })
        .collect();
    #[cfg(test)]
    let outgoing = (party.tamper)(channel, outgoing);
    let received = channel.exchange(outgoing).await?;
    let correction_words: usize = positions.iter().map(|xs| DIGEST_LANES * xs.len()).sum();
    let mut copies: Vec<Option<Vec<u64>>> = (0..conversion.len())
        .map(|s| own[s].is_some().then(|| words(s, id)))
        .collect();
    for (j, frame) in received.into_iter().enumerate().filter(|&(j, _)| j != id) {
        let terms = sent(j, id);
        if frame.len() != terms.len() * correction_words {
            return Err(format!("operator {j} sends corrections of the wrong length"));
        }
        for (s, words) in terms.into_iter().zip(frame.chunks(correction_words)) {
            copies[s] = Some(words.to_vec());
        }
    }
    // Each held MPC term `T` takes the copies of `c_S` with `T*_S = T`, which join its view, and its masks. The view
    // weights cover the most corrections of any term, which all operators know.
    let corrections = |term: usize| conversion.iter().filter(|conversion| conversion.star == term).count();
    let most = (0..group.terms.len()).map(corrections).max().unwrap_or(0);
    tuples.input_words += most * correction_words;
    let mut inputs: Inputs = positions
        .iter()
        .map(|xs| vec![vec![[0; N]; xs.len()]; party.held.len()])
        .collect();
    for (k, &term) in party.held.iter().enumerate() {
        for s in (0..conversion.len()).filter(|&s| conversion[s].star == term) {
            let copy = copies[s].as_ref().expect("a holder of T*_S holds S or receives c_S");
            tuples.inputs[k].extend_from_slice(copy);
            let mut values = digests(copy).into_iter();
            for (p, xs) in positions.iter().enumerate() {
                for value in inputs[p][k].iter_mut().take(xs.len()) {
                    *value = wots::xor(*value, values.next().unwrap());
                }
            }
        }
        for mask in masks[k].iter().flatten() {
            for (p, mask) in mask.iter().enumerate() {
                for (value, &r) in inputs[p][k].iter_mut().zip(mask) {
                    *value = wots::xor(*value, r);
                }
            }
        }
    }
    Ok(inputs)
}

/// Adds the values `values[k][instance]` of the held MPC terms into the `DIGEST_LANES` lanes from `first` of their
/// parts. The public part does not change.
fn add_inputs<const W: usize>(values: &[Vec<Digest>], blocks: &mut Replicated<W>, first: usize) {
    let instances = values.first().map_or(0, Vec::len);
    for (b, block) in blocks.blocks_mut().enumerate() {
        for slot in (0..LANES).take_while(|slot| b * LANES + slot < instances) {
            for (values, words) in values.iter().zip(&mut block[1..]) {
                let lanes = digest_lanes(&values[b * LANES + slot]);
                for (l, lane) in lanes.into_iter().enumerate() {
                    words[first + l].0[slot] ^= lane;
                }
            }
        }
    }
}

/// The descriptor of a ceremony of the tree with the leaves `ranges`. It has each setting that changes the messages of
/// the ceremony, as 64-bit words.
///
/// - The key of a prefix of `2^k` leaves has the words `[0, 2^k, reshare, batch_size]`: the first word was the tree
///   number of the two layers, and it is 0, so this descriptor keeps its bytes.
/// - Any other key has `[1, r, first_1, last_1, ..., first_r, last_r, reshare, batch_size]` for its `r` canonical
///   ranges. Its first word is 1, so it is never the descriptor of a prefix, and the count `r` fixes where each word
///   is, so operators with other ranges abort in the session round.
/// - A group other than `t`-of-`(2t - 1)` also has `n` and `t` at the end, so operators with other shapes abort in the
///   session round. The descriptor of upstream keeps its bytes.
fn descriptor(ranges: &Ranges, settings: &Settings, group: &Group) -> Vec<u8> {
    let (reshare, batch_size) = (settings.reshare as u64, settings.batch_size as u64);
    let shape = match group.native() {
        true => vec![],
        false => vec![group.n as u64, group.t as u64],
    };
    let leaves = match ranges.power_of_two_prefix() {
        Some(count) => vec![0, count.into()],
        None => {
            let pairs = ranges
                .as_slice()
                .iter()
                .flat_map(|&(first, last)| [first.into(), last.into()]);
            [vec![1, ranges.as_slice().len() as u64], pairs.collect()].concat()
        }
    };
    [leaves, vec![reshare, batch_size], shape]
        .concat()
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect()
}

/// The session id of the messages of the session round, the hash of the descriptor and the fresh values of all
/// operators. It fails if a message does not have the descriptor and one value.
fn session(descriptor: &[u8], messages: &[Vec<u8>]) -> Result<Key, String> {
    let other = |message: &Vec<u8>| message.len() != descriptor.len() + 32 || !message.starts_with(descriptor);
    if let Some(j) = messages.iter().position(other) {
        return Err(format!("operator {j} runs another ceremony"));
    }
    let values = messages.iter().map(|message| &message[descriptor.len()..]);
    let parts: Vec<&[u8]> = iter::once(descriptor).chain(values).collect();
    Ok(tagged_hash(SESSION, &parts))
}

/// Runs the session round of a ceremony of the tree with the leaves `ranges`, and returns the `Party` of the session.
async fn party(
    ranges: &Ranges,
    group: MpcGroup,
    operator: &Operator,
    mpc_keys: &[Key],
    network: &Arc<Network>,
    settings: &Settings,
) -> Result<Arc<Party>, String> {
    let descriptor = descriptor(ranges, settings, &group.sign);
    let message = [&descriptor[..], &rand::random::<Key>()].concat();
    let outgoing = vec![message.clone(); network.n];
    let mut messages = network.channel().exchange_bytes(outgoing).await?;
    messages[network.id] = message;
    let session = session(&descriptor, &messages)?;
    Ok(Arc::new(Party::new(
        group,
        operator,
        mpc_keys,
        network.clone(),
        settings.reshare,
        settings.batch_size,
        session,
    )))
}

/// The vote of the tree, the hash of the rows of `cpk`, the commitments and the root. The seed vote has `P`. The Merkle
/// levels follow from the rows and `P`, so the vote does not have them.
///
/// The kind byte is 3. The two layers had the kinds 1 and 2, and the Lean proofs in `formal/` give their vectors. A key
/// with a VRF tree also votes on its root, with the kind byte 4.
fn tree_vote(cpk: &[ChainRow], commitments: &[Digest], root: &Digest, vrf_root: Option<&lean_vrf::VrfValue>) -> Key {
    let (rows, commitments) = (cpk.as_flattened().as_flattened(), commitments.as_flattened());
    match vrf_root {
        None => tagged_hash(VOTE, &[&[3], rows, commitments, root]),
        Some(vrf_root) => tagged_hash(VOTE, &[&[4], rows, commitments, root, vrf_root]),
    }
}

/// Generates the key, its seeds and its tree with the keys of the leaves `ranges`, and returns the public key `root ||
/// P`. The ceremony builds the keys of all ranges in the same batches; the tree has a surrogate in place of each
/// subtree with none of them.
///
/// - The group is `t`-of-`n` for the `n` operators of the network and the threshold of `settings`, by default
///   `(n + 1) / 2` for odd `n`.
/// - The seed generation runs once. If the tree ceremony fails, a retry keeps the seeds, the MPC keys and `P`.
/// - Nothing signs during the ceremony, so a failed or repeated ceremony needs no lock: only the tree of a unanimous
///   vote reaches the disk, with the public key.
/// - After the vote it erases the MPC keys of a group whose MPC has its own sharing, so a later coalition finds only
///   the signing seeds and the pair keys (`doc/dkg.md`, Section 4.2). If that erasure fails, it returns an error that
///   starts with [`ERASURE`], with the key on disk.
/// - `dir` is the staging directory of the ceremony: it holds the key share and the VRF seed unencrypted, and the MPC
///   keys until the vote. Keep it on storage in RAM (tmpfs) or under encryption, apart from the output and its backups
///   ([`check_staging`]), and wipe it with [`store::cleanup_staging`] once the keystore is written or the ceremony is
///   abandoned.
pub async fn keygen(
    dir: &Path,
    network: &Arc<Network>,
    ranges: &Ranges,
    vrf_slots: u32,
    settings: &Settings,
    rng: &mut (impl CryptoRng + Send),
) -> Result<Vec<u8>, String> {
    let (group, operator, mpc_keys, vrf_seed) = match Operator::exists(dir) {
        true => {
            let (sign, operator) = Operator::load(dir);
            if settings.threshold.is_some_and(|t| t != sign.t) || sign.n != network.n {
                return Err(format!("the key share is {}-of-{}", sign.t, sign.n));
            }
            let group = MpcGroup::new(sign);
            let mpc_keys = match group.coincides() {
                true => Zeroizing::new(operator.sk.clone()),
                false => store::read_mpc_keys(dir).ok_or("the MPC keys of the seed generation are erased")?,
            };
            (group, operator, mpc_keys, store::read_vrf_seed(dir))
        }
        false => {
            let t = settings
                .threshold
                .map_or_else(|| Group::default_threshold(network.n), Ok)?;
            let sign = Group::shape(network.n, t)?;
            let group = MpcGroup::new(sign.clone());
            let seed_gen = async || {
                let (operator, mpc_keys, vrf_seed) = seed_gen(&group, network, rng).await?;
                let vote = seed_vote(&sign, &operator.public_parameter);
                Ok(((operator, mpc_keys, vrf_seed), vote))
            };
            let (operator, mpc_keys, vrf_seed) = unanimous(network, settings.time_limit, seed_gen).await?;
            store::write_vrf_seed(dir, &vrf_seed);
            if !group.coincides() {
                store::write_mpc_keys(dir, &mpc_keys);
            }
            operator.write(dir, &sign);
            (group, operator, mpc_keys, vrf_seed)
        }
    };
    // The VRF tree over slots `0..vrf_slots`, in the clear: every operator builds the same one.
    let vrf_root = (vrf_slots > 0).then(|| {
        // Upstream takes the seed by value and keeps it in the key, which does not zero it on drop.
        let key = lean_vrf::VrfKey::pruned(*vrf_seed, 0..=vrf_slots - 1).expect("a nonempty slot range");
        key.root()
    });
    let public_parameter = operator.public_parameter;
    let tree = async || {
        let party = party(ranges, group, &operator, &mpc_keys, network, settings).await?;
        let keys: Vec<u32> = ranges.leaves().collect();
        let (leaves, cpk, commitments, ..) = ceremony(&party, public_parameter, &keys, settings.concurrency).await?;
        let levels = wots::Levels::new(&public_parameter, ranges, leaves);
        let root = levels.root();
        let vote = tree_vote(&cpk, &commitments, &root, vrf_root.as_ref());
        let pk = wots::public_key(&root, &public_parameter).to_vec();
        Ok(((store::Tree::bytes(&levels.nodes, &cpk, &commitments), pk), vote))
    };
    let (tree, pk) = unanimous(network, settings.time_limit, tree).await?;
    store::write_tree(dir, ranges, &tree);
    if let Some(vrf_root) = vrf_root {
        store::write_vrf_root(dir, vrf_slots, &vrf_root);
    }
    store::write_pk(dir, &pk);
    store::erase_mpc_keys(dir).map_err(|error| format!("{ERASURE}: {error}"))?;
    Ok([pk, vrf_root.map_or(vec![], |r| r.to_vec())].concat())
}

/// The start of the error of [`keygen`] when the key is complete and on disk, but the erasure of its MPC keys failed.
/// The caller decides: export the key and destroy the staging storage, or wipe it and abandon the key.
pub const ERASURE: &str = "the key is complete, but erasing its MPC keys failed";

/// The canonical form of `path`: its nearest ancestor that exists, canonical, with the rest of `path` after it.
fn resolve(path: &Path) -> Result<PathBuf, String> {
    let absolute = std::path::absolute(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let mut rest = Vec::new();
    let mut existing = absolute.as_path();
    loop {
        match existing.canonicalize() {
            Ok(canonical) => return Ok(rest.iter().rev().fold(canonical, |path, name| path.join(name))),
            Err(_) => {
                rest.push(
                    existing
                        .file_name()
                        .ok_or_else(|| format!("{} does not resolve", path.display()))?,
                );
                existing = existing
                    .parent()
                    .ok_or_else(|| format!("{} does not resolve", path.display()))?;
            }
        }
    }
}

/// Fails unless the staging directory of a ceremony and the output directory are apart: neither is the other or
/// inside it. The staging directory holds the unencrypted key share, the VRF seed and the MPC keys while the ceremony
/// runs and until [`store::cleanup_staging`]; the output directory holds what the operator keeps and backs up.
pub fn check_staging(staging: &Path, output: &Path) -> Result<(), String> {
    let (inner, outer) = (resolve(staging)?, resolve(output)?);
    if inner == outer {
        return Err(format!(
            "the staging directory {} is the output directory",
            staging.display()
        ));
    }
    if inner.starts_with(&outer) {
        return Err(format!(
            "the staging directory {} is inside the output directory {}",
            staging.display(),
            output.display()
        ));
    }
    if outer.starts_with(&inner) {
        return Err(format!(
            "the output {} is inside the staging directory {}",
            output.display(),
            staging.display()
        ));
    }
    Ok(())
}

#[cfg(test)]
pub mod tests {
    use std::future;

    use primitives::hash::Hasher;
    use rand::SeedableRng;
    use rand::rngs::StdRng;
    use tokio::time::sleep;

    use crate::dealer;
    use crate::dkg::circuit::{Keccak, evaluate};
    use crate::dkg::mpc::setup::commitment;
    use crate::dkg::mpc::tests::{group_operators, local_keys, local_operators, local_parties};
    use crate::dkg::mpc::xor_into;
    use crate::dkg::*;
    use crate::node::net::pack;
    use crate::node::store::tests::{temp_dir, temp_dirs};
    use crate::prawns;
    use crate::prawns::tests::{local_group, local_networks};
    use crate::wots::xor;

    const TIME_LIMIT: Duration = Duration::from_secs(600);

    /// The settings of an operator in peer mode with this batch size.
    pub fn settings(batch_size: usize) -> Settings {
        Settings {
            threshold: None,
            reshare: Reshare::Peer,
            batch_size,
            concurrency: 4,
            time_limit: TIME_LIMIT,
        }
    }

    /// The commitment and the reveal of operator 2 to operator `j`, from `j` and the reveal of an
    /// honest operator.
    type Commit = fn(usize, Vec<u8>) -> (Key, Vec<u8>);

    /// The echo of operator 2, from the hash of all `P` contributions in `seed_gen`.
    type Echo = fn(Key) -> Vec<u8>;

    /// Operator 2 runs the rounds of the seed generation by hand. All its parts are 7.
    async fn corrupt_seed_gen(network: &Arc<Network>, t: usize, commit: Commit, echo: Echo) {
        let group = Group::new(t);
        let n = group.n;
        let shared = |j: usize| {
            let terms = 0..group.terms.len();
            terms.filter(|&k| group.holds(2, k) && group.holds(j, k)).count()
        };
        let (commitments, reveals): (Vec<Key>, Vec<Vec<u8>>) =
            (0..n).map(|j| commit(j, vec![7; 32 + 32 * (shared(j) + 1)])).unzip();
        let mut channel = network.channel();
        let commitments = commitments.iter().map(|c| c.to_vec()).collect();
        channel.exchange_bytes(commitments).await.unwrap();
        let revealed = channel.exchange_bytes(reveals).await.unwrap();
        let contributions: Vec<u8> = (0..n)
            .flat_map(|j| match j {
                2 => vec![7; 32],
                _ => revealed[j][..32].to_vec(),
            })
            .collect();
        let echo = echo(setup::derive(KeyKind::Parameter, &[&contributions]));
        channel.exchange_bytes(vec![echo; n]).await.ok();
    }

    #[test]
    fn seed_gen_gives_each_key_to_its_holders_in_a_file_that_loads_back() {
        let group = Group::new(2);
        let operators = local_networks(2, async |network, _| {
            seed_gen(&MpcGroup::new(Group::new(2)), &network, &mut StdRng::from_os_rng())
                .await
                .unwrap()
        });
        assert!(
            operators
                .iter()
                .all(|(operator, mpc_keys, vrf_seed)| *vrf_seed == operators[0].2 && mpc_keys[..] == operator.sk[..]),
            "one VRF seed for all, and the seeds are the MPC keys"
        );
        let operators: Vec<Operator> = operators.into_iter().map(|(operator, ..)| operator).collect();
        let seed = |i: usize, term: usize| {
            let local = group.held(i).iter().position(|&k| k == term).unwrap();
            operators[i].sk[local]
        };
        for term in 0..group.terms.len() {
            let holders: Vec<usize> = (0..group.n).filter(|&i| group.holds(i, term)).collect();
            assert!(holders.iter().all(|&i| seed(i, term) == seed(holders[0], term)));
        }
        for (i, j) in [(0, 1), (0, 2), (1, 2)] {
            assert_eq!(operators[i].k_ij[j], operators[j].k_ij[i]);
        }
        let public_parameter = operators[0].public_parameter;
        assert!(operators.iter().all(|o| o.public_parameter == public_parameter));
        let dir = temp_dir();
        for operator in &operators {
            operator.write(&dir, &group);
            let (loaded_group, loaded) = Operator::load(&dir);
            let fields = |o: &Operator| (o.id, o.public_parameter, o.sk.clone(), o.k_ij.clone());
            assert_eq!((loaded_group.t, fields(&loaded)), (2, fields(operator)));
        }
    }

    #[test]
    fn a_wrong_reveal_a_copied_commitment_or_a_wrong_echo_aborts_seed_gen() {
        let honest: Commit = |j, message| (commitment(2, j, &message), message);
        let no_echo: Echo = |_| vec![];
        // The third fault commits to a short message, so only the length check stops it. The fourth
        // fault copies a commitment, which names the receiver as its sender.
        let reveal_faults: [Commit; 4] = [
            |j, message| {
                let mut reveal = message.clone();
                reveal[0] ^= 1;
                (commitment(2, j, &message), reveal)
            },
            |j, message| (commitment(2, j, &message), message[..32].to_vec()),
            |j, message| (commitment(2, j, &message[..8]), message[..8].to_vec()),
            |j, message| (commitment(j, 2, &message), message),
        ];
        let aborts = |error: &str| vec![Some(error.to_string()), Some(error.to_string()), None];
        let wrong_reveal = aborts("operator 2 reveals a value that differs from its commitment");
        let echo_faults: [(Echo, &str); 2] = [
            (|_| vec![0; 64], "operator 2 received other contributions"),
            (|p| [&p[..], &[0; 32]].concat(), "operator 2 holds other seeds"),
        ];
        // At t = 3, operator 2 gives each receiver other term parts with a matching commitment.
        // So the holders of a term with operator 2 derive different seeds, and only the echo
        // between two honest operators stops them.
        let split: Commit = |j, message| {
            let reveal = [&message[..32], &vec![j as u8; message.len() - 32]].concat();
            (commitment(2, j, &reveal), reveal)
        };
        let other_seeds = |j: usize| Some(format!("operator {j} holds other seeds"));
        let split_outcomes = vec![other_seeds(1), other_seeds(0), None, other_seeds(0), other_seeds(0)];
        let faults = reveal_faults
            .map(|commit| (2, commit, no_echo, wrong_reveal.clone()))
            .into_iter()
            .chain(echo_faults.map(|(echo, error)| (2, honest, echo, aborts(error))))
            .chain([(3, split, echo_faults[1].0, split_outcomes)]);
        for (t, commit, echo, expected) in faults {
            let outcomes = local_networks(t, async |network, _| match network.id {
                2 => {
                    corrupt_seed_gen(&network, t, commit, echo).await;
                    None
                }
                _ => seed_gen(&MpcGroup::new(Group::new(t)), &network, &mut StdRng::from_os_rng())
                    .await
                    .err(),
            });
            assert_eq!(outcomes, expected, "t = {t}");
        }
    }

    /// Runs a ceremony of the keys 5 and 9000 with `P = [9; 16]` at the reshare mode and the batch
    /// size. Operator `i` has the concurrency `2 << i`, and different concurrencies must not deadlock.
    ///
    /// It asserts that every operator opens the values of the trusted dealer, and it returns the
    /// ANDs and rounds of each operator.
    fn local_ceremony(t: usize, reshare: Reshare, batch_size: usize) -> Vec<(u64, [u64; 2])> {
        group_ceremony(&Group::new(t), reshare, batch_size)
    }

    /// [`local_ceremony`] for any signing group.
    fn group_ceremony(group: &Group, reshare: Reshare, batch_size: usize) -> Vec<(u64, [u64; 2])> {
        let (public_parameter, keys) = ([9; N], [5, 9_000]);
        let outcomes = group_operators(group, reshare, batch_size, async |party, all_seeds| {
            let party = Arc::new(party);
            let concurrency = 2 << party.id;
            let outcome = ceremony(&party, public_parameter, &keys, concurrency).await;
            (outcome.unwrap(), all_seeds)
        });
        outcomes
            .into_iter()
            .map(|((leaves, cpk, commitments, ands, rounds), all_seeds)| {
                let dealt = dealer::keygen_wots(&all_seeds, public_parameter, &keys);
                assert!((leaves, cpk, commitments) == dealt);
                (ands, rounds)
            })
            .collect()
    }

    #[test]
    fn a_ceremony_matches_the_trusted_dealer_at_each_batch_size_with_36992_ands_per_hash() {
        // The rounds of a chain batch and of a commitment batch. The commitment batch holds one
        // word of keys, and a full commitment batch of 128 keys takes 100 or 76 rounds.
        let expected_rounds = |reshare, batch_size| match (reshare, batch_size) {
            (Reshare::Collector, 128) => Some([198, 90]),
            (Reshare::Peer, 128) => Some([126, 66]),
            (Reshare::Collector, 4) => Some([188, 90]),
            (Reshare::Peer, 4) => Some([116, 66]),
            _ => None,
        };
        let modes = [Reshare::Collector, Reshare::Peer];
        for batch_size in [4, 64, 128, 256] {
            for (t, reshare) in [2, 3].into_iter().flat_map(|t| modes.map(|mode| (t, mode))) {
                let expected_rounds = expected_rounds(reshare, batch_size);
                // Each of the two keys hashes its chains 3 times. A word holds `LANES` instances,
                // so the commitments of the two keys take the hashes of one word.
                let hashes = 2 * V * 3 + LANES;
                for (ands, rounds) in local_ceremony(t, reshare, batch_size) {
                    assert_eq!(ands, hashes as u64 * 36_992);
                    if let Some(expected_rounds) = expected_rounds {
                        assert_eq!(rounds, expected_rounds, "{reshare:?} at {batch_size}");
                    }
                }
            }
        }
    }

    /// The chain steps of the circuit equal the chain steps of leanVM, `lean_xmss::internals::chain`, for chains, steps
    /// and leaf indices up to the top bits. The circuit hashes the threshold PRF values of the instances in MPC from the
    /// public lanes of `hash_public`, and the opened outputs must be the upstream steps. The cleartext input
    /// `P || ADRSc || value` of the lanes must give the same steps.
    #[test]
    fn the_chain_steps_of_the_circuit_match_the_upstream_chain_steps() {
        let public_parameter = [0xa5; N];
        let instances: Vec<(u32, usize, usize)> = [0, 9, 0x1_0005, (1 << 31) - 1, u32::MAX]
            .into_iter()
            .flat_map(|e| [0, 1, 57, 64, V - 1].map(|chain| (e, chain)))
            .flat_map(|(e, chain)| (0..3).map(move |step| (e, chain, step)))
            .collect();
        let xs: Vec<PrfInput> = instances
            .iter()
            .map(|&(e, chain, step)| prf_address(e, chain, step))
            .collect();
        let upstream = |all_seeds: &[Key]| -> Vec<Digest> {
            let value = |x| prawns::prf(all_seeds, x);
            instances
                .iter()
                .zip(&xs)
                .map(|(&(e, chain, step), &x)| wots::chain(&public_parameter, e, chain, step, 1, value(x)))
                .collect()
        };
        // The cleartext lanes.
        let all_seeds: Vec<Key> = (0..3u8).map(|k| [k; 32]).collect();
        for ((&(e, chain, step), &x), expected) in instances.iter().zip(&xs).zip(upstream(&all_seeds)) {
            let prefix = hash_public(&public_parameter, e, chain, step);
            let mut input: Vec<u8> = prefix.iter().flat_map(|lane| lane.to_le_bytes()).collect();
            input.truncate(PREFIX_LEN);
            input.extend_from_slice(&prawns::prf(&all_seeds, x));
            assert_eq!(input.len(), 62);
            assert_eq!(keccak(&input)[..N], expected, "e {e}, chain {chain}, step {step}");
        }
        for t in [2, 3] {
            let outcomes = local_parties(t, Reshare::Peer, async |party, all_seeds| {
                let words = instances.len().div_ceil(LANES);
                let (mut state, mut channel) = (Replicated::new(&party, words), party.network.channel());
                let mut tuples = Tuples::new(&party, 0);
                let inputs = convert(&party, &mut channel, std::slice::from_ref(&xs), &mut tuples)
                    .await
                    .unwrap();
                add_inputs(&inputs[0], &mut state, 0);
                let public = |k: usize| {
                    let &(e, chain, step) = instances.get(k)?;
                    Some(hash_public(&public_parameter, e, chain, step))
                };
                circuit::hash(&party, &mut channel, &mut state, public, &mut tuples)
                    .await
                    .unwrap();
                let opened = party.open(&mut channel, &state).await.unwrap();
                let steps: Vec<Digest> = opened
                    .iter()
                    .flat_map(|lanes| (0..LANES).map(move |slot| lanes_digest(&from_fn(|l| lanes[l].0[slot]))))
                    .take(instances.len())
                    .collect();
                (steps, upstream(&all_seeds))
            });
            for (steps, expected) in outcomes {
                assert_eq!(steps, expected, "t = {t}");
            }
        }
    }

    #[test]
    fn the_rerand_the_check_and_the_opening_of_a_chain_batch_send_the_same_bytes_in_both_modes() {
        // The bytes that each operator sends in the rerand of the six lanes of 128 chains, in the
        // check and in the opening.
        for (t, expected) in [(2, (6_144, 4_608, 6_176)), (3, (12_288, 9_408, 24_832))] {
            for reshare in [Reshare::Collector, Reshare::Peer] {
                let sent = local_parties(t, reshare, async |party, _| {
                    let (words, mut channel) = (BATCH_SIZE / LANES, party.network.channel());
                    let mut state = Replicated::new(&party, words);
                    let mut tuples = Tuples::new(&party, padded_words(BATCH_SIZE, 3, 6));
                    for _ in 0..3 {
                        let hash = circuit::hash(&party, &mut channel, &mut state, |_| None, &mut tuples);
                        hash.await.unwrap();
                    }
                    let sent = || party.network.sent.load(Ordering::Relaxed);
                    let start = sent();
                    let rows = Replicated::<6>::new(&party, words);
                    let reshared = party.rerand(&mut channel, &rows, &mut tuples).await.unwrap();
                    let rerandomized = sent();
                    check::mult_verification(&party, &mut channel, tuples).await.unwrap();
                    let checked = sent();
                    party.open(&mut channel, &reshared).await.unwrap();
                    (rerandomized - start, checked - rerandomized, sent() - checked)
                });
                assert_eq!(sent, vec![expected; 2 * t - 1], "t = {t}, {reshare:?}");
            }
        }
    }

    #[test]
    fn a_tampered_contribution_to_an_and_gate_or_to_the_rerand_in_batch_3_fails_the_check_at_every_operator() {
        // Batch `b` has the tag `1 + b`. Round 0 is the first AND layer, and round 144 is the rerand
        // after the 72 AND layers of 2 rounds. Operator 0 flips every message of the round and the copy
        // that it keeps, so the holders of each term agree and only the multiplication check catches it.
        // With the vote, its channel opens before the batches, so the tag `1 + 3` is batch 2. An operator can then
        // stop first because another operator votes for the abort.
        for (round, vote) in [(0, false), (144, false), (0, true)] {
            let outcomes = local_operators(2, Reshare::Collector, 4, async |mut party, _| {
                if party.id == 0 {
                    party.tamper = match round {
                        0 => flip_in_batch_3::<0>,
                        _ => flip_in_batch_3::<144>,
                    };
                }
                let party = Arc::new(party);
                let keys = async || {
                    let (leaves, ..) = ceremony(&party, [9; N], &[5, 9_000], 1).await?;
                    Ok((leaves, [7; 32]))
                };
                match vote {
                    true => unanimous(&party.network, TIME_LIMIT, keys).await.unwrap_err(),
                    false => keys().await.unwrap_err(),
                }
            });
            let failed = |error: &String| error == "the AND tuples fail the check" || (vote && aborts(error));
            assert!(outcomes.iter().all(failed), "round {round}, vote {vote}: {outcomes:?}");
        }
    }

    /// The error of an operator that stops because operator `j` votes for the abort.
    pub fn aborts(error: &str) -> bool {
        (0..3).any(|j| error == format!("operator {j} aborts"))
    }

    #[test]
    fn a_ceremony_with_another_batch_size_or_reshare_mode_at_one_operator_aborts_in_the_session_round() {
        // Operator 2 runs the first ceremony with another batch size and the second with another reshare mode. Each
        // fails before a `Party` exists, after the operators commit the seed generation, and a retry keeps the files.
        let dirs = temp_dirs(3);
        let tree = |other: fn() -> Settings| {
            let outcomes = local_networks(2, async |network, _| {
                let dir = &dirs[network.id];
                let settings = match network.id {
                    2 => other(),
                    _ => settings(BATCH_SIZE),
                };
                let outcome = keygen(
                    dir,
                    &network,
                    &Ranges::prefix(2).unwrap(),
                    0,
                    &settings,
                    &mut StdRng::from_os_rng(),
                )
                .await;
                (outcome.unwrap_err(), fs::read(dir.join("prawns/operator")).unwrap())
            });
            let other_ceremony = |error: &str| (0..3).any(|j| error == format!("operator {j} runs another ceremony"));
            assert!(outcomes.iter().all(|(error, _)| other_ceremony(error) || aborts(error)));
            let files: Vec<Vec<u8>> = outcomes.into_iter().map(|(_, file)| file).collect();
            assert!(
                dirs.iter()
                    .all(|dir| !store::tree_file(dir).exists() && !store::key_exists(dir))
            );
            files
        };
        let first = tree(|| settings(BATCH_SIZE / 2));
        let collector = || Settings {
            reshare: Reshare::Collector,
            ..settings(BATCH_SIZE)
        };
        assert_eq!(tree(collector), first);
    }

    /// The descriptor of a power-of-two prefix keeps the bytes of the earlier ceremonies, `[0, leaves, reshare,
    /// batch_size]`, and keys of other ranges have descriptors of their own.
    #[test]
    fn the_descriptor_of_a_prefix_keeps_its_bytes_and_other_ranges_have_their_own() {
        let (settings, group) = (settings(4), Group::new(2));
        let words = |words: &[u64]| words.iter().flat_map(|word| word.to_le_bytes()).collect::<Vec<u8>>();
        let reshare = settings.reshare as u64;
        let prefix = descriptor(&Ranges::prefix(16).unwrap(), &settings, &group);
        assert_eq!(prefix, words(&[0, 16, reshare, 4]));
        let cases = [
            vec![(0, 11)],
            vec![(0, 7), (16, 23)],
            vec![(0, 7), (17, 23)],
            vec![(1, 16)],
        ];
        let mut descriptors: Vec<Vec<u8>> = cases
            .into_iter()
            .map(|case| descriptor(&Ranges::new(case).unwrap(), &settings, &group))
            .collect();
        assert_eq!(descriptors[1], words(&[1, 2, 0, 7, 16, 23, reshare, 4]));
        descriptors.push(prefix);
        descriptors.sort();
        descriptors.dedup();
        assert_eq!(descriptors.len(), 5);
    }

    #[test]
    fn a_coalition_that_sends_another_value_to_each_honest_operator_splits_their_sessions_and_the_check_aborts() {
        let outcomes = local_keys(2, async |group, operator, network, _| {
            let settings = settings(4);
            let party = match network.id {
                // Operator 2 sends the value `[j; 32]` to operator `j`, and then plays with the session id of operator
                // 0.
                2 => {
                    let descriptor = descriptor(&Ranges::prefix(2).unwrap(), &settings, &Group::new(2));
                    let message = |j: usize| [&descriptor[..], &[j as u8; 32]].concat();
                    let mut channel = network.channel();
                    let mut messages = channel.exchange_bytes((0..3).map(message).collect()).await.unwrap();
                    messages[2] = message(0);
                    let session = session(&descriptor, &messages).unwrap();
                    Arc::new(Party::new(
                        group,
                        &operator,
                        &operator.sk,
                        network,
                        Reshare::Peer,
                        4,
                        session,
                    ))
                }
                _ => party(
                    &Ranges::prefix(2).unwrap(),
                    group,
                    &operator,
                    &operator.sk,
                    &network,
                    &settings,
                )
                .await
                .unwrap(),
            };
            let mut channel = party.network.channel();
            let (mut blocks, mut tuples) = (Replicated::new(&party, 1), Tuples::new(&party, 0));
            let circuit = Keccak { outputs: 25 };
            let evaluation = evaluate(&party, &circuit, &mut channel, &mut blocks, [true; 25], &mut tuples);
            evaluation.await.unwrap();
            let outcome = check::mult_verification(&party, &mut channel, tuples).await;
            (party.session, outcome)
        });
        assert!(outcomes[0].0 != outcomes[1].0 && outcomes[2].0 == outcomes[0].0);
        assert!(
            outcomes[..2].iter().all(|(_, outcome)| outcome.is_err()),
            "{outcomes:?}"
        );
    }

    #[test]
    fn two_ceremonies_of_one_tree_at_the_same_time_have_two_sessions_with_other_streams_that_all_operators_share() {
        let runs = local_keys(2, async |group, operator, network, _| {
            let settings = settings(BATCH_SIZE);
            // The two runs have their own networks, as two requests at a node. The first stream of each run has the
            // same label.
            let run = async |number: u32| {
                let network = network.session(number);
                let party = party(
                    &Ranges::prefix(2).unwrap(),
                    group.clone(),
                    &operator,
                    &operator.sk,
                    &network,
                    &settings,
                )
                .await
                .unwrap();
                let stream = party.rand(&party.network.channel(), 0, 2).column(0, 0).to_vec();
                (party.session, stream)
            };
            tokio::join!(run(1), run(2))
        });
        assert!(runs.iter().all(|(a, b)| a.0 != b.0 && a.1 != b.1));
        assert!(runs.iter().all(|(a, b)| a.0 == runs[0].0.0 && b.0 == runs[0].1.0));
    }

    /// Each operator runs `unanimous` on a ceremony with its outcome of `outcomes`, the vote or the failure. The
    /// ceremony of an operator with no outcome does not end.
    fn local_votes(outcomes: [Option<Result<u8, &str>>; 3], time_limit: Duration) -> Vec<Result<usize, String>> {
        local_networks(2, async |network, _| {
            let ceremony = async || match outcomes[network.id] {
                Some(outcome) => outcome.map(|vote| (network.id, [vote; 32])).map_err(String::from),
                None => future::pending().await,
            };
            unanimous(&network, time_limit, ceremony).await
        })
    }

    #[test]
    fn each_operator_commits_only_if_the_votes_of_all_operators_are_equal() {
        let committed = local_votes([Some(Ok(7)); 3], TIME_LIMIT);
        assert_eq!(committed, vec![Ok(0), Ok(1), Ok(2)]);
        let other = local_votes([Some(Ok(7)), Some(Ok(7)), Some(Ok(8))], TIME_LIMIT);
        let another = |j| Err(format!("operator {j} has another result"));
        assert_eq!(other, vec![another(2), another(2), another(0)]);
    }

    #[test]
    fn one_operator_that_fails_alone_stops_the_ceremony_of_each_operator_and_all_abort() {
        // The ceremonies of operators 0 and 2 do not end, as the wait for an operator that left the ceremony.
        let outcomes = local_votes([None, Some(Err("the check fails")), None], TIME_LIMIT);
        assert_eq!(outcomes[1], Err("the check fails".to_string()));
        assert!([0, 2].iter().all(|&i| aborts(outcomes[i].as_ref().unwrap_err())));
        // Operator 1 fails 200 ms after the start, when the others likely voted for the commit. All abort in each
        // order.
        let late = local_networks(2, async |network, _| {
            let ceremony = async || match network.id {
                1 => {
                    sleep(Duration::from_millis(200)).await;
                    Err("the check fails".to_string())
                }
                id => Ok((id, [7; 32])),
            };
            unanimous(&network, TIME_LIMIT, ceremony).await
        });
        let failed = [Err("operator 1 aborts".into()), Err("the check fails".into())];
        assert_eq!(late, vec![failed[0].clone(), failed[1].clone(), failed[0].clone()]);
    }

    #[test]
    fn an_operator_with_two_votes_splits_the_others_on_channels_with_no_broadcast() {
        // Operator 2 sends the vote of the others to operator 0 and another vote to operator 1. The channels of the
        // proof of concept are no broadcast channel, so operator 0 commits and operator 1 aborts.
        let outcomes = local_networks(2, async |network, _| match network.id {
            2 => {
                network.channel().send(vec![pack(&[7; 32]), pack(&[8; 32]), vec![]]);
                Ok(2)
            }
            id => unanimous(&network, TIME_LIMIT, async || Ok((id, [7; 32]))).await,
        });
        let another = Err("operator 2 has another result".to_string());
        assert_eq!(outcomes, vec![Ok(0), another, Ok(2)]);
    }

    #[test]
    fn an_operator_with_no_vote_makes_the_others_wait_and_all_abort_when_it_leaves() {
        let silence = Duration::from_millis(300);
        let outcomes = local_networks(2, async |network, _| {
            let start = Instant::now();
            let outcome = match network.id {
                2 => {
                    // Operator 2 receives the votes of the others, stays silent and then closes the vote channel.
                    let (mut channel, mut waiting) = (network.channel(), [true, true, false]);
                    for _ in 0..2 {
                        waiting[channel.receive(&waiting).await.0] = false;
                    }
                    sleep(silence).await;
                    Ok(2)
                }
                id => unanimous(&network, TIME_LIMIT, async || Ok((id, [7; 32]))).await,
            };
            (outcome, start.elapsed())
        });
        let aborted = Err("operator 2 aborts".to_string());
        assert!(
            outcomes[..2]
                .iter()
                .all(|(outcome, waited)| *outcome == aborted && *waited >= silence)
        );
    }

    #[test]
    fn a_ceremony_over_the_time_limit_votes_for_the_abort() {
        let time_limit = Duration::from_millis(100);
        let outcomes = local_votes([None; 3], time_limit);
        let late = format!("the ceremony takes more than {time_limit:?}");
        assert!(outcomes.iter().all(|outcome| {
            let error = outcome.as_ref().unwrap_err();
            *error == late || aborts(error)
        }));
        assert!(outcomes.contains(&Err(late)));
    }

    fn flip_in_batch_3<const ROUND: u64>(channel: &Channel, mut outgoing: Vec<Vec<u64>>) -> Vec<Vec<u64>> {
        if channel.tag == 1 + 3 && channel.rounds == ROUND {
            let messages = outgoing.iter_mut().filter(|words| !words.is_empty());
            messages.for_each(|words| words[0] ^= 1);
        }
        outgoing
    }

    /// The DKG and the dealer write the same files for a prefix and for keys of two ranges, one of them at the end of
    /// the tree.
    #[test]
    fn the_dkg_and_the_dealer_write_the_same_signing_setup_for_the_same_secrets() {
        let ranges = [
            Ranges::prefix(2).unwrap(),
            Ranges::new(vec![(1, 2), (u32::MAX, u32::MAX)]).unwrap(),
        ];
        for ranges in &ranges {
            the_dkg_and_the_dealer_write_the_same_signing_setup(ranges);
        }
    }

    fn the_dkg_and_the_dealer_write_the_same_signing_setup(ranges: &Ranges) {
        let (generated, dealt) = (temp_dirs(3), temp_dirs(3));
        let operators = local_networks(2, async |network, _| {
            // Collector mode is the default of the operators. The server test runs peer mode.
            let settings = Settings {
                reshare: Reshare::Collector,
                ..settings(BATCH_SIZE)
            };
            let (dir, rng) = (&generated[network.id], &mut StdRng::from_os_rng());
            keygen(dir, &network, ranges, 0, &settings, rng).await.unwrap();
            Operator::load(dir).1
        });
        let group = Group::new(2);
        let all_seeds: Vec<Key> = (0..group.terms.len())
            .map(|term| {
                let holder = (0..group.n).find(|&i| group.holds(i, term)).unwrap();
                operators[holder].sk[group.held(holder).iter().position(|&k| k == term).unwrap()]
            })
            .collect();
        let k_ij: Vec<Vec<Key>> = operators.iter().map(|operator| operator.k_ij.clone()).collect();
        dealer::deal(&dealt, &group, operators[0].public_parameter, &all_seeds, &k_ij, ranges);
        let setup = |dir: &Path| {
            let mut files: Vec<_> = fs::read_dir(dir.join("prawns"))
                .unwrap()
                .map(|file| file.unwrap().path())
                .map(|file| (file.file_name().unwrap().to_owned(), fs::read(file).unwrap()))
                // The dealer makes no VRF seed: the DKG draws it in seed_gen.
                .filter(|(name, _)| name != "vrf_seed")
                .collect();
            files.sort();
            files
        };
        for (id, (generated, dealt)) in generated.iter().zip(&dealt).enumerate() {
            let names: Vec<_> = setup(dealt).into_iter().map(|(name, _)| name).collect();
            assert_eq!(names, ["operator", "pk", "ranges", "tree"]);
            assert!(setup(generated) == setup(dealt), "operator {id}");
        }
    }

    /// The Keccak-256 hash of `bytes` in one piece.
    fn keccak(bytes: &[u8]) -> Key {
        let mut hasher = Hasher::new();
        hasher.update(bytes).finalize()
    }

    /// `tlxmss-vote` padded with `0x5f` to 32 bytes, and the kind byte of the vote.
    fn vote_head(kind: u8) -> Vec<u8> {
        [&b"tlxmss-vote"[..], &[0x5f; 32 - 11], &[kind]].concat()
    }

    #[test]
    fn the_tree_vote_hashes_the_tag_the_kind_the_rows_the_commitments_and_the_root() {
        let digest = |byte: u8| [byte; N];
        let cpk = [[digest(1), digest(2), digest(3)], [digest(4), digest(5), digest(6)]];
        let commitments = [digest(7), digest(8)];
        let root = lanes_digest(&[9, 10, 11]);
        let expected = [
            vote_head(3),
            (1..=6).flat_map(digest).collect(),
            (7..=8).flat_map(digest).collect(),
            [9, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0].to_vec(),
        ]
        .concat();
        assert_eq!(expected.len(), 33 + 9 * N);
        assert_eq!(tree_vote(&cpk, &commitments, &root, None), keccak(&expected));
    }

    /// The 3-of-4 group, whose MPC runs on the four terms `{i}`.
    fn three_of_four() -> Group {
        Group::shape(4, 3).unwrap()
    }

    #[test]
    fn a_3_of_4_ceremony_matches_the_trusted_dealer_with_one_more_round_per_batch_for_the_corrections() {
        let expected_rounds = |reshare, batch_size| match (reshare, batch_size) {
            (Reshare::Collector, 128) => Some([199, 91]),
            (Reshare::Peer, 128) => Some([127, 67]),
            (Reshare::Collector, 4) => Some([189, 91]),
            (Reshare::Peer, 4) => Some([117, 67]),
            _ => None,
        };
        for batch_size in [4, 128] {
            for reshare in [Reshare::Collector, Reshare::Peer] {
                for (ands, rounds) in group_ceremony(&three_of_four(), reshare, batch_size) {
                    assert_eq!(ands, (2 * V * 3 + LANES) as u64 * 36_992);
                    assert_eq!(
                        Some(rounds),
                        expected_rounds(reshare, batch_size),
                        "{reshare:?} at {batch_size}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_4_of_6_ceremony_whose_terms_take_unequal_counts_of_corrections_matches_the_trusted_dealer() {
        // 4-of-6 runs the MPC on the 15 pairs of operators, each held by 4. Its 20 signing terms put 1 or 2 corrections
        // on each MPC term, so the operators hold terms with different counts and the view weights must be public.
        let group = MpcGroup::new(Group::shape(6, 4).unwrap());
        let count = |k: usize| group.conversion.iter().filter(|c| c.star == k).count();
        let counts: Vec<usize> = (0..group.terms.len()).map(count).collect();
        assert!(counts.iter().min() != counts.iter().max(), "{counts:?}");
        for reshare in [Reshare::Collector, Reshare::Peer] {
            for (ands, rounds) in group_ceremony(&group.sign, reshare, 4) {
                assert_eq!(ands, (2 * V * 3 + LANES) as u64 * 36_992);
                let expected = if reshare == Reshare::Collector {
                    [189, 91]
                } else {
                    [117, 67]
                };
                assert_eq!(rounds, expected, "{reshare:?}");
            }
        }
    }

    #[test]
    fn a_5_of_7_ceremony_matches_the_trusted_dealer() {
        // 5-of-7 runs the MPC on the 35 triples of operators. Each signing term of 4 has 3 holders, one receiver and a
        // correction, as at 4-of-6.
        let group = MpcGroup::new(Group::shape(7, 5).unwrap());
        assert!(
            group
                .conversion
                .iter()
                .all(|conversion| conversion.receivers.len() == 1)
        );
        for (ands, rounds) in group_ceremony(&group.sign, Reshare::Collector, 4) {
            assert_eq!(ands, (2 * V * 3 + LANES) as u64 * 36_992);
            assert_eq!(rounds, [189, 91]);
        }
    }

    #[test]
    fn three_colluders_who_hold_every_copy_of_a_5_of_7_signing_term_plant_a_value_that_no_honest_operator_sees() {
        // The accepted integrity gap of `ACCEPTED_GAP_SHAPES`: operators 0, 1 and 2 hold every copy of the signing term
        // {3, 4, 5, 6}. They change its PRF value alike at one address of each batch, so every view of its MPC term
        // agrees and no operator aborts. The honest operators end with one consistent key, which is not the key of the
        // seeds: the planted chain values sign only with the colluders' help, and they sit in every quorum anyway.
        let planted: fn(&mut Party) = |party| {
            party.corrections = |_, s, _, p, i, c| {
                let term = Group::with_shape(7, 5).terms.iter().position(|&set| set == 0b111_1000);
                if Some(s) == term && (p, i) == (1, 2) {
                    xor(c, [1; N])
                } else {
                    c
                }
            };
        };
        let outcomes = group_operators(
            &Group::shape(7, 5).unwrap(),
            Reshare::Collector,
            4,
            async |mut party, all_seeds| {
                if party.id < 3 {
                    planted(&mut party);
                }
                let party = Arc::new(party);
                (ceremony(&party, [9; N], &[5], 1).await, all_seeds)
            },
        );
        let keys: Vec<_> = outcomes
            .into_iter()
            .map(|(outcome, all_seeds)| {
                let (leaves, cpk, commitments, ..) = outcome.unwrap();
                ((leaves, cpk, commitments), all_seeds)
            })
            .collect();
        assert!(keys.iter().all(|(key, _)| *key == keys[3].0));
        assert_ne!(keys[3].0, dealer::keygen_wots(&keys[3].1, [9; N], &[5]));
    }

    /// Each operator runs a ceremony of key 5 at 3-of-4 in batches of 4, one batch at a time, with or without the vote.
    /// Operator `corrupt` runs `setup` on its party first, and it ignores the view values. It returns the outcome of
    /// each operator.
    fn corrupt_conversion(corrupt: usize, setup: fn(&mut Party), vote: bool) -> Vec<Result<(), String>> {
        group_operators(&three_of_four(), Reshare::Collector, 4, async |mut party, _| {
            if party.id == corrupt {
                party.ignores_views = true;
                setup(&mut party);
            }
            let party = Arc::new(party);
            let keys = async || {
                let (leaves, ..) = ceremony(&party, [9; N], &[5], 1).await?;
                Ok((leaves, [7; 32]))
            };
            match vote {
                true => unanimous(&party.network, TIME_LIMIT, keys).await.map(|_| ()),
                false => keys().await.map(|_| ()),
            }
        })
    }

    /// Asserts that every operator other than `corrupt` aborts the ceremony, and that without the vote one of them
    /// sees `cause`. With the vote, an operator can stop first because another one votes for the abort.
    fn all_honest_abort(corrupt: usize, setup: fn(&mut Party), cause: &str) {
        for vote in [false, true] {
            let outcomes = corrupt_conversion(corrupt, setup, vote);
            let honest = outcomes.iter().enumerate().filter(|&(id, _)| id != corrupt);
            let errors: Vec<&String> = honest.map(|(_, outcome)| outcome.as_ref().unwrap_err()).collect();
            let seen = errors.iter().any(|error| error.ends_with(cause));
            assert!(vote || seen, "operator {corrupt}: {errors:?}");
        }
    }

    #[test]
    fn a_wrong_prf_value_or_a_wrong_correction_of_one_operator_at_3_of_4_aborts_every_honest_operator() {
        let group = MpcGroup::new(three_of_four());
        // Each operator in turn computes `c_S` from a wrong `f_S` at one address of each batch, for its copy and the
        // copies that it sends. Its co-holder of `S` holds the true value, so the views of `T*_S` differ.
        let wrong_prf: fn(&mut Party) = |party| {
            party.corrections = |_, _, _, p, i, c| if (p, i) == (1, 2) { xor(c, [1; N]) } else { c };
        };
        for corrupt in 0..4 {
            all_honest_abort(corrupt, wrong_prf, "sends other view values");
        }
        // Each operator in turn sends a correction off by one byte, or the same change of every correction it sends,
        // while it keeps the true copy. A sender of two corrections into one term then shifts both receivers alike, so
        // only views with each correction in its own place catch it.
        let off_by_one: fn(&mut Party) = |party| {
            party.corrections = |from, _, to, p, i, c| match to != from && (p, i) == (0, 3) {
                true => {
                    let mut c = c;
                    c[N - 1] ^= 0x80;
                    c
                }
                false => c,
            };
        };
        let same_shift: fn(&mut Party) = |party| {
            party.corrections = |from, _, to, _, _, c| if to != from { xor(c, [5; N]) } else { c };
        };
        for corrupt in 0..4 {
            assert!(group.conversion.iter().any(|conversion| conversion.sender == corrupt));
            for setup in [off_by_one, same_shift] {
                all_honest_abort(corrupt, setup, "sends other view values");
            }
        }
        // A correction frame one word short or long aborts its receiver.
        let short: fn(&mut Party) = |party| {
            party.tamper = |channel, mut outgoing| {
                if channel.rounds == 0 {
                    outgoing.iter_mut().filter(|frame| !frame.is_empty()).for_each(|frame| {
                        frame.pop();
                    });
                }
                outgoing
            };
        };
        let long: fn(&mut Party) = |party| {
            party.tamper = |channel, mut outgoing| {
                if channel.rounds == 0 {
                    outgoing
                        .iter_mut()
                        .filter(|frame| !frame.is_empty())
                        .for_each(|frame| frame.push(0));
                }
                outgoing
            };
        };
        for setup in [short, long] {
            all_honest_abort(1, setup, "sends corrections of the wrong length");
        }
        // An honest run passes.
        assert!(corrupt_conversion(0, |_| (), true).iter().all(Result::is_ok));
    }

    /// An operator's party, the values of its held MPC terms, the copies of the corrections in its views, and the seeds
    /// of all signing terms.
    type Converted = (Arc<Party>, Inputs, Vec<Vec<u64>>, Vec<Key>);

    /// Each operator converts the PRF values of three positions of 8 addresses at 3-of-4 in one batch. It returns its
    /// party, the values of its held MPC terms and the copies of the corrections in its views.
    fn converted(session: Key) -> Vec<Converted> {
        group_operators(
            &three_of_four(),
            Reshare::Peer,
            BATCH_SIZE,
            async |mut party, all_seeds| {
                party.session = session;
                let positions: Vec<Vec<PrfInput>> =
                    (0..3).map(|p| (0..8).map(|e| prf_address(e, 7, p)).collect()).collect();
                let mut channel = party.network.channel();
                let mut tuples = Tuples::new(&party, 0);
                let inputs = convert(&party, &mut channel, &positions, &mut tuples).await.unwrap();
                (Arc::new(party), inputs, tuples.inputs, all_seeds)
            },
        )
    }

    #[test]
    fn the_converted_sharing_of_3_of_4_opens_to_the_prf_and_each_holder_of_a_term_has_the_same_value() {
        let outcomes = converted([3; 32]);
        let group = &outcomes[0].0.group;
        let all_seeds = &outcomes[0].3;
        for (p, i) in (0..3).flat_map(|p| (0..8).map(move |i| (p, i))) {
            let x = prf_address(i as u32, 7, p);
            let term = |k: usize| {
                let copies = outcomes
                    .iter()
                    .filter_map(|(party, inputs, ..)| Some(inputs[p][party.local(k)?][i]));
                let copies: Vec<Digest> = copies.collect();
                assert!(copies.iter().all(|&copy| copy == copies[0]), "term {k} at {p}, {i}");
                copies[0]
            };
            let opened = (0..group.terms.len()).map(term).fold([0; N], xor);
            assert_eq!(opened, prawns::prf(all_seeds, x));
        }
    }

    #[test]
    fn each_correction_that_an_operator_receives_at_3_of_4_is_its_prf_value_under_a_fresh_mask_of_a_key_it_lacks() {
        let outcomes = converted([4; 32]);
        let group = outcomes[0].0.group.clone();
        let all_seeds = outcomes[0].3.clone();
        // The PRSS key of each MPC term, from any holder.
        let mpc_key = |k: usize| {
            let (party, ..) = outcomes.iter().find(|(party, ..)| party.local(k).is_some()).unwrap();
            party.seeds[party.local(k).unwrap()]
        };
        let channel = outcomes[0].0.network.channel();
        // The channel of `converted` was the first of each network.
        let mut channel = channel;
        channel.tag = 1;
        let mut labels = vec![];
        for (party, _, views, _) in &outcomes {
            let r = party.id;
            // The corrections that `r` receives, in the order of its views.
            let mut received: Vec<(usize, Vec<u64>)> = vec![];
            for (k, &term) in party.held.iter().enumerate() {
                let corrections = (0..group.conversion.len()).filter(|&s| group.conversion[s].star == term);
                for (s, words) in corrections.zip(views[k].chunks(DIGEST_LANES * 24)) {
                    if group.conversion[s].receivers.contains(&r) {
                        received.push((s, words.to_vec()));
                    }
                }
            }
            assert!(!received.is_empty(), "operator {r} receives corrections");
            let mut sum_c = vec![0; DIGEST_LANES * 24];
            let mut sum_f = vec![0; DIGEST_LANES * 24];
            for (s, words) in &received {
                // `c_S + f_S` is the conversion mask of the one masked term of `S`, which holds `r`.
                let f: Vec<u64> = (0..3)
                    .flat_map(|p| (0..8).map(move |i| prf_address(i, 7, p)))
                    .flat_map(|x| digest_lanes(&truncated_hash(PRF, &[&all_seeds[*s], &x])))
                    .collect();
                let [masked] = group.conversion[*s].masked[..] else {
                    panic!("one masked term at 3-of-4")
                };
                assert!(!group.holds(r, masked), "operator {r} holds the key of its mask");
                // The mask of a value is its `DIGEST_LANES` words, truncated to `N` bytes.
                let mask: Vec<u64> = (0..3)
                    .flat_map(|p| party.conversion_mask(&mpc_key(masked), &channel, *s, p, DIGEST_LANES * 8))
                    .enumerate()
                    .map(|(w, word)| match w % DIGEST_LANES == DIGEST_LANES - 1 {
                        true => word & circuit::LAST_LANE_MASK,
                        false => word,
                    })
                    .collect();
                let unmasked: Vec<u64> = words.iter().zip(&f).map(|(c, f)| c ^ f).collect();
                assert_eq!(unmasked, mask, "operator {r}, signing term {s}");
                labels.push((masked, *s));
                xor_into(&mut sum_c, words);
                xor_into(&mut sum_f, &f);
            }
            // The masks of two corrections into one receiver never cancel, so their sum hides the sum of PRF values.
            if received.len() > 1 {
                assert!(sum_c.iter().zip(&sum_f).all(|(c, f)| c != f), "operator {r}");
            }
        }
        // Each `(masked term, S)` stream is used once: two signing terms that mask the same term draw two streams.
        let count = labels.len();
        labels.sort();
        labels.dedup();
        assert_eq!(labels.len(), count);
        let mut by_term: Vec<usize> = labels.iter().map(|&(masked, _)| masked).collect();
        by_term.sort();
        assert!(
            by_term.windows(2).any(|pair| pair[0] == pair[1]),
            "a masked term of two signing terms"
        );
        // Another session draws other masks.
        let other = converted([5; 32]);
        for ((_, _, views, _), (_, _, other_views, _)) in outcomes.iter().zip(&other) {
            for (view, other) in views.iter().zip(other_views) {
                assert!(view.is_empty() || view != other);
            }
        }
    }

    #[test]
    fn the_3_of_4_seed_generation_gives_each_signing_seed_and_mpc_key_to_its_holders_and_a_split_part_aborts() {
        let group = MpcGroup::new(three_of_four());
        let outcomes = local_group(&three_of_four(), async |network, _| {
            seed_gen(&group, &network, &mut StdRng::from_os_rng()).await.unwrap()
        });
        let check = |access: &Group, keys: &dyn Fn(usize) -> Vec<Key>| {
            for k in 0..access.terms.len() {
                let key = |i: usize| keys(i)[access.held(i).iter().position(|&h| h == k).unwrap()];
                let holders = access.holders(k);
                assert!(holders.iter().all(|&i| key(i) == key(holders[0])));
            }
        };
        check(&group.sign, &|i| outcomes[i].0.sk.clone());
        check(&group, &|i| outcomes[i].1.to_vec());
        let signing: Vec<Key> = outcomes.iter().flat_map(|o| o.0.sk.clone()).collect();
        assert!(
            outcomes
                .iter()
                .flat_map(|o| o.1.iter())
                .all(|key| !signing.contains(key))
        );
        // The reveal is 32 B of P, one signing part, two MPC parts and the pair part.
        assert_eq!(
            setup::Parts::random(&group, &mut StdRng::from_os_rng())
                .reveal(&group, 0, 1)
                .len(),
            128
        );
        // Operator 2 reveals its MPC parts with another value to each operator. The holders of an MPC term with
        // operator 2 derive different keys, and the echo between the two honest holders stops them.
        let outcomes = local_group(&three_of_four(), async |network, _| match network.id {
            2 => {
                let rng = &mut StdRng::from_os_rng();
                let parts = setup::Parts::random(&group, rng);
                let reveal = |j: usize| {
                    let mut reveal = [&[7; 32][..], &parts.reveal(&group, 2, j)].concat();
                    // The MPC parts sit after P and the one signing part.
                    reveal[64..128].fill(j as u8);
                    reveal
                };
                let mut channel = network.channel();
                let revealed = setup::commit_reveal(&mut channel, 2, (0..4).map(reveal).collect())
                    .await
                    .unwrap();
                let contributions: Vec<u8> = (0..4)
                    .flat_map(|j| {
                        if j == 2 {
                            vec![7; 32]
                        } else {
                            revealed[j][..32].to_vec()
                        }
                    })
                    .collect();
                let echo = [&setup::derive(KeyKind::Parameter, &[&contributions])[..], &[0; 32]].concat();
                channel.exchange_bytes(vec![echo; 4]).await.ok();
                None
            }
            _ => seed_gen(&group, &network, &mut StdRng::from_os_rng()).await.err(),
        });
        let honest: Vec<&Option<String>> = outcomes
            .iter()
            .enumerate()
            .filter(|&(i, _)| i != 2)
            .map(|(_, o)| o)
            .collect();
        assert!(
            honest
                .iter()
                .all(|outcome| outcome.as_ref().is_some_and(|e| e.ends_with("holds other seeds")))
        );
        assert!(
            honest.iter().any(|outcome| outcome
                .as_deref()
                .is_some_and(|e| e.ends_with("holds other seeds") && !e.starts_with("operator 2"))),
            "{honest:?}"
        );
    }

    #[test]
    fn a_3_of_4_keygen_keeps_the_mpc_keys_out_of_the_key_share_retries_with_them_and_erases_them_after_the_vote() {
        let dirs = temp_dirs(4);
        let settings = Settings {
            threshold: Some(3),
            ..settings(BATCH_SIZE)
        };
        // The first tree fails: operator 1 runs another batch size, so the session round fails. Only the seed generation
        // commits.
        let first = local_group(&three_of_four(), async |network, _| {
            let dir = &dirs[network.id];
            let mut other = settings;
            if network.id == 1 {
                other.batch_size = BATCH_SIZE / 2;
            }
            keygen(
                dir,
                &network,
                &Ranges::prefix(4).unwrap(),
                0,
                &other,
                &mut StdRng::from_os_rng(),
            )
            .await
            .unwrap_err();
            (
                store::read_mpc_keys(dir),
                fs::read(dir.join("prawns/operator")).unwrap(),
            )
        });
        for (id, (mpc_keys, operator)) in first.iter().enumerate() {
            assert!(!store::key_exists(&dirs[id]) && !store::tree_file(&dirs[id]).exists());
            assert_eq!(mpc_keys.as_ref().unwrap().len(), 3);
            let (group, loaded) = Operator::from_bytes(operator).unwrap();
            assert_eq!((group.n, group.t, operator.len()), (4, 3, 3 + N + 32 * (3 + 4)));
            assert_eq!(operator[..3], [0x80 | 3, id as u8, 4]);
            assert!(mpc_keys.as_ref().unwrap().iter().all(|key| !loaded.sk.contains(key)));
        }
        // The retry keeps the seeds and the MPC keys, and the vote erases the MPC keys.
        let second = local_group(&three_of_four(), async |network, _| {
            let dir = &dirs[network.id];
            let pk = keygen(
                dir,
                &network,
                &Ranges::prefix(4).unwrap(),
                0,
                &settings,
                &mut StdRng::from_os_rng(),
            )
            .await
            .unwrap();
            (
                pk,
                store::read_mpc_keys(dir),
                fs::read(dir.join("prawns/operator")).unwrap(),
            )
        });
        for (id, (pk, mpc_keys, operator)) in second.iter().enumerate() {
            assert_eq!(*pk, second[0].0);
            assert!(mpc_keys.is_none() && !dirs[id].join("prawns/mpc_keys").exists());
            assert_eq!(*operator, first[id].1);
        }
        // A retry of a key with erased MPC keys fails at once.
        fs::remove_file(store::tree_file(&dirs[0])).unwrap();
        let network = crate::node::net::memory(4).remove(0);
        let runtime = tokio::runtime::Runtime::new().unwrap();
        let outcome = runtime.block_on(keygen(
            &dirs[0],
            &network,
            &Ranges::prefix(4).unwrap(),
            0,
            &settings,
            &mut StdRng::from_os_rng(),
        ));
        assert_eq!(
            outcome,
            Err("the MPC keys of the seed generation are erased".to_string())
        );
    }
}

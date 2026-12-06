//! This module runs the seed generation, the top tree and the bottom trees of the leanXMSS note in MPC.
//!
//! - `seed_gen` gives the public parameter `P`, the term seeds of the threshold PRF and the pair keys of the signing
//!   masks. It uses one commit-reveal, as Section 2.1 of the note asks, and an echo.
//! - A ceremony splits its chains into batches. A batch takes its inputs from the threshold PRF and hashes its chain
//!   steps in MPC. Then `rerand` reshares its outputs, `mult_verification` checks its AND tuples, and `open` opens the
//!   outputs.
//! - The top tree and each bottom tree open the rows of `cpk` of PRAWNS, with the masked middle values, so that a
//!   quorum signs with no MPC.
//! - After the vote of a bottom tree, a quorum signs its root with its top key, as a quorum signs a message.
//! - A `Party` takes the seeds and the pair keys as its PRSS keys (CDI05). Each stream key also hashes the session id.
//! - A ceremony starts with the session round of `init` of Barak, Lindell and Rabin (ePrint 2004/006, Section 2.2).
//!   Each operator sends a fresh value and the descriptor of the ceremony, and each operator acts as the initiator.
//!
//! The module adds these points to the note, and `doc/dkg.md`, Section 3, describes them.
//!
//! - The seed generation and each tree end with one vote on the public result, in `unanimous`. So all honest operators
//!   keep the result or none keeps it. The vote assumes a broadcast channel, as in Goldwasser and Lindell (ePrint
//!   2002/040, Section 1.5). In GS20 (ePrint 2020/134) each party aborts alone.
//! - A tree also opens the commitment `c_e` to `F(A_rnd(e))` of each key `e`, which a signer checks before it grinds.
//! - The top keys have masked rows as the bottom keys. The note, Section 2.1, opens only their chain ends and signs a
//!   bottom root in MPC.
//! - A ceremony can generate only the first keys of its tree, a power of two, with a public surrogate node in the place
//!   of each subtree with no keys. No proof covers a tree with fewer keys.

use std::array::from_fn;
use std::path::Path;
use std::pin::pin;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};
use std::{fs, iter};

use futures::stream::{self, StreamExt, TryStreamExt};
use primitives::field::F128;
use primitives::load_at;
use rand::{CryptoRng, Rng};
use tokio::time::sleep;
use tracing::info;

use crate::dkg::circuit::HashPublic;
use crate::dkg::mpc::reshare::Reshare;
use crate::dkg::mpc::setup::{self, KeyKind};
use crate::dkg::mpc::{LANES, MpcGroup, Party, Replicated, Tuples, Word};
use crate::node::net::{Channel, Network, pack};
use crate::node::store;
use crate::prawns::{self, ChainRow, Group, Key, Operator, PRF, Tag, tag, tagged_hash, truncated_hash};
use crate::wots::{
    self, Digest, LAYER_HEIGHT, LAYER_SIG_SIZE, Layer, TWEAK_CHAIN, TWEAK_RANDOMIZER, V, layer_address, prf_address,
};

pub mod check;
pub mod circuit;
pub mod mpc;

/// The default chains or keys of a batch, in 32 words of `LANES` instances.
pub const BATCH_SIZE: usize = 32 * LANES;

/// The tag of the vote of a ceremony.
pub const VOTE: &Tag = &tag(b"thlxmss-vote");

/// The tag of the session id of a ceremony.
pub const SESSION: &Tag = &tag(b"thlxmss-session");

/// The settings of the key ceremonies of an operator.
pub struct Settings {
    pub reshare: Reshare,
    pub batch_size: usize,
    pub concurrency: usize,
    pub time_limit: Duration,
}

fn hash_public(public_parameter: &Digest, layer: Layer, e: u32, chain: usize, step: usize) -> HashPublic {
    let [p0, p1] = digest_lanes(public_parameter);
    let [a0, a1] = digest_lanes(&layer_address(TWEAK_CHAIN, layer, 0, e, step));
    ([p0, p1, a0, a1], [chain as u64, 0])
}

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

/// Hashes three chain steps in MPC and opens the row of each chain. The six lanes of `published`
/// hold the three positions, two lanes each.
async fn masked_batch(
    party: &Party,
    channel: &mut Channel,
    addresses: impl Fn(usize) -> Vec<Digest>,
    public: impl Fn(usize, usize) -> Option<HashPublic>,
) -> Result<(Vec<ChainRow>, u64), String> {
    let x_0 = addresses(0);
    let mut tuples = Tuples::new(party, padded_words(x_0.len(), 3, 6));
    let words = x_0.len().div_ceil(LANES);
    let mut state = Replicated::new(party, words);
    prf_inputs(party, &x_0, &mut state, [0, 1]);
    let mut published = Replicated::<6>::new(party, words);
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
        for (published, lanes) in published.blocks_mut().zip(state.blocks()) {
            for (published, lanes) in published.iter_mut().zip(lanes) {
                published[2 * step..2 * step + 2].copy_from_slice(&lanes[..2]);
            }
        }
        if step < 2 {
            prf_inputs(party, &addresses(step + 1), &mut published, [2 * step, 2 * step + 1]);
        }
    }
    let cpk = checked_open(party, channel, &published, tuples)
        .await?
        .iter()
        .flat_map(|opened| {
            (0..LANES)
                .map(move |slot| [0, 1, 2].map(|p| lanes_digest(opened[2 * p].0[slot], opened[2 * p + 1].0[slot])))
        })
        .take(x_0.len())
        .collect();
    Ok((cpk, ands))
}

/// Hashes `F(A_rnd(e))` of each key `e` of `layer` once in MPC and opens its commitment `c_e`.
async fn commitment_batch(
    party: &Party,
    channel: &mut Channel,
    public_parameter: &Digest,
    layer: Layer,
    keys: &[u32],
) -> Result<(Vec<Digest>, u64), String> {
    let address = |e, step| layer_address(TWEAK_RANDOMIZER, layer, 0, e, step);
    let x_0: Vec<Digest> = keys.iter().map(|&e| address(e, 0)).collect();
    let words = keys.len().div_ceil(LANES);
    let mut tuples = Tuples::new(party, padded_words(keys.len(), 1, 2));
    let mut state = Replicated::new(party, words);
    prf_inputs(party, &x_0, &mut state, [0, 1]);
    let [p0, p1] = digest_lanes(public_parameter);
    let public = |instance: usize| {
        let [a0, a1] = digest_lanes(&address(*keys.get(instance)?, 1));
        Some(([p0, p1, a0, a1], [0, 0]))
    };
    let ands = circuit::hash(party, channel, &mut state, public, &mut tuples).await?;
    let mut outputs = Replicated::<2>::new(party, words);
    for (outputs, lanes) in outputs.blocks_mut().zip(state.blocks()) {
        for (outputs, lanes) in outputs.iter_mut().zip(lanes) {
            outputs.copy_from_slice(&lanes[..2]);
        }
    }
    let commitments = checked_open(party, channel, &outputs, tuples)
        .await?
        .iter()
        .flat_map(|opened| (0..LANES).map(move |slot| lanes_digest(opened[0].0[slot], opened[1].0[slot])))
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
/// and reshares 6 output lanes, and the tuples of all held terms coexist with the check vectors `x`
/// and `y` in `Slices::materialize`.
fn chain_batch_estimate(party: &Party) -> (usize, f64) {
    let words = tuple_words(party.batch_size, 3, 6);
    let padded = padded_words(party.batch_size, 3, 6);
    // `lift` gives `x` and `y` one element for each bit of a slice word.
    let vector = 64 * (padded / check::SLICES);
    let bytes = padded * 3 * party.held.len() * size_of::<u64>() + 2 * vector * size_of::<F128>();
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
    layer: Layer,
    keys: &[u32],
    concurrency: usize,
) -> Result<(Vec<Digest>, Vec<ChainRow>, Vec<Digest>, u64, [u64; 2]), String> {
    let tree = match layer {
        Layer::Top => "top".to_string(),
        Layer::Bottom => format!("bottom {}", keys[0] >> LAYER_HEIGHT),
    };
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
    let (bytes, padding) = chain_batch_estimate(party);
    info!(
        "{tree}: {chain_batches} batches of {batch_size} chains and {} batches of {batch_size} keys, {concurrency} in flight, about {bytes} bytes of tuples and check vectors for each chain batch and {} bytes in flight, check padding {padding:.3}",
        channels.len() - chain_batches,
        concurrency * bytes
    );
    let mut batches: Vec<_> = stream::iter(channels.into_iter().enumerate())
        .map(|(b, mut channel)| {
            let (party, chains, committed) = (party.clone(), chains.clone(), committed.clone());
            tokio::spawn(async move {
                if let Some(k) = b.checked_sub(chain_batches) {
                    let keys = &committed[k * batch_size..committed.len().min((k + 1) * batch_size)];
                    let (commitments, ands) =
                        commitment_batch(&party, &mut channel, &public_parameter, layer, keys).await?;
                    return Ok((b, commitments, vec![], ands, channel.rounds));
                }
                let chains = &chains[b * batch_size..chains.len().min((b + 1) * batch_size)];
                let addresses = |position| -> Vec<Digest> {
                    chains
                        .iter()
                        .map(|&(e, chain)| prf_address(layer, e, chain, position))
                        .collect()
                };
                let public = |step, instance: usize| {
                    let &(e, chain) = chains.get(instance)?;
                    Some(hash_public(&public_parameter, layer, e, chain, step))
                };
                let (cpk, ands) = masked_batch(&party, &mut channel, addresses, public).await?;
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
        .map(|(cpk, &e)| wots::wots_leaf_hash(&public_parameter, layer as usize, e, &from_fn(|chain| cpk[chain][2])))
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

/// `seed_gen` in three rounds. Each operator commits to and reveals `[contribution to P || seed parts
/// of the terms shared with j || pair part for j]` for each `j`. Then it echoes `[H(all P
/// contributions) || hash of the seeds shared with j]`, and it aborts on a mismatch.
pub async fn seed_gen(group: &Group, network: &Arc<Network>, rng: &mut impl CryptoRng) -> Result<Operator, String> {
    let id = network.id;
    let contribution: Key = rng.random();
    let parts = setup::Parts::random(group, rng);
    let outgoing = (0..group.n)
        .map(|j| [&contribution[..], &parts.reveal(group, id, j)].concat())
        .collect();
    let mut channel = network.channel();
    let received = setup::commit_reveal(&mut channel, id, outgoing).await?;
    let contributions: Vec<u8> = (0..group.n)
        .flat_map(|j| match j == id {
            true => contribution.to_vec(),
            false => received[j][..32].to_vec(),
        })
        .collect();
    let contributions_hash = setup::derive(KeyKind::Parameter, &[&contributions]);
    let revealed: Vec<&[u8]> = received.iter().map(|bytes| &bytes[32.min(bytes.len())..]).collect();
    let (sk, k_ij) = parts.keys(group, id, &revealed);
    let seed_digest = |j: usize| setup::shared_keys_hash(group, id, j, &sk);
    let echo = |j: usize| [&contributions_hash[..], &seed_digest(j)].concat();
    let echoes = channel.exchange_bytes((0..group.n).map(echo).collect()).await?;
    let others = || (0..group.n).filter(|&j| j != id);
    if let Some(j) = others().find(|&j| !echoes[j].starts_with(&contributions_hash)) {
        return Err(format!("operator {j} received other contributions"));
    }
    if let Some(j) = others().find(|&j| echoes[j][32..] != seed_digest(j)) {
        return Err(format!("operator {j} holds other seeds"));
    }
    Ok(Operator {
        id,
        public_parameter: contributions_hash[..16].try_into().unwrap(),
        sk,
        k_ij,
    })
}

fn digest_lanes(digest: &Digest) -> [u64; 2] {
    load_at(digest, 0)
}

fn lanes_digest(low: u64, high: u64) -> Digest {
    load_at(&[low, high], 0)
}

/// Adds the shares of `F(x)` for each instance into the lanes `lanes` of the held terms. The public
/// part does not change.
fn prf_inputs<const W: usize>(party: &Party, xs: &[Digest], blocks: &mut Replicated<W>, lanes: [usize; 2]) {
    for (block, xs) in blocks.blocks_mut().zip(xs.chunks(LANES)) {
        for (slot, x) in xs.iter().enumerate() {
            for (seed, words) in party.seeds.iter().zip(&mut block[1..]) {
                let [low, high] = digest_lanes(&truncated_hash(PRF, &[seed, x]));
                words[lanes[0]].0[slot] ^= low;
                words[lanes[1]].0[slot] ^= high;
            }
        }
    }
}

/// The descriptor of a ceremony of tree `tree`, 0 for the top tree and `b + 1` for bottom tree `b`, with `leaves` keys.
/// It has each setting that changes the messages of the ceremony.
fn descriptor(tree: u32, leaves: u32, settings: &Settings) -> Vec<u8> {
    let (reshare, batch_size) = (settings.reshare as u64, settings.batch_size as u64);
    [tree.into(), leaves.into(), reshare, batch_size]
        .map(u64::to_le_bytes)
        .concat()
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

/// Runs the session round of a ceremony of tree `tree` with `leaves` keys, and returns the `Party` of the session.
async fn party(
    tree: u32,
    leaves: u32,
    group: MpcGroup,
    operator: &Operator,
    network: &Arc<Network>,
    settings: &Settings,
) -> Result<Arc<Party>, String> {
    let descriptor = descriptor(tree, leaves, settings);
    let message = [&descriptor[..], &rand::random::<Key>()].concat();
    let outgoing = vec![message.clone(); network.n];
    let mut messages = network.channel().exchange_bytes(outgoing).await?;
    messages[network.id] = message;
    let session = session(&descriptor, &messages)?;
    Ok(Arc::new(Party::new(
        group,
        operator,
        network.clone(),
        settings.reshare,
        settings.batch_size,
        session,
    )))
}

/// The vote of the top tree, the hash of its leaves and its root. The seed vote has `P`.
fn top_vote(leaves: &[Digest], root: &Digest) -> Key {
    tagged_hash(VOTE, &[&[1], leaves.as_flattened(), root])
}

/// The vote of the bottom tree `bottom`, the hash of the rows of `cpk`, the commitments, the root and a zero top
/// signature, because the top signature follows the vote. The Merkle levels follow from the rows, so the vote does not
/// have them.
fn bottom_vote(bottom: u32, cpk: &[ChainRow], commitments: &[Digest], root: &Digest) -> Key {
    let (rows, commitments) = (cpk.as_flattened().as_flattened(), commitments.as_flattened());
    let top_signature = [0; LAYER_SIG_SIZE];
    tagged_hash(
        VOTE,
        &[&[2], &bottom.to_le_bytes(), rows, commitments, root, &top_signature],
    )
}

/// Generates the key and its top tree with the first `leaves` top keys, a power of two.
pub async fn keygen_top(
    dir: &Path,
    network: &Arc<Network>,
    leaves: u32,
    settings: &Settings,
    rng: &mut (impl CryptoRng + Send),
) -> Result<Vec<u8>, String> {
    let (group, operator) = match Operator::exists(dir) {
        true => Operator::load(dir),
        false => {
            let group = Group::new(network.n.div_ceil(2));
            let seed_gen = async || {
                let operator = seed_gen(&group, network, rng).await?;
                let vote = tagged_hash(VOTE, &[&[0], &operator.public_parameter]);
                Ok((operator, vote))
            };
            let operator = unanimous(network, settings.time_limit, seed_gen).await?;
            operator.write(dir, group.t);
            (group, operator)
        }
    };
    let group = MpcGroup::new(group);
    let top_tree = async || {
        let party = party(0, leaves, group, &operator, network, settings).await?;
        let keys: Vec<u32> = (0..leaves).collect();
        let (leaves, cpk, commitments, ..) = ceremony(
            &party,
            operator.public_parameter,
            Layer::Top,
            &keys,
            settings.concurrency,
        )
        .await?;
        let levels = wots::levels(&operator.public_parameter, Layer::Top, 0, leaves.clone());
        let root = levels[LAYER_HEIGHT][0];
        let pk = [root, operator.public_parameter].concat();
        let vote = top_vote(&leaves, &root);
        let top = store::Tree::bytes(&levels, &cpk, &[], &commitments);
        Ok(((top, pk), vote))
    };
    let (top, pk) = unanimous(network, settings.time_limit, top_tree).await?;
    store::write_top(dir, &top);
    store::write_pk(dir, &pk);
    Ok(pk)
}

/// Generates the bottom tree `bottom` with its first `leaves` keys, a power of two, and signs its root with the top
/// key `bottom`.
///
/// - Each operator locks the tree to its count and root before its yes vote. So after a unanimous vote, each honest
///   operator holds the lock of one root, and the top key signs only that root.
/// - The quorum is the first `t` operators, and each other operator combines their parts. No vote follows.
pub async fn keygen_bottom(
    dir: &Path,
    network: &Arc<Network>,
    bottom: u32,
    leaves: u32,
    settings: &Settings,
) -> Result<(), String> {
    let (group, operator) = Operator::load(dir);
    let group = MpcGroup::new(group);
    let public_parameter = operator.public_parameter;
    let bottom_tree = async || {
        store::admit(dir, bottom, leaves)?;
        let keys: Vec<u32> = (0..leaves).map(|k| bottom << LAYER_HEIGHT | k).collect();
        let party = party(bottom + 1, leaves, group.clone(), &operator, network, settings).await?;
        let (leaves, cpk, commitments, ..) =
            ceremony(&party, public_parameter, Layer::Bottom, &keys, settings.concurrency).await?;
        let levels = wots::levels(&public_parameter, Layer::Bottom, bottom, leaves);
        let root = levels[LAYER_HEIGHT][0];
        store::lock(dir, bottom, keys.len() as u32, &root)
            .map_err(|_| format!("bottom tree {bottom} has another lock"))?;
        let vote = bottom_vote(bottom, &cpk, &commitments, &root);
        Ok(((levels, cpk, commitments), vote))
    };
    let (levels, cpk, commitments) = unanimous(network, settings.time_limit, bottom_tree).await?;
    let (top, root) = (store::Tree::top(dir), levels[LAYER_HEIGHT][0]);
    let quorum: Vec<usize> = (0..group.t).collect();
    let top_key = (&top.cpk(bottom as usize)[..], &top.commitment(bottom as usize));
    let mut channel = network.channel();
    let signature = prawns::sign(
        &mut channel,
        &group,
        &operator,
        &quorum,
        (Layer::Top, bottom),
        &root,
        top_key,
    )
    .await?;
    let top_signature = [signature, top.path(bottom as usize)].concat();
    let tree = store::Tree::bytes(&levels, &cpk, &top_signature, &commitments);
    store::write_tree(dir, bottom, &tree);
    Ok(())
}

#[cfg(test)]
pub mod tests {
    use std::future;

    use primitives::hash::Hasher;
    use rand::SeedableRng;
    use rand::rngs::StdRng;
    use tokio::time::{sleep, timeout};

    use crate::dealer;
    use crate::dkg::circuit::{Keccak, evaluate};
    use crate::dkg::mpc::setup::commitment;
    use crate::dkg::mpc::tests::{local_keys, local_operators, local_parties};
    use crate::dkg::*;
    use crate::node::net::pack;
    use crate::node::store::tests::{temp_dir, temp_dirs};
    use crate::prawns::tests::local_networks;

    const TIME_LIMIT: Duration = Duration::from_secs(600);

    /// The settings of an operator in peer mode with this batch size.
    pub fn settings(batch_size: usize) -> Settings {
        Settings {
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
            seed_gen(&Group::new(2), &network, &mut StdRng::from_os_rng())
                .await
                .unwrap()
        });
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
            operator.write(&dir, 2);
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
                _ => seed_gen(&Group::new(t), &network, &mut StdRng::from_os_rng())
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
    fn local_ceremony(layer: Layer, t: usize, reshare: Reshare, batch_size: usize) -> Vec<(u64, [u64; 2])> {
        let (public_parameter, keys) = ([9; 16], [5, 9_000]);
        let outcomes = local_operators(t, reshare, batch_size, async |party, all_seeds| {
            let party = Arc::new(party);
            let concurrency = 2 << party.id;
            let outcome = ceremony(&party, public_parameter, layer, &keys, concurrency).await;
            (outcome.unwrap(), all_seeds)
        });
        outcomes
            .into_iter()
            .map(|((leaves, cpk, commitments, ands, rounds), all_seeds)| {
                let dealt = dealer::keygen_wots(&all_seeds, public_parameter, layer, &keys);
                assert!((leaves, cpk, commitments) == dealt);
                (ands, rounds)
            })
            .collect()
    }

    #[test]
    fn a_ceremony_matches_the_trusted_dealer_at_each_batch_size_with_36288_ands_per_hash() {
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
        let trees = [(2, Layer::Bottom), (3, Layer::Bottom), (2, Layer::Top)];
        for batch_size in [4, 64, 128, 256] {
            for ((t, layer), reshare) in trees.into_iter().flat_map(|tree| modes.map(|mode| (tree, mode))) {
                let expected_rounds = expected_rounds(reshare, batch_size);
                // Each of the two keys hashes its chains 3 times. A word holds `LANES` instances,
                // so the commitments of the two keys take the hashes of one word.
                let hashes = 2 * V * 3 + LANES;
                for (ands, rounds) in local_ceremony(layer, t, reshare, batch_size) {
                    assert_eq!(ands, hashes as u64 * 36_288);
                    if let Some(expected_rounds) = expected_rounds {
                        assert_eq!(rounds, expected_rounds, "{reshare:?} at {batch_size}");
                    }
                }
            }
        }
    }

    #[test]
    fn the_rerand_the_check_and_the_opening_of_a_bottom_chain_batch_send_the_same_bytes_in_both_modes() {
        // The bytes that each operator sends in the rerand of the six lanes of 128 chains, in the
        // check and in the opening.
        for (t, expected) in [(2, (6_144, 3_072, 6_176)), (3, (12_288, 6_272, 24_832))] {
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
                    let (leaves, ..) = ceremony(&party, [9; 16], Layer::Bottom, &[5, 9_000], 1).await?;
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
    fn a_top_ceremony_with_another_batch_size_or_reshare_mode_at_one_operator_aborts_in_the_session_round() {
        // Operator 2 runs the first top ceremony with another batch size and the second with another reshare mode. Each
        // fails before a `Party` exists, after the operators commit the seed generation, and a retry keeps the files.
        let dirs = temp_dirs(3);
        let top_tree = |other: fn() -> Settings| {
            let outcomes = local_networks(2, async |network, _| {
                let dir = &dirs[network.id];
                let settings = match network.id {
                    2 => other(),
                    _ => settings(BATCH_SIZE),
                };
                let outcome = keygen_top(dir, &network, 2, &settings, &mut StdRng::from_os_rng()).await;
                (outcome.unwrap_err(), fs::read(dir.join("prawns/operator")).unwrap())
            });
            let other_ceremony = |error: &str| (0..3).any(|j| error == format!("operator {j} runs another ceremony"));
            assert!(outcomes.iter().all(|(error, _)| other_ceremony(error) || aborts(error)));
            let files: Vec<Vec<u8>> = outcomes.into_iter().map(|(_, file)| file).collect();
            assert!(
                dirs.iter()
                    .all(|dir| store::top_keys(dir).is_none() && !store::key_exists(dir))
            );
            files
        };
        let first = top_tree(|| settings(BATCH_SIZE / 2));
        let collector = || Settings {
            reshare: Reshare::Collector,
            ..settings(BATCH_SIZE)
        };
        assert_eq!(top_tree(collector), first);
    }

    #[test]
    fn a_coalition_that_sends_another_value_to_each_honest_operator_splits_their_sessions_and_the_check_aborts() {
        let outcomes = local_keys(2, async |group, operator, network, _| {
            let settings = settings(4);
            let party = match network.id {
                // Operator 2 sends the value `[j; 32]` to operator `j`, and then plays with the session id of operator
                // 0.
                2 => {
                    let descriptor = descriptor(1, 2, &settings);
                    let message = |j: usize| [&descriptor[..], &[j as u8; 32]].concat();
                    let mut channel = network.channel();
                    let mut messages = channel.exchange_bytes((0..3).map(message).collect()).await.unwrap();
                    messages[2] = message(0);
                    let session = session(&descriptor, &messages).unwrap();
                    Arc::new(Party::new(group, &operator, network, Reshare::Peer, 4, session))
                }
                _ => party(1, 2, group, &operator, &network, &settings).await.unwrap(),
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
                let party = party(1, 2, group.clone(), &operator, &network, &settings)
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

    #[test]
    fn a_bottom_tree_gets_no_top_part_unless_each_operator_locks_its_root_before_the_vote_and_the_lock_stays() {
        let (dirs, settings) = (temp_dirs(3), settings(BATCH_SIZE));
        let lock_of = |id: usize| fs::read(dirs[id].join("mpc/lock0")).ok();
        // Operator 2 holds a lock of tree 0 with another root, as after another ceremony of the tree that locked it
        // after this ceremony passed `admit`. A corrupt operator 2 can also write it.
        let first = local_networks(2, async |network, _| {
            let (dir, rng) = (&dirs[network.id], &mut StdRng::from_os_rng());
            keygen_top(dir, &network, 1, &settings, rng).await.unwrap();
            if network.id == 2 {
                store::lock(dir, 0, 1, &[7; 16]).unwrap();
            }
            // The time limit ends a run in which operators 0 and 1 wait in the top session for operator 2.
            let outcome = timeout(Duration::from_secs(60), keygen_bottom(dir, &network, 0, 1, &settings)).await;
            outcome.unwrap_or(Err("no outcome".into())).unwrap_err()
        });
        assert_eq!(first[2], "bottom tree 0 has another lock");
        assert!(first[..2].iter().all(|error| aborts(error)));
        assert!(dirs.iter().all(|dir| !store::tree_file(dir, 0).exists()));
        // The abort of operator 2 can reach operator 0 or 1 before it writes its lock.
        let first_locks = [lock_of(0), lock_of(1)];
        assert!(first_locks.iter().flatten().all(|lock| lock[..4] == [1, 0, 0, 0]));
        // Operator 2 removes its lock. A new attempt with the same count gives the same root at each operator.
        fs::remove_file(dirs[2].join("mpc/lock0")).unwrap();
        let retry = local_networks(2, async |network, _| {
            keygen_bottom(&dirs[network.id], &network, 0, 1, &settings).await
        });
        assert_eq!(retry, vec![Ok(()); 3]);
        let locks: Vec<Vec<u8>> = (0..3).map(|id| lock_of(id).unwrap()).collect();
        assert!(locks.iter().all(|lock| *lock == locks[0]));
        assert!((0..2).all(|id| first_locks[id].as_ref().is_none_or(|first| *first == locks[id])));
        assert!(dirs.iter().all(|dir| store::tree_file(dir, 0).exists()));
        // Each run has its own networks, as a node has for each session. An operator stops at the refusal or at the
        // abort vote that reaches it first.
        let other_count = local_networks(2, async |network, _| {
            keygen_bottom(&dirs[network.id], &network, 0, 2, &settings)
                .await
                .unwrap_err()
        });
        let refused = "bottom tree 0 must have the 1 keys of its earlier ceremony".to_string();
        assert!(other_count.iter().all(|error| *error == refused || aborts(error)) && other_count.contains(&refused));
        assert!((0..3).all(|id| lock_of(id).unwrap() == locks[id]));
    }

    #[test]
    fn the_dkg_and_the_dealer_write_the_same_signing_setup_for_the_same_secrets() {
        let (generated, dealt) = (temp_dirs(3), temp_dirs(3));
        let operators = local_networks(2, async |network, _| {
            // Collector mode is the default of the operators. The server test runs peer mode.
            let settings = Settings {
                reshare: Reshare::Collector,
                ..settings(BATCH_SIZE)
            };
            let (dir, rng) = (&generated[network.id], &mut StdRng::from_os_rng());
            keygen_top(dir, &network, 1, &settings, rng).await.unwrap();
            keygen_bottom(dir, &network, 0, 2, &settings).await.unwrap();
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
        dealer::deal(&dealt, &group, operators[0].public_parameter, &all_seeds, &k_ij, 2);
        let setup = |dir: &Path| {
            let mut files: Vec<_> = fs::read_dir(dir.join("prawns"))
                .unwrap()
                .map(|file| file.unwrap().path())
                .map(|file| (file.file_name().unwrap().to_owned(), fs::read(file).unwrap()))
                .collect();
            files.sort();
            files
        };
        for (id, (generated, dealt)) in generated.iter().zip(&dealt).enumerate() {
            let names: Vec<_> = setup(dealt).into_iter().map(|(name, _)| name).collect();
            assert_eq!(names, ["operator", "pk", "tree0"]);
            assert!(setup(generated) == setup(dealt), "operator {id}");
        }
    }

    /// The Keccak-256 hash of `bytes` in one piece.
    fn keccak(bytes: &[u8]) -> Key {
        let mut hasher = Hasher::new();
        hasher.update(bytes).finalize()
    }

    /// `thlxmss-vote` padded with `0x5f` to 32 bytes, and the kind byte of the vote.
    fn vote_head(kind: u8) -> Vec<u8> {
        [&b"thlxmss-vote"[..], &[0x5f; 20], &[kind]].concat()
    }

    #[test]
    fn the_top_vote_hashes_the_tag_the_kind_the_leaves_and_the_root() {
        let leaves = [lanes_digest(1, 2), lanes_digest(3, 4)];
        let root = lanes_digest(7, 9);
        let expected = [
            vote_head(1),
            [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0].to_vec(),
            [3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0].to_vec(),
            [7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0].to_vec(),
        ]
        .concat();
        assert_eq!(expected.len(), 33 + 3 * 16);
        assert_eq!(top_vote(&leaves, &root), keccak(&expected));
    }

    #[test]
    fn the_bottom_vote_hashes_the_index_the_rows_the_commitments_the_root_and_a_zero_top_signature() {
        let digest = |byte: u8| [byte; 16];
        let cpk = [[digest(1), digest(2), digest(3)], [digest(4), digest(5), digest(6)]];
        let commitments = [digest(7), digest(8)];
        let root = digest(9);
        let expected = [
            vote_head(2),
            vec![0x04, 0x03, 0x02, 0x01],
            (1..=6).flat_map(digest).collect(),
            (7..=8).flat_map(digest).collect(),
            digest(9).to_vec(),
            vec![0; LAYER_SIG_SIZE],
        ]
        .concat();
        assert_eq!(expected.len(), 37 + 9 * 16 + LAYER_SIG_SIZE);
        let vote = bottom_vote(0x01020304, &cpk, &commitments, &root);
        assert_eq!(vote, keccak(&expected));
    }

    /// The top vote vector of the Lean test library, with the lanes `(k, 2k + 1)` for leaf `k` and `(7, 9)` for the
    /// root.
    #[test]
    fn the_top_vote_of_a_full_tree_matches_the_lean_vector() {
        let leaves: Vec<Digest> = (0..1u64 << LAYER_HEIGHT).map(|k| lanes_digest(k, 2 * k + 1)).collect();
        let expected = [vote_head(1), leaves.concat(), lanes_digest(7, 9).to_vec()].concat();
        assert_eq!(expected.len(), 1_048_625);
        let lean = "c6f3fbbb2cbb67a24db5ad496bbef82c60256003767e0be6df9ed6ea062733c3";
        assert_eq!(hex::encode(keccak(&expected)), lean);
        assert_eq!(hex::encode(top_vote(&leaves, &lanes_digest(7, 9))), lean);
    }
}

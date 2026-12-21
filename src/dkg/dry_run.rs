//! This module is the dry run of a ceremony: one operator hashes chains on this machine without its peers, which
//! measures how fast it is.
//!
//! - The network echoes each frame of the operator back to it, as the frame of the peer that it was for. So each round
//!   has its messages, and the operator does the work of each chain batch: the conversion, the three hashes, `rerand`
//!   and the check. `reshare` pads or cuts a message of another length.
//! - Echoed shares lie on a constant polynomial, and an echoed view value is the sent one. So the coins open and the
//!   views compare, and the batch fails only at the last comparison of the check, [`check::FAILED`]: the echoed
//!   messages are not those of a multiplication. The dry run takes this error as the end of the batch. It leaves
//!   out the opening after the check, a hash of a few words for each held term.
//! - The work of an operator depends on `n` and not on `t`, up to the conversion at `n != 2t - 1`. The dry run takes
//!   the least threshold, at which the MPC runs on the signing sharing itself.
//! - The result is that of an operator whose peers and network never make it wait.

use std::sync::atomic::Ordering;
use std::sync::{Arc, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use tokio::runtime;

use crate::dkg::mpc::reshare::Reshare;
use crate::dkg::mpc::{MpcGroup, Party};
use crate::dkg::{BATCH_SIZE, check, hash_public, masked_batch};
use crate::node::net::{FrameSink, Inbox, Network};
use crate::prawns::{Group, Key, Operator};
use crate::wots::{Digest, V, prf_address};

/// The peer of the operator, which sends each frame back.
struct Echo(OnceLock<Inbox>);

impl FrameSink for Echo {
    fn send(&self, tag: u64, words: Vec<u64>) -> bool {
        match self.0.get() {
            Some(inbox) => inbox.deliver(tag, words),
            None => return false,
        }
        true
    }
}

/// What the dry run of [`operator`] measures.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DryRun {
    pub leaves_per_second: f64,
    /// The bytes of frame words that the operator sends to all its peers for one leaf.
    pub bytes_per_leaf: f64,
}

/// The dry run of one operator of `n` on `threads` threads, for about `duration`. A leaf hashes three steps of
/// each of its `V` chains and one commitment, and the dry run counts the hashes of its chain batches.
pub fn operator(n: usize, threads: usize, duration: Duration) -> Result<DryRun, String> {
    let sign = Group::shape(n, n.saturating_sub(1) / 2 + 1)?;
    let rng = &mut StdRng::from_os_rng();
    // The keys are random: the echo stands for every peer, so no peer has to hold the same ones.
    let group = MpcGroup::new(sign);
    let mpc_keys: Vec<Key> = group.held(0).iter().map(|_| rng.random()).collect();
    let public_parameter: Digest = rng.random();
    let operator = Operator {
        id: 0,
        public_parameter,
        sk: mpc_keys.clone(),
        k_ij: (0..n).map(|_| rng.random()).collect(),
    };
    let echoes: Vec<Arc<Echo>> = (0..n).map(|_| Arc::new(Echo(OnceLock::new()))).collect();
    let sinks = echoes.iter().enumerate();
    let sinks = sinks.map(|(j, echo)| (j != 0).then(|| echo.clone() as Arc<dyn FrameSink>));
    let (network, inboxes) = Network::new(0, sinks.collect());
    for (echo, inbox) in echoes.iter().zip(inboxes) {
        inbox.map(|inbox| echo.0.set(inbox));
    }
    let session = rng.random();
    let party = Party::new(
        group,
        &operator,
        &mpc_keys,
        network,
        Reshare::Collector,
        BATCH_SIZE,
        session,
    );
    // Each thread runs its batches on a runtime of its own. An echoed round never waits, so the tasks of one runtime
    // would not yield to each other.
    let (start, threads) = (Instant::now(), threads.max(1));
    let run = || -> Result<u64, String> {
        let runtime = runtime::Builder::new_current_thread().build();
        let runtime = runtime.map_err(|error| error.to_string())?;
        let mut batches = 0;
        while batches == 0 || start.elapsed() < duration {
            runtime.block_on(chain_batch(&party, &public_parameter))?;
            batches += 1;
        }
        Ok(batches)
    };
    let counts: Vec<Result<u64, String>> = thread::scope(|scope| {
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(run)).collect();
        let join = |worker: thread::ScopedJoinHandle<_>| worker.join().unwrap_or(Err("a batch panics".into()));
        workers.into_iter().map(join).collect()
    });
    let batches = counts.into_iter().sum::<Result<u64, String>>()?;
    let leaves = (3 * BATCH_SIZE as u64 * batches) as f64 / (3 * V + 1) as f64;
    Ok(DryRun {
        leaves_per_second: leaves / start.elapsed().as_secs_f64(),
        bytes_per_leaf: party.network.sent.load(Ordering::Relaxed) as f64 / leaves,
    })
}

/// One chain batch of the operator against its echo.
async fn chain_batch(party: &Party, public_parameter: &Digest) -> Result<(), String> {
    let mut channel = party.network.channel();
    let chain = |instance: usize| ((instance / V) as u32, instance % V);
    let addresses = |position| {
        let address = |instance| prf_address(chain(instance).0, chain(instance).1, position);
        (0..party.batch_size).map(address).collect()
    };
    let public = |step, instance: usize| {
        (instance < party.batch_size).then(|| hash_public(public_parameter, chain(instance).0, chain(instance).1, step))
    };
    match masked_batch(party, &mut channel, addresses, public).await {
        Err(error) if error == check::FAILED => Ok(()),
        Err(error) => Err(error),
        Ok(_) => Err("the echoed batch passes the check".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_operator_runs_its_batches_against_its_echo() {
        for n in [2, 3, 4, 5, 7] {
            let run = operator(n, 2, Duration::from_millis(1)).unwrap();
            assert!(
                run.leaves_per_second > 0.0 && run.leaves_per_second.is_finite(),
                "{n}: {run:?}"
            );
            // An AND gate sends one to two bits, and a leaf has 241 hashes of 36,992 gates.
            assert!((1.0e6..3.0e6).contains(&run.bytes_per_leaf), "{n}: {run:?}");
        }
        assert!(operator(0, 1, Duration::ZERO).is_err());
    }
}

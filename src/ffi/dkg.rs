//! The C ABI of one key ceremony over a transport of the host, which `include/tlxmss.h` declares.
//!
//! - [`tlxmss_dkg_new_ranges`] (and [`tlxmss_dkg_new`] for a prefix) runs [`dkg::keygen`] for one operator on a runtime of its own, as `serve` runs a `Keygen`
//!   session: on the network of a session number, with the threshold of the request, after the shape and
//!   acknowledgement-quorum checks, and only into a directory with no key.
//! - The host moves the frames. Each frame to a peer goes out through the callback `send_cb`, from any thread of the
//!   runtime, and the host passes each frame from a peer to [`tlxmss_dkg_deliver`], in the order the peer sent them. A
//!   frame is a tag and its words, and the host does not look inside it.
//! - [`tlxmss_dkg_peer_gone`] is the disconnection of a transport: the frames that arrived stay, later ones are
//!   dropped, and the ceremony counts the peer as aborted.
//! - The ceremony is the one of the TCP and in-memory transports: same session round, tags and vote.
//! - The ceremony writes the key share, the VRF seed and the MPC keys unencrypted to its staging directory, an explicit
//!   argument that must be on storage in RAM (tmpfs) or under encryption, and apart from the output directory, which
//!   [`tlxmss_dkg_new_ranges`] and [`tlxmss_dkg_export`] check. [`tlxmss_dkg_cleanup_staging`] wipes it and reports what
//!   it could not wipe.

use std::ffi::{c_char, c_void};
use std::panic::AssertUnwindSafe;
use std::path::{Path, PathBuf};
use std::slice;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use futures::FutureExt;
use rand::SeedableRng;
use rand::rngs::StdRng;
use tokio::runtime::{self, Runtime};

use crate::dkg::mpc::LANES;
use crate::dkg::mpc::reshare::Reshare;
use crate::dkg::{self, BATCH_SIZE, Settings};
use crate::ffi::{ERASURE, Error, FAILED, INVALID, PANIC, TlxmssRange, call, invalid, out, password, text};
use crate::keystore::Kdf;
use crate::node::net::{FrameSink, Inbox, Network};
use crate::node::serve::check_ack_quorum;
use crate::node::store;
use crate::prawns::Group;
use crate::ranges::Ranges;
use crate::signer;
use crate::wots::PUB_KEY_SIZE;

/// The ceremony is still running.
pub const RUNNING: u32 = 0;
/// The ceremony ended with a key.
pub const DONE: u32 = 1;
/// The ceremony failed; the call that reports it returns [`FAILED`] or [`PANIC`] with the reason.
pub const ABORTED: u32 = 2;

/// Sends one frame to `peer`. `words` is valid only during the call. It returns nonzero if the host takes the frame,
/// and 0 once the peer is gone. The library calls it from any thread of the ceremony, and during [`tlxmss_dkg_free`],
/// whose dropped channels send their abort frames; never after `tlxmss_dkg_free` returns.
pub type SendCallback =
    unsafe extern "C" fn(ctx: *mut c_void, peer: u32, tag: u64, words: *const u64, words_len: usize) -> i32;

/// The settings of a ceremony. A zero field takes its default. All operators must use the same `batch_size` and
/// `reshare`, which the session round checks.
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct TlxmssDkgSettings {
    /// The chains of a chain batch and the keys of a commitment batch, a multiple of 4; default 128.
    pub batch_size: u32,
    /// The batches in flight; default twice the available parallelism.
    pub concurrency: u32,
    /// The seconds the ceremony can take before this operator votes for its abort; default 86,400.
    pub time_limit_secs: u32,
    /// 0 or 1 for the collector mode of the reshare, 2 for the peer mode.
    pub reshare: u32,
    /// The worker threads of the runtime of the ceremony; default the available parallelism.
    pub threads: u32,
}

/// The outcome of a ceremony so far.
#[repr(C)]
pub struct TlxmssDkgResult {
    /// [`RUNNING`], [`DONE`] or [`ABORTED`].
    pub status: u32,
    /// 1 if the key has a VRF tree, whose root is in `vrf_root`.
    pub has_vrf_root: u32,
    /// The public key `P || root`, once done.
    pub public_key: [u8; PUB_KEY_SIZE],
    pub vrf_root: [u8; lean_vrf::VRF_VALUE_LEN],
}

/// The counters of a ceremony, for progress and metrics.
#[repr(C)]
#[derive(Default)]
pub struct TlxmssDkgStats {
    /// The bytes of the words of the frames that this operator sent, abort frames and headers excluded.
    pub bytes_sent: u64,
    /// The most rounds of a finished batch of the tree.
    pub rounds: u64,
    pub batches_done: u64,
    /// The batches of the tree, 0 until the seed generation and the session round end.
    pub batches_total: u64,
    /// The milliseconds from the start to the end of the ceremony, or to now while it runs.
    pub elapsed_ms: u64,
    pub status: u32,
}

/// A peer of the host: its callback, which the host promises to be callable from any thread.
struct HostSink {
    send: SendCallback,
    ctx: usize,
    peer: u32,
    gone: AtomicBool,
}

impl FrameSink for HostSink {
    fn send(&self, tag: u64, words: Vec<u64>) -> bool {
        if self.gone.load(Ordering::Acquire) {
            return false;
        }
        let taken = unsafe { (self.send)(self.ctx as *mut c_void, self.peer, tag, words.as_ptr(), words.len()) } != 0;
        if !taken {
            self.gone.store(true, Ordering::Release);
        }
        taken
    }
}

/// The outcome of the ceremony task: the reply of `keygen`, or its error code and text.
type Outcome = Option<Result<Vec<u8>, (i32, String)>>;

#[derive(Default)]
struct Shared {
    outcome: Mutex<Outcome>,
    ended: Condvar,
    elapsed: Mutex<Option<Duration>>,
}

/// The opaque handle of one ceremony.
pub struct TlxmssDkg {
    id: usize,
    network: Arc<Network>,
    inboxes: Vec<Option<Inbox>>,
    sinks: Vec<Option<Arc<HostSink>>>,
    shared: Arc<Shared>,
    start: Instant,
    runtime: Option<Runtime>,
}

impl Drop for TlxmssDkg {
    fn drop(&mut self) {
        // The runtime ends its tasks, whose dropped channels send their abort frames, before the handle goes.
        if let Some(runtime) = self.runtime.take() {
            drop(runtime);
        }
        for inbox in self.inboxes.iter().flatten() {
            inbox.disconnect();
        }
    }
}

fn ceremony_settings(settings: Option<&TlxmssDkgSettings>, t: usize) -> Result<(Settings, usize), Error> {
    let given = settings.copied().unwrap_or_default();
    let parallelism = std::thread::available_parallelism().map_or(1, |n| n.get());
    let or = |value: u32, default: usize| if value == 0 { default } else { value as usize };
    let batch_size = or(given.batch_size, BATCH_SIZE);
    if !batch_size.is_multiple_of(LANES) {
        return Err(invalid(&format!(
            "the batch size {batch_size} is not a multiple of {LANES}"
        )));
    }
    let reshare = match given.reshare {
        0 | 1 => Reshare::Collector,
        2 => Reshare::Peer,
        other => return Err(invalid(&format!("the reshare mode {other} is not 1 or 2"))),
    };
    let settings = Settings {
        threshold: Some(t),
        reshare,
        batch_size,
        concurrency: or(given.concurrency, 2 * parallelism),
        time_limit: Duration::from_secs(or(given.time_limit_secs, 86_400) as u64),
    };
    Ok((settings, or(given.threads, parallelism)))
}

unsafe fn handle<'a>(dkg: *const TlxmssDkg) -> Result<&'a TlxmssDkg, Error> {
    match dkg.is_null() {
        true => Err(invalid("the ceremony is null")),
        false => Ok(unsafe { &*dkg }),
    }
}

impl TlxmssDkg {
    fn peer(&self, peer: u32) -> Result<usize, Error> {
        let peer = peer as usize;
        match peer < self.network.n && peer != self.id {
            true => Ok(peer),
            false => Err(invalid(&format!(
                "{peer} is not a peer of operator {} of {}",
                self.id, self.network.n
            ))),
        }
    }

    /// The status of the outcome, and its error if it failed.
    fn result(&self, outcome: &Outcome, result: &mut TlxmssDkgResult) -> Result<(), Error> {
        *result = TlxmssDkgResult {
            status: RUNNING,
            has_vrf_root: 0,
            public_key: [0; PUB_KEY_SIZE],
            vrf_root: [0; lean_vrf::VRF_VALUE_LEN],
        };
        match outcome {
            None => Ok(()),
            Some(Ok(reply)) => {
                result.status = DONE;
                result.public_key.copy_from_slice(&reply[..PUB_KEY_SIZE]);
                if let Some(vrf_root) = reply.get(PUB_KEY_SIZE..PUB_KEY_SIZE + lean_vrf::VRF_VALUE_LEN) {
                    result.has_vrf_root = 1;
                    result.vrf_root.copy_from_slice(vrf_root);
                }
                Ok(())
            }
            Some(Err((code, reason))) => {
                result.status = ABORTED;
                Err(Error(*code, reason.clone()))
            }
        }
    }
}

/// Checks that the DKG supports a `t`-of-`n` key: the shapes with `m + 1 <= t <= n - m` (2-of-3, 3-of-4, 4-of-6, 4-of-7,
/// ...) and the accepted-gap shape 5-of-7; not 5-of-6.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_check_shape(n: u32, t: u32, err: *mut c_char, err_len: usize) -> i32 {
    unsafe {
        call(err, err_len, || {
            let group = Group::shape(n as usize, t as usize).map_err(|reason| invalid(&reason))?;
            check_ack_quorum(group.n, group.t, None).map_err(|reason| invalid(&reason))?;
            Ok(())
        })
    }
}

/// Measures the leaves per second that this machine hashes as one operator of `n`, the bytes that it sends for each
/// leaf, and the leaves and the rounds of a chain batch, for about `millis` milliseconds. It runs the chain batches of [`crate::dkg::dry_run`] against an echo, so
/// it needs no peer and writes no file.
///
/// - `n` is 2 to [`crate::dkg::dry_run::MAX_OPERATORS`], else the call returns [`INVALID`]. The dry run takes the least
///   threshold of `n`.
/// - It runs on `threads` threads, on all cores at 0, and on at most one thread for each core.
/// - The call blocks and cannot be stopped. Each thread runs at least one batch, so it can take longer than `millis`.
/// - A batch that fails returns [`FAILED`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_dry_run(
    n: u32,
    threads: u32,
    millis: u64,
    leaves_per_second: *mut f64,
    bytes_per_leaf: *mut f64,
    leaves_per_batch: *mut f64,
    rounds_per_batch: *mut u64,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            if leaves_per_second.is_null()
                || bytes_per_leaf.is_null()
                || leaves_per_batch.is_null()
                || rounds_per_batch.is_null()
            {
                return Err(invalid("the result is null"));
            }
            dkg::dry_run::check_operators(n as usize).map_err(|reason| invalid(&reason))?;
            let threads = match threads {
                0 => std::thread::available_parallelism().map_or(1, |n| n.get()),
                threads => threads as usize,
            };
            let run = dkg::dry_run::operator(n as usize, threads, Duration::from_millis(millis));
            let run = run.map_err(|reason| Error(FAILED, reason))?;
            (*leaves_per_second, *bytes_per_leaf) = (run.leaves_per_second, run.bytes_per_leaf);
            (*leaves_per_batch, *rounds_per_batch) = (run.leaves_per_batch, run.rounds_per_batch);
            Ok(())
        })
    }
}

/// The sizes of a ceremony of the leaves of some ranges, for a preflight before it starts.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TlxmssDkgSizes {
    /// The leaves of the ranges.
    pub leaves: u64,
    /// The bytes of the tree that the ceremony writes to the staging directory: 4,820 for each leaf and 20 for each
    /// stored node. The key share and the other staged files are a few kilobytes more.
    pub staged_tree_bytes: u64,
    /// The bytes of the public cache that the export writes to the output directory.
    pub cache_bytes: u64,
    /// The MPC batches: `ceil(72 leaves / batch_size)` chain batches, then `ceil(leaves / batch_size)` commitment
    /// batches.
    pub chain_batches: u64,
    pub commitment_batches: u64,
}

/// The sizes of a ceremony of the leaves `ranges` (`range_count` entries, as [`tlxmss_dkg_new_ranges`] takes them) at
/// `batch_size` (0 for the default) to `*sizes`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_sizes(
    ranges: *const TlxmssRange,
    range_count: usize,
    batch_size: u32,
    sizes: *mut TlxmssDkgSizes,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            if ranges.is_null() || range_count == 0 || sizes.is_null() {
                return Err(invalid("the ranges are empty or sizes is null"));
            }
            let ranges = slice::from_raw_parts(ranges, range_count);
            let ranges = Ranges::new(ranges.iter().map(|range| (range.first, range.last)).collect())
                .map_err(|reason| invalid(&reason))?;
            let batch = if batch_size == 0 {
                BATCH_SIZE as u64
            } else {
                u64::from(batch_size)
            };
            let leaves = ranges.count();
            *sizes = TlxmssDkgSizes {
                leaves,
                staged_tree_bytes: crate::node::store::Tree::size(&ranges),
                cache_bytes: crate::cache::keys_start(ranges.as_slice().len()) as u64
                    + crate::cache::KEY_SIZE as u64 * leaves,
                chain_batches: (crate::wots::V as u64 * leaves).div_ceil(batch),
                commitment_batches: leaves.div_ceil(batch),
            };
            Ok(())
        })
    }
}

/// Starts the ceremony of operator `id` of `n` for a `t`-of-`n` key of the first `leaves` keys, a power of two: the
/// convenience of [`tlxmss_dkg_new_ranges`] for the prefix `[(0, leaves - 1)]`, whose ceremony and key keep the bytes of
/// the time before the ranges.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_new(
    id: u32,
    n: u32,
    t: u32,
    leaves: u32,
    vrf_slots: u32,
    session: u32,
    staging_dir: *const c_char,
    output_dir: *const c_char,
    settings: *const TlxmssDkgSettings,
    send_cb: Option<SendCallback>,
    cb_ctx: *mut c_void,
    out: *mut *mut TlxmssDkg,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            if leaves == 0 || !leaves.is_power_of_two() {
                return Err(invalid(&format!("the leaves {leaves} are not a power of two")));
            }
            let ranges = Ranges::prefix(leaves).map_err(|reason| invalid(&reason))?;
            let settings = settings.as_ref();
            new(
                id,
                n,
                t,
                ranges,
                vrf_slots,
                session,
                staging_dir,
                output_dir,
                settings,
                send_cb,
                cb_ctx,
                out,
            )
        })
    }
}

/// Starts the ceremony of operator `id` of `n` for a `t`-of-`n` key of the leaves `ranges` (`range_count` entries:
/// sorted, disjoint, at most 16 after adjacent ones merge, at most 2^31 leaves in all), with a VRF tree over
/// `vrf_slots` slots (none at 0), in session `session` (at least 1, the same at all operators and new for each
/// ceremony that the operators run on one transport). All operators must pass the same ranges; the session round
/// aborts otherwise. It writes the key share to `staging_dir`, which must hold no key, and puts the handle in `*out`.
/// `settings` may be null.
///
/// `staging_dir` holds the key share, the VRF seed and the MPC keys unencrypted: put it on storage in RAM (tmpfs) or
/// under encryption. It must be apart from `output_dir`, where the keystore and the cache go and which the operator
/// keeps and backs up: neither may be the other or inside it ([`INVALID`] otherwise). It is made, readable only by its
/// owner, if it does not exist.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_new_ranges(
    id: u32,
    n: u32,
    t: u32,
    ranges: *const TlxmssRange,
    range_count: usize,
    vrf_slots: u32,
    session: u32,
    staging_dir: *const c_char,
    output_dir: *const c_char,
    settings: *const TlxmssDkgSettings,
    send_cb: Option<SendCallback>,
    cb_ctx: *mut c_void,
    out: *mut *mut TlxmssDkg,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            if ranges.is_null() || range_count == 0 {
                return Err(invalid("the ranges are empty"));
            }
            let ranges = slice::from_raw_parts(ranges, range_count);
            let ranges = Ranges::new(ranges.iter().map(|range| (range.first, range.last)).collect())
                .map_err(|reason| invalid(&reason))?;
            let settings = settings.as_ref();
            new(
                id,
                n,
                t,
                ranges,
                vrf_slots,
                session,
                staging_dir,
                output_dir,
                settings,
                send_cb,
                cb_ctx,
                out,
            )
        })
    }
}

/// The body of [`tlxmss_dkg_new`] and [`tlxmss_dkg_new_ranges`].
#[allow(clippy::too_many_arguments)]
unsafe fn new(
    id: u32,
    n: u32,
    t: u32,
    ranges: Ranges,
    vrf_slots: u32,
    session: u32,
    staging_dir: *const c_char,
    output_dir: *const c_char,
    settings: Option<&TlxmssDkgSettings>,
    send_cb: Option<SendCallback>,
    cb_ctx: *mut c_void,
    out: *mut *mut TlxmssDkg,
) -> Result<(), Error> {
    unsafe {
        {
            let dir = PathBuf::from(text(staging_dir, "staging_dir")?);
            let output = PathBuf::from(text(output_dir, "output_dir")?);
            let send = send_cb.ok_or_else(|| invalid("send_cb is null"))?;
            if out.is_null() {
                return Err(invalid("out is null"));
            }
            let (id, n, t) = (id as usize, n as usize, t as usize);
            if id >= n {
                return Err(invalid(&format!("operator {id} is not one of {n}")));
            }
            if session == 0 {
                return Err(invalid("session 0 carries the announcements of serve; start at 1"));
            }
            // The checks of `Server::run` before a key ceremony.
            let group = Group::shape(n, t).map_err(|reason| invalid(&reason))?;
            check_ack_quorum(n, group.t, None).map_err(|reason| invalid(&reason))?;
            dkg::check_staging(&dir, &output).map_err(|reason| invalid(&reason))?;
            if store::key_exists(&dir) {
                return Err(Error(INVALID, format!("{} holds a key", dir.display())));
            }
            let (settings, threads) = ceremony_settings(settings, group.t)?;
            parallel::init();
            let sinks: Vec<Option<Arc<HostSink>>> = (0..n)
                .map(|j| {
                    (j != id).then(|| {
                        Arc::new(HostSink {
                            send,
                            ctx: cb_ctx as usize,
                            peer: j as u32,
                            gone: AtomicBool::new(false),
                        })
                    })
                })
                .collect();
            let frame_sinks = sinks
                .iter()
                .map(|sink| sink.clone().map(|sink| sink as Arc<dyn FrameSink>))
                .collect();
            let (network, inboxes) = Network::new(id, frame_sinks);
            let runtime = runtime::Builder::new_multi_thread()
                .worker_threads(threads)
                .thread_name(format!("tlxmss-dkg-{id}"))
                .enable_all()
                .build()
                .map_err(|error| Error(PANIC, format!("start the runtime: {error}")))?;
            let shared = Arc::new(Shared::default());
            let start = Instant::now();
            {
                let (shared, network) = (shared.clone(), network.session(session));
                runtime.spawn(async move {
                    let mut rng = StdRng::from_os_rng();
                    let keygen = dkg::keygen(&dir, &network, &ranges, vrf_slots, &settings, &mut rng);
                    let outcome = match AssertUnwindSafe(keygen).catch_unwind().await {
                        Ok(Ok(reply)) => Ok(reply),
                        Ok(Err(reason)) if reason.starts_with(dkg::ERASURE) => Err((ERASURE, reason)),
                        Ok(Err(reason)) => Err((FAILED, reason)),
                        Err(panic) => Err((PANIC, panic_text(&*panic))),
                    };
                    *shared.elapsed.lock().unwrap() = Some(start.elapsed());
                    *shared.outcome.lock().unwrap() = Some(outcome);
                    shared.ended.notify_all();
                });
            }
            *out = Box::into_raw(Box::new(TlxmssDkg {
                id,
                network,
                inboxes,
                sinks,
                shared,
                start,
                runtime: Some(runtime),
            }));
            Ok(())
        }
    }
}

fn panic_text(panic: &(dyn std::any::Any + Send)) -> String {
    panic
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| panic.downcast_ref::<&str>().map(|text| text.to_string()))
        .unwrap_or_else(|| "a panic".into())
}

/// Passes a frame from `peer` to the ceremony. The host calls it in the order in which the peer sent the frames.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_deliver(
    dkg: *const TlxmssDkg,
    peer: u32,
    tag: u64,
    words: *const u64,
    words_len: usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let dkg = handle(dkg)?;
            let peer = dkg.peer(peer)?;
            let words = match (words.is_null(), words_len) {
                (_, 0) => vec![],
                (true, _) => return Err(invalid("words is null")),
                (false, _) => slice::from_raw_parts(words, words_len).to_vec(),
            };
            dkg.inboxes[peer].as_ref().unwrap().deliver(tag, words);
            Ok(())
        })
    }
}

/// Tells the ceremony that `peer` is gone: the frames that it delivered stay, later ones are dropped, no frame goes to
/// it, and a round that waits for it fails.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_peer_gone(
    dkg: *const TlxmssDkg,
    peer: u32,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let dkg = handle(dkg)?;
            let peer = dkg.peer(peer)?;
            dkg.sinks[peer].as_ref().unwrap().gone.store(true, Ordering::Release);
            dkg.inboxes[peer].as_ref().unwrap().disconnect();
            Ok(())
        })
    }
}

/// Writes the outcome so far to `*result`. It returns [`OK`](crate::ffi::OK) while the ceremony runs and once it is done, and the error
/// of the ceremony, [`FAILED`] or [`PANIC`] with its reason, once it failed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_poll(
    dkg: *const TlxmssDkg,
    result: *mut TlxmssDkgResult,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let dkg = handle(dkg)?;
            let result = result.as_mut().ok_or_else(|| invalid("result is null"))?;
            let outcome = dkg.shared.outcome.lock().unwrap();
            dkg.result(&outcome, result)
        })
    }
}

/// As [`tlxmss_dkg_poll`], after waiting up to `timeout_ms` milliseconds for the end of the ceremony.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_wait(
    dkg: *const TlxmssDkg,
    timeout_ms: u64,
    result: *mut TlxmssDkgResult,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let dkg = handle(dkg)?;
            let result = result.as_mut().ok_or_else(|| invalid("result is null"))?;
            let outcome = dkg.shared.outcome.lock().unwrap();
            let (outcome, _) = dkg
                .shared
                .ended
                .wait_timeout_while(outcome, Duration::from_millis(timeout_ms), |outcome| outcome.is_none())
                .unwrap();
            dkg.result(&outcome, result)
        })
    }
}

/// Writes the counters of the ceremony to `*stats`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_stats(
    dkg: *const TlxmssDkg,
    stats: *mut TlxmssDkgStats,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let dkg = handle(dkg)?;
            let stats = stats.as_mut().ok_or_else(|| invalid("stats is null"))?;
            let progress = &dkg.network.progress;
            let elapsed = dkg
                .shared
                .elapsed
                .lock()
                .unwrap()
                .unwrap_or_else(|| dkg.start.elapsed());
            let status = match &*dkg.shared.outcome.lock().unwrap() {
                None => RUNNING,
                Some(Ok(_)) => DONE,
                Some(Err(_)) => ABORTED,
            };
            *stats = TlxmssDkgStats {
                bytes_sent: dkg.network.sent.load(Ordering::Relaxed),
                rounds: progress.rounds.load(Ordering::Relaxed),
                batches_done: progress.batches_done.load(Ordering::Relaxed),
                batches_total: progress.batches_total.load(Ordering::Relaxed),
                elapsed_ms: elapsed.as_millis() as u64,
                status,
            };
            Ok(())
        })
    }
}

/// Stops the ceremony, if it runs, and frees the handle. The callback may run during the call, never after. A null
/// handle is fine.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_free(dkg: *mut TlxmssDkg) {
    if !dkg.is_null() {
        let _ = std::panic::catch_unwind(AssertUnwindSafe(|| drop(unsafe { Box::from_raw(dkg) })));
    }
}

/// The key derivation of [`tlxmss_dkg_export`]: scrypt with `N = 2^param` (default 18, r = 8, p = 1).
pub const KDF_SCRYPT: u32 = 0;
/// PBKDF2-SHA256 with `c = param` (default 262,144).
pub const KDF_PBKDF2: u32 = 1;

/// Writes the key share of the staging directory `dir` of a finished ceremony to a keystore under `password`, and its
/// public cache to `cache`, as `tlxmss export` does. `kdf_param` 0 takes the default of `kdf`. It writes the 40-byte
/// public key to `public_key` if it is not null. The folders of `keystore` and `cache` must be apart from `dir`, as in
/// [`tlxmss_dkg_new_ranges`]. The password is a byte buffer that the caller owns and wipes. The keystore has no
/// `layout`; [`tlxmss_dkg_export_layout`] sets one.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn tlxmss_dkg_export(
    dir: *const c_char,
    password: *const u8,
    password_len: usize,
    kdf: u32,
    kdf_param: u32,
    chain_id: u32,
    keystore: *const c_char,
    cache: *const c_char,
    public_key: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        tlxmss_dkg_export_layout(
            dir,
            password,
            password_len,
            kdf,
            kdf_param,
            chain_id,
            std::ptr::null(),
            keystore,
            cache,
            public_key,
            std::ptr::null_mut(),
            err,
            err_len,
        )
    }
}

/// As [`tlxmss_dkg_export`], with `layout` (null for none) as the keystore's `layout`: the name and version of the
/// leaf layout the key was made for, such as `gasper-v0`. It writes the SSZ `hash_tree_root` of the cache, which the
/// keystore carries as `cache.hash_tree_root`, to `cache_root` (32 bytes) if it is not null: computed in the pass that
/// wrote the cache and its SHA-256, from the same bytes.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn tlxmss_dkg_export_layout(
    dir: *const c_char,
    password: *const u8,
    password_len: usize,
    kdf: u32,
    kdf_param: u32,
    chain_id: u32,
    layout: *const c_char,
    keystore: *const c_char,
    cache: *const c_char,
    public_key: *mut u8,
    cache_root: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let (dir, password) = (text(dir, "dir")?, self::password(password, password_len)?);
            let layout = match layout.is_null() {
                true => None,
                false => Some(text(layout, "layout")?),
            };
            let (keystore, cache) = (text(keystore, "keystore")?, text(cache, "cache")?);
            for output in [keystore, cache] {
                let folder = Path::new(output).parent().unwrap_or(Path::new("."));
                let folder = if folder.as_os_str().is_empty() {
                    Path::new(".")
                } else {
                    folder
                };
                dkg::check_staging(Path::new(dir), folder).map_err(|reason| invalid(&reason))?;
            }
            let kdf = kdf_of(kdf, kdf_param)?;
            let chain_id = chain_id_of(chain_id)?;
            if !store::key_exists(Path::new(dir)) {
                return Err(Error(INVALID, format!("{dir} holds no key")));
            }
            let written = signer::export_layout(
                Path::new(dir),
                password,
                kdf,
                chain_id,
                layout,
                Path::new(keystore),
                Path::new(cache),
            )
            .map_err(|reason| Error(FAILED, reason))?;
            let public = written.public().map_err(|reason| Error(FAILED, reason))?;
            if !public_key.is_null() {
                out(public_key, PUB_KEY_SIZE, "public_key")?.copy_from_slice(&public.pubkey);
            }
            if !cache_root.is_null() {
                let root = public.cache.hash_tree_root.expect("an export computes the cache root");
                out(cache_root, 32, "cache_root")?.copy_from_slice(&root);
            }
            Ok(())
        })
    }
}

/// The keystore `chain_id` of a C `chain_id`, refused outside ERC-8519's `1..2^31`.
pub(super) fn chain_id_of(chain_id: u32) -> Result<u32, Error> {
    match (1..=crate::keystore::MAX_CHAIN_ID).contains(&chain_id) {
        true => Ok(chain_id),
        false => Err(invalid(&format!("chain_id {chain_id} is not in 1..2^31"))),
    }
}

/// The key derivation of a C `kdf` and `kdf_param`, 0 taking the default parameter.
pub(super) fn kdf_of(kdf: u32, kdf_param: u32) -> Result<Kdf, Error> {
    match (kdf, kdf_param) {
        (KDF_SCRYPT, 0) => Ok(Kdf::default()),
        (KDF_SCRYPT, log_n) if log_n < 64 => Ok(Kdf::Scrypt {
            log_n: log_n as u8,
            r: 8,
            p: 1,
        }),
        (KDF_PBKDF2, 0) => Ok(Kdf::Pbkdf2 { c: 262_144 }),
        (KDF_PBKDF2, c) => Ok(Kdf::Pbkdf2 { c }),
        _ => Err(invalid(&format!(
            "the key derivation {kdf} with {kdf_param} is unknown"
        ))),
    }
}

/// Wipes the staging directory of a ceremony after [`tlxmss_dkg_free`]: it overwrites each file of the key share with
/// zeros, syncs and removes it, and leaves the directory empty ([`store::cleanup_staging`]). [`OK`](crate::ffi::OK) once all is wiped
/// or the directory does not exist; [`ERASURE`] with every failure otherwise, as a file that may still hold secrets;
/// [`INVALID`] for a directory that holds anything a ceremony does not write, which it leaves untouched. The overwrite
/// cannot reach copies that a copy-on-write file system, a snapshot or a flash device keeps: the storage requirement
/// of the staging directory is what protects those.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_dkg_cleanup_staging(
    staging_dir: *const c_char,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let dir = Path::new(text(staging_dir, "staging_dir")?);
            store::cleanup_staging(dir).map_err(|cleanup| match cleanup {
                store::Cleanup::NotStaging(reason) => invalid(&reason),
                store::Cleanup::Failed(reason) => Error(ERASURE, reason),
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::wots::{MESSAGE_LEN, Message};
    use std::ffi::CString;
    use std::fs;
    use std::ptr::{null, null_mut};
    use std::sync::RwLock;
    use std::thread;

    use ::lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};

    use crate::ffi::dkg::*;
    use crate::ffi::{
        BUFFER, ERASURE, FAILED, INVALID, OK, OPEN_PROVISION, REFUSED, tlxmss_round1_share, tlxmss_signer_free,
        tlxmss_signer_info, tlxmss_signer_open, tlxmss_signer_ranges,
    };
    use crate::node::store::tests::{TempDir, temp_dir, temp_dirs};
    use crate::steps::{Mode, Signer, StepError};
    use crate::wots::Digest;

    /// A host that wires the handles of one process to each other through their callbacks, as a transport would.
    struct Hub {
        /// The handle of each operator, 0 before it exists and after it is freed.
        slots: Vec<RwLock<usize>>,
        /// Set once every handle exists, so a callback waits for its peer as a transport would buffer.
        started: (Mutex<bool>, Condvar),
    }

    struct Context {
        hub: Arc<Hub>,
        id: u32,
    }

    unsafe extern "C" fn send(ctx: *mut c_void, peer: u32, tag: u64, words: *const u64, words_len: usize) -> i32 {
        let context = unsafe { &*(ctx as *const Context) };
        let (started, all) = &context.hub.started;
        drop(all.wait_while(started.lock().unwrap(), |started| !*started).unwrap());
        let slot = context.hub.slots[peer as usize].read().unwrap();
        if *slot == 0 {
            return 0;
        }
        let code = unsafe {
            tlxmss_dkg_deliver(
                *slot as *const TlxmssDkg,
                context.id,
                tag,
                words,
                words_len,
                null_mut(),
                0,
            )
        };
        assert_eq!(code, OK);
        1
    }

    struct Ceremony {
        hub: Arc<Hub>,
        contexts: Vec<Context>,
        dirs: Vec<TempDir>,
    }

    fn error_text(buffer: &[u8]) -> String {
        let end = buffer.iter().position(|&b| b == 0).unwrap_or(buffer.len());
        String::from_utf8_lossy(&buffer[..end]).into_owned()
    }

    fn test_settings(batch_size: u32) -> TlxmssDkgSettings {
        TlxmssDkgSettings {
            batch_size,
            concurrency: 2,
            threads: 2,
            ..TlxmssDkgSettings::default()
        }
    }

    impl Ceremony {
        /// Starts the ceremonies of `n` operators at `t`, one handle each, through `tlxmss_dkg_new` for a power-of-two
        /// prefix and `tlxmss_dkg_new_ranges` for other ranges.
        fn start(n: usize, t: usize, ranges: &[(u32, u32)], vrf_slots: u32, settings: TlxmssDkgSettings) -> Ceremony {
            let prefix = match ranges {
                [(0, last)] if (last + 1).is_power_of_two() => Some(last + 1),
                _ => None,
            };
            let ranges: Vec<TlxmssRange> = ranges
                .iter()
                .map(|&(first, last)| TlxmssRange { first, last })
                .collect();
            let hub = Arc::new(Hub {
                slots: (0..n).map(|_| RwLock::new(0)).collect(),
                started: (Mutex::new(false), Condvar::new()),
            });
            let contexts: Vec<Context> = (0..n)
                .map(|id| Context {
                    hub: hub.clone(),
                    id: id as u32,
                })
                .collect();
            let dirs = temp_dirs(n);
            for (id, dir) in dirs.iter().enumerate() {
                let (dir, output, mut handle, mut err) = (
                    CString::new(dir.join("op").to_str().unwrap()).unwrap(),
                    CString::new(dir.join("out").to_str().unwrap()).unwrap(),
                    null_mut(),
                    [0u8; 256],
                );
                let ctx = &contexts[id] as *const Context as *mut c_void;
                let (id32, n32, t32, err_ptr) = (id as u32, n as u32, t as u32, err.as_mut_ptr() as *mut c_char);
                let code = unsafe {
                    match prefix {
                        Some(leaves) => tlxmss_dkg_new(
                            id32,
                            n32,
                            t32,
                            leaves,
                            vrf_slots,
                            1,
                            dir.as_ptr(),
                            output.as_ptr(),
                            &settings,
                            Some(send),
                            ctx,
                            &mut handle,
                            err_ptr,
                            err.len(),
                        ),
                        None => tlxmss_dkg_new_ranges(
                            id32,
                            n32,
                            t32,
                            ranges.as_ptr(),
                            ranges.len(),
                            vrf_slots,
                            1,
                            dir.as_ptr(),
                            output.as_ptr(),
                            &settings,
                            Some(send),
                            ctx,
                            &mut handle,
                            err_ptr,
                            err.len(),
                        ),
                    }
                };
                assert_eq!(code, OK, "{}", error_text(&err));
                *hub.slots[id].write().unwrap() = handle as usize;
            }
            *hub.started.0.lock().unwrap() = true;
            hub.started.1.notify_all();
            Ceremony { hub, contexts, dirs }
        }

        fn handle(&self, id: usize) -> *const TlxmssDkg {
            *self.hub.slots[id].read().unwrap() as *const TlxmssDkg
        }

        fn wait(&self, id: usize) -> (i32, TlxmssDkgResult, String) {
            let mut result = TlxmssDkgResult {
                status: 9,
                has_vrf_root: 0,
                public_key: [0; PUB_KEY_SIZE],
                vrf_root: [0; lean_vrf::VRF_VALUE_LEN],
            };
            let mut err = [0u8; 256];
            let code = unsafe {
                tlxmss_dkg_wait(
                    self.handle(id),
                    600_000,
                    &mut result,
                    err.as_mut_ptr() as *mut c_char,
                    err.len(),
                )
            };
            (code, result, error_text(&err))
        }

        fn stats(&self, id: usize) -> TlxmssDkgStats {
            let mut stats = TlxmssDkgStats::default();
            assert_eq!(
                unsafe { tlxmss_dkg_stats(self.handle(id), &mut stats, null_mut(), 0) },
                OK
            );
            stats
        }

        /// Frees the handle of `id` after the hub forgets it, so no callback reaches it any more.
        fn free(&self, id: usize) {
            let handle = std::mem::take(&mut *self.hub.slots[id].write().unwrap());
            unsafe { tlxmss_dkg_free(handle as *mut TlxmssDkg) };
        }
    }

    impl Drop for Ceremony {
        fn drop(&mut self) {
            for id in 0..self.contexts.len() {
                self.free(id);
            }
        }
    }

    fn export(dir: &Path, out: &Path) -> (PathBuf, PathBuf, [u8; PUB_KEY_SIZE]) {
        let (keystore, cache) = (out.join("keystore.json"), out.join("cache.ssz"));
        let text = |path: &Path| CString::new(path.to_str().unwrap()).unwrap();
        let (dir, keystore_c, cache_c) = (text(dir), text(&keystore), text(&cache));
        let (mut public_key, mut err) = ([0; PUB_KEY_SIZE], [0u8; 256]);
        let code = unsafe {
            tlxmss_dkg_export(
                dir.as_ptr(),
                b"pq".as_ptr(),
                2,
                KDF_PBKDF2,
                1000,
                1,
                keystore_c.as_ptr(),
                cache_c.as_ptr(),
                public_key.as_mut_ptr(),
                err.as_mut_ptr() as *mut c_char,
                err.len(),
            )
        };
        assert_eq!(code, OK, "{}", error_text(&err));
        (keystore, cache, public_key)
    }

    /// The signature of `root` at `leaf` by the steps of `quorum`.
    fn sign(signers: &[Signer], leaf: u32, root: &Message, quorum: &[usize]) -> Vec<u8> {
        let context = [7; 32];
        let round1: Vec<Digest> = quorum
            .iter()
            .map(|&j| signers[j].round1_share(leaf, quorum, &context).unwrap())
            .collect();
        let rho = signers[quorum[0]].combine_round1(leaf, quorum, &round1).unwrap();
        let round2: Vec<Vec<u8>> = quorum
            .iter()
            .map(|&j| signers[j].round2_shares(leaf, root, quorum, &rho).unwrap())
            .collect();
        let round2: Vec<&[u8]> = round2.iter().map(Vec::as_slice).collect();
        signers[quorum[0]]
            .combine_round2(leaf, root, quorum, &rho, &round2)
            .unwrap()
            .to_vec()
    }

    fn upstream_verify(public_key: &[u8; PUB_KEY_SIZE], message: &Message, signature: &[u8]) -> bool {
        let public_key = LeanXmssPublicKey::from_bytes(public_key);
        let signature = LeanXmssSignature::from_bytes(signature.try_into().unwrap());
        ::lean_xmss::verify(&public_key, message, &signature)
    }

    /// Runs a ceremony of 16 keys through the handles, exports each share and signs with the quorums.
    fn a_ceremony_through_callbacks_gives_keys_that_sign(n: usize, t: usize, quorums: &[&[usize]]) {
        let ceremony = Ceremony::start(n, t, &[(0, 15)], 16, test_settings(0));
        let results: Vec<_> = (0..n).map(|id| ceremony.wait(id)).collect();
        for (code, result, err) in &results {
            assert_eq!((*code, result.status), (OK, DONE), "{err}");
            assert_eq!(result.has_vrf_root, 1);
            assert_eq!(result.public_key, results[0].1.public_key);
            assert_eq!(result.vrf_root, results[0].1.vrf_root);
        }
        for id in 0..n {
            let stats = ceremony.stats(id);
            assert_eq!(stats.status, DONE);
            assert!(stats.bytes_sent > 0 && stats.rounds > 0);
            // 16 keys of 80 chains in batches of 128 chains, then one commitment batch.
            assert_eq!((stats.batches_done, stats.batches_total), (11, 11));
        }
        let out = temp_dir();
        let exported: Vec<_> = (0..n)
            .map(|id| {
                let dir = out.join(format!("export{id}"));
                fs::create_dir(&dir).unwrap();
                export(&ceremony.dirs[id].join("op"), &dir)
            })
            .collect();
        let cache = fs::read(&exported[0].1).unwrap();
        for (_, path, public_key) in &exported {
            assert_eq!(*public_key, results[0].1.public_key);
            assert_eq!(fs::read(path).unwrap(), cache, "the caches differ");
        }
        let signers: Vec<Signer> = exported
            .iter()
            .enumerate()
            .map(|(id, (keystore, cache, _))| {
                Signer::open(
                    keystore,
                    "pq",
                    cache,
                    &out.join(format!("records{id}")),
                    Mode::Provision,
                )
                .unwrap()
            })
            .collect();
        for (leaf, quorum) in quorums.iter().enumerate() {
            let message = [leaf as u8 + 1; MESSAGE_LEN];
            let signature = sign(&signers, leaf as u32, &message, quorum);
            assert!(upstream_verify(&results[0].1.public_key, &message, &signature));
            assert!(!upstream_verify(
                &results[0].1.public_key,
                &[0; MESSAGE_LEN],
                &signature
            ));
        }
    }

    #[test]
    fn a_2_of_3_ceremony_through_callbacks_gives_keys_that_sign() {
        a_ceremony_through_callbacks_gives_keys_that_sign(3, 2, &[&[0, 1], &[1, 2], &[0, 2]]);
    }

    #[test]
    fn a_3_of_4_ceremony_through_callbacks_gives_keys_that_sign() {
        a_ceremony_through_callbacks_gives_keys_that_sign(4, 3, &[&[0, 1, 2], &[1, 2, 3], &[0, 1, 3]]);
    }

    /// A 2-of-3 ceremony of three ranges of 4 leaves through `tlxmss_dkg_new_ranges`: the keys sign at a leaf of each
    /// range, refuse a leaf in a gap, and `tlxmss_signer_ranges` gives the ranges.
    #[test]
    fn a_ceremony_of_several_ranges_through_callbacks_gives_keys_that_sign_in_each_range() {
        let ranges = [(0, 3), ((1 << 24) + 100, (1 << 24) + 103), (1 << 30, (1 << 30) + 3)];
        let ceremony = Ceremony::start(3, 2, &ranges, 0, test_settings(0));
        let results: Vec<_> = (0..3).map(|id| ceremony.wait(id)).collect();
        for (code, result, err) in &results {
            assert_eq!(
                (*code, result.status, result.public_key),
                (OK, DONE, results[0].1.public_key),
                "{err}"
            );
        }
        // 12 keys of 80 chains in batches of 128 chains, then one commitment batch.
        assert_eq!(ceremony.stats(0).batches_total, 9);
        let out = temp_dir();
        let exported: Vec<_> = (0..3)
            .map(|id| {
                let dir = out.join(format!("export{id}"));
                fs::create_dir(&dir).unwrap();
                export(&ceremony.dirs[id].join("op"), &dir)
            })
            .collect();
        let signers: Vec<Signer> = exported
            .iter()
            .enumerate()
            .map(|(id, (keystore, cache, _))| {
                Signer::open(
                    keystore,
                    "pq",
                    cache,
                    &out.join(format!("records{id}")),
                    Mode::Provision,
                )
                .unwrap()
            })
            .collect();
        let public_key = results[0].1.public_key;
        for (leaf, quorum) in [(1, [0, 1]), ((1 << 24) + 103, [1, 2]), (1 << 30, [0, 2])] {
            let message = [leaf as u8 ^ 0x5a; MESSAGE_LEN];
            let signature = sign(&signers, leaf, &message, &quorum);
            assert_eq!(crate::wots::signature_leaf(&signature), Some(leaf));
            assert!(upstream_verify(&public_key, &message, &signature));
        }
        for gap in [4, (1 << 24) + 99, (1 << 24) + 104, (1 << 30) + 4] {
            let refused = signers[0].round1_share(gap, &[0, 1], &[7; 32]);
            assert_eq!(refused, Err(StepError::Refused(format!("leaf {gap} has no key"))));
        }
        // The C ABI gives the ranges of the key, and the count of its leaves.
        let text = |path: &Path| CString::new(path.to_str().unwrap()).unwrap();
        let (keystore, cache, _) = &exported[0];
        let (keystore, cache, records) = (text(keystore), text(cache), text(&out.join("records-c")));
        let mut handle = null_mut();
        let code = unsafe {
            tlxmss_signer_open(
                keystore.as_ptr(),
                b"pq".as_ptr(),
                2,
                cache.as_ptr(),
                records.as_ptr(),
                OPEN_PROVISION,
                &mut handle,
                null_mut(),
                0,
            )
        };
        assert_eq!(code, OK);
        let (mut held, mut len) = ([TlxmssRange { first: 9, last: 9 }; 16], 0);
        assert_eq!(
            unsafe { tlxmss_signer_ranges(handle, held.as_mut_ptr(), 2, &mut len, null_mut(), 0) },
            BUFFER
        );
        assert_eq!(len, 3);
        assert_eq!(
            unsafe { tlxmss_signer_ranges(handle, held.as_mut_ptr(), 16, &mut len, null_mut(), 0) },
            OK
        );
        let held: Vec<(u32, u32)> = held[..len].iter().map(|range| (range.first, range.last)).collect();
        assert_eq!(held, ranges);
        let (mut id, mut threshold, mut operators, mut leaves, mut pk) = (0, 0, 0, 0, [0; PUB_KEY_SIZE]);
        let code = unsafe {
            tlxmss_signer_info(
                handle,
                &mut id,
                &mut threshold,
                &mut operators,
                &mut leaves,
                pk.as_mut_ptr(),
                null_mut(),
                0,
            )
        };
        assert_eq!((code, threshold, operators, leaves, pk), (OK, 2, 3, 12, public_key));
        let mut share = [0; crate::wots::N];
        let quorum = [0u32, 1];
        let code = unsafe {
            tlxmss_round1_share(
                handle,
                4,
                quorum.as_ptr(),
                2,
                [7; 32].as_ptr(),
                share.as_mut_ptr(),
                null_mut(),
                0,
            )
        };
        assert_eq!(code, REFUSED);
        unsafe { tlxmss_signer_free(handle) };
    }

    /// Ranges that overlap are refused before any ceremony starts.
    #[test]
    fn overlapping_ranges_are_refused() {
        let ranges = [TlxmssRange { first: 0, last: 7 }, TlxmssRange { first: 7, last: 9 }];
        let (dir, mut handle, mut err) = (temp_dir(), null_mut(), [0u8; 256]);
        let (staging, output) = (
            CString::new(dir.join("op").to_str().unwrap()).unwrap(),
            CString::new(dir.join("out").to_str().unwrap()).unwrap(),
        );
        let code = unsafe {
            tlxmss_dkg_new_ranges(
                0,
                3,
                2,
                ranges.as_ptr(),
                2,
                0,
                1,
                staging.as_ptr(),
                output.as_ptr(),
                null(),
                Some(send),
                null_mut(),
                &mut handle,
                err.as_mut_ptr() as *mut c_char,
                err.len(),
            )
        };
        assert_eq!(
            (code, error_text(&err).as_str()),
            (INVALID, "the ranges [0, 7] and [7, 9] overlap")
        );
    }

    #[test]
    fn a_peer_that_goes_mid_ceremony_fails_it_at_the_others_and_leaves_no_key() {
        // Small batches and 1,024 leaves, so the tree runs long enough to lose operator 2 in it even on a fast runner.
        let ceremony = Ceremony::start(3, 2, &[(0, 1023)], 0, test_settings(4));
        while ceremony.stats(0).batches_done == 0 {
            assert_eq!(ceremony.stats(0).status, RUNNING);
            thread::sleep(Duration::from_millis(5));
        }
        ceremony.free(2);
        for id in 0..2 {
            assert_eq!(
                unsafe { tlxmss_dkg_peer_gone(ceremony.handle(id), 2, null_mut(), 0) },
                OK
            );
        }
        for id in 0..2 {
            let (code, result, err) = ceremony.wait(id);
            assert_eq!((code, result.status), (FAILED, ABORTED), "{err}");
            assert!(err.contains("operator 2"), "{err}");
            assert!(!store::key_exists(&ceremony.dirs[id].join("op")));
            let stats = ceremony.stats(id);
            assert_eq!(stats.status, ABORTED);
            assert!(stats.batches_done < stats.batches_total);
        }
    }

    #[test]
    fn the_dry_run_measures_an_operator_and_refuses_a_shape_or_a_null() {
        let (mut leaves, mut bytes, mut batch, mut rounds) = (0.0, 0.0, 0.0, 0);
        let dry_run = |n, leaves, bytes, batch, rounds| unsafe {
            tlxmss_dkg_dry_run(n, 1, 1, leaves, bytes, batch, rounds, null_mut(), 0)
        };
        assert_eq!(dry_run(4, &mut leaves, &mut bytes, &mut batch, &mut rounds), OK);
        assert!(
            leaves > 0.0 && bytes > 0.0 && batch > 0.0 && rounds > 0,
            "{leaves} {bytes} {batch} {rounds}"
        );
        for n in [0, 1, 11, 31, u32::MAX] {
            assert_eq!(
                dry_run(n, &mut leaves, &mut bytes, &mut batch, &mut rounds),
                INVALID,
                "{n}"
            );
        }
        assert_eq!(dry_run(4, null_mut(), &mut bytes, &mut batch, &mut rounds), INVALID);
        assert_eq!(dry_run(4, &mut leaves, null_mut(), &mut batch, &mut rounds), INVALID);
        assert_eq!(dry_run(4, &mut leaves, &mut bytes, null_mut(), &mut rounds), INVALID);
        assert_eq!(dry_run(4, &mut leaves, &mut bytes, &mut batch, null_mut()), INVALID);
    }

    #[test]
    fn the_handle_refuses_a_shape_a_session_or_a_directory_that_the_dkg_does_not_take() {
        let check = |n, t| unsafe { tlxmss_dkg_check_shape(n, t, null_mut(), 0) };
        assert_eq!((check(3, 2), check(4, 3), check(5, 3)), (OK, OK, OK));
        assert_eq!((check(6, 4), check(7, 4), check(7, 5)), (OK, OK, OK));
        assert_eq!((check(7, 6), check(6, 5), check(4, 1)), (INVALID, INVALID, INVALID));
        let base = temp_dir();
        let dir = base.join("staging");
        let new_in = |id, n, t, session, dir: &Path, output: &Path| {
            let (dir, mut handle, mut err) = (CString::new(dir.to_str().unwrap()).unwrap(), null_mut(), [0u8; 256]);
            let output = CString::new(output.to_str().unwrap()).unwrap();
            let code = unsafe {
                tlxmss_dkg_new(
                    id,
                    n,
                    t,
                    16,
                    0,
                    session,
                    dir.as_ptr(),
                    output.as_ptr(),
                    null(),
                    Some(send),
                    null_mut(),
                    &mut handle,
                    err.as_mut_ptr() as *mut c_char,
                    err.len(),
                )
            };
            assert!(handle.is_null());
            (code, error_text(&err))
        };
        let new = |id, n, t, session, dir: &Path| new_in(id, n, t, session, dir, &base.join("output"));
        let (code, err) = new(0, 7, 6, 1, &dir);
        assert_eq!(code, INVALID);
        assert!(err.contains("6-of-7"), "{err}");
        assert_eq!(new(0, 3, 2, 0, &dir).0, INVALID);
        assert_eq!(new(3, 3, 2, 1, &dir).0, INVALID);
        store::write_pk(&dir, &[0; PUB_KEY_SIZE]);
        let (code, err) = new(0, 3, 2, 1, &dir);
        assert_eq!(code, INVALID);
        assert!(err.contains("holds a key"), "{err}");
        // The staging directory must be apart from the output: not inside it, not around it, not the same, also
        // through a symbolic link.
        let staging = base.join("fresh");
        for (staging, output, reason) in [
            (
                base.join("output/staging"),
                base.join("output"),
                "is inside the output directory",
            ),
            (staging.clone(), staging.join("keys"), "is inside the staging directory"),
            (staging.clone(), staging.clone(), "is the output directory"),
        ] {
            let (code, err) = new_in(0, 3, 2, 1, &staging, &output);
            assert_eq!(code, INVALID);
            assert!(err.contains(reason), "{err}");
        }
        fs::create_dir(base.join("output")).unwrap();
        std::os::unix::fs::symlink(base.join("output"), base.join("link")).unwrap();
        let (code, err) = new_in(0, 3, 2, 1, &base.join("output/x"), &base.join("link"));
        assert_eq!(code, INVALID);
        assert!(err.contains("is inside the output directory"), "{err}");
    }

    /// The export refuses a keystore or a cache in the staging directory or around it, and the cleanup wipes the
    /// staging directory of a ceremony, refuses one that holds anything else, and reports what it cannot wipe.
    #[test]
    fn the_staging_directory_stays_apart_from_the_output_and_its_cleanup_reports_failures() {
        use std::os::unix::fs::PermissionsExt;
        let ceremony = Ceremony::start(3, 2, &[(0, 3)], 4, test_settings(0));
        for id in 0..3 {
            assert_eq!(ceremony.wait(id).0, OK);
        }
        let staging = ceremony.dirs[0].join("op");
        let text = |path: &Path| CString::new(path.to_str().unwrap()).unwrap();
        let export_to = |keystore: &Path, cache: &Path| {
            let (dir, keystore, cache, mut err) = (text(&staging), text(keystore), text(cache), [0u8; 256]);
            let code = unsafe {
                tlxmss_dkg_export(
                    dir.as_ptr(),
                    b"pq".as_ptr(),
                    2,
                    KDF_PBKDF2,
                    1000,
                    1,
                    keystore.as_ptr(),
                    cache.as_ptr(),
                    null_mut(),
                    err.as_mut_ptr() as *mut c_char,
                    err.len(),
                )
            };
            (code, error_text(&err))
        };
        let out = temp_dir();
        let (code, err) = export_to(&staging.join("keystore.json"), &out.join("cache.ssz"));
        assert_eq!(code, INVALID);
        assert!(err.contains("is the output directory"), "{err}");
        let (code, err) = export_to(&out.join("keystore.json"), &staging.join("prawns/cache.ssz"));
        assert_eq!(code, INVALID, "{err}");
        let (code, err) = export_to(&ceremony.dirs[0].join("keystore.json"), &out.join("cache.ssz"));
        assert_eq!(code, INVALID);
        assert!(err.contains("is inside the output directory"), "{err}");
        assert_eq!(export_to(&out.join("keystore.json"), &out.join("cache.ssz")).0, OK);
        ceremony.free(0);
        let cleanup = |dir: &Path| {
            let (dir, mut err) = (text(dir), [0u8; 512]);
            let code = unsafe { tlxmss_dkg_cleanup_staging(dir.as_ptr(), err.as_mut_ptr() as *mut c_char, err.len()) };
            (code, error_text(&err))
        };
        // A directory with anything but the key share is not a staging directory: it stays untouched.
        fs::write(staging.join("notes"), b"keep").unwrap();
        let (code, err) = cleanup(&staging);
        assert_eq!(code, INVALID);
        assert!(err.contains("not a staging directory"), "{err}");
        assert!(store::key_exists(&staging));
        fs::remove_file(staging.join("notes")).unwrap();
        // A folder that cannot be changed: the files stay, and the cleanup says which.
        let prawns = staging.join("prawns");
        if !store::tests::root() {
            fs::set_permissions(&prawns, fs::Permissions::from_mode(0o500)).unwrap();
            let (code, err) = cleanup(&staging);
            fs::set_permissions(&prawns, fs::Permissions::from_mode(0o700)).unwrap();
            assert_eq!(code, ERASURE);
            assert!(err.contains("Permission denied"), "{err}");
            assert!(store::key_exists(&staging));
        }
        // The staging directory through a link to its storage, as a tmpfs mount.
        let link = ceremony.dirs[0].join("staging-link");
        std::os::unix::fs::symlink(&staging, &link).unwrap();
        assert_eq!(cleanup(&link), (OK, String::new()));
        assert!(!store::key_exists(&staging));
        assert_eq!(fs::read_dir(&staging).unwrap().count(), 0);
        // Wiped already, or never made.
        assert_eq!(cleanup(&staging).0, OK);
        assert_eq!(cleanup(&staging.join("missing")).0, OK);
    }

    /// The sizes of the devnet gasper-v0 key, which a staging preflight checks against the free space.
    #[test]
    fn the_sizes_of_a_ceremony_are_its_staged_tree_cache_and_batches() {
        use crate::layout::{DEVNET_LIFETIME_EPOCHS, Layout};
        let ranges = Layout::gasper_v0(0, DEVNET_LIFETIME_EPOCHS)
            .key_ranges(0, DEVNET_LIFETIME_EPOCHS)
            .unwrap();
        let ranges: Vec<TlxmssRange> = ranges
            .as_slice()
            .iter()
            .map(|&(first, last)| TlxmssRange { first, last })
            .collect();
        let mut sizes = TlxmssDkgSizes::default();
        let code = unsafe { tlxmss_dkg_sizes(ranges.as_ptr(), ranges.len(), 0, &mut sizes, null_mut(), 0) };
        assert_eq!(code, crate::ffi::OK);
        assert_eq!(
            sizes,
            TlxmssDkgSizes {
                leaves: 16_952,
                staged_tree_bytes: 82_389_660,
                cache_bytes: 113 + 16 * 6 + 4_820 * 16_952,
                chain_batches: (80 * 16_952u64).div_ceil(128),
                commitment_batches: 16_952u64.div_ceil(128),
            }
        );
        let code = unsafe { tlxmss_dkg_sizes(ranges.as_ptr(), ranges.len(), 256, &mut sizes, null_mut(), 0) };
        assert_eq!(
            (code, sizes.chain_batches),
            (crate::ffi::OK, (80 * 16_952u64).div_ceil(256))
        );
        // The default devnet orbit-v0 key (proposer 4,096, preferences 2,048, PTC window 12,600): with 1 MiB of headroom
        // it needs 153,461,596 bytes (the PTC window in its own region adds 560 bytes of surrogate nodes), more than an empty 64 MiB mount (Docker's default /dev/shm) at N = 20, as does the
        // gasper-v0 key above.
        let orbit = crate::layout::Layout::orbit_v0(0, crate::layout::Role::Core, DEVNET_LIFETIME_EPOCHS)
            .key_ranges(0, DEVNET_LIFETIME_EPOCHS)
            .unwrap();
        let orbit: Vec<TlxmssRange> = orbit
            .as_slice()
            .iter()
            .map(|&(first, last)| TlxmssRange { first, last })
            .collect();
        let code = unsafe { tlxmss_dkg_sizes(orbit.as_ptr(), orbit.len(), 0, &mut sizes, null_mut(), 0) };
        assert_eq!(code, crate::ffi::OK);
        assert_eq!((sizes.leaves, sizes.staged_tree_bytes), (31_360, 152_413_020));
    }
}

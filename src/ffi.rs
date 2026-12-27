//! The C ABI of [`crate::steps`], which `include/tlxmss.h` declares.
//!
//! - Each function returns [`OK`] or an error code, and writes the error text, NUL-terminated and cut to fit, to the
//!   buffer `err` of `err_len` bytes that the caller passes, if it is not null. A caller buffer, not a thread-local
//!   last error, because a Go goroutine can move to another thread between two calls.
//! - Each function catches a panic and returns [`PANIC`].
//! - A handle is safe to use from several threads at once, and its free is safe against calls in flight: the handle is a
//!   lock around its state. A call holds it shared; the free takes it exclusively, so it waits for the calls in flight,
//!   then drops the state (the key share, the lock of the records, the cache). The small shell of the lock stays
//!   allocated and is never reused, so a later call on the freed handle fails with [`INVALID`] instead of reading freed
//!   memory, and a second free does nothing.
//! - A password is a byte buffer `(password, password_len)` that the caller owns and wipes. The library reads it during
//!   the call and keeps no copy beyond the call, except in buffers that it zeroes on drop.

#![allow(clippy::missing_safety_doc)]

use std::ffi::{CStr, c_char};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::slice;
use std::sync::{PoisonError, RwLock};

use crate::steps::{Combiner, Mode, Pin, Public, Signer, StepError};

pub mod deal;
pub mod dkg;
use crate::guard;
use crate::keystore::Origin;
use crate::ranges::Ranges;
use crate::steps::ROUND1_CONTEXT_LEN;
use crate::wots::{self, Digest, MESSAGE_LEN, N, PUB_KEY_SIZE};

pub const OK: i32 = 0;
/// A null pointer, a path or password that is not UTF-8, or an argument that [`StepError::Invalid`] rejects.
pub const INVALID: i32 = 1;
/// [`StepError::Refused`]: a leaf with no key or with another root, a quorum without this operator.
pub const REFUSED: i32 = 2;
/// [`StepError::Failed`]: a value that does not match its commitment, a signature that does not verify.
pub const FAILED: i32 = 3;
/// The keystore or the cache does not load.
pub const LOAD: i32 = 4;
/// The output buffer is too small.
pub const BUFFER: i32 = 5;
/// A panic in the library, as an I/O error on the records.
pub const PANIC: i32 = 6;
/// A ceremony ended with a key in its staging directory, but erasing its temporary secrets failed: the caller decides
/// whether to export the key and destroy the staging storage, or to wipe it and abandon the key.
pub const ERASURE: i32 = 7;
/// [`StepError::NoCommitment`]: a signer without a cache holds no verified commitment for the leaf; supply its proof
/// with [`tlxmss_signer_add_proof`] and retry.
pub const NO_COMMITMENT: i32 = 8;

/// The most bytes of a commitment proof, [`crate::cache::PROOF_MAX`].
pub const PROOF_MAX: usize = crate::cache::PROOF_MAX;

/// [`Mode::Provision`]: the first open after the ceremony.
pub const OPEN_PROVISION: u32 = 1;
/// [`Mode::Resume`]: every later open.
pub const OPEN_RESUME: u32 = 2;
/// [`Mode::Recover`]: the records are lost or stale; every range waits for its fence.
pub const OPEN_RECOVER: u32 = 3;

/// The opaque handle of a [`Signer`]: `None` once freed.
pub struct TlxmssSigner(RwLock<Option<Box<Signer>>>);

/// The opaque handle of a [`Combiner`], public data only, no key share: `None` once freed.
pub struct TlxmssCombiner(RwLock<Option<Box<Combiner>>>);

struct Error(i32, String);

impl From<StepError> for Error {
    fn from(error: StepError) -> Error {
        match error {
            StepError::Invalid(reason) => Error(INVALID, reason),
            StepError::Refused(reason) => Error(REFUSED, reason),
            StepError::Failed(reason) => Error(FAILED, reason),
            StepError::NoCommitment(reason) => Error(NO_COMMITMENT, reason),
        }
    }
}

fn invalid(reason: &str) -> Error {
    Error(INVALID, reason.into())
}

/// Runs `body`, catches a panic, and writes the error text to `err`.
unsafe fn call(err: *mut c_char, err_len: usize, body: impl FnOnce() -> Result<(), Error>) -> i32 {
    let outcome = catch_unwind(AssertUnwindSafe(body)).unwrap_or_else(|panic| {
        let text = panic
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| panic.downcast_ref::<&str>().map(|text| text.to_string()))
            .unwrap_or_else(|| "a panic".into());
        Err(Error(PANIC, text))
    });
    match outcome {
        Ok(()) => OK,
        Err(Error(code, text)) => {
            if !err.is_null() && err_len > 0 {
                let length = text.len().min(err_len - 1);
                unsafe {
                    std::ptr::copy_nonoverlapping(text.as_ptr(), err as *mut u8, length);
                    *err.add(length) = 0;
                }
            }
            code
        }
    }
}

unsafe fn text<'a>(pointer: *const c_char, name: &str) -> Result<&'a str, Error> {
    if pointer.is_null() {
        return Err(invalid(&format!("{name} is null")));
    }
    unsafe { CStr::from_ptr(pointer) }
        .to_str()
        .map_err(|_| invalid(&format!("{name} is not UTF-8")))
}

/// The password of `(pointer, length)`, borrowed: it must be UTF-8, as ERC-2335 asks.
unsafe fn password<'a>(pointer: *const u8, length: usize) -> Result<&'a str, Error> {
    let bytes = unsafe { bytes(pointer, length, "password") }?;
    std::str::from_utf8(bytes).map_err(|_| invalid("password is not UTF-8"))
}

fn mode(mode: u32) -> Result<Mode, Error> {
    match mode {
        OPEN_PROVISION => Ok(Mode::Provision),
        OPEN_RESUME => Ok(Mode::Resume),
        OPEN_RECOVER => Ok(Mode::Recover),
        other => Err(invalid(&format!("the open mode {other} is not 1, 2 or 3"))),
    }
}

unsafe fn bytes<'a>(pointer: *const u8, length: usize, name: &str) -> Result<&'a [u8], Error> {
    match (pointer.is_null(), length) {
        (_, 0) => Ok(&[]),
        (true, _) => Err(invalid(&format!("{name} is null"))),
        (false, _) => Ok(unsafe { slice::from_raw_parts(pointer, length) }),
    }
}

unsafe fn array<const N: usize>(pointer: *const u8, name: &str) -> Result<[u8; N], Error> {
    Ok(unsafe { bytes(pointer, N, name) }?.try_into().unwrap())
}

unsafe fn quorum(pointer: *const u32, length: usize) -> Result<Vec<usize>, Error> {
    if length == 0 || pointer.is_null() {
        return Err(invalid("the quorum is empty"));
    }
    Ok(unsafe { slice::from_raw_parts(pointer, length) }
        .iter()
        .map(|&j| j as usize)
        .collect())
}

/// Runs `body` on the signer of a handle, holding the handle shared, so a free waits for it.
unsafe fn with_signer<T>(
    signer: *const TlxmssSigner,
    body: impl FnOnce(&Signer) -> Result<T, Error>,
) -> Result<T, Error> {
    if signer.is_null() {
        return Err(invalid("the signer is null"));
    }
    let slot = unsafe { &(*signer).0 }.read().unwrap_or_else(PoisonError::into_inner);
    body(slot.as_deref().ok_or_else(|| invalid("the signer is freed"))?)
}

/// Runs `body` on the combiner of a handle, holding the handle shared, so a free waits for it.
unsafe fn with_combiner<T>(
    combiner: *const TlxmssCombiner,
    body: impl FnOnce(&Combiner) -> Result<T, Error>,
) -> Result<T, Error> {
    if combiner.is_null() {
        return Err(invalid("the combiner is null"));
    }
    let slot = unsafe { &(*combiner).0 }.read().unwrap_or_else(PoisonError::into_inner);
    body(slot.as_deref().ok_or_else(|| invalid("the combiner is freed"))?)
}

/// Waits for the calls in flight on `slot`, then drops its state. The shell stays allocated: see the module doc.
fn close<T>(slot: &RwLock<Option<Box<T>>>) {
    let taken = slot.write().unwrap_or_else(PoisonError::into_inner).take();
    drop(taken);
}

unsafe fn out<'a>(pointer: *mut u8, length: usize, name: &str) -> Result<&'a mut [u8], Error> {
    match pointer.is_null() {
        true => Err(invalid(&format!("{name} is null"))),
        false => Ok(unsafe { slice::from_raw_parts_mut(pointer, length) }),
    }
}

/// Loads the key share of a keystore and its cache, with the leaf records in `records` opened in `mode`
/// ([`OPEN_PROVISION`], [`OPEN_RESUME`] or [`OPEN_RECOVER`]), into `*out`.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn tlxmss_signer_open(
    keystore: *const c_char,
    password: *const u8,
    password_len: usize,
    cache: *const c_char,
    records: *const c_char,
    mode: u32,
    out: *mut *mut TlxmssSigner,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let (keystore, password) = (text(keystore, "keystore")?, self::password(password, password_len)?);
            let (cache, records) = (text(cache, "cache")?, text(records, "records")?);
            let mode = self::mode(mode)?;
            if out.is_null() {
                return Err(invalid("out is null"));
            }
            let signer = Signer::open(
                Path::new(keystore),
                password,
                Path::new(cache),
                Path::new(records),
                mode,
            )
            .map_err(|reason| Error(LOAD, reason))?;
            *out = Box::into_raw(Box::new(TlxmssSigner(RwLock::new(Some(Box::new(signer))))));
            Ok(())
        })
    }
}

/// Frees the state of a handle of [`tlxmss_signer_open`]: it waits for the calls in flight, then drops the key share
/// and releases the lock of the records. A later call on the handle fails with [`INVALID`]; a second free and a null
/// handle are fine.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_free(signer: *mut TlxmssSigner) {
    if !signer.is_null() {
        let _ = catch_unwind(AssertUnwindSafe(|| close(unsafe { &(*signer).0 })));
    }
}

/// The operator number, the threshold, the count of operators and of leaves (of all ranges, [`tlxmss_signer_ranges`]),
/// and the 40-byte public key.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_info(
    signer: *const TlxmssSigner,
    id: *mut u32,
    threshold: *mut u32,
    operators: *mut u32,
    leaves: *mut u32,
    public_key: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                let key = signer.key();
                if id.is_null() || threshold.is_null() || operators.is_null() || leaves.is_null() {
                    return Err(invalid("an output is null"));
                }
                *id = key.id() as u32;
                *threshold = key.threshold() as u32;
                *operators = key.operators() as u32;
                *leaves = key.leaves() as u32;
                out(public_key, PUB_KEY_SIZE, "public_key")?.copy_from_slice(&key.public_key());
                Ok(())
            })
        })
    }
}

/// A range of leaves, inclusive, as `include/tlxmss.h` declares it.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TlxmssRange {
    pub first: u32,
    pub last: u32,
}

/// The fields of a key that the operator-signed cluster lock pins, as `include/tlxmss.h` declares it.
#[repr(C)]
pub struct TlxmssPin {
    pub public_key: [u8; PUB_KEY_SIZE],
    pub cache_sha256: [u8; 32],
    pub cache_root: [u8; 32],
    pub threshold: u32,
    pub operators: u32,
    pub ranges: *const TlxmssRange,
    pub range_count: usize,
    /// Who made the key, as the lock records it: [`ORIGIN_DKG`] (0, the default of a zeroed field) or
    /// [`ORIGIN_DEALER`].
    pub origin: u32,
}

/// [`TlxmssPin::origin`] of a key from the key ceremony.
pub const ORIGIN_DKG: u32 = 0;
/// [`TlxmssPin::origin`] of a key from a trusted dealer ([`crate::dealer`]).
pub const ORIGIN_DEALER: u32 = 1;

/// The [`Origin`] of a C origin.
fn origin(origin: u32) -> Result<Origin, Error> {
    match origin {
        ORIGIN_DKG => Ok(Origin::Ceremony),
        ORIGIN_DEALER => Ok(Origin::Dealer),
        other => Err(invalid(&format!(
            "the origin {other} is not TLXMSS_ORIGIN_DKG or TLXMSS_ORIGIN_DEALER"
        ))),
    }
}

/// The [`Pin`] of a non-null [`TlxmssPin`].
unsafe fn pin(pin: *const TlxmssPin) -> Result<Pin, Error> {
    if pin.is_null() {
        return Err(invalid("pin is null"));
    }
    let pin = unsafe { &*pin };
    if pin.ranges.is_null() || pin.range_count == 0 {
        return Err(invalid("the pin has no ranges"));
    }
    let ranges = unsafe { slice::from_raw_parts(pin.ranges, pin.range_count) };
    let ranges = Ranges::new(ranges.iter().map(|range| (range.first, range.last)).collect())
        .map_err(|reason| invalid(&format!("the pinned ranges: {reason}")))?;
    Ok(Pin {
        public_key: pin.public_key,
        cache_checksum: pin.cache_sha256,
        cache_root: pin.cache_root,
        threshold: pin.threshold as usize,
        operators: pin.operators as usize,
        ranges,
        origin: origin(pin.origin)?,
    })
}

/// [`tlxmss_signer_open`] that first checks the clear fields of the keystore against `pin`, the fields of the key in
/// the operator-signed cluster lock, and refuses ([`LOAD`]) a keystore or cache that differs in any of them.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn tlxmss_signer_open_pinned(
    keystore: *const c_char,
    password: *const u8,
    password_len: usize,
    cache: *const c_char,
    records: *const c_char,
    mode: u32,
    expected: *const TlxmssPin,
    out: *mut *mut TlxmssSigner,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let (keystore, password) = (text(keystore, "keystore")?, self::password(password, password_len)?);
            let (cache, records) = (text(cache, "cache")?, text(records, "records")?);
            let (expected, mode) = (pin(expected)?, self::mode(mode)?);
            if out.is_null() {
                return Err(invalid("out is null"));
            }
            let signer = Signer::open_pinned(
                Path::new(keystore),
                password,
                Path::new(cache),
                Path::new(records),
                Some(&expected),
                mode,
            )
            .map_err(|reason| Error(LOAD, reason))?;
            *out = Box::into_raw(Box::new(TlxmssSigner(RwLock::new(Some(Box::new(signer))))));
            Ok(())
        })
    }
}

/// Loads the key share of a keystore **without its cache**: a signer-only open ([`Signer::open_proved`]). `expected` is
/// required and gives the cache's `hash_tree_root`; a keystore without `cache.hash_tree_root`, or with another, is
/// [`LOAD`]. The signer takes each commitment by proof ([`tlxmss_signer_add_proof`]).
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn tlxmss_signer_open_proved(
    keystore: *const c_char,
    password: *const u8,
    password_len: usize,
    records: *const c_char,
    mode: u32,
    expected: *const TlxmssPin,
    out: *mut *mut TlxmssSigner,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let (keystore, password) = (text(keystore, "keystore")?, self::password(password, password_len)?);
            let records = text(records, "records")?;
            let (expected, mode) = (pin(expected)?, self::mode(mode)?);
            if out.is_null() {
                return Err(invalid("out is null"));
            }
            let signer = Signer::open_proved(Path::new(keystore), password, Path::new(records), &expected, mode)
                .map_err(|reason| Error(LOAD, reason))?;
            *out = Box::into_raw(Box::new(TlxmssSigner(RwLock::new(Some(Box::new(signer))))));
            Ok(())
        })
    }
}

/// The SSZ `hash_tree_root` of the signer's cache (computed, or pinned for a signer-only open) to `root`, and whether
/// the signer takes commitments by proof to `proved` (1) or reads the cache (0). [`REFUSED`] for a key from the files
/// of the ceremony, which have no root.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_cache_root(
    signer: *const TlxmssSigner,
    root: *mut u8,
    proved: *mut u32,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                if proved.is_null() {
                    return Err(invalid("proved is null"));
                }
                let held = signer
                    .cache_root()
                    .ok_or_else(|| Error(REFUSED, "the key has no cache root".into()))?;
                out(root, 32, "root")?.copy_from_slice(&held);
                *proved = signer.proved() as u32;
                Ok(())
            })
        })
    }
}

/// Gives a signer without a cache the commitment proof of `leaf` ([`Signer::add_proof`]): [`REFUSED`] for a leaf it did
/// not ask a proof for, one its guard closes or one with no key, or a signer that reads the cache; [`FAILED`] for a
/// proof that does not verify against the pinned root. Neither changes a record or a kept commitment.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_add_proof(
    signer: *const TlxmssSigner,
    leaf: u32,
    proof: *const u8,
    proof_len: usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                if proof_len > PROOF_MAX {
                    return Err(invalid(&format!("a proof has at most {PROOF_MAX} bytes")));
                }
                let proof = bytes(proof, proof_len, "proof")?;
                Ok(signer.add_proof(leaf, proof)?)
            })
        })
    }
}

/// Raises the floor of the leaf guard of the partition that starts at `first` to `cursor` (from `first` to the
/// partition's exclusive end): the leaves of that partition below `cursor` are closed, durably, as for a fresh start.
/// At the exclusive end the partition is exhausted. It never lowers a floor. On a partition that awaits its recovery
/// fence it installs the fence: that partition takes both rounds again, from `cursor`; the others are unaffected.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_raise_floor(
    signer: *const TlxmssSigner,
    first: u32,
    cursor: u32,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                signer
                    .guard()
                    .raise_floor(first, cursor.into())
                    .map_err(|reason| Error(REFUSED, reason))
            })
        })
    }
}

/// The guard state of the partition of `leaf`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TlxmssGuardState {
    /// The partition, `first` to `last`.
    pub first: u32,
    pub last: u32,
    /// [`GUARD_ENABLED`], [`GUARD_PENDING`] or [`GUARD_EXHAUSTED`].
    pub state: u32,
    /// The recovery cursor installed: every leaf below it is closed. Up to `last + 1`.
    pub floor: u32,
    /// The lowest leaf that is not closed (the bottom of the window), at least `floor`.
    pub base: u32,
}

/// A partition that signs.
pub const GUARD_ENABLED: u32 = 0;
/// A partition that awaits its recovery fence.
pub const GUARD_PENDING: u32 = 1;
/// A partition whose floor is its exclusive end.
pub const GUARD_EXHAUSTED: u32 = 2;

/// The guard state of the partition of `leaf`, to `*state`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_guard_state(
    signer: *const TlxmssSigner,
    leaf: u32,
    state: *mut TlxmssGuardState,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                if state.is_null() {
                    return Err(invalid("state is null"));
                }
                let region = signer.guard().state(leaf).map_err(|reason| Error(REFUSED, reason))?;
                *state = TlxmssGuardState {
                    first: region.first,
                    last: region.last,
                    state: match region.state {
                        guard::State::Enabled => GUARD_ENABLED,
                        guard::State::Pending => GUARD_PENDING,
                        guard::State::Exhausted => GUARD_EXHAUSTED,
                    },
                    floor: region.floor as u32,
                    base: region.base as u32,
                };
                Ok(())
            })
        })
    }
}

/// The partitions of the leaf guard: the ranges of the key split at the regions of the layouts, one record each.
/// `*len` gets their count and `partitions` of `cap` entries gets them, ascending. [`BUFFER`] if `cap` is too small,
/// with `*len` set.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_partitions(
    signer: *const TlxmssSigner,
    partitions: *mut TlxmssRange,
    cap: usize,
    len: *mut usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                write_pairs(&signer.guard().partitions(), partitions, cap, len, "partitions")
            })
        })
    }
}

/// The ranges of leaves of the key, in canonical order: `*len` gets their count, at most 16, and `ranges` of `cap`
/// entries gets them. [`BUFFER`] if `cap` is too small, with `*len` set.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_ranges(
    signer: *const TlxmssSigner,
    ranges: *mut TlxmssRange,
    cap: usize,
    len: *mut usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| write_ranges(signer.key().ranges(), ranges, cap, len))
        })
    }
}

/// The EIP-8559 file of the key's used leaves ([`Signer::export_8559`]) on the chain of the 32-byte
/// `genesis_validators_root`, as UTF-8 JSON without a NUL to `json`: every partition of the records, a pending or
/// exhausted one whole. It writes the length to `*json_len`, and is [`BUFFER`] if `json_cap` is smaller. Call it only
/// while the signer signs nothing.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_export_8559(
    signer: *const TlxmssSigner,
    genesis_validators_root: *const u8,
    json: *mut u8,
    json_cap: usize,
    json_len: *mut usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                let root = array::<32>(genesis_validators_root, "genesis_validators_root")?;
                if json_len.is_null() {
                    return Err(invalid("json_len is null"));
                }
                let held = signer.export_8559(&root);
                *json_len = held.len();
                if held.len() > json_cap {
                    return Err(Error(BUFFER, format!("the file needs {} bytes", held.len())));
                }
                out(json, held.len(), "json")?.copy_from_slice(held.as_bytes());
                Ok(())
            })
        })
    }
}

/// Imports the EIP-8559 file `(json, json_len)` (UTF-8) into the records ([`Signer::import_8559`]), a union: every
/// partition that is not exhausted then awaits its recovery fence ([`GUARD_PENDING`], recovery level 1) until
/// [`tlxmss_signer_raise_floor`]: a duty partition with its floor past the highest imported leaf, the one-off region
/// with exactly the imported leaves marked used. No leaf is reopened. [`INVALID`] for a
/// file that does not parse; [`REFUSED`] for another format version, another `genesis_validators_root` or no item of
/// the key, and nothing changes then. `*blocks` and `*attestations`, if not null, get the counts of the file's
/// `signed_blocks` and `signed_attestations` for the key, which the records do not hold: the validator client
/// imports them. Call it only while the signer signs nothing.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn tlxmss_signer_import_8559(
    signer: *const TlxmssSigner,
    genesis_validators_root: *const u8,
    json: *const u8,
    json_len: usize,
    blocks: *mut usize,
    attestations: *mut usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                let root = array::<32>(genesis_validators_root, "genesis_validators_root")?;
                let json =
                    std::str::from_utf8(bytes(json, json_len, "json")?).map_err(|_| invalid("json is not UTF-8"))?;
                let imported = signer.import_8559(&root, json)?;
                if !blocks.is_null() {
                    *blocks = imported.signed_blocks;
                }
                if !attestations.is_null() {
                    *attestations = imported.signed_attestations;
                }
                Ok(())
            })
        })
    }
}

/// The leaves of the one-off region of the key's layout that the key covers ([`Signer::one_off_leaves`]), ascending:
/// `*len` gets their count and `leaves` of `cap` entries gets them; [`BUFFER`] if `cap` is too small, with `*len` set.
/// None for a key whose keystore names no layout.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_one_off_leaves(
    signer: *const TlxmssSigner,
    leaves: *mut u32,
    cap: usize,
    len: *mut usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                if len.is_null() {
                    return Err(invalid("len is null"));
                }
                let held = signer.one_off_leaves();
                *len = held.len();
                if cap < held.len() {
                    return Err(Error(
                        BUFFER,
                        format!("the key has {} one-off leaves, the buffer {cap}", held.len()),
                    ));
                }
                if held.is_empty() {
                    return Ok(());
                }
                if leaves.is_null() {
                    return Err(invalid("leaves is null"));
                }
                slice::from_raw_parts_mut(leaves, held.len()).copy_from_slice(&held);
                Ok(())
            })
        })
    }
}

/// Writes the round-1 values of the one-off leaves to the new file `path` in the format of a deal
/// ([`Signer::write_one_off_rho`]): `count` leaves in `leaves`, exactly those of [`tlxmss_signer_one_off_leaves`] in
/// order, with 20 bytes each in `rhos`. Each value is checked against its commitment before anything is written.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_write_one_off_rho(
    signer: *const TlxmssSigner,
    leaves: *const u32,
    rhos: *const u8,
    count: usize,
    path: *const c_char,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                let path = text(path, "path")?;
                if count == 0 || leaves.is_null() {
                    return Err(invalid("no leaves"));
                }
                let leaves = slice::from_raw_parts(leaves, count);
                let rhos = bytes(rhos, count * N, "rhos")?;
                let pairs: Vec<(u32, Digest)> = leaves
                    .iter()
                    .zip(rhos.as_chunks::<N>().0)
                    .map(|(&leaf, rho)| (leaf, *rho))
                    .collect();
                Ok(signer.write_one_off_rho(&pairs, Path::new(path))?)
            })
        })
    }
}

/// The 20-byte round-1 part of this operator at `leaf` for `quorum`, under the 32-byte `context`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_round1_share(
    signer: *const TlxmssSigner,
    leaf: u32,
    quorum_ids: *const u32,
    quorum_len: usize,
    context: *const u8,
    share: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                let (quorum, context) = (
                    quorum(quorum_ids, quorum_len)?,
                    array::<ROUND1_CONTEXT_LEN>(context, "context")?,
                );
                let part = signer.round1_share(leaf, &quorum, &context)?;
                out(share, N, "share")?.copy_from_slice(&part);
                Ok(())
            })
        })
    }
}

/// The 20-byte `rho` from the round-1 parts of `quorum`, 20 bytes each in the order of `quorum`, checked against
/// the commitment of `leaf`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combine_round1(
    signer: *const TlxmssSigner,
    leaf: u32,
    quorum_ids: *const u32,
    quorum_len: usize,
    shares: *const u8,
    rho: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                combine_round1(signer.public(), leaf, quorum_ids, quorum_len, shares, rho)
            })
        })
    }
}

/// The round-2 part of this operator for the 40-byte `root` at `leaf`, at most 1,600 bytes, into `share` of
/// `share_cap` bytes, with its length in `*share_len`. It records `root` at `leaf` first, and refuses another root,
/// and a spare one-off leaf of a layout key ([`Signer::round2_shares`]).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_round2_shares(
    signer: *const TlxmssSigner,
    leaf: u32,
    root: *const u8,
    quorum_ids: *const u32,
    quorum_len: usize,
    rho: *const u8,
    share: *mut u8,
    share_cap: usize,
    share_len: *mut usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                let (root, rho) = (array::<MESSAGE_LEN>(root, "root")?, array::<N>(rho, "rho")?);
                let quorum = quorum(quorum_ids, quorum_len)?;
                if share_len.is_null() {
                    return Err(invalid("share_len is null"));
                }
                let part = signer.round2_shares(leaf, &root, &quorum, &rho)?;
                *share_len = part.len();
                if part.len() > share_cap {
                    return Err(Error(BUFFER, format!("the share needs {} bytes", part.len())));
                }
                out(share, part.len(), "share")?.copy_from_slice(&part);
                Ok(())
            })
        })
    }
}

/// The 2,264-byte signature of `root` at `leaf` from the round-2 parts of `quorum`, each of `share_len` bytes,
/// concatenated in the order of `quorum`. It checks the signature with the leanVM verifier.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combine_round2(
    signer: *const TlxmssSigner,
    leaf: u32,
    root: *const u8,
    quorum_ids: *const u32,
    quorum_len: usize,
    rho: *const u8,
    shares: *const u8,
    share_len: usize,
    signature: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_signer(signer, |signer| {
                combine_round2(
                    signer.public(),
                    leaf,
                    root,
                    quorum_ids,
                    quorum_len,
                    rho,
                    shares,
                    share_len,
                    signature,
                )
            })
        })
    }
}

/// Writes `held` to `ranges` of `cap` entries, and their count to `*len`.
unsafe fn write_ranges(held: &Ranges, ranges: *mut TlxmssRange, cap: usize, len: *mut usize) -> Result<(), Error> {
    unsafe { write_pairs(held.as_slice(), ranges, cap, len, "ranges") }
}

/// Writes the `(first, last)` pairs `held` to `ranges` of `cap` entries and their count to `*len`.
unsafe fn write_pairs(
    held: &[(u32, u32)],
    ranges: *mut TlxmssRange,
    cap: usize,
    len: *mut usize,
    what: &str,
) -> Result<(), Error> {
    if len.is_null() {
        return Err(invalid("len is null"));
    }
    unsafe { *len = held.len() };
    if cap < held.len() {
        return Err(Error(
            BUFFER,
            format!("the key has {} {what}, the buffer {cap}", held.len()),
        ));
    }
    if ranges.is_null() {
        return Err(invalid("ranges is null"));
    }
    let out = unsafe { slice::from_raw_parts_mut(ranges, held.len()) };
    for (out, &(first, last)) in out.iter_mut().zip(held) {
        *out = TlxmssRange { first, last };
    }
    Ok(())
}

/// The body of [`tlxmss_combine_round1`] and [`tlxmss_combiner_combine_round1`].
unsafe fn combine_round1(
    public: Public,
    leaf: u32,
    quorum_ids: *const u32,
    quorum_len: usize,
    shares: *const u8,
    rho: *mut u8,
) -> Result<(), Error> {
    unsafe {
        let quorum = quorum(quorum_ids, quorum_len)?;
        let shares: Vec<Digest> = bytes(shares, N * quorum.len(), "shares")?
            .chunks(N)
            .map(|share| share.try_into().unwrap())
            .collect();
        let value = public.combine_round1(leaf, &quorum, &shares)?;
        out(rho, N, "rho")?.copy_from_slice(&value);
        Ok(())
    }
}

/// The body of [`tlxmss_combine_round2`] and [`tlxmss_combiner_combine_round2`].
#[allow(clippy::too_many_arguments)]
unsafe fn combine_round2(
    public: Public,
    leaf: u32,
    root: *const u8,
    quorum_ids: *const u32,
    quorum_len: usize,
    rho: *const u8,
    shares: *const u8,
    share_len: usize,
    signature: *mut u8,
) -> Result<(), Error> {
    unsafe {
        let (root, rho) = (array::<MESSAGE_LEN>(root, "root")?, array::<N>(rho, "rho")?);
        let quorum = quorum(quorum_ids, quorum_len)?;
        let all = bytes(shares, share_len * quorum.len(), "shares")?;
        let shares: Vec<&[u8]> = match share_len {
            0 => vec![&[][..]; quorum.len()],
            _ => all.chunks(share_len).collect(),
        };
        let value = public.combine_round2(leaf, &root, &quorum, &rho, &shares)?;
        out(signature, lean_xmss::SIG_SIZE, "signature")?.copy_from_slice(&value);
        Ok(())
    }
}

/// Loads a combiner from public data alone into `*out`: the clear fields of the keystore JSON at `public` (the keystore
/// itself, whose `crypto` it never reads, or its public part without `crypto`) and the cache at `cache`. It takes no
/// password and decrypts nothing. The clear fields must equal `expected`, the pin of the key in the operator-signed
/// cluster lock, so the cache must hash to the pinned checksum ([`LOAD`] otherwise). There is no unpinned open.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_open_pinned(
    public: *const c_char,
    cache: *const c_char,
    expected: *const TlxmssPin,
    out: *mut *mut TlxmssCombiner,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let (public, cache) = (text(public, "public")?, text(cache, "cache")?);
            let expected = pin(expected)?;
            if out.is_null() {
                return Err(invalid("out is null"));
            }
            let combiner = Combiner::open_pinned(Path::new(public), Path::new(cache), &expected)
                .map_err(|reason| Error(LOAD, reason))?;
            *out = Box::into_raw(Box::new(TlxmssCombiner(RwLock::new(Some(Box::new(combiner))))));
            Ok(())
        })
    }
}

/// Frees the state of a handle of [`tlxmss_combiner_open_pinned`], as [`tlxmss_signer_free`]: it waits for the calls in
/// flight, and a later call fails with [`INVALID`]. A second free and a null handle are fine.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_free(combiner: *mut TlxmssCombiner) {
    if !combiner.is_null() {
        let _ = catch_unwind(AssertUnwindSafe(|| close(unsafe { &(*combiner).0 })));
    }
}

/// The threshold, the count of operators and of leaves (of all ranges, [`tlxmss_combiner_ranges`]), and the 40-byte
/// public key.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_info(
    combiner: *const TlxmssCombiner,
    threshold: *mut u32,
    operators: *mut u32,
    leaves: *mut u32,
    public_key: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_combiner(combiner, |combiner| {
                if threshold.is_null() || operators.is_null() || leaves.is_null() {
                    return Err(invalid("an output is null"));
                }
                *threshold = combiner.threshold() as u32;
                *operators = combiner.operators() as u32;
                *leaves = combiner.ranges().count() as u32;
                out(public_key, PUB_KEY_SIZE, "public_key")?.copy_from_slice(&combiner.public_key());
                Ok(())
            })
        })
    }
}

/// The ranges of leaves of the key, as [`tlxmss_signer_ranges`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_ranges(
    combiner: *const TlxmssCombiner,
    ranges: *mut TlxmssRange,
    cap: usize,
    len: *mut usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_combiner(combiner, |combiner| write_ranges(combiner.ranges(), ranges, cap, len))
        })
    }
}

/// [`OK`] if the 20-byte `rho` is the value of the commitment `c_e` of `leaf`, [`FAILED`] if not, [`REFUSED`] for a
/// leaf with no key.
/// The SSZ `hash_tree_root` of the combiner's cache, as the open computed and checked it, to `root` (32 bytes).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_cache_root(
    combiner: *const TlxmssCombiner,
    root: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_combiner(combiner, |combiner| {
                out(root, 32, "root")?.copy_from_slice(&combiner.cache_root());
                Ok(())
            })
        })
    }
}

/// The commitment proof of `leaf` against the cache root ([`Combiner::commitment_proof`]) to `proof`: the 20-byte
/// commitment, the 32-byte root of the key's rows and `ceil(log2 L)` sibling roots bottom-up, at most [`PROOF_MAX`]
/// bytes. It writes the length to `*proof_len`, and is [`BUFFER`] if `proof_cap` is smaller. [`REFUSED`] for a leaf
/// with no key.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_commitment_proof(
    combiner: *const TlxmssCombiner,
    leaf: u32,
    proof: *mut u8,
    proof_cap: usize,
    proof_len: *mut usize,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_combiner(combiner, |combiner| {
                if proof_len.is_null() {
                    return Err(invalid("proof_len is null"));
                }
                let held = combiner.commitment_proof(leaf)?;
                *proof_len = held.len();
                if held.len() > proof_cap {
                    return Err(Error(BUFFER, format!("the proof needs {} bytes", held.len())));
                }
                out(proof, held.len(), "proof")?.copy_from_slice(&held);
                Ok(())
            })
        })
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_check_rho(
    combiner: *const TlxmssCombiner,
    leaf: u32,
    rho: *const u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_combiner(combiner, |combiner| {
                Ok(combiner.check_rho(leaf, &array::<N>(rho, "rho")?)?)
            })
        })
    }
}

/// As [`tlxmss_combine_round1`], from public data.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_combine_round1(
    combiner: *const TlxmssCombiner,
    leaf: u32,
    quorum_ids: *const u32,
    quorum_len: usize,
    shares: *const u8,
    rho: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_combiner(combiner, |combiner| {
                combine_round1(combiner.public(), leaf, quorum_ids, quorum_len, shares, rho)
            })
        })
    }
}

/// As [`tlxmss_combine_round2`], from public data.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_combine_round2(
    combiner: *const TlxmssCombiner,
    leaf: u32,
    root: *const u8,
    quorum_ids: *const u32,
    quorum_len: usize,
    rho: *const u8,
    shares: *const u8,
    share_len: usize,
    signature: *mut u8,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            with_combiner(combiner, |combiner| {
                combine_round2(
                    combiner.public(),
                    leaf,
                    root,
                    quorum_ids,
                    quorum_len,
                    rho,
                    shares,
                    share_len,
                    signature,
                )
            })
        })
    }
}

/// 1 if the signature of `signature_len` bytes of the 40-byte `message` passes the leanVM verifier under the 40-byte
/// `public_key`, else 0.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_verify(
    public_key: *const u8,
    message: *const u8,
    signature: *const u8,
    signature_len: usize,
) -> i32 {
    catch_unwind(|| unsafe {
        let (Ok(public_key), Ok(message), Ok(signature)) = (
            bytes(public_key, PUB_KEY_SIZE, "public_key"),
            bytes(message, MESSAGE_LEN, "message"),
            bytes(signature, signature_len, "signature"),
        ) else {
            return 0;
        };
        i32::from(wots::verify(public_key, message, signature))
    })
    .unwrap_or(0)
}

#[cfg(test)]
mod tests {
    /// The size defines of `include/tlxmss.h` are the constants of the crate.
    #[test]
    fn the_size_defines_of_the_header_are_the_constants_of_the_crate() {
        let header = include_str!("../include/tlxmss.h");
        let define = |name: &str| -> usize {
            let line = header
                .lines()
                .find(|line| line.starts_with(&format!("#define {name} ")))
                .unwrap();
            line.split_whitespace().nth(2).unwrap().parse().unwrap()
        };
        let expected = [
            ("TLXMSS_PUBLIC_KEY_SIZE", PUB_KEY_SIZE),
            ("TLXMSS_MESSAGE_SIZE", MESSAGE_LEN),
            ("TLXMSS_VALUE_SIZE", N),
            ("TLXMSS_CONTEXT_SIZE", ROUND1_CONTEXT_LEN),
            ("TLXMSS_VRF_ROOT_SIZE", lean_vrf::VRF_VALUE_LEN),
            ("TLXMSS_SIGNATURE_SIZE", wots::SIG_SIZE),
            ("TLXMSS_ROUND2_MAX", N * wots::V),
            ("TLXMSS_GUARD_ENABLED", GUARD_ENABLED as usize),
            ("TLXMSS_GUARD_PENDING", GUARD_PENDING as usize),
            ("TLXMSS_GUARD_EXHAUSTED", GUARD_EXHAUSTED as usize),
            ("TLXMSS_NO_COMMITMENT", NO_COMMITMENT as usize),
            ("TLXMSS_CACHE_ROOT_SIZE", 32),
            ("TLXMSS_PROOF_FIXED", crate::cache::PROOF_FIXED),
            ("TLXMSS_PROOF_MAX", PROOF_MAX),
            ("TLXMSS_ORIGIN_DKG", ORIGIN_DKG as usize),
            ("TLXMSS_ORIGIN_DEALER", ORIGIN_DEALER as usize),
            ("TLXMSS_DKG_DRY_RUN_MAX_OPERATORS", crate::dkg::dry_run::MAX_OPERATORS),
        ];
        for (name, value) in expected {
            assert_eq!(define(name), value, "{name}");
        }
    }

    use std::ffi::CString;
    use std::path::Path;
    use std::ptr;

    use crate::ffi::*;
    use crate::steps::tests::{PASSWORD, dealt_shape, exported, with_crypto};

    fn c(text: &str) -> CString {
        CString::new(text).unwrap()
    }

    /// The signer-only open of the C ABI: round 2 is TLXMSS_NO_COMMITMENT until the combiner's proof is added, an
    /// unsolicited or wrong proof is refused, and the part then equals the one of a signer that reads the cache.
    #[test]
    fn a_signer_without_the_cache_takes_proofs_through_the_c_abi() {
        let dirs = dealt_shape(4, 3);
        let files = exported(&dirs);
        let mut err = [0 as c_char; 256];
        let (keystore, cache) = &files[0];
        let held = crate::keystore::Keystore::read(keystore).unwrap().public().unwrap();
        let ranges = [TlxmssRange { first: 0, last: 7 }];
        let pin = TlxmssPin {
            public_key: held.pubkey,
            cache_sha256: held.cache.sha256,
            cache_root: held.cache.hash_tree_root.unwrap(),
            threshold: 3,
            operators: 4,
            ranges: ranges.as_ptr(),
            range_count: 1,
            origin: ORIGIN_DKG,
        };
        let (ks, cache_c) = (c(keystore.to_str().unwrap()), c(cache.to_str().unwrap()));
        let open = |records: &str, proved: bool| {
            let records = c(dirs[0].join(records).to_str().unwrap());
            let mut signer = ptr::null_mut();
            let mut err = [0 as c_char; 256];
            let code = unsafe {
                match proved {
                    true => tlxmss_signer_open_proved(
                        ks.as_ptr(),
                        PASSWORD.as_ptr(),
                        PASSWORD.len(),
                        records.as_ptr(),
                        OPEN_PROVISION,
                        &pin,
                        &mut signer,
                        err.as_mut_ptr(),
                        err.len(),
                    ),
                    false => tlxmss_signer_open_pinned(
                        ks.as_ptr(),
                        PASSWORD.as_ptr(),
                        PASSWORD.len(),
                        cache_c.as_ptr(),
                        records.as_ptr(),
                        OPEN_PROVISION,
                        &pin,
                        &mut signer,
                        err.as_mut_ptr(),
                        err.len(),
                    ),
                }
            };
            assert_eq!(
                code,
                OK,
                "{}",
                unsafe { CStr::from_ptr(err.as_ptr()) }.to_string_lossy()
            );
            signer
        };
        let (proved, full) = (open("proved", true), open("full", false));
        let mut combiner = ptr::null_mut();
        let code = unsafe {
            tlxmss_combiner_open_pinned(
                ks.as_ptr(),
                cache_c.as_ptr(),
                &pin,
                &mut combiner,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!(code, OK);
        let (mut root, mut flag) = ([0u8; 32], 9u32);
        assert_eq!(
            unsafe { tlxmss_signer_cache_root(proved, root.as_mut_ptr(), &mut flag, err.as_mut_ptr(), err.len()) },
            OK
        );
        assert_eq!((root, flag), (pin.cache_root, 1));
        assert_eq!(
            unsafe { tlxmss_signer_cache_root(full, root.as_mut_ptr(), &mut flag, err.as_mut_ptr(), err.len()) },
            OK
        );
        assert_eq!((root, flag), (pin.cache_root, 0));
        assert_eq!(
            unsafe { tlxmss_combiner_cache_root(combiner, root.as_mut_ptr(), err.as_mut_ptr(), err.len()) },
            OK
        );
        assert_eq!(root, pin.cache_root);
        let leaf = 3;
        let (mut proof, mut proof_len) = ([0u8; PROOF_MAX], 0usize);
        let code = unsafe {
            tlxmss_combiner_commitment_proof(
                combiner,
                leaf,
                proof.as_mut_ptr(),
                10,
                &mut proof_len,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!((code, proof_len), (BUFFER, 52 + 32 * 3));
        let code = unsafe {
            tlxmss_combiner_commitment_proof(
                combiner,
                leaf,
                proof.as_mut_ptr(),
                PROOF_MAX,
                &mut proof_len,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!(code, OK);
        let proof = &proof[..proof_len];
        let add = |leaf: u32, proof: &[u8]| unsafe {
            tlxmss_signer_add_proof(proved, leaf, proof.as_ptr(), proof.len(), ptr::null_mut(), 0)
        };
        assert_eq!(add(leaf, proof), REFUSED, "unsolicited");
        // Round 1 of the quorum, rho from the combiner.
        let quorum = [0u32, 1, 2];
        let signers: Vec<_> = (0..3)
            .map(|i| {
                let path = |name: &str| c(files[i].0.parent().unwrap().join(name).to_str().unwrap());
                let (k, ch, r) = (c(files[i].0.to_str().unwrap()), path("cache.ssz"), path("ffi-records"));
                let mut signer = ptr::null_mut();
                let code = unsafe {
                    tlxmss_signer_open(
                        k.as_ptr(),
                        PASSWORD.as_ptr(),
                        PASSWORD.len(),
                        ch.as_ptr(),
                        r.as_ptr(),
                        OPEN_PROVISION,
                        &mut signer,
                        ptr::null_mut(),
                        0,
                    )
                };
                assert_eq!(code, OK);
                signer
            })
            .collect();
        let context = [7u8; 32];
        let mut shares = [0u8; 20 * 3];
        for (k, &signer) in signers.iter().enumerate() {
            let signer = if k == 0 { proved } else { signer };
            let code = unsafe {
                tlxmss_round1_share(
                    signer,
                    leaf,
                    quorum.as_ptr(),
                    3,
                    context.as_ptr(),
                    shares[20 * k..].as_mut_ptr(),
                    ptr::null_mut(),
                    0,
                )
            };
            assert_eq!(code, OK);
        }
        let mut rho = [0u8; 20];
        let code = unsafe {
            tlxmss_combiner_combine_round1(
                combiner,
                leaf,
                quorum.as_ptr(),
                3,
                shares.as_ptr(),
                rho.as_mut_ptr(),
                ptr::null_mut(),
                0,
            )
        };
        assert_eq!(code, OK);
        let round2 = |signer: *const TlxmssSigner| {
            let (mut part, mut len) = ([0u8; 1600], 0usize);
            let code = unsafe {
                tlxmss_round2_shares(
                    signer,
                    leaf,
                    [0x31; 40].as_ptr(),
                    quorum.as_ptr(),
                    3,
                    rho.as_ptr(),
                    part.as_mut_ptr(),
                    part.len(),
                    &mut len,
                    ptr::null_mut(),
                    0,
                )
            };
            (code, part[..len].to_vec())
        };
        assert_eq!(round2(proved).0, NO_COMMITMENT);
        let mut bad = proof.to_vec();
        bad[0] ^= 1;
        assert_eq!(add(leaf, &bad), FAILED);
        assert_eq!(add(leaf, &[0; PROOF_MAX + 1]), INVALID);
        assert_eq!(add(leaf, proof), OK);
        let (code, part) = round2(proved);
        assert_eq!(code, OK);
        assert_eq!(round2(full), (OK, part));
        for signer in signers.into_iter().chain([proved, full]) {
            unsafe { tlxmss_signer_free(signer) };
        }
        unsafe { tlxmss_combiner_free(combiner) };
    }

    /// The combiner of the C ABI, from a public-only keystore (no `crypto`) and from one whose `crypto` is garbage,
    /// with no password, gives the signature of the signers' own combine.
    #[test]
    fn the_combiner_of_the_c_abi_combines_from_public_data_alone() {
        let dirs = dealt_shape(4, 3);
        let files = exported(&dirs);
        let mut err = [0 as c_char; 256];
        let signers: Vec<*mut TlxmssSigner> = files
            .iter()
            .zip(&dirs)
            .map(|((keystore, cache), dir)| {
                let mut signer = ptr::null_mut();
                let records = dir.join("records");
                let (keystore, cache, records) = (
                    c(keystore.to_str().unwrap()),
                    c(cache.to_str().unwrap()),
                    c(records.to_str().unwrap()),
                );
                let code = unsafe {
                    tlxmss_signer_open(
                        keystore.as_ptr(),
                        PASSWORD.as_ptr(),
                        PASSWORD.len(),
                        cache.as_ptr(),
                        records.as_ptr(),
                        OPEN_PROVISION,
                        &mut signer,
                        err.as_mut_ptr(),
                        err.len(),
                    )
                };
                assert_eq!(code, OK);
                signer
            })
            .collect();
        let (keystore, cache) = &files[3];
        let held = crate::keystore::Keystore::read(keystore).unwrap().public().unwrap();
        let held_ranges = [TlxmssRange { first: 0, last: 7 }];
        let lock_pin = TlxmssPin {
            public_key: held.pubkey,
            cache_sha256: held.cache.sha256,
            cache_root: held.cache.hash_tree_root.unwrap(),
            threshold: 3,
            operators: 4,
            ranges: held_ranges.as_ptr(),
            range_count: 1,
            origin: ORIGIN_DKG,
        };
        let mut combiners = vec![];
        for (k, crypto) in [None, Some("garbage".into())].into_iter().enumerate() {
            let public = dirs[3].join(format!("public{k}.json"));
            std::fs::write(&public, with_crypto(keystore, crypto)).unwrap();
            let (public, cache) = (c(public.to_str().unwrap()), c(cache.to_str().unwrap()));
            let mut combiner = ptr::null_mut();
            let code = unsafe {
                tlxmss_combiner_open_pinned(
                    public.as_ptr(),
                    cache.as_ptr(),
                    &lock_pin,
                    &mut combiner,
                    err.as_mut_ptr(),
                    err.len(),
                )
            };
            assert_eq!(code, OK);
            combiners.push(combiner);
        }
        // A pin that differs from the keystore in one field, or no pin, is refused.
        let (public, cache_c) = (c(keystore.to_str().unwrap()), c(cache.to_str().unwrap()));
        let wrong = TlxmssPin {
            threshold: 2,
            ..lock_pin
        };
        let mut refused = ptr::null_mut();
        for (pin, want) in [(&wrong as *const TlxmssPin, LOAD), (ptr::null(), INVALID)] {
            let code = unsafe {
                tlxmss_combiner_open_pinned(
                    public.as_ptr(),
                    cache_c.as_ptr(),
                    pin,
                    &mut refused,
                    err.as_mut_ptr(),
                    err.len(),
                )
            };
            assert_eq!(code, want);
            assert!(refused.is_null());
        }
        // The pinned signer opens with the right pin, and refuses a wrong one.
        let records = c(dirs[3].join("pinned").to_str().unwrap());
        let mut pinned = ptr::null_mut();
        for (pin, want) in [(&wrong as *const TlxmssPin, LOAD), (&lock_pin as *const TlxmssPin, OK)] {
            let code = unsafe {
                tlxmss_signer_open_pinned(
                    public.as_ptr(),
                    PASSWORD.as_ptr(),
                    PASSWORD.len(),
                    cache_c.as_ptr(),
                    records.as_ptr(),
                    OPEN_PROVISION,
                    pin,
                    &mut pinned,
                    err.as_mut_ptr(),
                    err.len(),
                )
            };
            assert_eq!(code, want);
        }
        // A raised floor closes the leaves below it.
        assert_eq!(
            unsafe { tlxmss_signer_raise_floor(pinned, 0, 5, err.as_mut_ptr(), err.len()) },
            OK
        );
        let mut state = TlxmssGuardState::default();
        let code = unsafe { tlxmss_signer_guard_state(pinned, 4, &mut state, err.as_mut_ptr(), err.len()) };
        assert_eq!((code, state.state, state.floor, state.base), (OK, GUARD_ENABLED, 5, 5));
        unsafe { tlxmss_signer_free(pinned) };
        let (mut t, mut n, mut leaves, mut public_key) = (0, 0, 0, [0u8; PUB_KEY_SIZE]);
        let code = unsafe {
            tlxmss_combiner_info(
                combiners[0],
                &mut t,
                &mut n,
                &mut leaves,
                public_key.as_mut_ptr(),
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!((code, t, n, leaves), (OK, 3, 4, 8));
        let (mut ranges, mut len) = ([TlxmssRange { first: 9, last: 9 }; 16], 0);
        let code = unsafe {
            tlxmss_combiner_ranges(
                combiners[0],
                ranges.as_mut_ptr(),
                16,
                &mut len,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!((code, len, ranges[0]), (OK, 1, TlxmssRange { first: 0, last: 7 }));

        let (leaf, root, quorum, context) = (6u32, [0x42u8; MESSAGE_LEN], [0u32, 2, 3], [9u8; ROUND1_CONTEXT_LEN]);
        let mut round1 = vec![];
        for &j in &quorum {
            let mut share = [0u8; N];
            let code = unsafe {
                tlxmss_round1_share(
                    signers[j as usize],
                    leaf,
                    quorum.as_ptr(),
                    3,
                    context.as_ptr(),
                    share.as_mut_ptr(),
                    err.as_mut_ptr(),
                    err.len(),
                )
            };
            assert_eq!(code, OK);
            round1.extend_from_slice(&share);
        }
        let mut rho = [0u8; N];
        let code = unsafe {
            tlxmss_combine_round1(
                signers[0],
                leaf,
                quorum.as_ptr(),
                3,
                round1.as_ptr(),
                rho.as_mut_ptr(),
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!(code, OK);
        let mut round2 = vec![];
        let mut share_len = 0;
        for &j in &quorum {
            let mut share = [0u8; N * wots::V];
            let code = unsafe {
                tlxmss_round2_shares(
                    signers[j as usize],
                    leaf,
                    root.as_ptr(),
                    quorum.as_ptr(),
                    3,
                    rho.as_ptr(),
                    share.as_mut_ptr(),
                    share.len(),
                    &mut share_len,
                    err.as_mut_ptr(),
                    err.len(),
                )
            };
            assert_eq!(code, OK);
            round2.extend_from_slice(&share[..share_len]);
        }
        let mut expected = [0u8; lean_xmss::SIG_SIZE];
        let code = unsafe {
            tlxmss_combine_round2(
                signers[0],
                leaf,
                root.as_ptr(),
                quorum.as_ptr(),
                3,
                rho.as_ptr(),
                round2.as_ptr(),
                share_len,
                expected.as_mut_ptr(),
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!(code, OK);
        for &combiner in &combiners {
            let mut value = [0u8; N];
            let code = unsafe {
                tlxmss_combiner_combine_round1(
                    combiner,
                    leaf,
                    quorum.as_ptr(),
                    3,
                    round1.as_ptr(),
                    value.as_mut_ptr(),
                    err.as_mut_ptr(),
                    err.len(),
                )
            };
            assert_eq!((code, value), (OK, rho));
            assert_eq!(
                unsafe { tlxmss_combiner_check_rho(combiner, leaf, rho.as_ptr(), err.as_mut_ptr(), err.len()) },
                OK
            );
            let wrong = [0u8; N];
            assert_eq!(
                unsafe { tlxmss_combiner_check_rho(combiner, leaf, wrong.as_ptr(), err.as_mut_ptr(), err.len()) },
                FAILED
            );
            assert_eq!(
                unsafe { tlxmss_combiner_check_rho(combiner, 8, rho.as_ptr(), err.as_mut_ptr(), err.len()) },
                REFUSED
            );
            let mut signature = [0u8; lean_xmss::SIG_SIZE];
            let code = unsafe {
                tlxmss_combiner_combine_round2(
                    combiner,
                    leaf,
                    root.as_ptr(),
                    quorum.as_ptr(),
                    3,
                    rho.as_ptr(),
                    round2.as_ptr(),
                    share_len,
                    signature.as_mut_ptr(),
                    err.as_mut_ptr(),
                    err.len(),
                )
            };
            assert_eq!(code, OK);
            assert_eq!(signature, expected);
            assert_eq!(
                unsafe { tlxmss_verify(public_key.as_ptr(), root.as_ptr(), signature.as_ptr(), signature.len()) },
                1
            );
        }
        // A cache that does not match is a load error.
        let other = exported(&dealt_shape(4, 3));
        let public = c(dirs[3].join("public0.json").to_str().unwrap());
        let cache = c(other[0].1.to_str().unwrap());
        let mut combiner = ptr::null_mut();
        let code = unsafe {
            tlxmss_combiner_open_pinned(
                public.as_ptr(),
                cache.as_ptr(),
                &lock_pin,
                &mut combiner,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!((code, combiner.is_null()), (LOAD, true));
        for combiner in combiners {
            unsafe { tlxmss_combiner_free(combiner) };
        }
        for signer in signers {
            unsafe { tlxmss_signer_free(signer) };
        }
    }

    fn error_text(err: &[c_char]) -> String {
        let bytes: Vec<u8> = err.iter().take_while(|&&c| c != 0).map(|&c| c as u8).collect();
        String::from_utf8(bytes).unwrap()
    }

    /// Opens the signer of `keystore` through the ABI: the code, the handle and the error text.
    fn open(
        keystore: &Path,
        cache: &Path,
        records: &Path,
        password: &[u8],
        mode: u32,
    ) -> (i32, *mut TlxmssSigner, String) {
        let (keystore, cache, records) = (
            c(keystore.to_str().unwrap()),
            c(cache.to_str().unwrap()),
            c(records.to_str().unwrap()),
        );
        let (mut signer, mut err) = (ptr::null_mut(), [0 as c_char; 512]);
        let code = unsafe {
            tlxmss_signer_open(
                keystore.as_ptr(),
                password.as_ptr(),
                password.len(),
                cache.as_ptr(),
                records.as_ptr(),
                mode,
                &mut signer,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        (code, signer, error_text(&err))
    }

    fn round1(signer: *const TlxmssSigner, leaf: u32) -> (i32, String) {
        let (quorum, context, mut share, mut err) =
            ([0u32, 1, 2], [0u8; ROUND1_CONTEXT_LEN], [0u8; N], [0 as c_char; 512]);
        let code = unsafe {
            tlxmss_round1_share(
                signer,
                leaf,
                quorum.as_ptr(),
                3,
                context.as_ptr(),
                share.as_mut_ptr(),
                err.as_mut_ptr(),
                err.len(),
            )
        };
        (code, error_text(&err))
    }

    /// The open modes of the ABI: no default mode, a resume of missing records refused, a recovery that refuses
    /// round 1 until its fence, and a password as a byte buffer that must be UTF-8.
    #[test]
    fn the_signer_of_the_c_abi_opens_in_an_explicit_mode() {
        let dirs = dealt_shape(4, 3);
        let files = exported(&dirs);
        let ((keystore, cache), records) = (&files[0], dirs[0].join("records"));
        let password = PASSWORD.as_bytes();
        for mode in [0, 4] {
            let (code, signer, text) = open(keystore, cache, &records, password, mode);
            assert_eq!((code, signer.is_null()), (INVALID, true), "{text}");
        }
        let (code, _, text) = open(keystore, cache, &records, password, OPEN_RESUME);
        assert_eq!(code, LOAD);
        assert!(text.contains("missing"), "{text}");
        let (code, _, text) = open(keystore, cache, &records, &[0xff, 0xfe], OPEN_PROVISION);
        assert_eq!((code, text.as_str()), (INVALID, "password is not UTF-8"));
        let (code, _, text) = open(keystore, cache, &records, b"wrong", OPEN_PROVISION);
        assert_eq!(code, LOAD, "{text}");
        let (code, signer, _) = open(keystore, cache, &records, password, OPEN_PROVISION);
        assert_eq!(code, OK);
        // A second handle on the records of a live one.
        let (code, _, text) = open(keystore, cache, &records, password, OPEN_RESUME);
        assert_eq!(code, LOAD);
        assert!(text.contains("another signer"), "{text}");
        unsafe { tlxmss_signer_free(signer) };
        let (code, signer, _) = open(keystore, cache, &records, password, OPEN_RECOVER);
        assert_eq!(code, OK);
        let (code, text) = round1(signer, 3);
        assert_eq!(code, REFUSED);
        assert!(text.contains("awaits its recovery fence"), "{text}");
        let (mut state, mut err) = (TlxmssGuardState::default(), [0 as c_char; 256]);
        let code = unsafe { tlxmss_signer_guard_state(signer, 3, &mut state, err.as_mut_ptr(), err.len()) };
        assert_eq!((code, state.state, state.base), (OK, GUARD_PENDING, 0));
        assert_eq!(
            unsafe { tlxmss_signer_raise_floor(signer, 0, 4, err.as_mut_ptr(), err.len()) },
            OK
        );
        assert_eq!(round1(signer, 3).0, REFUSED);
        assert_eq!(round1(signer, 4).0, OK);
        unsafe { tlxmss_signer_free(signer) };
        let (code, signer, _) = open(keystore, cache, &records, password, OPEN_RESUME);
        assert_eq!(code, OK);
        unsafe { tlxmss_signer_free(signer) };
    }

    /// EIP-8559 through the ABI: an export of fresh records holds no leaf, an import of another chain is refused, an
    /// import leaves the signer at level 1 with the imported leaves closed after the fence, and the export then holds
    /// them; a small buffer is TLXMSS_BUFFER with the length set.
    #[test]
    fn eip_8559_files_cross_the_c_abi() {
        let dirs = dealt_shape(4, 3);
        let files = exported(&dirs);
        let (keystore, cache) = &files[0];
        let password = PASSWORD.as_bytes();
        let (gvr, mut err) = ([0x4b; 32], [0 as c_char; 512]);
        let export = |signer: *const TlxmssSigner| -> String {
            let (mut json, mut len, mut err) = (vec![0u8; 8], 0usize, [0 as c_char; 512]);
            let code = unsafe {
                tlxmss_signer_export_8559(
                    signer,
                    gvr.as_ptr(),
                    json.as_mut_ptr(),
                    8,
                    &mut len,
                    err.as_mut_ptr(),
                    512,
                )
            };
            assert_eq!(code, BUFFER, "{}", error_text(&err));
            json.resize(len, 0);
            let code = unsafe {
                tlxmss_signer_export_8559(
                    signer,
                    gvr.as_ptr(),
                    json.as_mut_ptr(),
                    len,
                    &mut len,
                    err.as_mut_ptr(),
                    512,
                )
            };
            assert_eq!(code, OK, "{}", error_text(&err));
            String::from_utf8(json).unwrap()
        };
        let (code, signer, _) = open(keystore, cache, &dirs[0].join("records"), password, OPEN_PROVISION);
        assert_eq!(code, OK);
        let handle = unsafe { signer.as_ref() }.expect("an open signer handle");
        let public_key = handle.0.read().unwrap().as_ref().unwrap().key().public_key();
        let fresh = export(signer);
        assert!(fresh.contains("\"used_leaf_ranges\": []"), "{fresh}");
        unsafe { tlxmss_signer_free(signer) };

        let file = crate::interchange::write(&public_key, &gvr, &[(0, 2)]);
        let (code, signer, _) = open(keystore, cache, &dirs[0].join("imported"), password, OPEN_RECOVER);
        assert_eq!(code, OK);
        let import = |root: &[u8; 32], err: &mut [c_char]| {
            let (mut blocks, mut attestations) = (9usize, 9usize);
            let code = unsafe {
                tlxmss_signer_import_8559(
                    signer,
                    root.as_ptr(),
                    file.as_ptr(),
                    file.len(),
                    &mut blocks,
                    &mut attestations,
                    err.as_mut_ptr(),
                    err.len(),
                )
            };
            (code, blocks, attestations)
        };
        let (code, ..) = import(&[0; 32], &mut err);
        assert_eq!(code, REFUSED, "{}", error_text(&err));
        assert!(error_text(&err).contains("another chain"));
        assert_eq!(import(&gvr, &mut err), (OK, 0, 0), "{}", error_text(&err));
        let mut state = TlxmssGuardState::default();
        let code = unsafe { tlxmss_signer_guard_state(signer, 3, &mut state, err.as_mut_ptr(), err.len()) };
        // The one-off region: the imported leaves are marked one by one, no floor.
        assert_eq!((code, state.state, state.floor), (OK, GUARD_PENDING, 0));
        assert_eq!(round1(signer, 3).0, REFUSED);
        assert_eq!(
            unsafe { tlxmss_signer_raise_floor(signer, 0, 0, err.as_mut_ptr(), err.len()) },
            OK
        );
        assert_eq!(round1(signer, 1).0, REFUSED);
        assert_eq!(round1(signer, 2).0, REFUSED);
        assert_eq!(round1(signer, 3).0, OK);
        let again = export(signer);
        assert_eq!(
            crate::interchange::read(&again, &public_key, &gvr).unwrap().ranges,
            vec![(0, 2)]
        );
        unsafe { tlxmss_signer_free(signer) };
    }

    /// A free waits for the calls in flight on other threads; a call after it fails cleanly, a second free does
    /// nothing, and the records are free for the next handle.
    #[test]
    fn a_free_waits_for_calls_in_flight_and_later_calls_fail_cleanly() {
        use std::sync::Arc;
        use std::sync::atomic::{AtomicUsize, Ordering};
        let dirs = dealt_shape(4, 3);
        let files = exported(&dirs);
        let ((keystore, cache), records) = (&files[0], dirs[0].join("records"));
        let password = PASSWORD.as_bytes();
        let (code, signer, _) = open(keystore, cache, &records, password, OPEN_PROVISION);
        assert_eq!(code, OK);
        let calls = Arc::new(AtomicUsize::new(0));
        let address = signer as usize;
        let threads: Vec<_> = (0..4)
            .map(|_| {
                let calls = calls.clone();
                std::thread::spawn(move || {
                    loop {
                        let (code, text) = round1(address as *const TlxmssSigner, 5);
                        calls.fetch_add(1, Ordering::Relaxed);
                        match code {
                            OK => continue,
                            INVALID => return text,
                            other => panic!("{other}: {text}"),
                        }
                    }
                })
            })
            .collect();
        while calls.load(Ordering::Relaxed) < 40 {
            std::thread::yield_now();
        }
        unsafe { tlxmss_signer_free(signer) };
        for thread in threads {
            assert_eq!(thread.join().unwrap(), "the signer is freed");
        }
        assert_eq!(round1(signer, 5), (INVALID, "the signer is freed".to_string()));
        let mut err = [0 as c_char; 64];
        assert_eq!(
            unsafe { tlxmss_signer_raise_floor(signer, 0, 6, err.as_mut_ptr(), err.len()) },
            INVALID
        );
        unsafe { tlxmss_signer_free(signer) };
        let (code, again, text) = open(keystore, cache, &records, password, OPEN_RESUME);
        assert_eq!(code, OK, "{text}");
        unsafe { tlxmss_signer_free(again) };
        // The combiner handle too.
        let held = crate::keystore::Keystore::read(keystore).unwrap().public().unwrap();
        let held_ranges = [TlxmssRange { first: 0, last: 7 }];
        let pin = TlxmssPin {
            public_key: held.pubkey,
            cache_sha256: held.cache.sha256,
            cache_root: held.cache.hash_tree_root.unwrap(),
            threshold: 3,
            operators: 4,
            ranges: held_ranges.as_ptr(),
            range_count: 1,
            origin: ORIGIN_DKG,
        };
        let (public, cache) = (c(keystore.to_str().unwrap()), c(cache.to_str().unwrap()));
        let mut combiner = ptr::null_mut();
        let code = unsafe {
            tlxmss_combiner_open_pinned(
                public.as_ptr(),
                cache.as_ptr(),
                &pin,
                &mut combiner,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!(code, OK);
        unsafe { tlxmss_combiner_free(combiner) };
        let rho = [0u8; N];
        assert_eq!(
            unsafe { tlxmss_combiner_check_rho(combiner, 1, rho.as_ptr(), err.as_mut_ptr(), err.len()) },
            INVALID
        );
        unsafe { tlxmss_combiner_free(combiner) };
    }
}

//! The C ABI of [`crate::steps`], which `include/tlxmss.h` declares.
//!
//! - Each function returns [`OK`] or an error code, and writes the error text, NUL-terminated and cut to fit, to the
//!   buffer `err` of `err_len` bytes that the caller passes, if it is not null. A caller buffer, not a thread-local
//!   last error, because a Go goroutine can move to another thread between two calls.
//! - Each function catches a panic and returns [`PANIC`].
//! - A handle is safe to use from several threads at once.

#![allow(clippy::missing_safety_doc)]

use std::ffi::{CStr, c_char};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::slice;

use crate::steps::{Signer, StepError};

pub mod dkg;
use crate::wots::{self, Digest};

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

/// The opaque handle of a [`Signer`].
pub struct TlxmssSigner(Signer);

struct Error(i32, String);

impl From<StepError> for Error {
    fn from(error: StepError) -> Error {
        match error {
            StepError::Invalid(reason) => Error(INVALID, reason),
            StepError::Refused(reason) => Error(REFUSED, reason),
            StepError::Failed(reason) => Error(FAILED, reason),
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

unsafe fn handle<'a>(signer: *const TlxmssSigner) -> Result<&'a Signer, Error> {
    match signer.is_null() {
        true => Err(invalid("the signer is null")),
        false => Ok(unsafe { &(*signer).0 }),
    }
}

unsafe fn out<'a>(pointer: *mut u8, length: usize, name: &str) -> Result<&'a mut [u8], Error> {
    match pointer.is_null() {
        true => Err(invalid(&format!("{name} is null"))),
        false => Ok(unsafe { slice::from_raw_parts_mut(pointer, length) }),
    }
}

/// Loads the key share of a keystore and its cache, with the leaf records in `records`, into `*out`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_open(
    keystore: *const c_char,
    password: *const c_char,
    cache: *const c_char,
    records: *const c_char,
    out: *mut *mut TlxmssSigner,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let (keystore, password) = (text(keystore, "keystore")?, text(password, "password")?);
            let (cache, records) = (text(cache, "cache")?, text(records, "records")?);
            if out.is_null() {
                return Err(invalid("out is null"));
            }
            let signer = Signer::open(Path::new(keystore), password, Path::new(cache), Path::new(records))
                .map_err(|reason| Error(LOAD, reason))?;
            *out = Box::into_raw(Box::new(TlxmssSigner(signer)));
            Ok(())
        })
    }
}

/// Frees a handle of [`tlxmss_signer_open`]. A null handle is fine.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_free(signer: *mut TlxmssSigner) {
    if !signer.is_null() {
        drop(unsafe { Box::from_raw(signer) });
    }
}

/// The operator number, the threshold, the count of operators and of leaves (of all ranges, [`tlxmss_signer_ranges`]),
/// and the 32-byte public key.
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
            let key = handle(signer)?.key();
            if id.is_null() || threshold.is_null() || operators.is_null() || leaves.is_null() {
                return Err(invalid("an output is null"));
            }
            *id = key.id() as u32;
            *threshold = key.threshold() as u32;
            *operators = key.operators() as u32;
            *leaves = key.leaves() as u32;
            out(public_key, 32, "public_key")?.copy_from_slice(&key.public_key());
            Ok(())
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
            let key = handle(signer)?.key();
            if len.is_null() {
                return Err(invalid("len is null"));
            }
            let held = key.ranges().as_slice();
            *len = held.len();
            if cap < held.len() {
                return Err(Error(
                    BUFFER,
                    format!("the key has {} ranges, the buffer {cap}", held.len()),
                ));
            }
            if ranges.is_null() {
                return Err(invalid("ranges is null"));
            }
            let out = slice::from_raw_parts_mut(ranges, held.len());
            for (out, &(first, last)) in out.iter_mut().zip(held) {
                *out = TlxmssRange { first, last };
            }
            Ok(())
        })
    }
}

/// The 16-byte round-1 part of this operator at `leaf` for `quorum`, under the 32-byte `context`.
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
            let signer = handle(signer)?;
            let (quorum, context) = (quorum(quorum_ids, quorum_len)?, array::<32>(context, "context")?);
            let part = signer.round1_share(leaf, &quorum, &context)?;
            out(share, 16, "share")?.copy_from_slice(&part);
            Ok(())
        })
    }
}

/// The 16-byte `rho` from the round-1 parts of `quorum`, 16 bytes each in the order of `quorum`, checked against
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
            let signer = handle(signer)?;
            let quorum = quorum(quorum_ids, quorum_len)?;
            let shares: Vec<Digest> = bytes(shares, 16 * quorum.len(), "shares")?
                .chunks(16)
                .map(|share| share.try_into().unwrap())
                .collect();
            let value = signer.combine_round1(leaf, &quorum, &shares)?;
            out(rho, 16, "rho")?.copy_from_slice(&value);
            Ok(())
        })
    }
}

/// The round-2 part of this operator for the 32-byte `root` at `leaf`, at most 1,024 bytes, into `share` of
/// `share_cap` bytes, with its length in `*share_len`. It records `root` at `leaf` first, and refuses another root.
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
            let signer = handle(signer)?;
            let (root, rho) = (array::<32>(root, "root")?, array::<16>(rho, "rho")?);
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
    }
}

/// The 1,556-byte signature of `root` at `leaf` from the round-2 parts of `quorum`, each of `share_len` bytes,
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
            let signer = handle(signer)?;
            let (root, rho) = (array::<32>(root, "root")?, array::<16>(rho, "rho")?);
            let quorum = quorum(quorum_ids, quorum_len)?;
            let all = bytes(shares, share_len * quorum.len(), "shares")?;
            let shares: Vec<&[u8]> = match share_len {
                0 => vec![&[][..]; quorum.len()],
                _ => all.chunks(share_len).collect(),
            };
            let value = signer.combine_round2(leaf, &root, &quorum, &rho, &shares)?;
            out(signature, lean_xmss::SIG_SIZE, "signature")?.copy_from_slice(&value);
            Ok(())
        })
    }
}

/// 1 if the signature of `signature_len` bytes of the 32-byte `message` passes the leanVM verifier under the 32-byte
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
            bytes(public_key, 32, "public_key"),
            bytes(message, 32, "message"),
            bytes(signature, signature_len, "signature"),
        ) else {
            return 0;
        };
        i32::from(wots::verify(public_key, message, signature))
    })
    .unwrap_or(0)
}

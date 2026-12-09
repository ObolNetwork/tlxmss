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

use crate::steps::{Combiner, Pin, Public, Signer, StepError};

pub mod dkg;
use crate::ranges::Ranges;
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

/// The opaque handle of a [`Combiner`]: public data only, no key share.
pub struct TlxmssCombiner(Combiner);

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

unsafe fn combiner<'a>(combiner: *const TlxmssCombiner) -> Result<&'a Combiner, Error> {
    match combiner.is_null() {
        true => Err(invalid("the combiner is null")),
        false => Ok(unsafe { &(*combiner).0 }),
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

/// The fields of a key that the operator-signed cluster lock pins, as `include/tlxmss.h` declares it.
#[repr(C)]
pub struct TlxmssPin {
    pub public_key: [u8; 32],
    pub cache_sha256: [u8; 32],
    pub threshold: u32,
    pub operators: u32,
    pub ranges: *const TlxmssRange,
    pub range_count: usize,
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
        threshold: pin.threshold as usize,
        operators: pin.operators as usize,
        ranges,
    })
}

/// [`tlxmss_signer_open`] that first checks the clear fields of the keystore against `pin`, the fields of the key in
/// the operator-signed cluster lock, and refuses ([`LOAD`]) a keystore or cache that differs in any of them.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn tlxmss_signer_open_pinned(
    keystore: *const c_char,
    password: *const c_char,
    cache: *const c_char,
    records: *const c_char,
    expected: *const TlxmssPin,
    out: *mut *mut TlxmssSigner,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            let (keystore, password) = (text(keystore, "keystore")?, text(password, "password")?);
            let (cache, records) = (text(cache, "cache")?, text(records, "records")?);
            let expected = pin(expected)?;
            if out.is_null() {
                return Err(invalid("out is null"));
            }
            let signer = Signer::open_pinned(
                Path::new(keystore),
                password,
                Path::new(cache),
                Path::new(records),
                Some(&expected),
            )
            .map_err(|reason| Error(LOAD, reason))?;
            *out = Box::into_raw(Box::new(TlxmssSigner(signer)));
            Ok(())
        })
    }
}

/// Raises the floor of the leaf guard of the range of `floor`: the leaves of that range below `floor` are closed,
/// durably, as for a fresh start. It never lowers a floor.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_signer_raise_floor(
    signer: *const TlxmssSigner,
    floor: u32,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            handle(signer)?
                .guard()
                .raise_floor(floor)
                .map_err(|reason| Error(REFUSED, reason))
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
            write_ranges(handle(signer)?.key().ranges(), ranges, cap, len)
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
            combine_round1(handle(signer)?.public(), leaf, quorum_ids, quorum_len, shares, rho)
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
            let public = handle(signer)?.public();
            combine_round2(
                public, leaf, root, quorum_ids, quorum_len, rho, shares, share_len, signature,
            )
        })
    }
}

/// Writes `held` to `ranges` of `cap` entries, and their count to `*len`.
unsafe fn write_ranges(held: &Ranges, ranges: *mut TlxmssRange, cap: usize, len: *mut usize) -> Result<(), Error> {
    if len.is_null() {
        return Err(invalid("len is null"));
    }
    let held = held.as_slice();
    unsafe { *len = held.len() };
    if cap < held.len() {
        return Err(Error(
            BUFFER,
            format!("the key has {} ranges, the buffer {cap}", held.len()),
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
        let shares: Vec<Digest> = bytes(shares, 16 * quorum.len(), "shares")?
            .chunks(16)
            .map(|share| share.try_into().unwrap())
            .collect();
        let value = public.combine_round1(leaf, &quorum, &shares)?;
        out(rho, 16, "rho")?.copy_from_slice(&value);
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
        let (root, rho) = (array::<32>(root, "root")?, array::<16>(rho, "rho")?);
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
            *out = Box::into_raw(Box::new(TlxmssCombiner(combiner)));
            Ok(())
        })
    }
}

/// Frees a handle of [`tlxmss_combiner_open_pinned`]. A null handle is fine.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tlxmss_combiner_free(combiner: *mut TlxmssCombiner) {
    if !combiner.is_null() {
        drop(unsafe { Box::from_raw(combiner) });
    }
}

/// The threshold, the count of operators and of leaves (of all ranges, [`tlxmss_combiner_ranges`]), and the 32-byte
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
            let combiner = self::combiner(combiner)?;
            if threshold.is_null() || operators.is_null() || leaves.is_null() {
                return Err(invalid("an output is null"));
            }
            *threshold = combiner.threshold() as u32;
            *operators = combiner.operators() as u32;
            *leaves = combiner.ranges().count() as u32;
            out(public_key, 32, "public_key")?.copy_from_slice(&combiner.public_key());
            Ok(())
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
            write_ranges(self::combiner(combiner)?.ranges(), ranges, cap, len)
        })
    }
}

/// [`OK`] if the 16-byte `rho` is the value of the commitment `c_e` of `leaf`, [`FAILED`] if not, [`REFUSED`] for a
/// leaf with no key.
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
            let combiner = self::combiner(combiner)?;
            Ok(combiner.check_rho(leaf, &array::<16>(rho, "rho")?)?)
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
            combine_round1(
                self::combiner(combiner)?.public(),
                leaf,
                quorum_ids,
                quorum_len,
                shares,
                rho,
            )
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
            let public = self::combiner(combiner)?.public();
            combine_round2(
                public, leaf, root, quorum_ids, quorum_len, rho, shares, share_len, signature,
            )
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

#[cfg(test)]
mod tests {
    use std::ffi::CString;
    use std::ptr;

    use crate::ffi::*;
    use crate::steps::tests::{PASSWORD, dealt_shape, exported, with_crypto};

    fn c(text: &str) -> CString {
        CString::new(text).unwrap()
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
                let password = c(PASSWORD);
                let code = unsafe {
                    tlxmss_signer_open(
                        keystore.as_ptr(),
                        password.as_ptr(),
                        cache.as_ptr(),
                        records.as_ptr(),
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
            cache_sha256: held.cache_checksum,
            threshold: 3,
            operators: 4,
            ranges: held_ranges.as_ptr(),
            range_count: 1,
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
        let (password, records) = (c(PASSWORD), c(dirs[3].join("pinned").to_str().unwrap()));
        let mut pinned = ptr::null_mut();
        for (pin, want) in [(&wrong as *const TlxmssPin, LOAD), (&lock_pin as *const TlxmssPin, OK)] {
            let code = unsafe {
                tlxmss_signer_open_pinned(
                    public.as_ptr(),
                    password.as_ptr(),
                    cache_c.as_ptr(),
                    records.as_ptr(),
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
            unsafe { tlxmss_signer_raise_floor(pinned, 5, err.as_mut_ptr(), err.len()) },
            OK
        );
        assert_eq!(unsafe { pinned.as_ref() }.unwrap().0.guard().state(4).unwrap().base, 5);
        unsafe { tlxmss_signer_free(pinned) };
        let (mut t, mut n, mut leaves, mut public_key) = (0, 0, 0, [0u8; 32]);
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

        let (leaf, root, quorum, context) = (6u32, [0x42u8; 32], [0u32, 2, 3], [9u8; 32]);
        let mut round1 = vec![];
        for &j in &quorum {
            let mut share = [0u8; 16];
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
        let mut rho = [0u8; 16];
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
            let mut share = [0u8; 1024];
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
            let mut value = [0u8; 16];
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
            let wrong = [0u8; 16];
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
}

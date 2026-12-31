//! The C ABI of the trusted dealer ([`crate::dealer`]), for a DV client that makes dealer keys, as `charon create
//! cluster` does for BLS keys. One call deals one validator key to the output directories of all operators. The
//! client computes the leaves from its layout, as for [`super::dkg::tlxmss_dkg_new_ranges`], and records the origin
//! `dealer` in its signed lock, so that its validator clients import with [`super::ORIGIN_DEALER`] in their pin.

use std::ffi::c_char;
use std::path::PathBuf;
use std::slice;

use crate::dealer::{self, DealSpec, LayoutParams};
use crate::ffi::dkg::{chain_id_of, kdf_of};
use crate::ffi::{Error, FAILED, TlxmssRange, call, invalid, password, text};
use crate::ranges::Ranges;
use crate::wots::PUB_KEY_SIZE;

/// What a dealer makes, as `include/tlxmss.h` declares it.
#[repr(C)]
pub struct TlxmssDealSpec {
    pub threshold: u32,
    pub operators: u32,
    /// The leaves of the key, as for `tlxmss_dkg_new_ranges`.
    pub ranges: *const TlxmssRange,
    pub range_count: usize,
    /// The layout's name and version, the keystores' `layout`, or null for none; its one-off region gets `ρ_e`.
    pub layout: *const c_char,
    /// The layout's parameters for the manifest, if `lifetime_epochs` is not 0; `role` may be null.
    pub anchor_epoch: u64,
    pub start_epoch: u64,
    pub lifetime_epochs: u64,
    pub role: *const c_char,
    /// 1 for a VRF tree over the slots `vrf_first_slot..=vrf_last_slot`, 0 for none.
    pub has_vrf: u32,
    pub vrf_first_slot: u32,
    pub vrf_last_slot: u32,
    /// `TLXMSS_KDF_*` and its parameter, 0 for the default.
    pub kdf: u32,
    pub kdf_param: u32,
    /// The chain of the keys, the keystores' `chain_id`: `1 <= chain_id < 2^31`.
    pub chain_id: u32,
}

/// The public outcome of a deal, as `include/tlxmss.h` declares it.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlxmssDealResult {
    pub public_key: [u8; PUB_KEY_SIZE],
    pub cache_sha256: [u8; 32],
    pub cache_root: [u8; 32],
    pub cache_size: u64,
    pub has_vrf_root: u32,
    pub vrf_root: [u8; lean_vrf::VRF_VALUE_LEN],
    pub deal_id: [u8; 16],
    /// The leaves of the one-off region whose `ρ_e` the dealer wrote.
    pub one_off_leaves: u32,
}

/// Deals a key ([`dealer::deal_key`]): it writes the keystore of operator `i` under its password, the cache, the
/// provisioned leaf records, the one-off `ρ_e` and the manifest to `output_dirs[i]`, each new or empty, for `count`
/// operators, and its public outcome to `*result`. The passwords are byte buffers, as for `tlxmss_signer_open`.
/// [`INVALID`](crate::ffi::INVALID) for a bad argument, [`FAILED`] if the deal refuses (a shape, a layout or an
/// output directory) or a file cannot be written, with the reason. A failed deal can leave files in the directories.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn tlxmss_deal(
    spec: *const TlxmssDealSpec,
    output_dirs: *const *const c_char,
    passwords: *const *const u8,
    password_lens: *const usize,
    count: usize,
    result: *mut TlxmssDealResult,
    err: *mut c_char,
    err_len: usize,
) -> i32 {
    unsafe {
        call(err, err_len, || {
            if spec.is_null() || output_dirs.is_null() || passwords.is_null() || password_lens.is_null() {
                return Err(invalid(
                    "spec, output_dirs, passwords and password_lens must not be null",
                ));
            }
            let spec = &*spec;
            if spec.ranges.is_null() || spec.range_count == 0 {
                return Err(invalid("the spec has no ranges"));
            }
            let ranges = slice::from_raw_parts(spec.ranges, spec.range_count);
            let ranges = Ranges::new(ranges.iter().map(|range| (range.first, range.last)).collect())
                .map_err(|reason| invalid(&format!("the ranges: {reason}")))?;
            let layout = match spec.layout.is_null() {
                true => None,
                false => Some(text(spec.layout, "layout")?.to_string()),
            };
            let layout_params = match (layout.is_some(), spec.lifetime_epochs) {
                (true, lifetime) if lifetime > 0 => Some(LayoutParams {
                    anchor_epoch: spec.anchor_epoch,
                    role: match spec.role.is_null() {
                        true => None,
                        false => Some(text(spec.role, "role")?.to_string()),
                    },
                    start_epoch: spec.start_epoch,
                    lifetime_epochs: lifetime,
                }),
                _ => None,
            };
            let vrf_slots = match spec.has_vrf {
                0 => None,
                1 => Some((spec.vrf_first_slot, spec.vrf_last_slot)),
                other => return Err(invalid(&format!("has_vrf is {other}, not 0 or 1"))),
            };
            let deal = DealSpec {
                threshold: spec.threshold as usize,
                operators: spec.operators as usize,
                ranges,
                layout,
                layout_params,
                vrf_slots,
                kdf: kdf_of(spec.kdf, spec.kdf_param)?,
                chain_id: chain_id_of(spec.chain_id)?,
            };
            let dirs: Vec<PathBuf> = slice::from_raw_parts(output_dirs, count)
                .iter()
                .map(|&dir| text(dir, "output_dirs[i]").map(PathBuf::from))
                .collect::<Result<_, Error>>()?;
            let (pointers, lengths) = (
                slice::from_raw_parts(passwords, count),
                slice::from_raw_parts(password_lens, count),
            );
            let passwords: Vec<&str> = pointers
                .iter()
                .zip(lengths)
                .map(|(&pointer, &length)| password(pointer, length))
                .collect::<Result<_, Error>>()?;
            if result.is_null() {
                return Err(invalid("result is null"));
            }
            let dealt = dealer::deal_key(&deal, &dirs, &passwords).map_err(|reason| Error(FAILED, reason))?;
            *result = TlxmssDealResult {
                public_key: dealt.public_key,
                cache_sha256: dealt.cache.sha256,
                cache_root: dealt.cache.hash_tree_root.expect("a deal computes the cache root"),
                cache_size: dealt.cache.size,
                has_vrf_root: dealt.vrf.is_some() as u32,
                vrf_root: dealt.vrf.map_or([0; lean_vrf::VRF_VALUE_LEN], |vrf| vrf.root),
                deal_id: dealt.deal_id,
                one_off_leaves: dealt.one_off_rho.len() as u32,
            };
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use std::ffi::{CString, c_char};
    use std::ptr;

    use crate::erc_vectors::PASSWORD;
    use crate::ffi::deal::*;
    use crate::ffi::dkg::KDF_SCRYPT;
    use crate::ffi::{
        LOAD, OK, ORIGIN_DEALER, ORIGIN_DKG, TlxmssPin, tlxmss_signer_free, tlxmss_signer_open,
        tlxmss_signer_open_pinned,
    };
    use crate::keystore::Keystore;
    use crate::node::store::tests::temp_dirs;

    /// `tlxmss_deal` deals a 2-of-3 key of orbit-v0's one-off leaves with a VRF tree; the result is the keystores'
    /// key, cache and VRF root. The unpinned open and a pin of a key ceremony refuse a dealt keystore, a pin of the
    /// dealer's origin opens it on its provisioned records, and a bad argument is refused.
    #[test]
    fn the_c_dealer_deals_a_key_that_opens_only_as_a_dealer_key() {
        let dirs = temp_dirs(3);
        let outs: Vec<CString> = dirs
            .iter()
            .map(|dir| CString::new(dir.join("out").to_str().unwrap()).unwrap())
            .collect();
        let out_ptrs: Vec<*const c_char> = outs.iter().map(|out| out.as_ptr()).collect();
        let passwords = [PASSWORD.as_bytes(); 3];
        let password_ptrs: Vec<*const u8> = passwords.iter().map(|p| p.as_ptr()).collect();
        let lengths: Vec<usize> = passwords.iter().map(|p| p.len()).collect();
        let ranges = [TlxmssRange { first: 0, last: 15 }];
        let layout = CString::new("orbit-v0").unwrap();
        let spec = TlxmssDealSpec {
            threshold: 2,
            operators: 3,
            ranges: ranges.as_ptr(),
            range_count: 1,
            layout: layout.as_ptr(),
            anchor_epoch: 0,
            start_epoch: 0,
            lifetime_epochs: 0,
            role: ptr::null(),
            has_vrf: 1,
            vrf_first_slot: 0,
            vrf_last_slot: 15,
            kdf: KDF_SCRYPT,
            kdf_param: 10,
            chain_id: 1,
        };
        let (mut result, mut err) = (
            TlxmssDealResult {
                public_key: [0; PUB_KEY_SIZE],
                cache_sha256: [0; 32],
                cache_root: [0; 32],
                cache_size: 0,
                has_vrf_root: 0,
                vrf_root: [0; lean_vrf::VRF_VALUE_LEN],
                deal_id: [0; 16],
                one_off_leaves: 0,
            },
            [0 as c_char; 512],
        );
        let deal = |result: &mut TlxmssDealResult, err: &mut [c_char; 512], count: usize| unsafe {
            tlxmss_deal(
                &spec,
                out_ptrs.as_ptr(),
                password_ptrs.as_ptr(),
                lengths.as_ptr(),
                count,
                result,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!(deal(&mut result, &mut err, 2), crate::ffi::FAILED);
        assert_eq!(deal(&mut result, &mut err, 3), OK);
        let public = Keystore::read(&dirs[1].join("out/keystore.json"))
            .unwrap()
            .public()
            .unwrap();
        assert_eq!(result.public_key, public.pubkey);
        assert_eq!(
            (result.cache_sha256, Some(result.cache_root), result.cache_size),
            (public.cache.sha256, public.cache.hash_tree_root, public.cache.size)
        );
        assert_eq!((result.has_vrf_root, result.vrf_root), (1, public.vrf.unwrap().root));
        assert_eq!(result.one_off_leaves, 16);

        let out = dirs[1].join("out");
        let c = |path: std::path::PathBuf| CString::new(path.to_str().unwrap()).unwrap();
        let (keystore, cache, records) = (
            c(out.join("keystore.json")),
            c(out.join("cache.ssz")),
            c(out.join("one_off_records")),
        );
        let mut signer = ptr::null_mut();
        let opened = unsafe {
            tlxmss_signer_open(
                keystore.as_ptr(),
                PASSWORD.as_ptr(),
                PASSWORD.len(),
                cache.as_ptr(),
                records.as_ptr(),
                crate::ffi::OPEN_RESUME,
                &mut signer,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!(opened, LOAD);
        let mut pin = TlxmssPin {
            public_key: public.pubkey,
            cache_sha256: public.cache.sha256,
            cache_root: public.cache.hash_tree_root.unwrap(),
            threshold: 2,
            operators: 3,
            ranges: ranges.as_ptr(),
            range_count: 1,
            origin: ORIGIN_DKG,
        };
        let open_pinned = |pin: &TlxmssPin, signer: &mut *mut crate::ffi::TlxmssSigner, err: &mut [c_char; 512]| unsafe {
            tlxmss_signer_open_pinned(
                keystore.as_ptr(),
                PASSWORD.as_ptr(),
                PASSWORD.len(),
                cache.as_ptr(),
                records.as_ptr(),
                crate::ffi::OPEN_RESUME,
                pin,
                signer,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!(open_pinned(&pin, &mut signer, &mut err), LOAD);
        pin.origin = ORIGIN_DEALER;
        assert_eq!(open_pinned(&pin, &mut signer, &mut err), OK);

        // The C path of a key ceremony's host: the one-off leaves, then the file of their rho, as the dealer's.
        let (mut leaves, mut len) = ([0u32; 16], 0usize);
        let listed = unsafe {
            crate::ffi::tlxmss_signer_one_off_leaves(
                signer,
                leaves.as_mut_ptr(),
                4,
                &mut len,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!((listed, len), (crate::ffi::BUFFER, 16));
        let listed = unsafe {
            crate::ffi::tlxmss_signer_one_off_leaves(
                signer,
                leaves.as_mut_ptr(),
                16,
                &mut len,
                err.as_mut_ptr(),
                err.len(),
            )
        };
        assert_eq!((listed, leaves), (OK, std::array::from_fn(|i| i as u32)));
        let dealt: serde_json::Value =
            serde_json::from_slice(&std::fs::read(out.join("one_off_rho.json")).unwrap()).unwrap();
        let held = &dealt[format!("0x{}", hex::encode(public.pubkey))];
        let rhos: Vec<u8> = leaves
            .iter()
            .flat_map(|leaf| hex::decode(held[leaf.to_string()].as_str().unwrap().trim_start_matches("0x")).unwrap())
            .collect();
        let written = dirs[0].join("rho.json");
        let path = c(written.clone());
        let write = |rhos: &[u8], err: &mut [c_char; 512]| unsafe {
            crate::ffi::tlxmss_signer_write_one_off_rho(
                signer,
                leaves.as_ptr(),
                rhos.as_ptr(),
                16,
                path.as_ptr(),
                err.as_mut_ptr(),
                err.len(),
            )
        };
        let mut wrong = rhos.clone();
        wrong[0] ^= 1;
        assert_eq!(write(&wrong, &mut err), crate::ffi::FAILED);
        assert!(!written.exists());
        assert_eq!(write(&rhos, &mut err), OK);
        assert_eq!(
            std::fs::read(&written).unwrap(),
            std::fs::read(out.join("one_off_rho.json")).unwrap()
        );
        unsafe { tlxmss_signer_free(signer) };
        pin.origin = 7;
        assert_eq!(open_pinned(&pin, &mut signer, &mut err), crate::ffi::INVALID);
    }
}

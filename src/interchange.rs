//! EIP-8559 ("leanXMSS Signing Protection Interchange", ethereum/EIPs PR #12926): the EIP-3076 interchange format,
//! version "6", with the used leaves of each leanXMSS key as `used_leaf_ranges`.
//!
//! - An export holds one item, for the group public key: the used leaves of every partition of the leaf guard
//!   ([`crate::guard::LeafGuard::used_ranges`]) and empty `signed_blocks` and `signed_attestations`, since the leaf
//!   records hold `(leaf, root)` only, no slot or epoch.
//! - The format has no per-leaf root, so an import is conservative: it closes the imported leaves and cannot re-serve
//!   the identical signature at one of them.
//! - The `pubkey` is the group key, the same at every operator of a key. A file is per share: a union of several
//!   operators' files only over-refuses, but another operator's file in place of this share's may miss leaves that
//!   this share opened.
//! - tlxmss knows no chain: the caller gives the `genesis_validators_root`, which an export writes and an import must
//!   match.

use serde::{Deserialize, Serialize};

use crate::steps::StepError;
use crate::wots::PublicKey;

/// The `interchange_format_version` of EIP-8559.
pub const INTERCHANGE_FORMAT_VERSION: &str = "6";

#[derive(Serialize, Deserialize)]
struct Interchange {
    metadata: Metadata,
    data: Vec<Item>,
}

#[derive(Serialize, Deserialize)]
struct Metadata {
    interchange_format_version: String,
    genesis_validators_root: String,
}

#[derive(Serialize, Deserialize)]
struct Item {
    pubkey: String,
    used_leaf_ranges: Vec<LeafRange>,
    signed_blocks: Vec<serde_json::Value>,
    signed_attestations: Vec<serde_json::Value>,
}

#[derive(Serialize, Deserialize)]
struct LeafRange {
    first: String,
    last: String,
}

/// What an import found for the key.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Imported {
    /// The used leaves of every item of the key, sorted, disjoint and merged.
    pub ranges: Vec<(u32, u32)>,
    /// The `signed_blocks` and `signed_attestations` of the key's items, which the leaf records cannot hold: their
    /// slashing protection belongs to the validator client, which imports them under EIP-3076.
    pub signed_blocks: usize,
    pub signed_attestations: usize,
}

/// The EIP-8559 file of `public_key` on the chain of `genesis_validators_root`, with the used leaves `ranges`.
pub fn write(public_key: &PublicKey, genesis_validators_root: &[u8; 32], ranges: &[(u32, u32)]) -> String {
    let interchange = Interchange {
        metadata: Metadata {
            interchange_format_version: INTERCHANGE_FORMAT_VERSION.into(),
            genesis_validators_root: format!("0x{}", hex::encode(genesis_validators_root)),
        },
        data: vec![Item {
            pubkey: format!("0x{}", hex::encode(public_key)),
            used_leaf_ranges: ranges
                .iter()
                .map(|(first, last)| LeafRange {
                    first: first.to_string(),
                    last: last.to_string(),
                })
                .collect(),
            signed_blocks: Vec::new(),
            signed_attestations: Vec::new(),
        }],
    };
    serde_json::to_string_pretty(&interchange).unwrap() + "\n"
}

/// The used leaves of `public_key` in the EIP-8559 file `json`: the union of the ranges of every item of the key.
/// [`StepError::Invalid`] for a file that does not parse, or a range that is not two decimal leaves with
/// `first <= last`; [`StepError::Refused`] for another format version, another chain, or a file with no item of the
/// key. Items of other keys are skipped; unknown fields are ignored.
pub fn read(json: &str, public_key: &PublicKey, genesis_validators_root: &[u8; 32]) -> Result<Imported, StepError> {
    let interchange: Interchange =
        serde_json::from_str(json).map_err(|error| StepError::Invalid(format!("not an EIP-8559 file: {error}")))?;
    let metadata = &interchange.metadata;
    if metadata.interchange_format_version != INTERCHANGE_FORMAT_VERSION {
        return Err(StepError::Refused(format!(
            "the interchange_format_version {:?} is not {INTERCHANGE_FORMAT_VERSION:?} (EIP-8559)",
            metadata.interchange_format_version
        )));
    }
    if hex_bytes::<32>(&metadata.genesis_validators_root, "genesis_validators_root")? != *genesis_validators_root {
        return Err(StepError::Refused(format!(
            "the file is of another chain: genesis_validators_root {}, not 0x{}",
            metadata.genesis_validators_root,
            hex::encode(genesis_validators_root)
        )));
    }
    let mut imported = Imported::default();
    let mut found = false;
    for item in &interchange.data {
        // A key of any length is another key: the EIP's example has 32-byte ones.
        if hex_vec(&item.pubkey, "pubkey")? != public_key[..] {
            continue;
        }
        found = true;
        for range in &item.used_leaf_ranges {
            let (first, last) = (leaf(&range.first)?, leaf(&range.last)?);
            if first > last {
                return Err(StepError::Invalid(format!(
                    "the leaf range {first} to {last} is reversed"
                )));
            }
            imported.ranges.push((first, last));
        }
        imported.signed_blocks += item.signed_blocks.len();
        imported.signed_attestations += item.signed_attestations.len();
    }
    if !found {
        return Err(StepError::Refused(format!(
            "the file has no item of the key 0x{}",
            hex::encode(public_key)
        )));
    }
    imported.ranges = crate::guard::merge(imported.ranges);
    Ok(imported)
}

/// A leaf as EIP-8559 writes it: a decimal string from 0 to 2^32 - 1.
fn leaf(text: &str) -> Result<u32, StepError> {
    match text.bytes().all(|byte| byte.is_ascii_digit()) && !text.is_empty() {
        true => text.parse().ok(),
        false => None,
    }
    .ok_or_else(|| StepError::Invalid(format!("the leaf {text:?} is not a decimal integer below 2^32")))
}

/// Bytes in 0x-prefixed hex.
fn hex_vec(text: &str, name: &str) -> Result<Vec<u8>, StepError> {
    text.strip_prefix("0x")
        .and_then(|digits| hex::decode(digits).ok())
        .ok_or_else(|| StepError::Invalid(format!("{name} is not 0x-prefixed hex")))
}

/// `N` bytes in 0x-prefixed hex.
fn hex_bytes<const N: usize>(text: &str, name: &str) -> Result<[u8; N], StepError> {
    hex_vec(text, name)?
        .try_into()
        .map_err(|_| StepError::Invalid(format!("{name} is not {N} bytes in 0x-prefixed hex")))
}

#[cfg(test)]
mod tests {
    use crate::guard::{Identity, LeafGuard, Mode, State};
    use crate::interchange::*;
    use crate::node::store::tests::temp_dir;
    use crate::ranges::Ranges;
    use crate::wots::{MESSAGE_LEN, PUB_KEY_SIZE};

    /// The chain of the EIP's example.
    const GVR: [u8; 32] = [
        0x4b, 0x36, 0x3d, 0xb9, 0x4e, 0x28, 0x61, 0x20, 0xd7, 0x6e, 0xb9, 0x05, 0x34, 0x0f, 0xdd, 0x4e, 0x54, 0xbf,
        0xe9, 0xf0, 0x6b, 0xf3, 0x3f, 0xf6, 0xcf, 0x5a, 0xd2, 0x7f, 0x51, 0x1b, 0xfe, 0x95,
    ];
    /// The key of the ethstaker-deposit-cli vector: the bytes 0x10 to 0x37.
    const KEY: PublicKey = {
        let mut key = [0; PUB_KEY_SIZE];
        let mut i = 0;
        while i < PUB_KEY_SIZE {
            key[i] = 0x10 + i as u8;
            i += 1;
        }
        key
    };
    const ME: Identity = Identity {
        public_key: KEY,
        operator: 1,
        public_data: [9; 32],
        grind: 0,
    };
    /// A layout key: the one-off region 0..=255 of `gasper-v0` and an attestation partition.
    const A: u32 = 1 << 24;

    fn ranges() -> Ranges {
        Ranges::new(vec![(0, 255), (A, A + 999)]).unwrap()
    }

    fn open(dir: &std::path::Path, mode: Mode) -> LeafGuard {
        LeafGuard::open(dir, &ranges(), &ME, mode).unwrap()
    }

    /// Every leaf of `used` is refused by both rounds.
    fn all_closed(guard: &LeafGuard, used: &[(u32, u32)]) {
        for &(first, last) in used {
            for leaf in [first, last, first + (last - first) / 2] {
                assert!(guard.check_open(leaf).is_err(), "leaf {leaf} is open");
                assert!(guard.acquire(leaf, &[0; MESSAGE_LEN]).is_err(), "leaf {leaf} is open");
                assert!(
                    guard.acquire(leaf, &[0xee; MESSAGE_LEN]).is_err(),
                    "leaf {leaf} is open"
                );
            }
        }
    }

    /// Whether every leaf of `inner` is in `outer`.
    fn covers(outer: &[(u32, u32)], inner: &[(u32, u32)]) -> bool {
        inner
            .iter()
            .all(|&(first, last)| outer.iter().any(|&(f, l)| f <= first && last <= l))
    }

    #[test]
    fn an_export_holds_every_closed_leaf_and_a_round_trip_keeps_them_closed() {
        let source = temp_dir();
        let guard = open(&source, Mode::Provision);
        guard.acquire(0, &[1; MESSAGE_LEN]).unwrap();
        guard.acquire(2, &[2; MESSAGE_LEN]).unwrap();
        for leaf in [A + 3, A + 5, A + 100, A + 90] {
            guard.acquire(leaf, &[leaf as u8; MESSAGE_LEN]).unwrap();
        }
        let used = guard.used_ranges();
        // The one-offs at 0 and 2; below the window of A (base A + 37), then A + 90 and A + 100.
        assert_eq!(
            used,
            vec![(0, 0), (2, 2), (A, A + 36), (A + 90, A + 90), (A + 100, A + 100)]
        );
        let file = write(&KEY, &GVR, &used);
        drop(guard);

        let target = temp_dir();
        let imported = read(&file, &KEY, &GVR).unwrap();
        assert_eq!((imported.ranges.clone(), imported.signed_blocks), (used.clone(), 0));
        let guard = open(&target, Mode::Recover);
        guard.import_used(&imported.ranges);
        // Level 1: every partition waits for its fence.
        for leaf in [0, A] {
            assert_eq!(guard.state(leaf).unwrap().state, State::Pending);
        }
        // The fence at the lowest cursor enables the partition and keeps every imported leaf closed.
        guard.raise_floor(0, 0).unwrap();
        guard.raise_floor(A, A.into()).unwrap();
        all_closed(&guard, &used);
        assert_eq!(guard.state(A).unwrap().floor, u64::from(A) + 101);
        // A leaf above the imported ones signs; a one-off above them too.
        guard.acquire(A + 101, &[1; MESSAGE_LEN]).unwrap();
        guard.acquire(3, &[1; MESSAGE_LEN]).unwrap();
        // The second export covers the first.
        assert!(covers(&guard.used_ranges(), &used));
    }

    #[test]
    fn an_import_is_a_union_that_never_reopens_a_leaf() {
        let dir = temp_dir();
        {
            let guard = open(&dir, Mode::Provision);
            guard.acquire(A + 500, &[5; MESSAGE_LEN]).unwrap();
            guard.acquire(A + 480, &[4; MESSAGE_LEN]).unwrap();
        }
        let guard = open(&dir, Mode::Recover);
        // A file below the existing record: nothing in A is reopened or lost.
        guard.import_used(&[(A + 10, A + 20), (5, 5)]);
        let state = guard.state(A).unwrap();
        assert_eq!((state.state, state.base as u32), (State::Pending, A + 500 - 63));
        guard.raise_floor(A, A.into()).unwrap();
        // The used leaves of the window keep their roots: an identical re-sign still passes, another root not.
        guard.acquire(A + 480, &[4; MESSAGE_LEN]).unwrap();
        assert!(guard.acquire(A + 480, &[5; MESSAGE_LEN]).is_err());
        all_closed(&guard, &[(A, A + 436), (5, 5)]);
        // A file inside the window: the floor moves past it, so a used leaf below it loses its re-sign.
        guard.import_used(&[(A + 490, A + 490)]);
        assert_eq!(guard.state(A).unwrap().state, State::Pending);
        guard.raise_floor(A, A.into()).unwrap();
        all_closed(&guard, &[(A + 480, A + 490)]);
        guard.acquire(A + 500, &[5; MESSAGE_LEN]).unwrap();
        // The same import again changes nothing but the pending state.
        let before = guard.state(A).unwrap();
        guard.import_used(&[(A + 490, A + 490)]);
        let after = guard.state(A).unwrap();
        assert_eq!(
            (after.floor, after.base, after.used),
            (before.floor, before.base, before.used)
        );
        // A range over the whole partition, and past it, exhausts it; leaves outside the key are ignored.
        guard.import_used(&[(A + 900, u32::MAX)]);
        assert_eq!(guard.state(A).unwrap().state, State::Exhausted);
        drop(guard);
        let guard = open(&dir, Mode::Resume);
        assert_eq!(guard.state(A).unwrap().state, State::Exhausted);
        assert_eq!(guard.used_ranges(), vec![(0, 255), (A, A + 999)]);
    }

    /// In the one-off partition an import marks exactly its leaves: a leaf that holds a root keeps it, the leaves
    /// between stay open; only a leaf above the window falls back to the floor.
    #[test]
    fn an_import_marks_one_off_leaves_one_by_one() {
        let dir = temp_dir();
        {
            let guard = open(&dir, Mode::Provision);
            guard.acquire(2, &[2; MESSAGE_LEN]).unwrap();
        }
        let guard = open(&dir, Mode::Recover);
        guard.import_used(&[(0, 0), (2, 2), (9, 10)]);
        let state = guard.state(0).unwrap();
        assert_eq!((state.state, state.floor, state.base), (State::Pending, 0, 0));
        guard.raise_floor(0, 0).unwrap();
        all_closed(&guard, &[(0, 0), (9, 10)]);
        guard.acquire(2, &[2; MESSAGE_LEN]).unwrap();
        assert!(guard.acquire(2, &[3; MESSAGE_LEN]).is_err());
        for leaf in [1, 3, 8, 11] {
            guard.acquire(leaf, &[1; MESSAGE_LEN]).unwrap();
        }
        assert_eq!(guard.used_ranges()[0], (0, 3));
        // A leaf above the window: the floor moves past it.
        guard.import_used(&[(100, 100)]);
        assert_eq!(guard.state(0).unwrap().floor, 101);
    }

    #[test]
    fn a_file_of_another_key_chain_or_version_is_refused() {
        let file = write(&KEY, &GVR, &[(0, 0)]);
        let other_key = [0x11; PUB_KEY_SIZE];
        let refused = |result: Result<Imported, StepError>, text: &str| match result {
            Err(StepError::Refused(reason)) => assert!(reason.contains(text), "{reason}"),
            other => panic!("{other:?}"),
        };
        refused(read(&file, &other_key, &GVR), "no item of the key");
        refused(read(&file, &KEY, &[0; 32]), "another chain");
        refused(
            read(&file.replace("\"6\"", "\"5\""), &KEY, &GVR),
            "interchange_format_version",
        );
        let invalid = |json: &str| assert!(matches!(read(json, &KEY, &GVR), Err(StepError::Invalid(_))), "{json}");
        invalid(&file.replace("\"first\": \"0\"", "\"first\": \"1\""));
        invalid(&file.replace("\"last\": \"0\"", "\"last\": \"4294967296\""));
        invalid(&file.replace("\"last\": \"0\"", "\"last\": \"-1\""));
        invalid(&file.replace("\"last\": \"0\"", "\"last\": 0"));
        invalid(&file.replace(&format!("0x{}", hex::encode(KEY)), &hex::encode(KEY)));
        invalid("{}");
    }

    #[test]
    fn several_items_of_the_key_are_united_and_the_history_is_counted() {
        let json = format!(
            r#"{{"metadata": {{"interchange_format_version": "6", "genesis_validators_root": "0x{gvr}"}},
               "extra": true,
               "data": [
                 {{"pubkey": "0x{key}", "used_leaf_ranges": [{{"first": "32768", "last": "35776"}}, {{"first": "0", "last": "0"}}],
                   "signed_blocks": [{{"slot": "96250"}}], "signed_attestations": [{{"source_epoch": "1", "target_epoch": "2"}}]}},
                 {{"pubkey": "0x{other}", "used_leaf_ranges": [{{"first": "0", "last": "99"}}], "signed_blocks": [], "signed_attestations": []}},
                 {{"pubkey": "0x{upper}", "used_leaf_ranges": [{{"first": "1", "last": "2"}}, {{"first": "32770", "last": "40000"}}],
                   "signed_blocks": [], "signed_attestations": [{{"source_epoch": "3", "target_epoch": "4"}}]}}
               ]}}"#,
            gvr = hex::encode(GVR),
            key = hex::encode(KEY),
            other = hex::encode([0x11; PUB_KEY_SIZE]),
            upper = hex::encode_upper(KEY),
        );
        let imported = read(&json, &KEY, &GVR).unwrap();
        assert_eq!(
            imported,
            Imported {
                ranges: vec![(0, 2), (32768, 40000)],
                signed_blocks: 1,
                signed_attestations: 2,
            }
        );
    }

    /// The example instance of the EIP (32-byte keys), verbatim: another key, refused; with an item of the key
    /// added, imported.
    #[test]
    fn the_example_of_the_eip_is_another_key_until_an_item_of_the_key_is_added() {
        let example = include_str!("../vectors/eip-8559/eip-example.json");
        match read(example, &KEY, &GVR) {
            Err(StepError::Refused(reason)) => assert!(reason.contains("no item of the key"), "{reason}"),
            other => panic!("{other:?}"),
        }
        let mut json: serde_json::Value = serde_json::from_str(example).unwrap();
        let ours: serde_json::Value = serde_json::from_str(&write(&KEY, &GVR, &[(7, 9)])).unwrap();
        json["data"].as_array_mut().unwrap().push(ours["data"][0].clone());
        let imported = read(&json.to_string(), &KEY, &GVR).unwrap();
        assert_eq!((imported.ranges, imported.signed_blocks), (vec![(7, 9)], 0));
    }

    /// A file that ethstaker-deposit-cli writes next to a solo keystore after the proof of possession at leaf 0
    /// (`ethstaker_deposit/signing_protection.py`, `mark_leaf_used`, branch `feat/eip-8483` at 15b6e3c).
    #[test]
    fn an_ethstaker_deposit_cli_file_closes_the_proof_of_possession_leaf() {
        let file = include_str!("../vectors/eip-8559/ethstaker-leaf0.json");
        let imported = read(file, &KEY, &GVR).unwrap();
        assert_eq!(imported.ranges, vec![(0, 0)]);
        let dir = temp_dir();
        let guard = open(&dir, Mode::Recover);
        guard.import_used(&imported.ranges);
        guard.raise_floor(0, 0).unwrap();
        all_closed(&guard, &[(0, 0)]);
        // The other one-offs stay open: the preregistration at 1, the exit at 2.
        guard.acquire(1, &[1; MESSAGE_LEN]).unwrap();
        guard.acquire(2, &[2; MESSAGE_LEN]).unwrap();
        // Our export of the same record reads back in the format the deposit tool writes.
        guard.raise_floor(A, A.into()).unwrap();
        let ours = write(&KEY, &GVR, &guard.used_ranges());
        assert_eq!(read(&ours, &KEY, &GVR).unwrap().ranges, vec![(0, 2)]);
        let theirs: serde_json::Value = serde_json::from_str(file).unwrap();
        let mine: serde_json::Value = serde_json::from_str(&ours).unwrap();
        assert_eq!(theirs["metadata"], mine["metadata"]);
        assert_eq!(theirs["data"][0]["pubkey"], mine["data"][0]["pubkey"]);
    }
}

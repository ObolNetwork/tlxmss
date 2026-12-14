//! The test vectors of the threshold keystore ERC, in `vectors/erc/`: a 2-of-3, a 3-of-4 and a 3-of-5 key of 16 leaves over two
//! ranges, each with the keystores of all operators under scrypt and PBKDF2, the public cache and a signature at leaf
//! 0. Every input derives from a labelled SHA-256, so the files do not depend on a random number generator:
//! `cargo test erc_vectors` checks that they reproduce byte for byte, and `TLXMSS_WRITE_VECTORS=1 cargo test
//! erc_vectors` writes them again. `vectors/erc/README.md` describes them.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};

use crate::dealer;
use crate::keystore::schema::{ERC_SCHEMA_3DAB0A8A, fixed_schema, validate};
use crate::keystore::{Fixed, Kdf, Keystore};
use crate::node::store::{self, tests::temp_dirs};
use crate::prawns::{Group, Key};
use crate::ranges::Ranges;
use crate::signer::{self, KeyShare};
use crate::steps::{Mode, ROUND1_CONTEXT_LEN, Signer};
use crate::wots::{self, Digest, MESSAGE_LEN, N};

/// The password of the ERC-8519 test vectors.
pub const PASSWORD: &str = "𝔱𝔢𝔰𝔱𝔭𝔞𝔰𝔰𝔴𝔬𝔯𝔡🔑";

/// Low-cost KDF parameters, so that a test decrypts the vectors quickly; real keystores use at least ERC-8519's
/// scrypt `n = 2^18` or PBKDF2 `c = 2^18`.
pub const SCRYPT: Kdf = Kdf::Scrypt { log_n: 10, r: 8, p: 1 };
pub const PBKDF2: Kdf = Kdf::Pbkdf2 { c: 1024 };

/// The message that each key signs at leaf 0, 36 ASCII bytes.
pub const MESSAGE: &[u8; MESSAGE_LEN] = b"threshold leanXMSS ERC test vector!!";

/// The leaf of the signature.
pub const LEAF: u32 = 0;

/// `SHA256("tlxmss-erc-vector/" || label)`.
fn labelled(label: &str) -> [u8; 32] {
    Sha256::digest(format!("tlxmss-erc-vector/{label}")).into()
}

/// The two ranges of 8 leaves of both keys: the first 8 leaves and 8 leaves from `2^24`.
pub fn ranges() -> Ranges {
    Ranges::new(vec![(0, 7), (1 << 24, (1 << 24) + 7)]).unwrap()
}

/// The VRF slots of the 3-of-4 key; the 2-of-3 key has no VRF tree.
const VRF_SLOTS: u32 = 16;

/// The files of the vectors of the `t`-of-`n` key, by their path under `vectors/erc`.
fn key_vectors(n: usize, t: usize, vrf: bool) -> BTreeMap<String, Vec<u8>> {
    let shape = format!("{t}-of-{n}");
    let label = |rest: &str| labelled(&format!("{shape}/{rest}"));
    let group = Group::shape(n, t).unwrap();
    // The seed of each term is labelled by its sorted members, and the pair key of `i < j` by `i,j`.
    let members = |set: u32| {
        (0..n)
            .filter(|i| set >> i & 1 == 1)
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
    };
    let all_seeds: Vec<Key> = group
        .terms
        .iter()
        .map(|&set| label(&format!("term/{}", members(set).join(","))))
        .collect();
    let k_ij: Vec<Vec<Key>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| match i == j {
                    true => [0; 32],
                    false => label(&format!("pair/{},{}", i.min(j), i.max(j))),
                })
                .collect()
        })
        .collect();
    let public_parameter: Digest = label("public-parameter")[..N].try_into().unwrap();
    let dirs = temp_dirs(n);
    dealer::deal(&dirs, &group, public_parameter, &all_seeds, &k_ij, &ranges());
    if vrf {
        let seed = label("vrf-seed");
        let root = lean_vrf::VrfKey::pruned(seed, 0..=VRF_SLOTS - 1).unwrap().root();
        for dir in &dirs {
            store::write_vrf_seed(dir, &seed);
            store::write_vrf_root(dir, VRF_SLOTS, &root);
        }
    }

    let mut files = BTreeMap::new();
    let mut cache: Option<Vec<u8>> = None;
    for (i, dir) in dirs.iter().enumerate() {
        let cache_path = dir.join("cache.ssz");
        let (public, share) = signer::export_parts(dir, None, &cache_path).unwrap();
        let bytes = fs::read(&cache_path).unwrap();
        assert!(
            cache.as_ref().is_none_or(|cache| *cache == bytes),
            "every operator writes the same cache"
        );
        cache = Some(bytes);
        for (name, kdf) in [("scrypt", SCRYPT), ("pbkdf2", PBKDF2)] {
            let at = |part: &str| label(&format!("operator/{i}/{name}/{part}"));
            let fixed = Fixed {
                salt: at("salt"),
                iv: at("iv")[..16].try_into().unwrap(),
                uuid: at("uuid")[..16].try_into().unwrap(),
            };
            let keystore = Keystore::new_with(&share, &public, PASSWORD, kdf, &fixed);
            let json = keystore.to_json() + "\n";
            files.insert(format!("{shape}/keystore-{i}-{name}.json"), json.into_bytes());
        }
    }
    let cache = cache.unwrap();

    // Load each keystore with the cache, as a validator client would; the PBKDF2 one only to check that it loads.
    // Then sign at leaf 0 with the scrypt ones of two quorums: the first and the last `t` operators. A signature depends
    // only on the key, the leaf and the message.
    let work = temp_dirs(1).pop().unwrap();
    let cache_path = work.join("cache.ssz");
    fs::write(&cache_path, &cache).unwrap();
    for i in 0..n {
        let keystore =
            Keystore::parse(std::str::from_utf8(&files[&format!("{shape}/keystore-{i}-pbkdf2.json")]).unwrap());
        let key = KeyShare::from_keystore(&keystore.unwrap(), PASSWORD, &cache_path).unwrap();
        assert_eq!((key.id(), key.threshold(), key.operators()), (i, t, n));
    }
    let signers: Vec<Signer> = (0..n)
        .map(|i| {
            let keystore = work.join(format!("keystore-{i}.json"));
            fs::write(&keystore, &files[&format!("{shape}/keystore-{i}-scrypt.json")]).unwrap();
            let key = KeyShare::from_keystore(&Keystore::read(&keystore).unwrap(), PASSWORD, &cache_path).unwrap();
            Signer::new(key, &work.join(format!("records-{i}")), Mode::Provision).unwrap()
        })
        .collect();
    let sign = |quorum: &[usize]| {
        let context = [0; ROUND1_CONTEXT_LEN];
        let round1: Vec<Digest> = quorum
            .iter()
            .map(|&j| signers[j].round1_share(LEAF, quorum, &context).unwrap())
            .collect();
        let rho = signers[quorum[0]].combine_round1(LEAF, quorum, &round1).unwrap();
        let round2: Vec<Vec<u8>> = quorum
            .iter()
            .map(|&j| signers[j].round2_shares(LEAF, MESSAGE, quorum, &rho).unwrap())
            .collect();
        let round2: Vec<&[u8]> = round2.iter().map(Vec::as_slice).collect();
        signers[quorum[0]]
            .combine_round2(LEAF, MESSAGE, quorum, &rho, &round2)
            .unwrap()
    };
    let (first, last): (Vec<usize>, Vec<usize>) = ((0..t).collect(), (n - t..n).collect());
    let signature = sign(&first);
    assert_eq!(signature, sign(&last));
    let pubkey = signers[0].key().public_key();
    let upstream = ::lean_xmss::verify(
        &::lean_xmss::LeanXmssPublicKey::from_bytes(&pubkey),
        MESSAGE,
        &::lean_xmss::LeanXmssSignature::from_bytes(&signature),
    );
    assert!(upstream, "the unmodified leanXMSS verifier accepts the signature");
    assert!(!wots::verify(&pubkey, &[0; MESSAGE_LEN], &signature));
    let signature = json!({
        "pubkey": hex::encode(pubkey),
        "leaf": LEAF,
        "message": hex::encode(MESSAGE),
        "signature": hex::encode(signature),
    });
    let signature = serde_json::to_string_pretty(&signature).unwrap() + "\n";
    files.insert(format!("{shape}/signature.json"), signature.into_bytes());
    files.insert(format!("{shape}/cache.ssz"), cache);
    files
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors/erc")
}

#[test]
fn the_erc_vectors_reproduce_byte_for_byte() {
    let mut files = key_vectors(3, 2, false);
    files.extend(key_vectors(4, 3, true));
    files.extend(key_vectors(5, 3, false));
    let erc: Value = serde_json::from_str(ERC_SCHEMA_3DAB0A8A).unwrap();
    for (path, bytes) in &files {
        if path.ends_with(".json") && path.contains("keystore") {
            let keystore: Value = serde_json::from_slice(bytes).unwrap();
            assert_eq!(validate(&fixed_schema(), &keystore), Vec::<String>::new(), "{path}");
            let pattern_only: Vec<String> = validate(&erc, &keystore);
            assert!(
                pattern_only.iter().all(|e| e.ends_with(": pattern")),
                "{path}: {pattern_only:?}"
            );
        }
    }
    let write = std::env::var("TLXMSS_WRITE_VECTORS").is_ok_and(|value| value == "1");
    for (path, bytes) in &files {
        let file = root().join(path);
        if write {
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(&file, bytes).unwrap();
        } else {
            let held = fs::read(&file).unwrap_or_else(|error| panic!("{}: {error}", file.display()));
            assert!(
                held == *bytes,
                "{path} does not reproduce; TLXMSS_WRITE_VECTORS=1 writes it again"
            );
        }
    }
    // No stray file is left among the vectors.
    let mut held: Vec<String> = vec![];
    for shape in ["2-of-3", "3-of-4", "3-of-5"] {
        for entry in fs::read_dir(root().join(shape)).unwrap() {
            held.push(format!("{shape}/{}", entry.unwrap().file_name().to_string_lossy()));
        }
    }
    held.sort();
    assert_eq!(held, files.keys().cloned().collect::<Vec<_>>());
}

//! The test vectors of the threshold keystore ERC, in `vectors/erc/`: a 2-of-3, a 3-of-4 and a 3-of-5 key of 16 leaves over two
//! ranges, and `sparse-3-of-4`, an unaligned key whose VRF tree starts at slot 5, for the derived trees, each with the keystores of all operators under scrypt and PBKDF2, the public cache and a signature at leaf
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
        let (mut public, share) = signer::export_parts(dir, None, &cache_path).unwrap();
        assert_eq!(public.cache.hash_tree_root, Some(cache_root(&shape)));
        // The vector keystores do not carry the proposed `cache.hash_tree_root`; the README lists it.
        public.cache.hash_tree_root = None;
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

/// The key of the derived trees: an unaligned sparse 3-of-4 key with a VRF tree that starts at slot 5.

const SPARSE: &str = "sparse-3-of-4";
const SPARSE_LEAF: u32 = 5;
const SPARSE_VRF: (u32, u32) = (5, 20);

fn sparse_ranges() -> Ranges {
    Ranges::new(vec![(5, 12), (1021, 1027)]).unwrap()
}

fn sparse_vectors() -> BTreeMap<String, Vec<u8>> {
    let (n, t) = (4usize, 3usize);
    let label = |rest: &str| labelled(&format!("{SPARSE}/{rest}"));
    let group = Group::shape(n, t).unwrap();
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
                .map(|j| {
                    if i == j {
                        [0; 32]
                    } else {
                        label(&format!("pair/{},{}", i.min(j), i.max(j)))
                    }
                })
                .collect()
        })
        .collect();
    let public_parameter: Digest = label("public-parameter")[..N].try_into().unwrap();
    let dirs = temp_dirs(n);
    dealer::deal(&dirs, &group, public_parameter, &all_seeds, &k_ij, &sparse_ranges());
    let seed = label("vrf-seed");
    let vrf_key = lean_vrf::VrfKey::pruned(seed, SPARSE_VRF.0..=SPARSE_VRF.1).unwrap();
    let vrf_root = vrf_key.root();
    for dir in &dirs {
        store::write_vrf_seed(dir, &seed);
        store::write_vrf_root(dir, SPARSE_VRF.1 + 1, &vrf_root);
    }
    let mut files = BTreeMap::new();
    let mut cache: Option<Vec<u8>> = None;
    for (i, dir) in dirs.iter().enumerate() {
        let cache_path = dir.join("cache.ssz");
        let (mut public, share) = signer::export_parts(dir, None, &cache_path).unwrap();
        assert_eq!(public.cache.hash_tree_root, Some(cache_root(SPARSE)));
        public.cache.hash_tree_root = None;
        // The store keeps a prefix of slots; this key's tree starts at slot 5.
        public.vrf = Some(crate::keystore::Vrf {
            root: vrf_root,
            slots: SPARSE_VRF,
        });
        let bytes = fs::read(&cache_path).unwrap();
        assert!(cache.as_ref().is_none_or(|c| *c == bytes));
        cache = Some(bytes);
        let at = |part: &str| label(&format!("operator/{i}/scrypt/{part}"));
        let fixed = Fixed {
            salt: at("salt"),
            iv: at("iv")[..16].try_into().unwrap(),
            uuid: at("uuid")[..16].try_into().unwrap(),
        };
        let keystore = Keystore::new_with(&share, &public, PASSWORD, SCRYPT, &fixed);
        files.insert(
            format!("{SPARSE}/keystore-{i}-scrypt.json"),
            (keystore.to_json() + "\n").into_bytes(),
        );
    }
    let cache = cache.unwrap();
    let work = temp_dirs(1).pop().unwrap();
    let cache_path = work.join("cache.ssz");
    fs::write(&cache_path, &cache).unwrap();
    let signers: Vec<Signer> = (0..n)
        .map(|i| {
            let keystore = work.join(format!("keystore-{i}.json"));
            fs::write(&keystore, &files[&format!("{SPARSE}/keystore-{i}-scrypt.json")]).unwrap();
            let key = KeyShare::from_keystore(&Keystore::read(&keystore).unwrap(), PASSWORD, &cache_path).unwrap();
            Signer::new(key, &work.join(format!("records-{i}")), Mode::Provision).unwrap()
        })
        .collect();
    let sign = |quorum: &[usize]| {
        let context = [0; ROUND1_CONTEXT_LEN];
        let round1: Vec<Digest> = quorum
            .iter()
            .map(|&j| signers[j].round1_share(SPARSE_LEAF, quorum, &context).unwrap())
            .collect();
        let rho = signers[quorum[0]].combine_round1(SPARSE_LEAF, quorum, &round1).unwrap();
        let round2: Vec<Vec<u8>> = quorum
            .iter()
            .map(|&j| signers[j].round2_shares(SPARSE_LEAF, MESSAGE, quorum, &rho).unwrap())
            .collect();
        let round2: Vec<&[u8]> = round2.iter().map(Vec::as_slice).collect();
        signers[quorum[0]]
            .combine_round2(SPARSE_LEAF, MESSAGE, quorum, &rho, &round2)
            .unwrap()
    };
    let signature = sign(&[0, 1, 2]);
    assert_eq!(signature, sign(&[1, 2, 3]));
    let pubkey = signers[0].key().public_key();
    assert!(::lean_xmss::verify(
        &::lean_xmss::LeanXmssPublicKey::from_bytes(&pubkey),
        MESSAGE,
        &::lean_xmss::LeanXmssSignature::from_bytes(&signature),
    ));
    let sig = json!({"pubkey": hex::encode(pubkey), "leaf": SPARSE_LEAF, "message": hex::encode(MESSAGE), "signature": hex::encode(signature)});
    files.insert(
        format!("{SPARSE}/signature.json"),
        (serde_json::to_string_pretty(&sig).unwrap() + "\n").into_bytes(),
    );
    // The surrogates that the tree of this key uses at levels 0 to 3, and the VRF proofs of the first and last slot.
    let pp = wots::pk_parameter(&pubkey);
    let mut surrogates = vec![];
    let levels = wots::Levels::new(&pp, &sparse_ranges(), {
        // Rebuild from the cache, as a loader does, to list where surrogates sit.
        let c = crate::cache::Cache::open(
            &cache_path,
            &pubkey,
            &crate::keystore::CacheId {
                sha256: Sha256::digest(&cache).into(),
                size: cache.len() as u64,
                hash_tree_root: None,
            },
            &sparse_ranges(),
        )
        .unwrap();
        sparse_ranges()
            .leaves()
            .map(|e| {
                let ends: [Digest; wots::V] = std::array::from_fn(|k| c.cpk(e)[k][2]);
                wots::wots_pk(&pp, e, &ends)
            })
            .collect()
    });
    assert_eq!(levels.root(), wots::pk_root(&pubkey));
    for level in 0..4usize {
        for &(first, last) in &levels.spans[level] {
            for j in first..=last {
                let covered = sparse_ranges().as_slice().iter().any(|&(f, l)| {
                    let (lo, hi) = ((j as u64) << level, ((j as u64 + 1) << level) - 1);
                    (f as u64) <= hi && (l as u64) >= lo
                });
                if !covered {
                    surrogates
                        .push(json!({"level": level, "j": j, "value": hex::encode(wots::surrogate(&pp, level, j))}));
                }
            }
        }
    }
    let proof = |slot: u32| vrf_key.proof(slot).unwrap().iter().map(hex::encode).collect::<Vec<_>>();
    assert!(lean_vrf::verify_vrf_proof(
        &vrf_root,
        SPARSE_VRF.0.into(),
        &vrf_key.proof(SPARSE_VRF.0).unwrap()
    ));
    assert!(vrf_key.proof(SPARSE_VRF.0 - 1).is_none() && vrf_key.proof(SPARSE_VRF.1 + 1).is_none());
    let derived = json!({
        "public_parameter": hex::encode(pp),
        "surrogates": surrogates,
        "vrf": {"root": hex::encode(vrf_root), "slots": {"first": SPARSE_VRF.0, "last": SPARSE_VRF.1},
                "proof_first": proof(SPARSE_VRF.0), "proof_last": proof(SPARSE_VRF.1)},
    });
    files.insert(
        format!("{SPARSE}/derived.json"),
        (serde_json::to_string_pretty(&derived).unwrap() + "\n").into_bytes(),
    );
    files.insert(format!("{SPARSE}/cache.ssz"), cache);
    files
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors/erc")
}

/// The SSZ `hash_tree_root` of the cache of each vector, as `vectors/erc/README.md` and the ERC's assets list it
/// ("Proposed: SSZ root of each cache"), computed independently with `remerkleable`.
fn cache_root(shape: &str) -> [u8; 32] {
    let root = match shape {
        "2-of-3" => "61393fa0f5da324626cc03a5ff8cd506e79d3e487bfda26ce4e8e7a642f3b780",
        "3-of-4" => "41369a725b6d4fd05cc61e07ec0e3dadee819815692d4cd14b99e448f0a48b47",
        "3-of-5" => "9c21fac084e0de2d83df659a4ed41a7a509cab59c0db30cb7e150dc608864e69",
        "sparse-3-of-4" => "5896c6f389f726c0df2b684c75d70bd1bd72cbe09e8f3acfdfa236850dde65eb",
        other => panic!("no vector {other}"),
    };
    hex::decode(root).unwrap().try_into().unwrap()
}

/// The committed vector caches give the README's roots, and every leaf's commitment proof, 50 + 32 d bytes, verifies
/// against that constant with a header built from the keystore alone; a changed byte anywhere in a proof, or a proof
/// for the neighbouring leaf, does not.
#[test]
fn the_erc_vector_caches_give_their_roots_and_commitment_proofs() {
    use crate::cache::{self, Cache, Header};
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors/erc");
    let mut proofs = 0;
    for shape in ["2-of-3", "3-of-4", "3-of-5", "sparse-3-of-4"] {
        let keystore = Keystore::read(&dir.join(format!("{shape}/keystore-0-scrypt.json"))).unwrap();
        let public = keystore.public().unwrap();
        let ranges = public.leaves.ranges().unwrap();
        let root = cache_root(shape);
        let id = crate::keystore::CacheId {
            hash_tree_root: Some(root),
            ..public.cache
        };
        let cache = Cache::open(&dir.join(format!("{shape}/cache.ssz")), &public.pubkey, &id, &ranges).unwrap();
        assert_eq!(cache.hash_tree_root(), root, "{shape}");
        let header = Header {
            ranges: ranges.clone(),
            public_parameter: wots::pk_parameter(&public.pubkey),
            root: wots::pk_root(&public.pubkey),
        };
        let leaves: Vec<u32> = ranges.leaves().collect();
        for (k, &leaf) in leaves.iter().enumerate() {
            let proof = cache.proof(leaf).unwrap().bytes();
            assert_eq!(proof.len(), cache::proof_size(ranges.count()));
            assert_eq!(
                cache::verify_commitment(&header, &root, leaf, &proof),
                Ok(cache.commitment(leaf))
            );
            for at in [0, cache::PROOF_FIXED - 1, proof.len() - 1] {
                let mut bad = proof.clone();
                bad[at] ^= 1;
                assert!(cache::verify_commitment(&header, &root, leaf, &bad).is_err());
            }
            let other = leaves[(k + 1) % leaves.len()];
            assert!(cache::verify_commitment(&header, &root, other, &proof).is_err());
            proofs += 1;
        }
        // Another cache's root refuses the open.
        let other = crate::keystore::CacheId {
            hash_tree_root: Some([7; 32]),
            ..public.cache
        };
        let error = Cache::open(&dir.join(format!("{shape}/cache.ssz")), &public.pubkey, &other, &ranges).err();
        assert_eq!(
            error,
            Some("the SSZ root of the cache is not the cache.hash_tree_root of the keystore".into())
        );
    }
    assert_eq!(proofs, 63);
}

#[test]
fn the_erc_vectors_reproduce_byte_for_byte() {
    let mut files = key_vectors(3, 2, false);
    files.extend(key_vectors(4, 3, true));
    files.extend(key_vectors(5, 3, false));
    files.extend(sparse_vectors());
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
    for shape in ["2-of-3", "3-of-4", "3-of-5", SPARSE] {
        for entry in fs::read_dir(root().join(shape)).unwrap() {
            held.push(format!("{shape}/{}", entry.unwrap().file_name().to_string_lossy()));
        }
    }
    held.sort();
    assert_eq!(held, files.keys().cloned().collect::<Vec<_>>());
}

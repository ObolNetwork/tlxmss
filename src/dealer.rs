//! This module is the trusted dealer (mode A): it makes a key alone, in the clear, and writes for each of the `n`
//! operators exactly the artifacts that the DKG and its export write, so the validator client, the keystore format and
//! the signing are the same for both. It is also the reference of the DKG: `keygen_wots` computes in the clear the
//! values that the ceremonies open in MPC, and the tests compare the two.
//!
//! **A dealer is a custodian.** It sees every secret of the key, so it can sign alone, and learn every future VRF
//! reveal, for as long as it keeps them; no later signature shows that it erased them. Use it for disposable keys,
//! such as client tests on a devnet, or where the dealer is trusted anyway. Its keys say so: each keystore carries
//! `"origin": "dealer"` ([`Origin::Dealer`]), and every open of tlxmss refuses it unless the caller states that it
//! expects a dealer's key ([`crate::steps::Signer::open_expecting`], a [`crate::steps::Pin`] of that origin, or
//! `TLXMSS_ORIGIN_DEALER` in the C pin). A DV client records the origin in its signed cluster lock.
//!
//! [`deal_key`] writes, in a directory per operator:
//!
//! - [`KEYSTORE_FILE`], the operator's keystore, the only file with a secret, encrypted under the operator's password;
//! - [`CACHE_FILE`], the public cache, the same bytes at every operator;
//! - [`RECORDS_DIR`], the operator's leaf records, provisioned ([`Mode::Provision`]): the one-off record among them, so
//!   the first one-off of the key opens its records with [`Mode::Resume`] and needs no override;
//! - [`RHO_FILE`], if the key names a layout: `ρ_e`, the value that round 1 opens, for every leaf of the one-off region
//!   that the key covers, each checked against its commitment `c_e`. A one-off then needs round 2 only, which matters
//!   on a cold machine, and a request needs no round-1 exchange. `ρ_e` is no key material: round 1 discloses it to
//!   every combiner. But with it, round 2 of a quorum for any message gives a signature, and only the operators' leaf
//!   records keep them to one message per leaf; so it is precomputed for the one-off region alone, whose messages are
//!   canonical or bound once, never for a duty leaf, where the steps release round 1 only once the message is fixed;
//! - [`MANIFEST_FILE`], the public record of the deal: its origin, its identifier, the key, the shape, the layout,
//!   the leaves, the VRF tree, the cache and the SHA-256 of the keystore, for the operator to check and for the lock.
//!
//! The secrets derive from one 32-byte seed from the operating system, which is zeroized once the keystores are
//! written; the derived seeds, pair keys and VRF seed are zeroized too, best effort (a copy on the stack is not
//! reached). Nothing else secret is written, and no plaintext share is staged: the public tree is staged in a
//! temporary directory beside the outputs and removed. A test build, or the Cargo feature `dealer-test-seed`, adds
//! `deal_key_seeded`, which takes the seed: deterministic keys for tests only.

use std::array::from_fn;
use std::fs::{self, DirBuilder, OpenOptions};
use std::io::Write as _;
use std::os::unix::fs::{DirBuilderExt as _, OpenOptionsExt as _};
use std::path::{Path, PathBuf};

use rand::TryRngCore as _;
#[cfg(test)]
use rand::{CryptoRng, Rng};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use zeroize::Zeroizing;

#[cfg(test)]
use crate::dkg::mpc::MpcGroup;
use crate::keystore::{CacheId, Kdf, Keystore, Leaves, Origin, SCHEME, Vrf};
use crate::node::serve::check_ack_quorum;
use crate::node::store::{self, Tree};
use crate::prawns::{ChainRow, Group, Key, Operator, prf};
use crate::ranges::Ranges;
use crate::signer::{ShareParts, export_share};
use crate::steps::{Mode, Signer};
#[cfg(test)]
use crate::wots::MAX_KEYS;
use crate::wots::{self, Digest, N, PrfInput, PublicKey, V, prf_address, randomizer_address, xor};

/// The keystore of an operator, in its output directory.
pub const KEYSTORE_FILE: &str = "keystore.json";
/// The public cache, the same at every operator.
pub const CACHE_FILE: &str = "cache.ssz";
/// The operator's leaf records, provisioned.
pub const RECORDS_DIR: &str = "one_off_records";
/// The round-1 values `ρ_e` of the one-off region: `{"0x<pubkey>": {"<leaf>": "0x<ρ_e>"}}`.
pub const RHO_FILE: &str = "one_off_rho.json";
/// The public manifest of the deal.
pub const MANIFEST_FILE: &str = "deal.json";
/// The `format` of [`MANIFEST_FILE`].
pub const MANIFEST_FORMAT: &str = "tlxmss-deal-v0";

/// The domain of the derivation of every secret of a deal from its seed.
const DEAL_TAG: &[u8] = b"tlxmss-dealer-v0";

/// The parameters of the layout a key was made for, as the manifest records them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutParams {
    pub anchor_epoch: u64,
    /// `core` or `orbit` for orbit-v0.
    pub role: Option<String>,
    pub start_epoch: u64,
    pub lifetime_epochs: u64,
}

/// What a dealer makes: one validator key of `threshold`-of-`operators` over `ranges`.
#[derive(Clone, Debug)]
pub struct DealSpec {
    pub threshold: usize,
    pub operators: usize,
    /// The leaves of the key, as the layout gives them ([`crate::layout::Layout::key_ranges`]).
    pub ranges: Ranges,
    /// The name and version of the layout, the keystores' `layout`; its one-off region gets precomputed `ρ_e`.
    pub layout: Option<String>,
    /// The layout's parameters, for the manifest.
    pub layout_params: Option<LayoutParams>,
    /// The first and last slot of the VRF tree, if the key has one.
    pub vrf_slots: Option<(u32, u32)>,
    pub kdf: Kdf,
    /// The chain of the keys, the keystores' `chain_id`.
    pub chain_id: u32,
}

/// The public outcome of a deal, the same for every operator.
#[derive(Clone, Debug, PartialEq)]
pub struct Dealt {
    pub deal_id: [u8; 16],
    pub public_key: PublicKey,
    pub vrf: Option<Vrf>,
    pub cache: CacheId,
    pub ranges: Ranges,
    /// `ρ_e` of each leaf of the one-off region that the key covers, by leaf.
    pub one_off_rho: Vec<(u32, Digest)>,
}

/// Deals a key to `out_dirs`, one directory per operator, new or empty, with the keystore of operator `i` under
/// `passwords[i]`, from a seed of the operating system's generator. See the module.
pub fn deal_key(spec: &DealSpec, out_dirs: &[PathBuf], passwords: &[&str]) -> Result<Dealt, String> {
    let mut seed = Zeroizing::new([0; 32]);
    rand::rngs::OsRng
        .try_fill_bytes(&mut seed[..])
        .map_err(|error| format!("the operating system's random generator: {error}"))?;
    deal_from_seed(spec, out_dirs, passwords, &seed)
}

/// [`deal_key`] from a given seed, for deterministic test keys. Only in test builds and with the Cargo feature
/// `dealer-test-seed`: a key whose seed is known is no key.
#[cfg(any(test, feature = "dealer-test-seed"))]
pub fn deal_key_seeded(
    spec: &DealSpec,
    out_dirs: &[PathBuf],
    passwords: &[&str],
    seed: [u8; 32],
) -> Result<Dealt, String> {
    deal_from_seed(spec, out_dirs, passwords, &Zeroizing::new(seed))
}

/// The secret of `label` and `index` of the deal of `seed`: Keccak-256 of the tag, the seed, the label and the index,
/// through the hash for secret input, which wipes its state.
fn derive(seed: &[u8; 32], label: &str, index: u64) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(keccak256::hash_secret(&[
        DEAL_TAG,
        seed,
        label.as_bytes(),
        &index.to_le_bytes(),
    ]))
}

/// Fails unless `dir` is a directory that is empty, or can be made (mode 0700).
fn output_dir(dir: &Path) -> Result<(), String> {
    let display = |error: std::io::Error| format!("{}: {error}", dir.display());
    if dir.exists() {
        if fs::read_dir(dir).map_err(display)?.next().is_some() {
            return Err(format!("{}: the output directory is not empty", dir.display()));
        }
        return Ok(());
    }
    DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(dir)
        .map_err(display)
}

/// Writes `bytes` to the new file `path`, synced, readable by its owner only.
fn write_new(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let display = |error: std::io::Error| format!("{}: {error}", path.display());
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
        .map_err(display)?;
    file.write_all(bytes).and_then(|()| file.sync_all()).map_err(display)
}

fn deal_from_seed(
    spec: &DealSpec,
    out_dirs: &[PathBuf],
    passwords: &[&str],
    seed: &Zeroizing<[u8; 32]>,
) -> Result<Dealt, String> {
    let group = Group::shape(spec.operators, spec.threshold)?;
    check_ack_quorum(group.n, group.t, None)?;
    if !(1..=crate::keystore::MAX_CHAIN_ID).contains(&spec.chain_id) {
        return Err(format!("the chain_id {} is not in 1..2^31", spec.chain_id));
    }
    if out_dirs.len() != group.n || passwords.len() != group.n {
        return Err(format!(
            "a key of {} operators takes {} output directories and passwords, not {} and {}",
            group.n,
            group.n,
            out_dirs.len(),
            passwords.len()
        ));
    }
    let ranges = &spec.ranges;
    if let Some(name) = spec.layout.as_deref() {
        crate::layout::one_off_end_of(name).ok_or_else(|| format!("the layout {name:?} is not known"))?;
        crate::layout::check_key_ranges(ranges)?;
    }
    if let Some((first, last)) = spec.vrf_slots
        && first > last
    {
        return Err(format!("the VRF slots {first}..={last} are empty"));
    }
    let mut seen = std::collections::BTreeSet::new();
    for dir in out_dirs {
        output_dir(dir)?;
        let canonical = dir
            .canonicalize()
            .map_err(|error| format!("{}: {error}", dir.display()))?;
        if !seen.insert(canonical) {
            return Err(format!("{}: two operators share an output directory", dir.display()));
        }
    }

    // The secrets: the seed of each signing term, the pair keys, P and the VRF seed.
    let all_seeds: Zeroizing<Vec<Key>> = Zeroizing::new(
        (0..group.terms.len())
            .map(|k| *derive(seed, "term", k as u64))
            .collect(),
    );
    let k_ij: Zeroizing<Vec<Vec<Key>>> = Zeroizing::new(
        (0..group.n)
            .map(|i| {
                (0..group.n)
                    .map(|j| match i == j {
                        true => [0; 32],
                        false => *derive(seed, "pair", (i.min(j) * group.n + i.max(j)) as u64),
                    })
                    .collect()
            })
            .collect(),
    );
    let public_parameter: Digest = derive(seed, "public-parameter", 0)[..N].try_into().unwrap();
    let vrf_seed = derive(seed, "vrf-seed", 0);
    let deal_id: [u8; 16] = derive(seed, "deal-id", 0)[..16].try_into().unwrap();

    let keys: Vec<u32> = ranges.leaves().collect();
    let (leaves, cpk, commitments) = keygen_wots(&all_seeds, public_parameter, &keys);
    let levels = wots::Levels::new(&public_parameter, ranges, leaves);
    let public_key = wots::public_key(&levels.root(), &public_parameter);
    let vrf = match spec.vrf_slots {
        Some((first, last)) => {
            let key = lean_vrf::VrfKey::pruned(*vrf_seed, first..=last)
                .ok_or_else(|| format!("no VRF tree over the slots {first}..={last}"))?;
            Some(Vrf {
                root: key.root(),
                slots: (first, last),
            })
        }
        None => None,
    };
    // ρ_e of the one-off leaves that the key covers, each checked against its commitment.
    let one_off_rho: Vec<(u32, Digest)> = one_off_leaves(ranges, spec.layout.as_deref())
        .into_iter()
        .map(|leaf| {
            let rho = prf(&all_seeds, randomizer_address(leaf));
            let offset = ranges.offset(leaf).expect("a leaf of the ranges");
            assert_eq!(wots::commitment(&public_parameter, leaf, rho), commitments[offset]);
            (leaf, rho)
        })
        .collect();

    // The public tree, staged beside the first output for the cache writer, and removed.
    let staging = out_dirs[0].join(format!(".deal-tree-{}", hex::encode(deal_id)));
    let tree_bytes = Tree::bytes(&levels.nodes, &cpk, &commitments);
    drop((levels, cpk));
    store::write_tree(&staging, ranges, &tree_bytes);
    drop(tree_bytes);
    let written = write_operators(
        spec,
        &group,
        out_dirs,
        passwords,
        &staging,
        (&all_seeds, &k_ij, public_parameter, &vrf_seed),
        (public_key, vrf, deal_id, &one_off_rho),
    );
    let removed = fs::remove_dir_all(&staging).map_err(|error| format!("{}: {error}", staging.display()));
    let cache = written?;
    removed?;
    Ok(Dealt {
        deal_id,
        public_key,
        vrf,
        cache,
        ranges: ranges.clone(),
        one_off_rho,
    })
}

/// The secrets of a deal: the seeds of all terms, the pair keys, `P` and the VRF seed.
type Secrets<'a> = (&'a [Key], &'a [Vec<Key>], Digest, &'a [u8; 32]);
/// The public outcome of a deal: the key, its VRF tree, the deal identifier and the one-off `ρ_e`.
type Outcome<'a> = (PublicKey, Option<Vrf>, [u8; 16], &'a [(u32, Digest)]);

/// Writes the files of every operator and returns the cache's identity, the same for all.
fn write_operators(
    spec: &DealSpec,
    group: &Group,
    out_dirs: &[PathBuf],
    passwords: &[&str],
    staging: &Path,
    (all_seeds, k_ij, public_parameter, vrf_seed): Secrets,
    (public_key, vrf, deal_id, one_off_rho): Outcome,
) -> Result<CacheId, String> {
    let tree = Tree::open(staging);
    let mut cache_id: Option<CacheId> = None;
    for (id, (dir, password)) in out_dirs.iter().zip(passwords).enumerate() {
        let operator = operator(group, id, public_parameter, all_seeds, k_ij);
        let parts = ShareParts {
            group,
            operator: &operator,
            public_key,
            tree: &tree,
            vrf: vrf.map(|vrf| (vrf, vrf_seed)),
            chain_id: spec.chain_id,
            layout: spec.layout.as_deref(),
            origin: Origin::Dealer,
        };
        let (keystore_path, cache_path) = (dir.join(KEYSTORE_FILE), dir.join(CACHE_FILE));
        let (public, share) = export_share(&parts, &cache_path)?;
        drop(operator);
        if cache_id.as_ref().is_some_and(|held| *held != public.cache) {
            return Err("the operators' caches differ".into());
        }
        cache_id = Some(public.cache);
        let keystore = Keystore::new(&share, &public, password, spec.kdf);
        drop(share);
        keystore.write(&keystore_path)?;
        // The records, provisioned through the import that an operator runs, which also checks the files.
        let signer = Signer::open_expecting(
            &keystore_path,
            password,
            &cache_path,
            &dir.join(RECORDS_DIR),
            Origin::Dealer,
            Mode::Provision,
        )?;
        drop(signer);
        if !one_off_rho.is_empty() {
            write_rho_file(&dir.join(RHO_FILE), &public_key, one_off_rho)?;
        }
        let keystore_sha256: [u8; 32] = Sha256::digest(fs::read(&keystore_path).map_err(|e| e.to_string())?).into();
        let manifest = manifest(spec, &public, deal_id, &keystore_sha256, one_off_rho);
        write_new(
            &dir.join(MANIFEST_FILE),
            (serde_json::to_string_pretty(&manifest).unwrap() + "\n").as_bytes(),
        )?;
    }
    Ok(cache_id.expect("at least one operator"))
}

/// The leaves of the one-off region of `layout` that `ranges` cover, ascending: the leaves whose `ρ_e` a deal, or a
/// key ceremony after its export ([`crate::steps::Signer::write_one_off_rho`]), writes to [`RHO_FILE`]. None for a
/// key without a layout, or of an unknown one.
pub fn one_off_leaves(ranges: &Ranges, layout: Option<&str>) -> Vec<u32> {
    match layout.and_then(crate::layout::one_off_end_of) {
        Some(end) => (0..end).filter(|&leaf| ranges.contains(leaf)).collect(),
        None => vec![],
    }
}

/// The bytes of [`RHO_FILE`]: `{"0x<pubkey>": {"<leaf>": "0x<ρ_e>"}}`, pretty, with a final newline. A dealer and a
/// key ceremony write the same bytes for the same values.
pub fn rho_file(public_key: &PublicKey, one_off_rho: &[(u32, Digest)]) -> String {
    let leaves: serde_json::Map<String, Value> = one_off_rho
        .iter()
        .map(|(leaf, rho)| (leaf.to_string(), json!(format!("0x{}", hex::encode(rho)))))
        .collect();
    let file = json!({ format!("0x{}", hex::encode(public_key)): leaves });
    serde_json::to_string_pretty(&file).unwrap() + "\n"
}

/// Writes [`rho_file`] to the new file `path`, synced, readable by its owner only.
pub fn write_rho_file(path: &Path, public_key: &PublicKey, one_off_rho: &[(u32, Digest)]) -> Result<(), String> {
    write_new(path, rho_file(public_key, one_off_rho).as_bytes())
}

/// The manifest of operator `public.index`: every field public.
fn manifest(
    spec: &DealSpec,
    public: &crate::keystore::Public,
    deal_id: [u8; 16],
    keystore_sha256: &[u8; 32],
    one_off_rho: &[(u32, Digest)],
) -> Value {
    let one_off = match (one_off_rho.first(), one_off_rho.last()) {
        (Some(first), Some(last)) => json!({"first": first.0, "last": last.0, "file": RHO_FILE}),
        _ => Value::Null,
    };
    json!({
        "format": MANIFEST_FORMAT,
        "origin": Origin::Dealer.name(),
        "deal_id": hex::encode(deal_id),
        "tlxmss_version": env!("CARGO_PKG_VERSION"),
        "scheme": SCHEME,
        "parameter_set": String::from_utf8_lossy(wots::PARAMETER_SET),
        "pubkey": hex::encode(public.pubkey),
        "threshold": public.threshold,
        "operators": public.operators,
        "index": public.index,
        "layout": spec.layout,
        "layout_params": spec.layout_params.as_ref().map(|params| json!({
            "anchor_epoch": params.anchor_epoch,
            "role": params.role,
            "start_epoch": params.start_epoch,
            "lifetime_epochs": params.lifetime_epochs,
        })),
        "leaves": Leaves::of(&spec.ranges),
        "vrf": public.vrf.map(|vrf| json!({
            "root": hex::encode(vrf.root),
            "slots": {"first": vrf.slots.0, "last": vrf.slots.1},
        })),
        "cache": {
            "sha256": hex::encode(public.cache.sha256),
            "size": public.cache.size,
            "hash_tree_root": public.cache.hash_tree_root.map(hex::encode),
        },
        "keystore_sha256": hex::encode(keystore_sha256),
        "one_off": one_off,
        "files": {"keystore": KEYSTORE_FILE, "cache": CACHE_FILE, "records": RECORDS_DIR},
    })
}

/// The WOTS key generation for the one-time keys `keys`, in the clear from the seeds of all terms. It gives the
/// leaves, the rows of `cpk` and the commitments that a ceremony opens. The keys run in parallel.
pub fn keygen_wots(
    all_seeds: &[Key],
    public_parameter: Digest,
    keys: &[u32],
) -> (Vec<Digest>, Vec<ChainRow>, Vec<Digest>) {
    let f = |x: PrfInput| prf(all_seeds, x);
    let per_key = parallel::map_collect(keys.len(), |k| {
        let e = keys[k];
        let rows: Vec<ChainRow> = (0..V)
            .map(|chain| {
                let [start, mask_1, mask_2] = from_fn(|position| f(prf_address(e, chain, position)));
                let step = |from, value| wots::chain(&public_parameter, e, chain, from, 1, value);
                let value_1 = step(0, start);
                let value_2 = step(1, value_1);
                [xor(value_1, mask_1), xor(value_2, mask_2), step(2, value_2)]
            })
            .collect();
        let leaf = wots::wots_pk(&public_parameter, e, &from_fn(|chain| rows[chain][2]));
        let commitment = wots::commitment(&public_parameter, e, f(randomizer_address(e)));
        (leaf, rows, commitment)
    });
    let mut leaves = Vec::with_capacity(keys.len());
    let mut cpk = Vec::with_capacity(keys.len() * V);
    let mut commitments = Vec::with_capacity(keys.len());
    for (leaf, rows, commitment) in per_key {
        leaves.push(leaf);
        cpk.extend(rows);
        commitments.push(commitment);
    }
    (leaves, cpk, commitments)
}

/// Writes the signing setup of operator `i` to `dirs[i]`, for the leaves `ranges` of the key with these secrets, as the
/// DKG stages it, plaintext share included: the reference of the tests, never an output.
#[cfg(test)]
pub fn deal(
    dirs: &[impl AsRef<Path>],
    group: &Group,
    public_parameter: Digest,
    all_seeds: &[Key],
    k_ij: &[Vec<Key>],
    ranges: &Ranges,
) {
    assert!(dirs.len() == group.n);
    let keys: Vec<u32> = ranges.leaves().collect();
    let (leaves, cpk, commitments) = keygen_wots(all_seeds, public_parameter, &keys);
    let levels = wots::Levels::new(&public_parameter, ranges, leaves);
    let pk = wots::public_key(&levels.root(), &public_parameter);
    let tree = Tree::bytes(&levels.nodes, &cpk, &commitments);
    for (id, dir) in dirs.iter().enumerate() {
        operator(group, id, public_parameter, all_seeds, k_ij).write(dir.as_ref(), group);
        store::write_tree(dir.as_ref(), ranges, &tree);
        store::write_pk(dir.as_ref(), &pk);
    }
}

/// `KeyGen` of PRAWNS for a leanXMSS key of `n = dirs.len()` operators with the first `leaves` keys. The threshold is
/// `t = (n + 1) / 2`, as in the DKG. It samples the secrets, writes the signing setup of each operator with `deal`, and
/// drops the secrets.
/// The tree has the next power of two of `leaves` keys.
#[cfg(test)]
pub fn keygen(dirs: &[impl AsRef<Path>], leaves: u32, rng: &mut impl CryptoRng) {
    assert!((1..=MAX_KEYS).contains(&leaves));
    keygen_ranges(dirs, &Ranges::prefix(leaves.next_power_of_two()).unwrap(), rng)
}

/// As [`keygen`], for the leaves `ranges`.
#[cfg(test)]
pub fn keygen_ranges(dirs: &[impl AsRef<Path>], ranges: &Ranges, rng: &mut impl CryptoRng) {
    let group = Group::new(dirs.len().div_ceil(2));
    let (all_seeds, k_ij) = secrets(&group, rng);
    deal(dirs, &group, rng.random(), &all_seeds, &k_ij, ranges)
}

/// The key share of operator `id` from the seeds of all terms and the pair keys of each operator.
pub fn operator(group: &Group, id: usize, public_parameter: Digest, all_seeds: &[Key], k_ij: &[Vec<Key>]) -> Operator {
    Operator {
        id,
        public_parameter,
        sk: group.held(id).iter().map(|&k| all_seeds[k]).collect(),
        k_ij: k_ij[id].clone(),
    }
}

/// The PRSS keys of all MPC terms of `group`. At `n = 2t - 1` they are the seeds `all_seeds` of the signing terms, as
/// the DKG has them, and else fresh keys.
#[cfg(test)]
pub fn mpc_keys(group: &MpcGroup, all_seeds: &[Key], rng: &mut impl CryptoRng) -> Vec<Key> {
    match group.coincides() {
        true => all_seeds.to_vec(),
        false => (0..group.terms.len()).map(|_| rng.random()).collect(),
    }
}

/// Random seeds of all terms and the pair keys of each operator, with `k_ij[i][j] = k_ij[j][i]` and a zero key at `i =
/// j` as `dkg::seed_gen` gives.
#[cfg(test)]
pub fn secrets(group: &Group, rng: &mut impl CryptoRng) -> (Vec<Key>, Vec<Vec<Key>>) {
    let all_seeds = (0..group.terms.len()).map(|_| rng.random()).collect();
    let upper: Vec<Vec<Key>> = (0..group.n)
        .map(|_| (0..group.n).map(|_| rng.random()).collect())
        .collect();
    let k_ij = (0..group.n)
        .map(|i| {
            (0..group.n)
                .map(|j| match i == j {
                    true => [0; 32],
                    false => upper[i.min(j)][i.max(j)],
                })
                .collect()
        })
        .collect();
    (all_seeds, k_ij)
}

#[cfg(test)]
mod tests {
    use rand::SeedableRng;
    use rand::rngs::StdRng;

    use crate::dealer::*;
    use crate::node::serve;
    use crate::node::store::tests::{TempDir, temp_dirs};
    use crate::prawns::tests::local_networks;
    use crate::steps::StepError;

    /// `keygen` deals the first `leaves` keys to 3 operators. The quorum of operators 1 and 2 signs at `leaf` from the
    /// files, in two requests that give one signature. It returns the count of the keys of the tree.
    fn a_quorum_signs(leaves: u32, leaf: u32) -> usize {
        let (dirs, message, quorum) = (temp_dirs(3), [3; wots::MESSAGE_LEN], [1, 2]);
        keygen(&dirs, leaves, &mut StdRng::from_os_rng());
        let verifies = local_networks(2, async |network, _| {
            let dir = &dirs[network.id];
            let key = crate::signer::KeyShare::from_prawns(dir).unwrap();
            // Each request runs its two sessions on their own networks, as an operator does.
            let request = async |session: u32| {
                serve::acknowledge(dir, &network.session(session), leaf, &message, 3)
                    .await
                    .unwrap();
                match quorum.contains(&network.id) {
                    true => Some(
                        serve::sign(&key, dir, &network.session(session + 1), leaf, &quorum, &message)
                            .await
                            .unwrap(),
                    ),
                    false => None,
                }
            };
            let (first, second) = (request(1).await, request(3).await);
            assert_eq!(first, second);
            first.is_none_or(|signature| {
                wots::signature_leaf(&signature) == Some(leaf)
                    && wots::verify(&store::read_pk(dir), &message, &signature)
            })
        });
        assert_eq!(verifies, [true; 3]);
        Tree::open(&dirs[0]).keys()
    }

    #[test]
    fn a_quorum_signs_at_the_last_key_of_a_tree_of_the_first_keys_with_the_setup_of_the_dealer() {
        assert_eq!(a_quorum_signs(3, 3), 4);
    }

    use std::os::unix::fs::PermissionsExt as _;
    use std::time::Duration;

    use crate::dkg::mpc::reshare::Reshare;
    use crate::dkg::{self, BATCH_SIZE, Settings};
    use crate::erc_vectors::{PASSWORD, SCRYPT};
    use crate::keystore::{Keystore, Origin};
    use crate::layout::{ORBIT_V0, OneOff};
    use crate::prawns::tests::local_group;
    use crate::signer::{self, KeyShare};
    use crate::steps::{Combiner, OneOffRequest, Pin};

    /// The leaves of the tests' keys: the one-off region of orbit-v0 and 8 attestation leaves.
    fn orbit_ranges() -> Ranges {
        Ranges::new(vec![(0, 15), (1 << 24, (1 << 24) + 7)]).unwrap()
    }

    fn spec(t: usize, n: usize, vrf: Option<(u32, u32)>) -> DealSpec {
        DealSpec {
            threshold: t,
            operators: n,
            ranges: orbit_ranges(),
            layout: Some(ORBIT_V0.into()),
            layout_params: None,
            vrf_slots: vrf,
            kdf: SCRYPT,
            chain_id: 1,
        }
    }

    /// A deal of `spec` to new directories.
    fn dealt(spec: &DealSpec) -> (Vec<TempDir>, Dealt) {
        let dirs = temp_dirs(spec.operators);
        let paths: Vec<PathBuf> = dirs.iter().map(|dir| dir.join("out")).collect();
        let passwords = vec![PASSWORD.as_str(); spec.operators];
        let dealt = deal_key(spec, &paths, &passwords).unwrap();
        (dirs, dealt)
    }

    fn out(dir: &Path) -> PathBuf {
        dir.join("out")
    }

    /// The signer of operator `i`, imported as a dealer's key: its records exist, so it resumes.
    fn import(dir: &Path) -> Signer {
        let out = out(dir);
        Signer::open_expecting(
            &out.join(KEYSTORE_FILE),
            &PASSWORD,
            &out.join(CACHE_FILE),
            &out.join(RECORDS_DIR),
            Origin::Dealer,
            Mode::Resume,
        )
        .unwrap()
    }

    /// The JSON value of a file.
    fn json_of(path: &Path) -> Value {
        serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap()
    }

    /// A 3-of-4 deal and a 3-of-4 DKG of the same leaves, layout and VRF slots write files of the same shape: the
    /// keystores have the same fields (the dealer's has `origin` more) with the same clear values but for the key's,
    /// the shares decrypt to SSZ of the same length with a VRF seed, the caches have the same size and header but for
    /// `P` and the root, and both load.
    #[test]
    fn a_deal_writes_the_files_of_the_dkg() {
        let (group, ranges) = (Group::shape(4, 3).unwrap(), orbit_ranges());
        let generated = temp_dirs(4);
        local_group(&group, async |network, _| {
            let settings = Settings {
                threshold: Some(3),
                reshare: Reshare::Collector,
                batch_size: BATCH_SIZE,
                concurrency: 4,
                time_limit: Duration::from_secs(600),
            };
            let dir = &generated[network.id];
            let rng = &mut rand::rngs::StdRng::from_os_rng();
            dkg::keygen(dir, &network, &ranges, 16, &settings, rng).await.unwrap();
            let (keystore, cache) = (dir.join("ks.json"), dir.join("cache.ssz"));
            signer::export_layout(dir, &PASSWORD, SCRYPT, 1, Some(ORBIT_V0), &keystore, &cache).unwrap();
        });
        let (dealt_dirs, dealt) = dealt(&spec(3, 4, Some((0, 15))));
        let mut fields = vec![];
        for (i, (generated, dealt_dir)) in generated.iter().zip(&dealt_dirs).enumerate() {
            let (dkg_ks, deal_ks) = (
                json_of(&generated.join("ks.json")),
                json_of(&out(dealt_dir).join(KEYSTORE_FILE)),
            );
            let mut dkg_keys: Vec<&String> = dkg_ks.as_object().unwrap().keys().collect();
            let deal_keys: Vec<&String> = deal_ks
                .as_object()
                .unwrap()
                .keys()
                .filter(|&key| key != "origin")
                .collect();
            dkg_keys.sort();
            assert_eq!(
                dkg_keys,
                {
                    let mut keys = deal_keys.clone();
                    keys.sort();
                    keys
                },
                "operator {i}"
            );
            assert_eq!(deal_ks["origin"], "dealer");
            assert!(dkg_ks.get("origin").is_none());
            for field in [
                "scheme",
                "path",
                "version",
                "threshold",
                "operators",
                "index",
                "leaves",
                "layout",
            ] {
                assert_eq!(dkg_ks[field], deal_ks[field], "operator {i}: {field}");
            }
            assert_eq!(dkg_ks["vrf"]["slots"], deal_ks["vrf"]["slots"]);
            assert_eq!(dkg_ks["cache"]["size"], deal_ks["cache"]["size"]);
            assert_eq!(
                dkg_ks["crypto"]["kdf"]["params"]["n"],
                deal_ks["crypto"]["kdf"]["params"]["n"]
            );
            let (dkg_ks, deal_ks) = (
                Keystore::read(&generated.join("ks.json")).unwrap(),
                Keystore::read(&out(dealt_dir).join(KEYSTORE_FILE)).unwrap(),
            );
            let (dkg_share, deal_share) = (dkg_ks.decrypt(&PASSWORD).unwrap(), deal_ks.decrypt(&PASSWORD).unwrap());
            assert_eq!(dkg_share.bytes().len(), deal_share.bytes().len(), "operator {i}");
            assert!(dkg_share.vrf_seed.is_some() && deal_share.vrf_seed.is_some());
            let (dkg_cache, deal_cache) = (
                fs::read(generated.join("cache.ssz")).unwrap(),
                fs::read(out(dealt_dir).join(CACHE_FILE)).unwrap(),
            );
            assert_eq!(dkg_cache.len(), deal_cache.len());
            // The offsets, then the scheme, the parameter set and the ranges after P and the root.
            assert_eq!(dkg_cache[..20], deal_cache[..20]);
            let keys = crate::cache::keys_start(ranges.as_slice().len());
            assert_eq!(dkg_cache[60..keys], deal_cache[60..keys]);
            KeyShare::from_keystore(&dkg_ks, &PASSWORD, &generated.join("cache.ssz")).unwrap();
            let share = KeyShare::from_keystore_expecting(
                &deal_ks,
                &PASSWORD,
                &out(dealt_dir).join(CACHE_FILE),
                Origin::Dealer,
            )
            .unwrap();
            assert_eq!(share.public_key(), dealt.public_key);
            fields.push(deal_ks.public().unwrap());
        }
        // Every operator has the same key, cache and VRF tree.
        assert!(
            fields.iter().all(|public| public.pubkey == dealt.public_key
                && public.cache == dealt.cache
                && public.vrf == dealt.vrf)
        );
    }

    /// Every one of the four quorums of a dealt 3-of-4 key signs the same message to the same signature: at a duty
    /// leaf through both rounds, and the proof of possession from the dealt `ρ_0` with no round 1.
    #[test]
    fn every_quorum_of_a_dealt_key_signs_the_same_message_to_one_signature() {
        let (dirs, dealt) = dealt(&spec(3, 4, None));
        let signers: Vec<Signer> = dirs.iter().map(|dir| import(dir)).collect();
        let quorums = [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]];
        let message = [0x5a; wots::MESSAGE_LEN];
        let leaf = 1 << 24;
        let duty: Vec<_> = quorums
            .iter()
            .map(|quorum| {
                let round1: Vec<Digest> = quorum
                    .iter()
                    .map(|&j| signers[j].round1_share(leaf, quorum, &[7; 32]).unwrap())
                    .collect();
                let rho = signers[quorum[0]].combine_round1(leaf, quorum, &round1).unwrap();
                let round2: Vec<Vec<u8>> = quorum
                    .iter()
                    .map(|&j| signers[j].round2_shares(leaf, &message, quorum, &rho).unwrap())
                    .collect();
                let round2: Vec<&[u8]> = round2.iter().map(Vec::as_slice).collect();
                signers[quorum[0]]
                    .combine_round2(leaf, &message, quorum, &rho, &round2)
                    .unwrap()
            })
            .collect();
        assert!(duty.iter().all(|signature| *signature == duty[0]));
        assert!(wots::verify(&dealt.public_key, &message, &duty[0]));
        assert_eq!(wots::signature_leaf(&duty[0]), Some(leaf));

        let rho = dealt.one_off_rho.iter().find(|(leaf, _)| *leaf == 0).unwrap().1;
        let pop: Vec<_> = quorums
            .iter()
            .map(|quorum| {
                let parts: Vec<Vec<u8>> = quorum
                    .iter()
                    .map(|&j| {
                        signers[j]
                            .one_off_shares(OneOffRequest::ProofOfPossession, &message, quorum, &rho)
                            .unwrap()
                            .shares
                    })
                    .collect();
                let parts: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
                signers[quorum[0]]
                    .combine_round2(0, &message, quorum, &rho, &parts)
                    .unwrap()
            })
            .collect();
        assert!(pop.iter().all(|signature| *signature == pop[0]));
        assert!(wots::verify(&dealt.public_key, &message, &pop[0]));
        // The records hold the proof of possession: another message at leaf 0 is refused.
        let other = signers[0].one_off_shares(
            OneOffRequest::ProofOfPossession,
            &[1; wots::MESSAGE_LEN],
            &[0, 1, 2],
            &rho,
        );
        assert!(matches!(other, Err(crate::steps::StepError::Refused(_))), "{other:?}");
    }

    /// A dealt key signs its EIP-8394 deposit proof at leaf 1 with the dealer's precomputed `ρ_1`: the message of the
    /// keystore's chain and configuration, which the unmodified leanXMSS verifier accepts. Every quorum gives the same
    /// signature, a re-sign is idempotent, and a different configuration at leaf 1 is refused.
    #[test]
    fn a_dealt_key_signs_its_deposit_proof_at_leaf_1() {
        let (dirs, deal) = dealt(&spec(3, 4, Some((0, 15))));
        let public = Keystore::read(&out(&dirs[0]).join(KEYSTORE_FILE))
            .unwrap()
            .public()
            .unwrap();
        let address = [0xab; 20];
        let message = crate::deposit::message_of(&public, address, 2048 * 1_000_000_000).unwrap();
        let leaf = crate::layout::DEPOSIT_PROOF_LEAF;
        let rho = deal.one_off_rho.iter().find(|(l, _)| *l == leaf).unwrap().1;
        let signers: Vec<Signer> = dirs.iter().map(|dir| import(dir)).collect();
        let sign = |message: &wots::Message, quorum: &[usize]| {
            let parts: Vec<Vec<u8>> = quorum
                .iter()
                .map(|&j| signers[j].one_off_shares(OneOffRequest::DepositProof, message, quorum, &rho))
                .map(|part| part.map(|part| part.shares))
                .collect::<Result<_, _>>()?;
            let parts: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
            Ok::<_, crate::steps::StepError>(
                signers[quorum[0]]
                    .combine_round2(leaf, message, quorum, &rho, &parts)
                    .unwrap(),
            )
        };
        let signature = sign(&message, &[0, 1, 2]).unwrap();
        assert_eq!(wots::signature_leaf(&signature), Some(leaf));
        assert!(::lean_xmss::verify(
            &::lean_xmss::LeanXmssPublicKey::from_bytes(&deal.public_key),
            &message,
            &::lean_xmss::LeanXmssSignature::from_bytes(&signature),
        ));
        assert_eq!(sign(&message, &[1, 2, 3]), Ok(signature));
        let other = crate::deposit::message_of(&public, address, 32 * 1_000_000_000).unwrap();
        assert!(matches!(
            sign(&other, &[0, 1, 2]),
            Err(crate::steps::StepError::Refused(reason)) if reason.contains("another deposit proof")
        ));
        // A key without a VRF tree has no vrf_root to deposit.
        let (dirs, _) = dealt(&spec(2, 3, None));
        let public = Keystore::read(&out(&dirs[0]).join(KEYSTORE_FILE))
            .unwrap()
            .public()
            .unwrap();
        assert!(crate::deposit::message_of(&public, address, 1).is_err());
    }

    /// The operators of a dealt key share one VRF tree: the same root and slots in every keystore and the same seed in
    /// every share, which gives that root and proofs of the first and the last slot.
    #[test]
    fn the_operators_of_a_dealt_key_share_one_vrf_tree() {
        let (dirs, dealt) = dealt(&spec(3, 4, Some((5, 68))));
        let vrf = dealt.vrf.unwrap();
        assert_eq!(vrf.slots, (5, 68));
        let seeds: Vec<[u8; 32]> = dirs
            .iter()
            .map(|dir| {
                let signer = import(dir);
                let public = Keystore::read(&out(dir).join(KEYSTORE_FILE)).unwrap().public().unwrap();
                assert_eq!(public.vrf, Some(vrf));
                *signer.key().vrf_seed().unwrap()
            })
            .collect();
        assert!(seeds.iter().all(|seed| *seed == seeds[0]));
        let key = lean_vrf::VrfKey::pruned(seeds[0], 5..=68).unwrap();
        assert_eq!(key.root(), vrf.root);
        for slot in [5, 68] {
            assert!(lean_vrf::verify_vrf_proof(
                &vrf.root,
                slot as u64,
                &key.proof(slot).unwrap()
            ));
        }
        assert!(key.proof(69).is_none());
    }

    /// Every open that does not state a dealer's origin refuses a dealt keystore: the default signer, key share and
    /// combiner opens and a pin of a key ceremony. A pin of the dealer's origin opens it, and a key ceremony's keystore
    /// is refused where a dealer's is expected. An `origin` of another value is refused too.
    #[test]
    fn an_import_of_a_dealt_key_without_the_dealer_origin_is_refused() {
        let (dirs, dealt) = dealt(&spec(2, 3, None));
        let out = out(&dirs[0]);
        let (keystore, cache) = (out.join(KEYSTORE_FILE), out.join(CACHE_FILE));
        let refused = |result: Result<(), String>| {
            let error = result.unwrap_err();
            assert!(error.contains("made by a dealer"), "{error}");
        };
        let records = dirs[0].join("other-records");
        refused(Signer::open(&keystore, &PASSWORD, &cache, &records, Mode::Provision).map(drop));
        refused(
            Signer::open_expecting(
                &keystore,
                &PASSWORD,
                &cache,
                &records,
                Origin::Ceremony,
                Mode::Provision,
            )
            .map(drop),
        );
        refused(KeyShare::from_keystore(&Keystore::read(&keystore).unwrap(), &PASSWORD, &cache).map(drop));
        refused(Combiner::open(&keystore, &cache).map(drop));
        assert!(!records.exists(), "a refused open writes no record");
        let public = Keystore::read(&keystore).unwrap().public().unwrap();
        let mut pin = Pin {
            public_key: public.pubkey,
            cache_checksum: public.cache.sha256,
            cache_root: public.cache.hash_tree_root.unwrap(),
            threshold: 2,
            operators: 3,
            ranges: public.leaves.ranges().unwrap(),
            origin: Origin::Ceremony,
        };
        refused(Combiner::open_pinned(&keystore, &cache, &pin).map(drop));
        refused(Signer::open_pinned(&keystore, &PASSWORD, &cache, &records, Some(&pin), Mode::Provision).map(drop));
        refused(Signer::open_proved(&keystore, &PASSWORD, &records, &pin, Mode::Provision).map(drop));
        pin.origin = Origin::Dealer;
        assert_eq!(
            Combiner::open_pinned(&keystore, &cache, &pin).unwrap().public_key(),
            dealt.public_key
        );
        Signer::open_pinned(
            &keystore,
            &PASSWORD,
            &cache,
            &out.join(RECORDS_DIR),
            Some(&pin),
            Mode::Resume,
        )
        .unwrap();

        // The keystore without its origin is a key ceremony's to a load that expects a dealer's.
        let mut stripped = Keystore::read(&keystore).unwrap();
        stripped.origin = None;
        let error = KeyShare::from_keystore_expecting(&stripped, &PASSWORD, &cache, Origin::Dealer)
            .err()
            .unwrap();
        assert!(error.contains("not by the expected dealer"), "{error}");
        stripped.origin = Some("dkg".into());
        let error = KeyShare::from_keystore_expecting(&stripped, &PASSWORD, &cache, Origin::Ceremony)
            .err()
            .unwrap();
        assert!(error.contains("is not \"dealer\""), "{error}");
    }

    /// The dealt `ρ_e` are those of the one-off leaves of the key, none of a duty leaf; each passes the commitment
    /// check, is what round 1 of a quorum opens, and a changed one fails. Every operator has the same file, which names
    /// the key.
    #[test]
    fn the_dealt_one_off_rho_open_the_commitments() {
        let (dirs, dealt) = dealt(&spec(2, 3, None));
        let leaves: Vec<u32> = dealt.one_off_rho.iter().map(|(leaf, _)| *leaf).collect();
        assert_eq!(leaves, (0..crate::layout::ORBIT_ONE_OFF_END).collect::<Vec<_>>());
        assert_eq!(OneOff::of_leaf(15), OneOff::Spare(12));
        let file = fs::read(out(&dirs[0]).join(RHO_FILE)).unwrap();
        let json: Value = serde_json::from_slice(&file).unwrap();
        let held = &json[format!("0x{}", hex::encode(dealt.public_key))];
        assert_eq!(held.as_object().unwrap().len(), leaves.len());
        let signers: Vec<Signer> = dirs.iter().map(|dir| import(dir)).collect();
        let combiner = Combiner::open_expecting(
            &out(&dirs[0]).join(KEYSTORE_FILE),
            &out(&dirs[0]).join(CACHE_FILE),
            Origin::Dealer,
        )
        .unwrap();
        for &(leaf, rho) in &dealt.one_off_rho {
            assert_eq!(held[leaf.to_string()], format!("0x{}", hex::encode(rho)));
            combiner.check_rho(leaf, &rho).unwrap();
            let quorum = [0, 2];
            let round1: Vec<Digest> = quorum
                .iter()
                .map(|&j| signers[j].round1_share(leaf, &quorum, &[3; 32]).unwrap())
                .collect();
            assert_eq!(combiner.combine_round1(leaf, &quorum, &round1), Ok(rho));
            assert!(combiner.check_rho(leaf, &xor(rho, [1; N])).is_err());
        }
        for dir in &dirs[1..] {
            assert_eq!(fs::read(out(dir).join(RHO_FILE)).unwrap(), file);
        }
    }

    /// The host of a key ceremony gets `ρ_e` of the one-off leaves from a round 1 of a quorum right after the export
    /// and writes them through [`Signer::write_one_off_rho`]: the same bytes as the dealer's file. A wrong value, a
    /// missing or extra leaf, or an existing file is refused, and a key without a layout has no one-off leaves.
    #[test]
    fn a_round_one_after_the_ceremony_writes_the_rho_file_of_a_deal() {
        let (dirs, deal) = dealt(&spec(3, 4, None));
        let signers: Vec<Signer> = dirs.iter().map(|dir| import(dir)).collect();
        let leaves = signers[1].one_off_leaves();
        assert_eq!(leaves, (0..crate::layout::ORBIT_ONE_OFF_END).collect::<Vec<_>>());
        let quorum = [0, 1, 3];
        let rhos: Vec<(u32, Digest)> = leaves
            .iter()
            .map(|&leaf| {
                let round1: Vec<Digest> = quorum
                    .iter()
                    .map(|&j| signers[j].round1_share(leaf, &quorum, &[9; 32]).unwrap())
                    .collect();
                (leaf, signers[2].combine_round1(leaf, &quorum, &round1).unwrap())
            })
            .collect();
        assert_eq!(rhos, deal.one_off_rho);
        let target = temp_dirs(1);
        let path = target[0].join(RHO_FILE);
        signers[2].write_one_off_rho(&rhos, &path).unwrap();
        assert_eq!(
            fs::read(&path).unwrap(),
            fs::read(out(&dirs[2]).join(RHO_FILE)).unwrap()
        );
        assert!(matches!(
            signers[2].write_one_off_rho(&rhos, &path),
            Err(StepError::Failed(_))
        ));

        let other = target[0].join("other.json");
        let mut wrong = rhos.clone();
        wrong[1].1 = xor(wrong[1].1, [1; N]);
        assert!(matches!(
            signers[0].write_one_off_rho(&wrong, &other),
            Err(StepError::Failed(_))
        ));
        assert!(matches!(
            signers[0].write_one_off_rho(&rhos[1..], &other),
            Err(StepError::Invalid(_))
        ));
        let mut extra = rhos.clone();
        extra.push((1 << 24, rhos[0].1));
        assert!(matches!(
            signers[0].write_one_off_rho(&extra, &other),
            Err(StepError::Invalid(_))
        ));
        assert!(!other.exists());

        let mut bare = spec(2, 3, None);
        bare.layout = None;
        let (bare_dirs, _) = dealt(&bare);
        let signer = import(&bare_dirs[0]);
        assert!(signer.one_off_leaves().is_empty());
        assert!(matches!(
            signer.write_one_off_rho(&rhos, &other),
            Err(StepError::Refused(_))
        ));
    }

    /// A deal writes the keystore, the cache, the records, the `ρ_e` and the manifest in each directory and nothing
    /// else, no plaintext share and no staged tree; the keystore is readable by its owner only, the caches are the same
    /// bytes, and the manifest names the origin, the key and the keystore's SHA-256.
    #[test]
    fn a_deal_writes_its_files_and_no_secret_but_the_keystore() {
        let (dirs, dealt) = dealt(&spec(2, 3, Some((0, 7))));
        let cache = fs::read(out(&dirs[0]).join(CACHE_FILE)).unwrap();
        for (i, dir) in dirs.iter().enumerate() {
            let out = out(dir);
            let mut names: Vec<String> = fs::read_dir(&out)
                .unwrap()
                .map(|entry| entry.unwrap().file_name().into_string().unwrap())
                .collect();
            names.sort();
            assert_eq!(names, [CACHE_FILE, MANIFEST_FILE, KEYSTORE_FILE, RECORDS_DIR, RHO_FILE]);
            let mode = fs::metadata(out.join(KEYSTORE_FILE)).unwrap().permissions().mode();
            assert_eq!(mode & 0o777, 0o600);
            assert_eq!(fs::read(out.join(CACHE_FILE)).unwrap(), cache);
            let manifest = json_of(&out.join(MANIFEST_FILE));
            assert_eq!(manifest["origin"], "dealer");
            assert_eq!(manifest["format"], MANIFEST_FORMAT);
            assert_eq!(manifest["index"], i);
            assert_eq!(manifest["pubkey"], hex::encode(dealt.public_key));
            assert_eq!(manifest["deal_id"], hex::encode(dealt.deal_id));
            let keystore_sha256: [u8; 32] = Sha256::digest(fs::read(out.join(KEYSTORE_FILE)).unwrap()).into();
            assert_eq!(manifest["keystore_sha256"], hex::encode(keystore_sha256));
            assert_eq!(
                manifest["cache"]["hash_tree_root"],
                hex::encode(dealt.cache.hash_tree_root.unwrap())
            );
        }
        // A second deal to the same directories is refused before it writes.
        let paths: Vec<PathBuf> = dirs.iter().map(|dir| out(dir)).collect();
        let error = deal_key(&spec(2, 3, None), &paths, &[PASSWORD.as_str(); 3]).unwrap_err();
        assert!(error.contains("not empty"), "{error}");
    }

    /// The same seed deals the same key; deals from the operating system's generator differ. Shapes the DKG refuses and
    /// counts of directories or passwords other than `n` are refused.
    #[test]
    fn a_seed_deals_one_key_and_shapes_are_checked() {
        let spec = spec(2, 3, Some((0, 3)));
        let seeded = || {
            let dirs = temp_dirs(3);
            let paths: Vec<PathBuf> = dirs.iter().map(|dir| out(dir)).collect();
            (
                deal_key_seeded(&spec, &paths, &[PASSWORD.as_str(); 3], [9; 32]).unwrap(),
                dirs,
            )
        };
        let ((first, _a), (second, _b)) = (seeded(), seeded());
        assert_eq!(first, second);
        assert_ne!(first.public_key, dealt(&spec).1.public_key);
        let dirs = temp_dirs(7);
        let paths: Vec<PathBuf> = dirs.iter().map(|dir| out(dir)).collect();
        let mut refused = DealSpec {
            threshold: 5,
            operators: 7,
            ..spec.clone()
        };
        assert!(deal_key(&refused, &paths, &[PASSWORD.as_str(); 7]).is_err());
        refused = DealSpec {
            threshold: 2,
            operators: 3,
            ..spec.clone()
        };
        let error = deal_key(&refused, &paths[..2], &[PASSWORD.as_str(); 2]).unwrap_err();
        assert!(error.contains("takes 3 output directories"), "{error}");
    }
}

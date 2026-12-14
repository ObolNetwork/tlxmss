//! This module holds the public cache of a key: the rows and the commitment of each key of the tree, which all
//! operators hold alike, in an SSZ file that a keystore names by its SHA-256.
//!
//! The file is the SSZ serialization of the container below, format v0: it changes without migration until a key runs
//! on a public devnet, and is versioned from then on. `N = 18` and `V = 72` are the parameters of
//! leanXMSS at leanVM bindings-v0.23.0.
//!
//! ```text
//! class Range(Container):           # 16 bytes
//!     first: uint64                 # the first leaf of the range
//!     last: uint64                  # its last leaf, inclusive
//!
//! class Header(Container):          # 102 + 16 r bytes for r ranges
//!     scheme: ByteList[32]          # b"leanxmss-threshold-prawns-v0", keystore::SCHEME
//!     parameter_set: ByteList[32]   # b"leanXMSS:n18:h32:w4v72T147", the signed context of leanXMSS
//!     ranges: List[Range, 16]       # the leaves of the key, canonical (ranges::Ranges)
//!     public_parameter: Bytes18     # P
//!     root: Bytes18                 # the Merkle root of the tree
//!
//! class Key(Container):             # 3,906 bytes
//!     rows: Vector[Vector[Bytes18, 3], 72]  # per chain y_1 ^ F(X_1), y_2 ^ F(X_2), y_3, as store::Tree holds them
//!     commitment: Bytes18           # c_e, the commitment of F(A_rnd(e))
//!
//! class Cache(Container):
//!     header: Header
//!     keys: List[Key, 2^31]         # range by range, in the order of the leaves
//! ```
//!
//! Both fields of `Cache` and the `scheme`, `parameter_set` and `ranges` of `Header` have a variable size, so SSZ puts a
//! 4-byte little-endian offset in their place, counted from the start of their container. For `r` ranges the bytes
//! are:
//!
//! ```text
//! 0        uint32 8                 offset of the header
//! 4        uint32 110 + 16 r        offset of the keys
//! 8        uint32 48                offset of the scheme, from the start of the header
//! 12       uint32 76                offset of the parameter set
//! 16       uint32 102               offset of the ranges
//! 20       Bytes18                  P
//! 38       Bytes18                  root
//! 56       28 bytes                 the scheme
//! 84       26 bytes                 the parameter set
//! 110      r × (uint64, uint64)     the ranges
//! 110+16r  n × Key                  the keys, n the count of leaves of the ranges
//! ```
//!
//! The key of leaf `e` is at byte `110 + 16 r + 3906 · offset(e)`, with `offset(e)` its row among the leaves of the
//! ranges ([`Ranges::offset`]). The file leaves out the Merkle levels: [`Cache::open`] rebuilds them from the chain ends
//! `y_3` with [`wots::Levels`] and checks the root against the public key.
//!
//! This is the `Cache` of the threshold keystore ERC (its `LeafRange`, `CacheHeader` and `CacheLeaf` are `Range`,
//! `Header` and `Key` here). The ERC gives the list of leaves the limit `2^32`, which enters only the `hash_tree_root`
//! of the whole cache; tlxmss builds at most `wots::MAX_KEYS = 2^31` leaves, so the file layout is the same.
//!
//! **The SSZ root and commitment proofs** (the ERC's proposed `cache.hash_tree_root`). [`export`] and [`Cache::open`]
//! compute the `hash_tree_root` of `Cache` in the same pass as the SHA-256, from the same bytes. The list of `L` keys
//! is merkleized as a dense tree of depth `d = ceil(log2 L)` over the key roots (padded with zero subtrees), extended by
//! the zero-subtree roots of heights `d` to 31 to the limit `2^32`, with `L` mixed in; the root is then
//! `SHA256(header_root || list_root)`. The key at list position `k` is at generalized index `6·2^32 + k`, and its
//! commitment is that key's right child.
//!
//! A commitment proof ([`CommitmentProof`]) for leaf `e` at position `k` is the 18-byte commitment, the 32-byte root of
//! the key's rows and exactly `d` sibling roots bottom-up: `50 + 32 d` bytes, 530 for 16,952 leaves and 658 for
//! 312,336. [`verify_commitment`] rebuilds the key root as `SHA256(rows_root || commitment padded to 32 bytes)`, climbs
//! with the bits of `k`, adds the zero subtrees and `L` and hashes with a header root that the caller computes from
//! trusted fields (the keystore's ranges and public key), never from the supplier of the proof. A proof shows
//! membership only: that the commitment is the one in the cache of that root. That the cache is right is what the
//! ceremony's full check shows.
//!
//! [`Cache::open`] runs step 4 of the ERC's Loading: the size against the keystore's `cache.size`, the scheme and the
//! parameter set of the header, its ranges against the keystore's `leaves`, its `P` and root against `pubkey`, and,
//! in one pass over the file, the SHA-256 against `cache.sha256` and the root that the chain ends rebuild.

use std::array::from_fn;
use std::collections::{HashMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{BufReader, BufWriter, Read, Write};
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::sync::Mutex;

use sha2::{Digest as _, Sha256};

use crate::keystore::{CacheId, SCHEME};
use crate::node::store::{ROW_SIZE, Tree};
use crate::prawns::ChainRow;
use crate::ranges::{MAX_RANGES, Ranges};
use crate::wots::{self, Digest, N, PARAMETER_SET, PublicKey, V};

/// The size of the fixed part of the header: the offsets of the scheme, the parameter set and the ranges, `P` and the
/// root.
pub const HEADER_FIXED_SIZE: usize = 3 * 4 + 2 * N;

/// The most bytes of the scheme and of the parameter set, `ByteList[32]`.
pub const NAME_LIMIT: usize = 32;

/// The size of the rows and the commitment of one key.
pub const KEY_SIZE: usize = ROW_SIZE * V + N;

const _: () = assert!(HEADER_FIXED_SIZE == 48 && KEY_SIZE == 3906 && SCHEME.len() <= NAME_LIMIT);
const _: () = assert!(PARAMETER_SET.len() <= NAME_LIMIT);

/// The keys that a load reads and hashes at once.
const BLOCK: usize = 1024;

/// The bytes of a commitment proof before its siblings: the commitment and the root of the rows.
pub const PROOF_FIXED: usize = N + 32;

/// The most bytes of a commitment proof, for a list of `2^32` keys.
pub const PROOF_MAX: usize = PROOF_FIXED + 32 * LIST_DEPTH;

/// The depth of the list of keys under its limit `2^32`.
const LIST_DEPTH: usize = 32;

/// The depth `ceil(log2 count)` of the dense tree of `count` keys, 0 for one key.
pub fn depth(count: u64) -> usize {
    match count {
        0 | 1 => 0,
        count => (64 - (count - 1).leading_zeros()) as usize,
    }
}

/// The bytes of a commitment proof for a key of `count` leaves.
pub fn proof_size(count: u64) -> usize {
    PROOF_FIXED + 32 * depth(count)
}

/// `SHA256(left || right)`.
fn hash_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(left);
    hash.update(right);
    hash.finalize().into()
}

/// The roots of the zero subtrees of heights 0 to 32.
fn zero_hashes() -> [[u8; 32]; LIST_DEPTH + 1] {
    let mut zeros = [[0; 32]; LIST_DEPTH + 1];
    for h in 1..=LIST_DEPTH {
        zeros[h] = hash_pair(&zeros[h - 1], &zeros[h - 1]);
    }
    zeros
}

/// The SSZ root of the rows of a key, from its serialization (the rows, then the commitment).
fn rows_root(key: &[u8]) -> [u8; 32] {
    let rows: Vec<[u8; 32]> = key[..ROW_SIZE * V]
        .chunks(ROW_SIZE)
        .map(|row| merkleize(&from_fn::<[u8; 32], 3, _>(|k| chunk(&row[N * k..N * k + N]))))
        .collect();
    merkleize(&rows)
}

/// The SSZ root of a key from the root of its rows and its commitment.
fn record_root(rows_root: &[u8; 32], commitment: &Digest) -> [u8; 32] {
    hash_pair(rows_root, &chunk(commitment))
}

/// The SSZ root of a key from its serialization.
fn key_root(key: &[u8]) -> [u8; 32] {
    record_root(&rows_root(key), key[ROW_SIZE * V..KEY_SIZE].try_into().unwrap())
}

/// The dense tree of the key roots `records`, padded with zero subtrees to depth [`depth`]: the levels of heights 1 to
/// `d` (the last holds the one node of height `d`), and the node of height `d` itself.
fn dense_tree(records: Vec<[u8; 32]>) -> (Vec<Vec<[u8; 32]>>, [u8; 32]) {
    let zeros = zero_hashes();
    let d = depth(records.len() as u64);
    let mut levels: Vec<Vec<[u8; 32]>> = Vec::with_capacity(d);
    let mut level = records;
    for zero in &zeros[..d] {
        let next: Vec<[u8; 32]> = level
            .chunks(2)
            .map(|pair| hash_pair(&pair[0], pair.get(1).unwrap_or(zero)))
            .collect();
        levels.push(std::mem::replace(&mut level, next));
    }
    let top = level.first().copied().unwrap_or(zeros[0]);
    // The level of height 0, the key roots, is not kept: a proof rebuilds two of them from the file.
    if !levels.is_empty() {
        levels.remove(0);
        levels.push(level);
    }
    (levels, top)
}

/// The `hash_tree_root` of a `Cache` from its header root and the node of height `d` of its `count` keys.
fn cache_root(header_root: &[u8; 32], top: &[u8; 32], count: u64) -> [u8; 32] {
    let zeros = zero_hashes();
    let node = (depth(count)..LIST_DEPTH).fold(*top, |node, h| hash_pair(&node, &zeros[h]));
    hash_pair(header_root, &mix_in_length(&node, count as usize))
}

/// The proof that a commitment is the one of a leaf in the cache of a `hash_tree_root`: the commitment, the root of
/// the rows of its key and the `d` sibling roots from the key up to height `d`, bottom-up.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitmentProof {
    pub commitment: Digest,
    pub rows_root: [u8; 32],
    pub branch: Vec<[u8; 32]>,
}

impl CommitmentProof {
    /// `commitment || rows_root || branch`.
    pub fn bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(PROOF_FIXED + 32 * self.branch.len());
        bytes.extend_from_slice(&self.commitment);
        bytes.extend_from_slice(&self.rows_root);
        self.branch.iter().for_each(|node| bytes.extend_from_slice(node));
        bytes
    }

    /// The proof of `bytes` for a key of `count` leaves: exactly [`proof_size`] bytes.
    pub fn parse(bytes: &[u8], count: u64) -> Result<CommitmentProof, String> {
        let size = proof_size(count);
        if bytes.len() != size {
            return Err(format!(
                "a commitment proof for {count} leaves has {size} bytes, not {}",
                bytes.len()
            ));
        }
        Ok(CommitmentProof {
            commitment: bytes[..N].try_into().unwrap(),
            rows_root: bytes[N..PROOF_FIXED].try_into().unwrap(),
            branch: bytes[PROOF_FIXED..]
                .chunks(32)
                .map(|node| node.try_into().unwrap())
                .collect(),
        })
    }
}

/// The commitment of `leaf` from the proof `proof`, if it proves it in the cache of `header` whose `hash_tree_root` is
/// `root`. `header` must be built from trusted fields: the keystore's ranges and the halves of its public key. It
/// refuses a leaf the ranges do not cover and a proof of another length than [`proof_size`].
pub fn verify_commitment(header: &Header, root: &[u8; 32], leaf: u32, proof: &[u8]) -> Result<Digest, String> {
    let k = header
        .ranges
        .offset(leaf)
        .ok_or_else(|| format!("leaf {leaf} has no key"))? as u64;
    let count = header.ranges.count();
    let proof = CommitmentProof::parse(proof, count)?;
    let mut node = record_root(&proof.rows_root, &proof.commitment);
    for (h, sibling) in proof.branch.iter().enumerate() {
        node = match k >> h & 1 {
            0 => hash_pair(&node, sibling),
            _ => hash_pair(sibling, &node),
        };
    }
    match cache_root(&header.hash_tree_root(), &node, count) == *root {
        true => Ok(proof.commitment),
        false => Err(format!(
            "the commitment proof of leaf {leaf} does not give the cache root"
        )),
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Header {
    pub ranges: Ranges,
    pub public_parameter: Digest,
    pub root: Digest,
}

impl Header {
    /// The SSZ serialization of the header, with this crate's scheme and parameter set.
    pub fn bytes(&self) -> Vec<u8> {
        let ranges = self.ranges.as_slice().iter();
        let ranges = ranges.flat_map(|&(first, last)| [first as u64, last as u64].map(u64::to_le_bytes));
        let scheme_at = HEADER_FIXED_SIZE;
        let parameter_set_at = scheme_at + SCHEME.len();
        let ranges_at = parameter_set_at + PARAMETER_SET.len();
        let fixed = [
            &(scheme_at as u32).to_le_bytes()[..],
            &(parameter_set_at as u32).to_le_bytes(),
            &(ranges_at as u32).to_le_bytes(),
            &self.public_parameter,
            &self.root,
            SCHEME.as_bytes(),
            PARAMETER_SET,
        ];
        [fixed.concat(), ranges.flatten().collect()].concat()
    }

    /// The header of the SSZ serialization `bytes`, which must be canonical and of this crate's scheme and parameter
    /// set.
    pub fn parse(bytes: &[u8]) -> Result<Header, String> {
        let malformed = || "the header of the cache is malformed".to_string();
        let offset = |at: usize| {
            bytes
                .get(at..at + 4)
                .map(|b| u32::from_le_bytes(b.try_into().unwrap()) as usize)
        };
        if offset(0) != Some(HEADER_FIXED_SIZE) || bytes.len() < HEADER_FIXED_SIZE {
            return Err(malformed());
        }
        let (parameter_set_at, ranges_at) = (offset(4).unwrap(), offset(8).unwrap());
        if parameter_set_at < HEADER_FIXED_SIZE
            || parameter_set_at - HEADER_FIXED_SIZE > NAME_LIMIT
            || ranges_at < parameter_set_at
            || ranges_at - parameter_set_at > NAME_LIMIT
            || ranges_at > bytes.len()
            || !(bytes.len() - ranges_at).is_multiple_of(16)
        {
            return Err(malformed());
        }
        let (scheme, parameter_set) = (
            &bytes[HEADER_FIXED_SIZE..parameter_set_at],
            &bytes[parameter_set_at..ranges_at],
        );
        if scheme != SCHEME.as_bytes() {
            return Err(format!(
                "the cache scheme {:?} is not {SCHEME:?}",
                String::from_utf8_lossy(scheme)
            ));
        }
        if parameter_set != PARAMETER_SET {
            return Err(format!(
                "the cache parameter set {:?} is not {:?}",
                String::from_utf8_lossy(parameter_set),
                String::from_utf8_lossy(PARAMETER_SET)
            ));
        }
        let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        let ranges = (ranges_at..bytes.len()).step_by(16).map(|at| (word(at), word(at + 8)));
        let ranges: Option<Vec<(u32, u32)>> = ranges
            .map(|(first, last)| Some((u32::try_from(first).ok()?, u32::try_from(last).ok()?)))
            .collect();
        let ranges = Ranges::canonical(ranges.ok_or("a range of the cache is past the tree")?)
            .map_err(|error| format!("the ranges of the cache: {error}"))?;
        Ok(Header {
            ranges,
            public_parameter: bytes[12..12 + N].try_into().unwrap(),
            root: bytes[12 + N..12 + 2 * N].try_into().unwrap(),
        })
    }

    /// The SSZ `hash_tree_root` of the header.
    pub fn hash_tree_root(&self) -> [u8; 32] {
        let ranges: Vec<[u8; 32]> = self
            .ranges
            .as_slice()
            .iter()
            .map(|&(first, last)| {
                merkleize(&[
                    chunk(&(first as u64).to_le_bytes()),
                    chunk(&(last as u64).to_le_bytes()),
                ])
            })
            .collect();
        let ranges = mix_in_length(&merkleize_limit(&ranges, MAX_RANGES), ranges.len());
        merkleize(&[
            byte_list_root(SCHEME.as_bytes()),
            byte_list_root(PARAMETER_SET),
            ranges,
            chunk(&self.public_parameter),
            chunk(&self.root),
        ])
    }
}

/// The SSZ `hash_tree_root` of a `ByteList[32]`: one chunk, with the length mixed in.
fn byte_list_root(bytes: &[u8]) -> [u8; 32] {
    mix_in_length(&chunk(bytes), bytes.len())
}

/// The SSZ serialization of a key, its rows and then its commitment.
pub fn key_bytes(rows: &[ChainRow], commitment: &Digest) -> Vec<u8> {
    assert_eq!(rows.len(), V);
    rows.iter().flatten().flatten().chain(commitment).copied().collect()
}

/// The SSZ `hash_tree_root` of a key.
pub fn key_hash_tree_root(rows: &[ChainRow], commitment: &Digest) -> [u8; 32] {
    let rows: Vec<[u8; 32]> = rows.iter().map(|row| merkleize(&row.map(|d| chunk(&d)))).collect();
    merkleize(&[merkleize(&rows), chunk(commitment)])
}

/// A basic value or a `Bytes18` as one chunk, padded with zeros.
fn chunk(bytes: &[u8]) -> [u8; 32] {
    let mut chunk = [0; 32];
    chunk[..bytes.len()].copy_from_slice(bytes);
    chunk
}

/// The SSZ `merkleize` of the chunks, padded with zero chunks to a power of two.
fn merkleize(chunks: &[[u8; 32]]) -> [u8; 32] {
    merkleize_limit(chunks, chunks.len())
}

/// The SSZ `merkleize` of the chunks, padded with zero chunks to the power of two of `limit`.
fn merkleize_limit(chunks: &[[u8; 32]], limit: usize) -> [u8; 32] {
    let mut level = chunks.to_vec();
    level.resize(limit.max(1).next_power_of_two(), [0; 32]);
    while level.len() > 1 {
        let pairs = level.chunks(2);
        level = pairs.map(|pair| Sha256::digest(pair.concat()).into()).collect();
    }
    level[0]
}

/// The SSZ `mix_in_length` of a list root.
fn mix_in_length(root: &[u8; 32], length: usize) -> [u8; 32] {
    Sha256::digest([&root[..], &chunk(&(length as u64).to_le_bytes())].concat()).into()
}

/// The size of the header with `ranges` ranges.
fn header_size(ranges: usize) -> usize {
    HEADER_FIXED_SIZE + SCHEME.len() + PARAMETER_SET.len() + 16 * ranges
}

/// The offset of the keys in a cache with `ranges` ranges.
pub fn keys_start(ranges: usize) -> usize {
    8 + header_size(ranges)
}

/// Writes the cache of the tree of the key `public_key` to the new file `path`, and returns its SHA-256 and size.
pub fn export(tree: &Tree, public_key: &PublicKey, path: &Path) -> Result<CacheId, String> {
    let error = |error: std::io::Error| format!("{}: {error}", path.display());
    let header = Header {
        ranges: tree.ranges.clone(),
        public_parameter: wots::pk_parameter(public_key),
        root: tree.root(),
    };
    if header.root != wots::pk_root(public_key) {
        return Err("the tree does not have the root of the public key".into());
    }
    let file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(error)?;
    let mut writer = BufWriter::with_capacity(1 << 20, file);
    let mut hash = Sha256::new();
    let mut size = 0u64;
    let mut write = |bytes: &[u8]| {
        hash.update(bytes);
        size += bytes.len() as u64;
        writer.write_all(bytes)
    };
    let offsets = [8u32, keys_start(header.ranges.as_slice().len()) as u32].map(u32::to_le_bytes);
    write(&offsets.concat()).map_err(error)?;
    write(&header.bytes()).map_err(error)?;
    let mut records = Vec::with_capacity(header.ranges.count() as usize);
    for leaf in header.ranges.leaves() {
        let key = key_bytes(&tree.cpk(leaf), &tree.commitment(leaf));
        records.push(key_root(&key));
        write(&key).map_err(error)?;
    }
    let file = writer.into_inner().map_err(|e| error(e.into_error()))?;
    file.sync_all().map_err(error)?;
    let count = records.len() as u64;
    let (_, top) = dense_tree(records);
    Ok(CacheId {
        sha256: hash.finalize().into(),
        size,
        hash_tree_root: Some(cache_root(&header.hash_tree_root(), &top, count)),
    })
}

/// An open cache, with the Merkle levels that its chain ends give and the commitments of its keys. It reads the rows of
/// a key from the file when a signing needs them, but never a commitment: the commitments are those of the scan that
/// checked the SHA-256, kept in memory, so a write to the file after the open (the open descriptor does not stop one)
/// cannot admit another `ρ_e` for a leaf. 18 bytes per leaf: 282,384 bytes for 15,688 leaves. It also keeps the SSZ
/// tree of its keys from height 1 up (32 bytes per leaf), so it serves a commitment proof with two key reads and no
/// scan.
pub struct Cache {
    file: File,
    pub ranges: Ranges,
    /// The offset of the first key.
    keys_offset: usize,
    levels: wots::Levels,
    /// The commitment of each key, in the order of the leaves, from the authenticated scan.
    commitments: Vec<Digest>,
    /// The SHA-256 of the file that the scan checked.
    sha256: [u8; 32],
    /// The SSZ `hash_tree_root` of the file, from the same scan.
    hash_tree_root: [u8; 32],
    /// The levels of heights 1 to `d` of the dense tree of the key roots ([`dense_tree`]).
    levels_ssz: Vec<Vec<[u8; 32]>>,
    /// The node of height `d`.
    top: [u8; 32],
}

impl Cache {
    /// Opens the cache that a keystore names, step 4 of the ERC's Loading. It reads the file once: its size must be
    /// `id.size` and its SHA-256 `id.sha256`, its header must have this crate's scheme and parameter set, the ranges
    /// `leaves` and the `P` and root of `public_key`, and the tree of its chain ends must have that root. It computes
    /// the SSZ `hash_tree_root` in the same pass, which must be `id.hash_tree_root` if that is set.
    pub fn open(path: &Path, public_key: &PublicKey, id: &CacheId, leaves: &Ranges) -> Result<Cache, String> {
        let error = |error: std::io::Error| format!("{}: {error}", path.display());
        let file = File::open(path).map_err(error)?;
        let length = file.metadata().map_err(error)?.len();
        if length != id.size {
            return Err(format!(
                "the cache has {length} bytes, not the cache.size {} of the keystore",
                id.size
            ));
        }
        let mut reader = BufReader::with_capacity(1 << 20, file.try_clone().map_err(error)?);
        let mut hash = Sha256::new();
        let mut first = [0; 8];
        reader.read_exact(&mut first).map_err(|_| "the cache has no header")?;
        hash.update(first);
        let malformed = || "the header of the cache is malformed".to_string();
        let keys_offset = u32::from_le_bytes(first[4..].try_into().unwrap()) as usize;
        if u32::from_le_bytes(first[..4].try_into().unwrap()) != 8 || keys_offset > keys_start(MAX_RANGES) {
            return Err(malformed());
        }
        let mut bytes = vec![0; keys_offset.saturating_sub(8)];
        reader.read_exact(&mut bytes).map_err(|_| malformed())?;
        hash.update(&bytes);
        let header = Header::parse(&bytes)?;
        if header.ranges != *leaves {
            return Err(format!(
                "the cache has the leaves {}, the keystore {leaves}",
                header.ranges
            ));
        }
        if keys_offset != keys_start(header.ranges.as_slice().len()) {
            return Err(malformed());
        }
        let (keys, public_parameter) = (header.ranges.count() as usize, header.public_parameter);
        if length != (keys_offset + KEY_SIZE * keys) as u64 {
            return Err(format!("the cache of {keys} keys is not complete"));
        }
        if public_parameter != wots::pk_parameter(public_key) {
            return Err("the public parameter of the cache is not the second half of pubkey".into());
        }
        if header.root != wots::pk_root(public_key) {
            return Err("the root of the cache is not the first half of pubkey".into());
        }
        let leaf_indices: Vec<u32> = header.ranges.leaves().collect();
        let mut leaves = Vec::with_capacity(keys);
        let mut commitments = Vec::with_capacity(keys);
        let mut records = Vec::with_capacity(keys);
        let mut block = vec![0; BLOCK.min(keys) * KEY_SIZE];
        for start in (0..keys).step_by(BLOCK) {
            let count = BLOCK.min(keys - start);
            let block = &mut block[..count * KEY_SIZE];
            reader.read_exact(block).map_err(error)?;
            hash.update(&*block);
            let (block, indices) = (&*block, &leaf_indices[start..start + count]);
            commitments.extend(
                block
                    .chunks(KEY_SIZE)
                    .map(|key| -> Digest { key[ROW_SIZE * V..KEY_SIZE].try_into().unwrap() }),
            );
            records.extend(parallel::map_collect(count, |k| {
                key_root(&block[k * KEY_SIZE..(k + 1) * KEY_SIZE])
            }));
            leaves.extend(parallel::map_collect(count, |k| {
                let key = &block[k * KEY_SIZE..];
                let end = |chain: usize| {
                    key[ROW_SIZE * chain + 2 * N..ROW_SIZE * (chain + 1)]
                        .try_into()
                        .unwrap()
                };
                wots::wots_pk(&public_parameter, indices[k], &from_fn(end))
            }));
        }
        if <[u8; 32]>::from(hash.finalize()) != id.sha256 {
            return Err("the SHA-256 of the cache is not the cache.sha256 of the keystore".into());
        }
        let (tree, top) = dense_tree(records);
        let hash_tree_root = cache_root(&header.hash_tree_root(), &top, keys as u64);
        if id.hash_tree_root.is_some_and(|root| root != hash_tree_root) {
            return Err("the SSZ root of the cache is not the cache.hash_tree_root of the keystore".into());
        }
        let levels = wots::Levels::new(&public_parameter, &header.ranges, leaves);
        if levels.root() != header.root {
            return Err("the chain ends of the cache do not give the root of the key".into());
        }
        Ok(Cache {
            file,
            ranges: header.ranges,
            keys_offset,
            levels,
            commitments,
            sha256: id.sha256,
            hash_tree_root,
            levels_ssz: tree,
            top,
        })
    }

    fn read(&self, offset: usize, length: usize) -> Vec<u8> {
        let mut bytes = vec![0; length];
        self.file.read_exact_at(&mut bytes, offset as u64).unwrap();
        bytes
    }

    /// The offset of the key of `leaf`, which the key must cover.
    fn key(&self, leaf: u32) -> usize {
        let row = self
            .ranges
            .offset(leaf)
            .unwrap_or_else(|| panic!("leaf {leaf} has no key"));
        self.keys_offset + KEY_SIZE * row
    }

    pub fn keys(&self) -> usize {
        self.ranges.count() as usize
    }

    pub fn cpk(&self, leaf: u32) -> Vec<ChainRow> {
        let bytes = self.read(self.key(leaf), ROW_SIZE * V);
        let row = |row: &[u8]| from_fn(|k| row[N * k..N * k + N].try_into().unwrap());
        bytes.chunks(ROW_SIZE).map(row).collect()
    }

    /// The commitment `c_e` of `leaf`, from memory.
    pub fn commitment(&self, leaf: u32) -> Digest {
        let row = self
            .ranges
            .offset(leaf)
            .unwrap_or_else(|| panic!("leaf {leaf} has no key"));
        self.commitments[row]
    }

    /// The SHA-256 of the file, as the open checked it.
    pub fn sha256(&self) -> [u8; 32] {
        self.sha256
    }

    pub fn path(&self, leaf: u32) -> Vec<u8> {
        self.levels.path(leaf)
    }

    /// The SSZ `hash_tree_root` of the file, as the open computed it.
    pub fn hash_tree_root(&self) -> [u8; 32] {
        self.hash_tree_root
    }

    /// The SSZ root of the key at list position `k`: its rows from the file, its commitment from memory.
    fn key_root_at(&self, k: usize) -> ([u8; 32], [u8; 32]) {
        let rows = rows_root(&self.read(self.keys_offset + KEY_SIZE * k, ROW_SIZE * V));
        (rows, record_root(&rows, &self.commitments[k]))
    }

    /// The commitment proof of `leaf` against [`Cache::hash_tree_root`], from the retained tree and the rows of two keys.
    /// It refuses a leaf the cache does not cover, and fails if the rows read do not give the retained node: the file
    /// changed after the open.
    pub fn proof(&self, leaf: u32) -> Result<CommitmentProof, String> {
        let k = self
            .ranges
            .offset(leaf)
            .ok_or_else(|| format!("leaf {leaf} has no key"))?;
        let count = self.keys();
        let zeros = zero_hashes();
        let (rows_root, own) = self.key_root_at(k);
        let mut branch = Vec::with_capacity(depth(count as u64));
        let changed = || "the cache file changed after it was opened".to_string();
        match self.levels_ssz.first() {
            None if own != self.top => return Err(changed()),
            None => {}
            Some(first) => {
                let sibling = match k ^ 1 < count {
                    true => self.key_root_at(k ^ 1).1,
                    false => zeros[0],
                };
                let pair = match k & 1 {
                    0 => hash_pair(&own, &sibling),
                    _ => hash_pair(&sibling, &own),
                };
                if pair != first[k >> 1] {
                    return Err(changed());
                }
                branch.push(sibling);
            }
        }
        for h in 1..depth(count as u64) {
            let level = &self.levels_ssz[h - 1];
            branch.push(level.get((k >> h) ^ 1).copied().unwrap_or(zeros[h]));
        }
        Ok(CommitmentProof {
            commitment: self.commitments[k],
            rows_root,
            branch,
        })
    }
}

/// The leaves whose proofs a [`Proved`] keeps at most, and the leaves it awaits a proof for: a bound on its memory.
pub const PROVED_ENTRIES: usize = 4096;

/// A bounded set of entries by leaf that forgets its oldest entry when full.
#[derive(Default)]
struct Bounded<T> {
    entries: HashMap<u32, T>,
    order: VecDeque<u32>,
}

impl<T> Bounded<T> {
    fn get(&self, leaf: u32) -> Option<&T> {
        self.entries.get(&leaf)
    }

    /// Inserts `value` at `leaf` unless it holds one, and returns the one it holds.
    fn insert(&mut self, leaf: u32, value: T) -> &T {
        if !self.entries.contains_key(&leaf) {
            if self.order.len() >= PROVED_ENTRIES
                && let Some(oldest) = self.order.pop_front()
            {
                self.entries.remove(&oldest);
            }
            self.order.push_back(leaf);
            self.entries.insert(leaf, value);
        }
        &self.entries[&leaf]
    }
}

/// The public side of a signer that holds no cache: the header that the keystore's fields give, the pinned
/// `hash_tree_root`, and the commitments whose proofs it verified. It has no rows and no Merkle levels, so it cannot
/// combine round 2.
///
/// - A commitment is only ever taken from a proof that verifies against the pinned root, and once taken for a leaf it is
///   never replaced: a second proof for that leaf must give the same commitment.
/// - It takes a proof only for a leaf it asked for ([`Proved::solicit`]), which the signer does when it releases a
///   round-1 part or meets a round 2 without a commitment. Another proof is public data that it refuses: it grants no
///   authority, moves no record and takes no memory.
/// - Both sets are bounded by [`PROVED_ENTRIES`] and forget their oldest leaf. A forgotten commitment is verified again
///   from a new proof against the same root, so it cannot change.
pub struct Proved {
    pub ranges: Ranges,
    header: Header,
    root: [u8; 32],
    commitments: Mutex<Bounded<Digest>>,
    solicited: Mutex<Bounded<()>>,
}

impl Proved {
    /// The proved side of the key `public_key` over `ranges` whose cache has the pinned `hash_tree_root` `root`.
    pub fn new(public_key: &PublicKey, ranges: Ranges, root: [u8; 32]) -> Proved {
        let header = Header {
            ranges: ranges.clone(),
            public_parameter: wots::pk_parameter(public_key),
            root: wots::pk_root(public_key),
        };
        Proved {
            ranges,
            header,
            root,
            commitments: Mutex::default(),
            solicited: Mutex::default(),
        }
    }

    /// The pinned `hash_tree_root`.
    pub fn root(&self) -> [u8; 32] {
        self.root
    }

    /// The verified commitment of `leaf`, if it holds one.
    pub fn commitment(&self, leaf: u32) -> Option<Digest> {
        self.commitments.lock().unwrap().get(leaf).copied()
    }

    /// Marks `leaf` as one whose proof the signer asked for.
    pub fn solicit(&self, leaf: u32) {
        if self.ranges.contains(leaf) {
            self.solicited.lock().unwrap().insert(leaf, ());
        }
    }

    /// Verifies the proof of `leaf` and keeps its commitment. It refuses a leaf it did not ask for and holds no
    /// commitment of, and fails a proof that does not verify; neither changes anything.
    pub fn add(&self, leaf: u32, proof: &[u8]) -> Result<Digest, ProofError> {
        if !self.ranges.contains(leaf) {
            return Err(ProofError::Refused(format!("leaf {leaf} has no key")));
        }
        let held = self.commitment(leaf);
        if held.is_none() && self.solicited.lock().unwrap().get(leaf).is_none() {
            return Err(ProofError::Refused(format!("no proof was asked for leaf {leaf}")));
        }
        let commitment = verify_commitment(&self.header, &self.root, leaf, proof).map_err(ProofError::Failed)?;
        let kept = *self.commitments.lock().unwrap().insert(leaf, commitment);
        match kept == commitment {
            true => Ok(kept),
            false => Err(ProofError::Failed(format!("leaf {leaf} holds another commitment"))),
        }
    }
}

/// Why [`Proved::add`] did not take a proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofError {
    /// A leaf with no key, or one it did not ask a proof for.
    Refused(String),
    /// A proof that does not verify against the pinned root.
    Failed(String),
}

#[cfg(test)]
pub mod tests {
    use std::fs;

    use rand::SeedableRng;
    use rand::rngs::StdRng;

    use crate::cache::*;
    use crate::dealer;
    use crate::node::store::tests::temp_dirs;
    use crate::node::store::{self, Tree};
    use crate::ranges::Ranges;

    /// The SSZ bytes and roots of a small header and key, against values from an independent Python script with
    /// `hashlib` that follows the SSZ spec: the scheme and parameter set as `ByteList[32]` (one chunk, the length mixed
    /// in), the ranges `[0, 7], [2^24 + 100, 2^24 + 107]` (the list merkleized to its limit of 16, with its length mixed
    /// in), rows byte `k` is `k mod 251`, the commitment is `0xc0..0xd1`.
    #[test]
    fn the_ssz_layout_and_hash_tree_root_match_a_hand_computed_vector() {
        let header = Header {
            ranges: Ranges::new(vec![(0, 7), ((1 << 24) + 100, (1 << 24) + 107)]).unwrap(),
            public_parameter: [0x11; N],
            root: [0x22; N],
        };
        let bytes = header.bytes();
        assert_eq!(hex::encode(&bytes), HEADER_BYTES);
        assert_eq!(Header::parse(&bytes), Ok(header.clone()));
        assert_eq!(hex::encode(header.hash_tree_root()), HEADER_ROOT);
        // A header with ranges that are not canonical, or past the tree, is refused.
        let ranges_at = header_size(0);
        let mut swapped = bytes.clone();
        swapped[ranges_at..].rotate_left(16);
        assert!(Header::parse(&swapped).is_err());
        let mut past = bytes.clone();
        past[ranges_at + 4] = 1;
        assert!(Header::parse(&past).is_err());
        // Another scheme or parameter set is refused.
        let mut other = bytes.clone();
        other[HEADER_FIXED_SIZE + SCHEME.len() - 1] = b'3';
        assert!(Header::parse(&other).unwrap_err().contains("scheme"));
        let mut other = bytes.clone();
        other[HEADER_FIXED_SIZE + SCHEME.len() + 10] = b'7';
        assert!(Header::parse(&other).unwrap_err().contains("parameter set"));

        let flat: Vec<u8> = (0..ROW_SIZE * V).map(|k| (k % 251) as u8).collect();
        let rows: Vec<ChainRow> = flat
            .chunks(ROW_SIZE)
            .map(|row| from_fn(|k| row[N * k..N * k + N].try_into().unwrap()))
            .collect();
        let commitment: Digest = from_fn(|k| 0xc0 + k as u8);
        let bytes = key_bytes(&rows, &commitment);
        assert_eq!(bytes.len(), KEY_SIZE);
        assert_eq!(
            (&bytes[..ROW_SIZE * V], &bytes[ROW_SIZE * V..]),
            (&flat[..], &commitment[..])
        );
        assert_eq!(hex::encode(key_hash_tree_root(&rows, &commitment)), KEY_ROOT);
    }

    const HEADER_BYTES: &str = "300000004c000000660000001111111111111111111111111111111111112222222222222222222222222222222222226c65616e786d73732d7468726573686f6c642d707261776e732d76306c65616e584d53533a6e31383a6833323a7734763732543134370000000000000000070000000000000064000001000000006b00000100000000";
    const HEADER_ROOT: &str = "8243944eec1f1bb6a36f60d3ce8c106272d09de5b9029f820b2d5431608c0ee5";
    const KEY_ROOT: &str = "0bb7f178ffa92b7636a5d3188c7c6cb691d183dae7342999f045f1fb5fba023e";

    /// The ranges of the dealt keys of `exported`: three ranges of 8 leaves, aligned or not, far apart.
    pub fn three_ranges() -> Ranges {
        Ranges::new(vec![
            (0, 7),
            ((1 << 24) + 100, (1 << 24) + 107),
            (1 << 30, (1 << 30) + 7),
        ])
        .unwrap()
    }

    /// A dealt key of `ranges` with its cache. It returns the operator directories, the cache files and their SHA-256
    /// and size.
    fn exported(caches: usize, ranges: &Ranges) -> (Vec<store::tests::TempDir>, Vec<(std::path::PathBuf, CacheId)>) {
        let dirs = temp_dirs(3 * caches);
        let caches = (0..caches)
            .map(|k| {
                let dirs = &dirs[3 * k..3 * k + 3];
                dealer::keygen_ranges(dirs, ranges, &mut StdRng::from_os_rng());
                let pk: PublicKey = store::read_pk(&dirs[0]).try_into().unwrap();
                let path = dirs[0].join("cache.ssz");
                let id = export(&Tree::open(&dirs[0]), &pk, &path).unwrap();
                (path, id)
            })
            .collect();
        (dirs, caches)
    }

    #[test]
    fn a_cache_gives_the_rows_the_commitment_and_the_path_of_the_tree_file() {
        for ranges in [Ranges::prefix(8).unwrap(), three_ranges()] {
            let (dirs, caches) = exported(1, &ranges);
            let (path, id) = &caches[0];
            let pk: PublicKey = store::read_pk(&dirs[0]).try_into().unwrap();
            let r = ranges.as_slice().len();
            let size = keys_start(r) + ranges.count() as usize * KEY_SIZE;
            assert_eq!(keys_start(r), 110 + 16 * r);
            assert_eq!((fs::metadata(path).unwrap().len(), id.size), (size as u64, size as u64));
            let sha: [u8; 32] = Sha256::digest(fs::read(path).unwrap()).into();
            assert_eq!(id.sha256, sha);
            let (cache, tree) = (Cache::open(path, &pk, id, &ranges).unwrap(), Tree::open(&dirs[0]));
            assert_eq!((&cache.ranges, cache.keys()), (&ranges, ranges.count() as usize));
            for leaf in ranges.leaves() {
                assert_eq!(cache.cpk(leaf), tree.cpk(leaf));
                assert_eq!(cache.commitment(leaf), tree.commitment(leaf));
                assert_eq!(cache.path(leaf), tree.path(leaf));
            }
            // A second export does not replace the file.
            assert!(export(&tree, &pk, path).is_err());
        }
    }

    /// The depth and proof size of a key of `count` leaves: 530 bytes for the devnet key, 658 for three years.
    #[test]
    fn a_proof_has_50_bytes_and_one_sibling_per_level_of_the_dense_tree() {
        let sizes = [
            (1, 0),
            (2, 1),
            (3, 2),
            (8, 3),
            (9, 4),
            (16_952, 15),
            (312_336, 19),
            (1 << 31, 31),
            (1 << 32, 32),
        ];
        for (count, d) in sizes {
            assert_eq!((depth(count), proof_size(count)), (d, PROOF_FIXED + 32 * d), "{count}");
        }
        assert_eq!((proof_size(16_952), proof_size(312_336), PROOF_MAX), (530, 658, 1074));
    }

    /// Exported caches of 1, 8 (a power of two) and 24 leaves over three ranges: the export and the open give the same
    /// root, every leaf's proof verifies against it, a proof is refused for another root, leaf or header, and a proof
    /// served after the file changed under the open cache fails.
    #[test]
    fn a_cache_serves_a_commitment_proof_of_every_leaf() {
        for ranges in [Ranges::prefix(1).unwrap(), Ranges::prefix(8).unwrap(), three_ranges()] {
            let (dirs, caches) = exported(1, &ranges);
            let (path, id) = &caches[0];
            let pk: PublicKey = store::read_pk(&dirs[0]).try_into().unwrap();
            let cache = Cache::open(path, &pk, id, &ranges).unwrap();
            let root = id.hash_tree_root.unwrap();
            assert_eq!(cache.hash_tree_root(), root);
            let header = Header {
                ranges: ranges.clone(),
                public_parameter: wots::pk_parameter(&pk),
                root: wots::pk_root(&pk),
            };
            for leaf in ranges.leaves() {
                let proof = cache.proof(leaf).unwrap();
                assert_eq!(proof.branch.len(), depth(ranges.count()));
                let bytes = proof.bytes();
                assert_eq!(CommitmentProof::parse(&bytes, ranges.count()), Ok(proof));
                assert_eq!(
                    verify_commitment(&header, &root, leaf, &bytes),
                    Ok(cache.commitment(leaf))
                );
                assert!(verify_commitment(&header, &[0; 32], leaf, &bytes).is_err());
                let other_header = Header {
                    root: [9; N],
                    ..header.clone()
                };
                assert!(verify_commitment(&other_header, &root, leaf, &bytes).is_err());
                // One sibling more or less.
                assert!(verify_commitment(&header, &root, leaf, &[&bytes[..], &[0; 32]].concat()).is_err());
                if bytes.len() > PROOF_FIXED {
                    assert!(verify_commitment(&header, &root, leaf, &bytes[..bytes.len() - 32]).is_err());
                }
            }
            assert!(verify_commitment(&header, &root, 1 << 31, &cache.proof(0).unwrap().bytes()).is_err());
            assert!(cache.proof(1 << 31).is_err());
            // A changed row under the open cache.
            let mut bytes = fs::read(path).unwrap();
            bytes[keys_start(ranges.as_slice().len()) + 1] ^= 1;
            fs::write(path, &bytes).unwrap();
            let first = ranges.leaves().next().unwrap();
            assert_eq!(
                cache.proof(first).err(),
                Some("the cache file changed after it was opened".into())
            );
        }
    }

    /// Loading, step 4: each check of the cache. A changed file is opened both with the keystore's `cache` and with
    /// the SHA-256 and size of the changed file, so that the checks after the hash are reached.
    #[test]
    fn a_cache_with_a_changed_byte_or_of_another_key_is_refused() {
        let ranges = three_ranges();
        let (dirs, caches) = exported(2, &ranges);
        let (path, id) = &caches[0];
        let pk: PublicKey = store::read_pk(&dirs[0]).try_into().unwrap();
        let bytes = fs::read(path).unwrap();
        // Opens `changed` as the cache, then puts the original back.
        let open_as = |changed: &[u8]| {
            fs::write(path, changed).unwrap();
            let own = CacheId {
                sha256: Sha256::digest(changed).into(),
                size: changed.len() as u64,
                hash_tree_root: None,
            };
            let errors = (
                Cache::open(path, &pk, id, &ranges).err(),
                Cache::open(path, &pk, &own, &ranges).err(),
            );
            fs::write(path, &bytes).unwrap();
            errors
        };
        let changed = |offset: usize| {
            let mut bytes = bytes.clone();
            bytes[offset] ^= 1;
            open_as(&bytes)
        };
        let sha_error = Some("the SHA-256 of the cache is not the cache.sha256 of the keystore".to_string());
        // The size.
        let size = Some(format!(
            "the cache has {} bytes, not the cache.size {} of the keystore",
            bytes.len(),
            id.size + 1
        ));
        let bigger = CacheId {
            size: id.size + 1,
            ..*id
        };
        assert_eq!(Cache::open(path, &pk, &bigger, &ranges).err(), size);
        let cut = open_as(&bytes[..bytes.len() - 1]);
        assert!(cut.0.unwrap().contains("not the cache.size"));
        assert_eq!(cut.1, Some("the cache of 24 keys is not complete".into()));
        // The scheme and the parameter set of the header.
        let (scheme_at, parameter_set_at) = (8 + HEADER_FIXED_SIZE, 8 + HEADER_FIXED_SIZE + SCHEME.len());
        assert!(changed(scheme_at + 3).1.unwrap().contains("the cache scheme"));
        assert!(
            changed(parameter_set_at + 3)
                .1
                .unwrap()
                .contains("the cache parameter set")
        );
        // The ranges of the header against the keystore's leaves.
        let other_leaves = Ranges::new(vec![
            (0, 7),
            ((1 << 24) + 100, (1 << 24) + 107),
            (1 << 29, (1 << 29) + 7),
        ])
        .unwrap();
        assert_eq!(
            Cache::open(path, &pk, id, &other_leaves).err(),
            Some(format!(
                "the cache has the leaves {ranges}, the keystore {other_leaves}"
            ))
        );
        // P and the root of the header against pubkey.
        assert_eq!(
            changed(8 + 12 + 1).1,
            Some("the public parameter of the cache is not the second half of pubkey".into())
        );
        assert_eq!(
            changed(8 + 12 + N + 1).1,
            Some("the root of the cache is not the first half of pubkey".into())
        );
        // A byte of a masked row, of a chain end and of a commitment of the key of row 5. With the SHA-256 of the
        // changed file, a changed chain end still fails the root, while the other rows and the commitment only fail a
        // signing and its verification.
        let key = keys_start(3) + 5 * KEY_SIZE;
        let root_error = Some("the chain ends of the cache do not give the root of the key".to_string());
        assert_eq!(changed(key + 3), (sha_error.clone(), None));
        assert_eq!(changed(key + ROW_SIZE * 9 + 2 * N + 4), (sha_error.clone(), root_error));
        assert_eq!(changed(key + ROW_SIZE * V + 2), (sha_error.clone(), None));
        // The cache of another key over the same leaves, even with its own SHA-256 and size.
        let (other, other_id) = &caches[1];
        let another = Some("the public parameter of the cache is not the second half of pubkey".to_string());
        assert_eq!(Cache::open(other, &pk, other_id, &ranges).err(), another);
        assert!(Cache::open(path, &pk, id, &ranges).is_ok());
    }
}

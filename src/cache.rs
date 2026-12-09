//! This module holds the public cache of a key: the rows and the commitment of each key of the tree, which all
//! operators hold alike, in an SSZ file that a keystore names by its SHA-256.
//!
//! The file is the SSZ serialization of the container
//!
//! ```text
//! class Range(Container):           # 16 bytes
//!     first: uint64                 # the first leaf of the range
//!     last: uint64                  # its last leaf, inclusive
//!
//! class Header(Container):          # 36 + 16 r bytes for r ranges
//!     ranges: List[Range, 16]       # the leaves of the key, canonical (ranges::Ranges)
//!     public_parameter: Bytes16     # P
//!     root: Bytes16                 # the Merkle root of the tree
//!
//! class Key(Container):             # 3,088 bytes
//!     rows: Vector[Vector[Bytes16, 3], 64]  # per chain y_1 ^ F(X_1), y_2 ^ F(X_2), y_3, as store::Tree holds them
//!     commitment: Bytes16           # c_e, the commitment of F(A_rnd(e))
//!
//! class Cache(Container):
//!     header: Header
//!     keys: List[Key, 2^31]         # range by range, in the order of the leaves
//! ```
//!
//! Both fields of `Cache` and the `ranges` of `Header` have a variable size, so SSZ puts a 4-byte little-endian offset
//! in their place, counted from the start of their container. For `r` ranges the bytes are:
//!
//! ```text
//! 0       uint32 8                  offset of the header
//! 4       uint32 44 + 16 r          offset of the keys
//! 8       uint32 36                 offset of the ranges, from the start of the header
//! 12      Bytes16                   P
//! 28      Bytes16                   root
//! 44      r × (uint64, uint64)      the ranges
//! 44+16r  n × Key                   the keys, n the count of leaves of the ranges
//! ```
//!
//! The key of leaf `e` is at byte `44 + 16 r + 3088 · offset(e)`, with `offset(e)` its row among the leaves of the ranges
//! ([`Ranges::offset`]). The file leaves out the Merkle levels: [`Cache::open`] rebuilds them from the chain ends `y_3`
//! with [`wots::Levels`] and checks the root against the public key.
//!
//! [`Cache::open`] also reads the cache of the time before the ranges, a 40-byte header `{leaves: uint64,
//! public_parameter: Bytes16, root: Bytes16}` of a prefix of a power of two and then the keys. Its bytes 4 to 8 are the
//! high half of `leaves`, so zero, where the new format has the offset of the keys, at least 60. [`export`] writes the
//! new format only.

use std::array::from_fn;
use std::fs::{File, OpenOptions};
use std::io::{BufReader, BufWriter, Read, Write};
use std::os::unix::fs::FileExt;
use std::path::Path;

use sha2::{Digest as _, Sha256};

use crate::node::store::Tree;
use crate::prawns::ChainRow;
use crate::ranges::{MAX_RANGES, Ranges};
use crate::wots::{self, Digest, MAX_KEYS, V};

/// The size of the fixed part of the header: the offset of the ranges, `P` and the root.
pub const HEADER_FIXED_SIZE: usize = 36;

/// The size of the header of the cache of the time before the ranges.
pub const LEGACY_HEADER_SIZE: usize = 40;

/// The size of the rows and the commitment of one key.
pub const KEY_SIZE: usize = 48 * V + 16;

/// The keys that a load reads and hashes at once.
const BLOCK: usize = 1024;

#[derive(Clone, Debug, PartialEq)]
pub struct Header {
    pub ranges: Ranges,
    pub public_parameter: Digest,
    pub root: Digest,
}

impl Header {
    /// The SSZ serialization of the header.
    pub fn bytes(&self) -> Vec<u8> {
        let ranges = self.ranges.as_slice().iter();
        let ranges = ranges.flat_map(|&(first, last)| [first as u64, last as u64].map(u64::to_le_bytes));
        let fixed = [
            &(HEADER_FIXED_SIZE as u32).to_le_bytes()[..],
            &self.public_parameter,
            &self.root,
        ];
        [fixed.concat(), ranges.flatten().collect()].concat()
    }

    /// The header of the SSZ serialization `bytes`, which must be canonical.
    pub fn parse(bytes: &[u8]) -> Result<Header, String> {
        let malformed = || "the header of the cache is malformed".to_string();
        if bytes.len() < HEADER_FIXED_SIZE || !(bytes.len() - HEADER_FIXED_SIZE).is_multiple_of(16) {
            return Err(malformed());
        }
        if u32::from_le_bytes(bytes[..4].try_into().unwrap()) != HEADER_FIXED_SIZE as u32 {
            return Err(malformed());
        }
        let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        let ranges = (HEADER_FIXED_SIZE..bytes.len())
            .step_by(16)
            .map(|at| (word(at), word(at + 8)));
        let ranges: Option<Vec<(u32, u32)>> = ranges
            .map(|(first, last)| Some((u32::try_from(first).ok()?, u32::try_from(last).ok()?)))
            .collect();
        let ranges = Ranges::canonical(ranges.ok_or("a range of the cache is past the tree")?)
            .map_err(|error| format!("the ranges of the cache: {error}"))?;
        Ok(Header {
            ranges,
            public_parameter: bytes[4..20].try_into().unwrap(),
            root: bytes[20..36].try_into().unwrap(),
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
        merkleize(&[ranges, chunk(&self.public_parameter), chunk(&self.root)])
    }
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

/// A basic value or a `Bytes16` as one chunk, padded with zeros.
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

/// The offset of the keys in a cache with `ranges` ranges.
fn keys_start(ranges: usize) -> usize {
    8 + HEADER_FIXED_SIZE + 16 * ranges
}

/// Writes the cache of the tree of the key `public_key` to the new file `path`, and returns its SHA-256.
pub fn export(tree: &Tree, public_key: &[u8; 32], path: &Path) -> Result<[u8; 32], String> {
    let error = |error: std::io::Error| format!("{}: {error}", path.display());
    let header = Header {
        ranges: tree.ranges.clone(),
        public_parameter: public_key[16..].try_into().unwrap(),
        root: tree.root(),
    };
    if header.root[..] != public_key[..16] {
        return Err("the tree does not have the root of the public key".into());
    }
    let file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(error)?;
    let mut writer = BufWriter::with_capacity(1 << 20, file);
    let mut hash = Sha256::new();
    let mut write = |bytes: &[u8]| {
        hash.update(bytes);
        writer.write_all(bytes)
    };
    let offsets = [8u32, keys_start(header.ranges.as_slice().len()) as u32].map(u32::to_le_bytes);
    write(&offsets.concat()).map_err(error)?;
    write(&header.bytes()).map_err(error)?;
    for leaf in header.ranges.leaves() {
        write(&key_bytes(&tree.cpk(leaf), &tree.commitment(leaf))).map_err(error)?;
    }
    let file = writer.into_inner().map_err(|e| error(e.into_error()))?;
    file.sync_all().map_err(error)?;
    Ok(hash.finalize().into())
}

/// An open cache, with the Merkle levels that its chain ends give. It reads the rows of a key from the file when a
/// signing needs them.
pub struct Cache {
    file: File,
    pub ranges: Ranges,
    /// The offset of the first key.
    keys_offset: usize,
    levels: wots::Levels,
}

impl Cache {
    /// Opens the cache of the key `public_key`. It reads the file once: its SHA-256 must be `checksum`, and the tree of
    /// its chain ends must have the root of `public_key`.
    pub fn open(path: &Path, public_key: &[u8; 32], checksum: &[u8; 32]) -> Result<Cache, String> {
        let error = |error: std::io::Error| format!("{}: {error}", path.display());
        let file = File::open(path).map_err(error)?;
        let length = file.metadata().map_err(error)?.len();
        let mut reader = BufReader::with_capacity(1 << 20, file.try_clone().map_err(error)?);
        let mut hash = Sha256::new();
        let mut first = [0; 8];
        reader.read_exact(&mut first).map_err(|_| "the cache has no header")?;
        hash.update(first);
        let (header, keys_offset) = match u32::from_le_bytes(first[4..].try_into().unwrap()) {
            0 => {
                // The cache of the time before the ranges.
                let mut rest = [0; LEGACY_HEADER_SIZE - 8];
                reader.read_exact(&mut rest).map_err(|_| "the cache has no header")?;
                hash.update(rest);
                let keys = u64::from_le_bytes(first);
                if !keys.is_power_of_two() || keys > MAX_KEYS as u64 {
                    return Err(format!(
                        "the cache has {keys} keys, not a power of two up to {MAX_KEYS}"
                    ));
                }
                let header = Header {
                    ranges: Ranges::prefix(keys as u32)?,
                    public_parameter: rest[..16].try_into().unwrap(),
                    root: rest[16..].try_into().unwrap(),
                };
                (header, LEGACY_HEADER_SIZE)
            }
            keys_offset => {
                let malformed = || "the header of the cache is malformed".to_string();
                let keys_offset = keys_offset as usize;
                if u32::from_le_bytes(first[..4].try_into().unwrap()) != 8
                    || keys_offset < keys_start(1)
                    || keys_offset > keys_start(MAX_RANGES)
                {
                    return Err(malformed());
                }
                let mut bytes = vec![0; keys_offset - 8];
                reader.read_exact(&mut bytes).map_err(|_| malformed())?;
                hash.update(&bytes);
                (Header::parse(&bytes)?, keys_offset)
            }
        };
        let (keys, public_parameter) = (header.ranges.count() as usize, header.public_parameter);
        if length != (keys_offset + KEY_SIZE * keys) as u64 {
            return Err(format!("the cache of {keys} keys is not complete"));
        }
        if header.root[..] != public_key[..16] || public_parameter[..] != public_key[16..] {
            return Err("the cache is of another key".into());
        }
        let leaf_indices: Vec<u32> = header.ranges.leaves().collect();
        let mut leaves = Vec::with_capacity(keys);
        let mut block = vec![0; BLOCK.min(keys) * KEY_SIZE];
        for start in (0..keys).step_by(BLOCK) {
            let count = BLOCK.min(keys - start);
            let block = &mut block[..count * KEY_SIZE];
            reader.read_exact(block).map_err(error)?;
            hash.update(&*block);
            let (block, indices) = (&*block, &leaf_indices[start..start + count]);
            leaves.extend(parallel::map_collect(count, |k| {
                let key = &block[k * KEY_SIZE..];
                let end = |chain: usize| key[48 * chain + 32..48 * chain + 48].try_into().unwrap();
                wots::wots_leaf_hash(&public_parameter, indices[k], &from_fn(end))
            }));
        }
        if <[u8; 32]>::from(hash.finalize()) != *checksum {
            return Err("the SHA-256 of the cache is not the checksum of the keystore".into());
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
        let bytes = self.read(self.key(leaf), 48 * V);
        let row = |row: &[u8]| from_fn(|k| row[16 * k..16 * k + 16].try_into().unwrap());
        bytes.chunks(48).map(row).collect()
    }

    pub fn commitment(&self, leaf: u32) -> Digest {
        self.read(self.key(leaf) + 48 * V, 16).try_into().unwrap()
    }

    pub fn path(&self, leaf: u32) -> Vec<u8> {
        self.levels.path(leaf)
    }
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
    /// `hashlib` that follows the SSZ spec: the ranges `[0, 7], [2^24 + 100, 2^24 + 107]` (the list merkleized to its
    /// limit of 16, with its length mixed in), rows byte `k` is `k mod 251`, the commitment is `0xc0..0xcf`.
    #[test]
    fn the_ssz_layout_and_hash_tree_root_match_a_hand_computed_vector() {
        let header = Header {
            ranges: Ranges::new(vec![(0, 7), ((1 << 24) + 100, (1 << 24) + 107)]).unwrap(),
            public_parameter: [0x11; 16],
            root: [0x22; 16],
        };
        let bytes = header.bytes();
        assert_eq!(hex::encode(&bytes), HEADER_BYTES);
        assert_eq!(Header::parse(&bytes), Ok(header.clone()));
        assert_eq!(hex::encode(header.hash_tree_root()), HEADER_ROOT);
        // A header with ranges that are not canonical, or past the tree, is refused.
        let mut swapped = bytes.clone();
        swapped[36..].rotate_left(16);
        assert!(Header::parse(&swapped).is_err());
        let mut past = bytes.clone();
        past[40] = 1;
        assert!(Header::parse(&past).is_err());

        let flat: Vec<u8> = (0..48 * V).map(|k| (k % 251) as u8).collect();
        let rows: Vec<ChainRow> = flat
            .chunks(48)
            .map(|row| from_fn(|k| row[16 * k..16 * k + 16].try_into().unwrap()))
            .collect();
        let commitment: Digest = from_fn(|k| 0xc0 + k as u8);
        let bytes = key_bytes(&rows, &commitment);
        assert_eq!(bytes.len(), KEY_SIZE);
        assert_eq!((&bytes[..48 * V], &bytes[48 * V..]), (&flat[..], &commitment[..]));
        assert_eq!(hex::encode(key_hash_tree_root(&rows, &commitment)), KEY_ROOT);
    }

    const HEADER_BYTES: &str = "2400000011111111111111111111111111111111222222222222222222222222222222220000000000000000070000000000000064000001000000006b00000100000000";
    const HEADER_ROOT: &str = "5d4774b01c052b040fa235db7ea37bd30106c87f096c10f81f159fe5ad9be9a7";
    const KEY_ROOT: &str = "d4102e8a576b71ed32299370f54d952e8c3369e1209f72a0167ea68bb037d63c";

    /// The ranges of the dealt keys of `exported`: three ranges of 8 leaves, aligned or not, far apart.
    pub fn three_ranges() -> Ranges {
        Ranges::new(vec![
            (0, 7),
            ((1 << 24) + 100, (1 << 24) + 107),
            (1 << 30, (1 << 30) + 7),
        ])
        .unwrap()
    }

    /// A dealt key of `ranges` with its cache. It returns the operator directories, the cache files and their checksums.
    fn exported(caches: usize, ranges: &Ranges) -> (Vec<store::tests::TempDir>, Vec<(std::path::PathBuf, [u8; 32])>) {
        let dirs = temp_dirs(3 * caches);
        let caches = (0..caches)
            .map(|k| {
                let dirs = &dirs[3 * k..3 * k + 3];
                dealer::keygen_ranges(dirs, ranges, &mut StdRng::from_os_rng());
                let pk = store::read_pk(&dirs[0]).try_into().unwrap();
                let path = dirs[0].join("cache.ssz");
                let checksum = export(&Tree::open(&dirs[0]), &pk, &path).unwrap();
                (path, checksum)
            })
            .collect();
        (dirs, caches)
    }

    #[test]
    fn a_cache_gives_the_rows_the_commitment_and_the_path_of_the_tree_file() {
        for ranges in [Ranges::prefix(8).unwrap(), three_ranges()] {
            let (dirs, caches) = exported(1, &ranges);
            let (path, checksum) = &caches[0];
            let pk: [u8; 32] = store::read_pk(&dirs[0]).try_into().unwrap();
            let r = ranges.as_slice().len();
            let size = 8 + HEADER_FIXED_SIZE + 16 * r + ranges.count() as usize * KEY_SIZE;
            assert_eq!(fs::metadata(path).unwrap().len(), size as u64);
            let (cache, tree) = (Cache::open(path, &pk, checksum).unwrap(), Tree::open(&dirs[0]));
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

    /// The cache of a prefix in the format before the ranges, the 40-byte header and the keys, opens as the prefix.
    #[test]
    fn a_cache_of_the_format_before_the_ranges_opens_as_its_prefix() {
        let (dirs, caches) = exported(1, &Ranges::prefix(8).unwrap());
        let (path, _) = &caches[0];
        let pk: [u8; 32] = store::read_pk(&dirs[0]).try_into().unwrap();
        let bytes = fs::read(path).unwrap();
        let keys = &bytes[8 + HEADER_FIXED_SIZE + 16..];
        let legacy = [&8u64.to_le_bytes()[..], &pk[16..], &pk[..16], keys].concat();
        fs::write(path, &legacy).unwrap();
        let checksum: [u8; 32] = Sha256::digest(&legacy).into();
        let (cache, tree) = (Cache::open(path, &pk, &checksum).unwrap(), Tree::open(&dirs[0]));
        assert_eq!(cache.ranges, Ranges::prefix(8).unwrap());
        for leaf in 0..8 {
            assert_eq!((cache.cpk(leaf), cache.path(leaf)), (tree.cpk(leaf), tree.path(leaf)));
        }
    }

    #[test]
    fn a_cache_with_a_changed_byte_or_of_another_key_is_refused() {
        let (dirs, caches) = exported(2, &three_ranges());
        let (path, checksum) = &caches[0];
        let pk: [u8; 32] = store::read_pk(&dirs[0]).try_into().unwrap();
        let bytes = fs::read(path).unwrap();
        let changed = |offset: usize| {
            let mut bytes = bytes.clone();
            bytes[offset] ^= 1;
            fs::write(path, &bytes).unwrap();
            let sha: [u8; 32] = Sha256::digest(&bytes).into();
            (
                Cache::open(path, &pk, checksum).err(),
                Cache::open(path, &pk, &sha).err(),
            )
        };
        let checksum_error = Some("the SHA-256 of the cache is not the checksum of the keystore".to_string());
        // A byte of a masked row, of a chain end and of a commitment of the key of row 5. With the checksum of the changed file, a
        // changed chain end still fails the root, while the other rows and the commitment only fail a signing and its
        // verification.
        let key = 8 + HEADER_FIXED_SIZE + 16 * 3 + 5 * KEY_SIZE;
        let root_error = Some("the chain ends of the cache do not give the root of the key".to_string());
        assert_eq!(changed(key + 3), (checksum_error.clone(), None));
        assert_eq!(changed(key + 48 * 9 + 40), (checksum_error.clone(), root_error));
        assert_eq!(changed(key + 48 * V + 2), (checksum_error.clone(), None));
        // The cache of another key, even with its own checksum.
        let (other, other_checksum) = &caches[1];
        let another = Some("the cache is of another key".to_string());
        assert_eq!(Cache::open(other, &pk, other_checksum).err(), another);
        // A cut file.
        fs::write(path, &bytes[..bytes.len() - 1]).unwrap();
        let cut = Some("the cache of 24 keys is not complete".to_string());
        assert_eq!(Cache::open(path, &pk, checksum).err(), cut);
    }
}

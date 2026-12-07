//! This module holds the public cache of a key: the rows and the commitment of each key of the tree, which all
//! operators hold alike, in an SSZ file that a keystore names by its SHA-256.
//!
//! The file is the SSZ serialization of the container
//!
//! ```text
//! class Header(Container):          # 40 bytes
//!     leaves: uint64                # the count of keys, a power of two
//!     public_parameter: Bytes16     # P
//!     root: Bytes16                 # the Merkle root of the tree
//!
//! class Key(Container):             # 3,088 bytes
//!     rows: Vector[Vector[Bytes16, 3], 64]  # per chain y_1 ^ F(X_1), y_2 ^ F(X_2), y_3, as store::Tree holds them
//!     commitment: Bytes16           # c_e, the commitment of F(A_rnd(e))
//!
//! class Cache(Container):
//!     header: Header
//!     keys: Vector[Key, leaves]
//! ```
//!
//! All types are fixed-size, so the serialization is the header and then the keys, each a concatenation of its fields.
//! Key `e` starts at byte `40 + 3088 e`. The file leaves out the Merkle levels: [`Cache::open`] rebuilds them from the
//! chain ends `y_3` with [`wots::levels`] and checks the root against the public key.

use std::array::from_fn;
use std::fs::{File, OpenOptions};
use std::io::{BufReader, BufWriter, Read, Write};
use std::os::unix::fs::FileExt;
use std::path::Path;

use sha2::{Digest as _, Sha256};

use crate::node::store::Tree;
use crate::prawns::ChainRow;
use crate::wots::{self, Digest, LOG_LIFETIME, MAX_KEYS, V};

/// The size of the header.
pub const HEADER_SIZE: usize = 40;

/// The size of the rows and the commitment of one key.
pub const KEY_SIZE: usize = 48 * V + 16;

/// The keys that a load reads and hashes at once.
const BLOCK: usize = 1024;

#[derive(Clone, Debug, PartialEq)]
pub struct Header {
    pub leaves: u64,
    pub public_parameter: Digest,
    pub root: Digest,
}

impl Header {
    pub fn bytes(&self) -> [u8; HEADER_SIZE] {
        let bytes = [&self.leaves.to_le_bytes()[..], &self.public_parameter, &self.root].concat();
        bytes.try_into().unwrap()
    }

    pub fn parse(bytes: &[u8; HEADER_SIZE]) -> Header {
        Header {
            leaves: u64::from_le_bytes(bytes[..8].try_into().unwrap()),
            public_parameter: bytes[8..24].try_into().unwrap(),
            root: bytes[24..].try_into().unwrap(),
        }
    }

    /// The SSZ `hash_tree_root` of the header.
    pub fn hash_tree_root(&self) -> [u8; 32] {
        let leaves = chunk(&self.leaves.to_le_bytes());
        let fields = [leaves, chunk(&self.public_parameter), chunk(&self.root)];
        merkleize(&fields)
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
    let mut level = chunks.to_vec();
    level.resize(chunks.len().next_power_of_two(), [0; 32]);
    while level.len() > 1 {
        let pairs = level.chunks(2);
        level = pairs.map(|pair| Sha256::digest(pair.concat()).into()).collect();
    }
    level[0]
}

/// Writes the cache of the tree of the key `public_key` to the new file `path`, and returns its SHA-256.
pub fn export(tree: &Tree, public_key: &[u8; 32], path: &Path) -> Result<[u8; 32], String> {
    let error = |error: std::io::Error| format!("{}: {error}", path.display());
    let header = Header {
        leaves: tree.keys as u64,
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
    write(&header.bytes()).map_err(error)?;
    for leaf in 0..tree.keys {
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
    pub keys: usize,
    levels: Vec<Vec<Digest>>,
}

impl Cache {
    /// Opens the cache of the key `public_key`. It reads the file once: its SHA-256 must be `checksum`, and the tree of
    /// its chain ends must have the root of `public_key`.
    pub fn open(path: &Path, public_key: &[u8; 32], checksum: &[u8; 32]) -> Result<Cache, String> {
        let error = |error: std::io::Error| format!("{}: {error}", path.display());
        let file = File::open(path).map_err(error)?;
        let length = file.metadata().map_err(error)?.len();
        let mut reader = BufReader::with_capacity(1 << 20, file.try_clone().map_err(error)?);
        let mut bytes = [0; HEADER_SIZE];
        reader.read_exact(&mut bytes).map_err(|_| "the cache has no header")?;
        let header = Header::parse(&bytes);
        let mut hash = Sha256::new();
        hash.update(bytes);
        let (keys, public_parameter) = (header.leaves as usize, header.public_parameter);
        if !keys.is_power_of_two() || keys > MAX_KEYS as usize {
            return Err(format!(
                "the cache has {keys} keys, not a power of two up to {MAX_KEYS}"
            ));
        }
        if length != (HEADER_SIZE + KEY_SIZE * keys) as u64 {
            return Err(format!("the cache of {keys} keys is not complete"));
        }
        if header.root[..] != public_key[..16] || public_parameter[..] != public_key[16..] {
            return Err("the cache is of another key".into());
        }
        let mut leaves = Vec::with_capacity(keys);
        let mut block = vec![0; BLOCK.min(keys) * KEY_SIZE];
        for start in (0..keys).step_by(BLOCK) {
            let count = BLOCK.min(keys - start);
            let block = &mut block[..count * KEY_SIZE];
            reader.read_exact(block).map_err(error)?;
            hash.update(&*block);
            let block = &*block;
            leaves.extend(parallel::map_collect(count, |k| {
                let key = &block[k * KEY_SIZE..];
                let end = |chain: usize| key[48 * chain + 32..48 * chain + 48].try_into().unwrap();
                wots::wots_leaf_hash(&public_parameter, (start + k) as u32, &from_fn(end))
            }));
        }
        if <[u8; 32]>::from(hash.finalize()) != *checksum {
            return Err("the SHA-256 of the cache is not the checksum of the keystore".into());
        }
        let levels = wots::levels(&public_parameter, leaves);
        if levels[LOG_LIFETIME][0] != header.root {
            return Err("the chain ends of the cache do not give the root of the key".into());
        }
        Ok(Cache { file, keys, levels })
    }

    fn read(&self, offset: usize, length: usize) -> Vec<u8> {
        let mut bytes = vec![0; length];
        self.file.read_exact_at(&mut bytes, offset as u64).unwrap();
        bytes
    }

    pub fn cpk(&self, leaf: usize) -> Vec<ChainRow> {
        let bytes = self.read(HEADER_SIZE + KEY_SIZE * leaf, 48 * V);
        let row = |row: &[u8]| from_fn(|k| row[16 * k..16 * k + 16].try_into().unwrap());
        bytes.chunks(48).map(row).collect()
    }

    pub fn commitment(&self, leaf: usize) -> Digest {
        self.read(HEADER_SIZE + KEY_SIZE * leaf + 48 * V, 16)
            .try_into()
            .unwrap()
    }

    pub fn path(&self, leaf: usize) -> Vec<u8> {
        wots::path(&self.levels, leaf)
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use rand::SeedableRng;
    use rand::rngs::StdRng;

    use crate::cache::*;
    use crate::dealer;
    use crate::node::store::tests::temp_dirs;
    use crate::node::store::{self, Tree};

    /// The SSZ bytes and roots of a small header and key, against values from an independent Python script with
    /// `hashlib` that follows the SSZ spec: rows byte `k` is `k mod 251`, the commitment is `0xc0..0xcf`.
    #[test]
    fn the_ssz_layout_and_hash_tree_root_match_a_hand_computed_vector() {
        let header = Header {
            leaves: 1,
            public_parameter: [0x11; 16],
            root: [0x22; 16],
        };
        let bytes = header.bytes();
        let expected = ["0100000000000000", &"11".repeat(16), &"22".repeat(16)].concat();
        assert_eq!(hex::encode(bytes), expected);
        assert_eq!(Header::parse(&bytes), header);
        assert_eq!(hex::encode(header.hash_tree_root()), HEADER_ROOT);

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

    const HEADER_ROOT: &str = "110a691efe6f916bf0b7df0068baba05249bb024fb9e09c7556c05a2c8764c2f";
    const KEY_ROOT: &str = "d4102e8a576b71ed32299370f54d952e8c3369e1209f72a0167ea68bb037d63c";

    /// A dealt key of 8 keys with its cache. It returns the operator directories, the cache files and their checksums.
    fn exported(caches: usize) -> (Vec<store::tests::TempDir>, Vec<(std::path::PathBuf, [u8; 32])>) {
        let dirs = temp_dirs(3 * caches);
        let caches = (0..caches)
            .map(|k| {
                let dirs = &dirs[3 * k..3 * k + 3];
                dealer::keygen(dirs, 8, &mut StdRng::from_os_rng());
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
        let (dirs, caches) = exported(1);
        let (path, checksum) = &caches[0];
        let pk: [u8; 32] = store::read_pk(&dirs[0]).try_into().unwrap();
        assert_eq!(fs::metadata(path).unwrap().len(), (HEADER_SIZE + 8 * KEY_SIZE) as u64);
        let (cache, tree) = (Cache::open(path, &pk, checksum).unwrap(), Tree::open(&dirs[0]));
        assert_eq!(cache.keys, 8);
        for leaf in 0..8 {
            assert_eq!(cache.cpk(leaf), tree.cpk(leaf));
            assert_eq!(cache.commitment(leaf), tree.commitment(leaf));
            assert_eq!(cache.path(leaf), tree.path(leaf));
        }
        // A second export does not replace the file.
        assert!(export(&tree, &pk, path).is_err());
    }

    #[test]
    fn a_cache_with_a_changed_byte_or_of_another_key_is_refused() {
        let (dirs, caches) = exported(2);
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
        // A byte of a masked row, of a chain end and of a commitment of key 5. With the checksum of the changed file, a
        // changed chain end still fails the root, while the other rows and the commitment only fail a signing and its
        // verification.
        let key = HEADER_SIZE + 5 * KEY_SIZE;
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
        let cut = Some("the cache of 8 keys is not complete".to_string());
        assert_eq!(Cache::open(path, &pk, checksum).err(), cut);
    }
}

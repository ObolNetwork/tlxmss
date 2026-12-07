//! This module holds the files of an operator.
//!
//! - `prawns` holds the setup of the signing, which is the key share, the public key and the tree. The DKG and the
//!   trusted dealer write the same bytes there for the same secrets and the same count of keys.
//! - The records of the agreement on the messages stay in the directory of the operator.

use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::os::unix::fs::{DirBuilderExt, FileExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use crate::prawns::{ChainRow, Group, Key, Operator};
use crate::wots::{Digest, LOG_LIFETIME, V};

/// The folder of the signing setup.
const PRAWNS: &str = "prawns";

fn prawns(dir: &Path, name: &str) -> PathBuf {
    dir.join(PRAWNS).join(name)
}

/// Makes the folder of `file`, readable only by its owner, if necessary.
fn create_folder(file: &Path) {
    let folder = file.parent().unwrap();
    DirBuilder::new().recursive(true).mode(0o700).create(folder).unwrap();
}

impl Operator {
    pub fn exists(dir: &Path) -> bool {
        prawns(dir, "operator").exists()
    }

    /// Writes the file of the operator, readable only by its owner.
    pub fn write(&self, dir: &Path, t: usize) {
        let file = prawns(dir, "operator");
        create_folder(&file);
        OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .mode(0o600)
            .open(file)
            .and_then(|mut file| file.write_all(&self.bytes(t)))
            .unwrap();
    }

    /// The file of an operator holds `t`, the operator number, `P`, the seeds and the pair keys.
    pub fn bytes(&self, t: usize) -> Vec<u8> {
        [
            &[t as u8, self.id as u8][..],
            &self.public_parameter,
            &self.sk.concat(),
            &self.k_ij.concat(),
        ]
        .concat()
    }

    pub fn load(dir: &Path) -> (Group, Operator) {
        Operator::from_bytes(&fs::read(prawns(dir, "operator")).unwrap()).unwrap()
    }

    /// The group and the operator from the bytes of [`Operator::bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Result<(Group, Operator), String> {
        let incomplete = || "the file of the operator is not complete".to_string();
        let (&t, &id) = (
            bytes.first().ok_or_else(incomplete)?,
            bytes.get(1).ok_or_else(incomplete)?,
        );
        if !(1..=16).contains(&t) || id as usize >= 2 * t as usize - 1 {
            return Err(format!("operator {id} of a group with threshold {t}"));
        }
        let group = Group::new(t as usize);
        let held = group.held(id as usize).len();
        let end = Operator::size(&group, id as usize);
        if bytes.len() != end {
            return Err(incomplete());
        }
        let keys: Vec<Key> = bytes[18..end].chunks(32).map(|k| k.try_into().unwrap()).collect();
        let operator = Operator {
            id: id as usize,
            public_parameter: bytes[2..18].try_into().unwrap(),
            sk: keys[..held].to_vec(),
            k_ij: keys[held..].to_vec(),
        };
        Ok((group, operator))
    }

    /// The length of [`Operator::bytes`] for operator `id` of `group`.
    pub fn size(group: &Group, id: usize) -> usize {
        18 + 32 * (group.held(id).len() + group.n)
    }
}

pub fn write_pk(dir: &Path, pk: &[u8]) {
    let file = prawns(dir, "pk");
    create_folder(&file);
    fs::write(file, pk).unwrap();
}

/// The VRF seed that `seed_gen` gives, which all operators know.
pub fn write_vrf_seed(dir: &Path, seed: &[u8; 32]) {
    let file = prawns(dir, "vrf_seed");
    create_folder(&file);
    OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(file)
        .and_then(|mut file| file.write_all(seed))
        .unwrap();
}

pub fn read_vrf_seed(dir: &Path) -> [u8; 32] {
    fs::read(prawns(dir, "vrf_seed")).unwrap().try_into().unwrap()
}

/// The VRF seed, if the key has one: the trusted dealer writes none.
pub fn try_read_vrf_seed(dir: &Path) -> Option<[u8; 32]> {
    fs::read(prawns(dir, "vrf_seed")).ok()?.try_into().ok()
}

/// The slot count and the root of the VRF tree over slots `0..slots`.
pub fn write_vrf_root(dir: &Path, slots: u32, root: &[u8; 32]) {
    let file = prawns(dir, "vrf_root");
    create_folder(&file);
    fs::write(file, [&slots.to_le_bytes()[..], root].concat()).unwrap();
}

/// The slot count and the root of the VRF tree, if the ceremony made one.
pub fn read_vrf_root(dir: &Path) -> Option<(u32, [u8; 32])> {
    let bytes = fs::read(prawns(dir, "vrf_root")).ok()?;
    let slots = u32::from_le_bytes(bytes.get(..4)?.try_into().ok()?);
    Some((slots, bytes.get(4..)?.try_into().ok()?))
}

/// Whether the key exists, which is so when its public key is on disk.
pub fn key_exists(dir: &Path) -> bool {
    prawns(dir, "pk").exists()
}

pub fn read_pk(dir: &Path) -> Vec<u8> {
    fs::read(prawns(dir, "pk")).unwrap()
}

pub fn write_tree(dir: &Path, tree: &[u8]) {
    let file = tree_file(dir);
    create_folder(&file);
    fs::write(file, tree).unwrap();
}

pub fn tree_file(dir: &Path) -> PathBuf {
    prawns(dir, "tree")
}

/// Writes `message` to the new file `name` and syncs it to disk. If the file exists, it must hold
/// the same message.
///
/// The record appears with its whole message: a task writes and syncs a temporary file and then links it to `name`,
/// which fails if `name` exists. So a concurrent task that finds the record reads the whole message, never an empty
/// file that is still being written.
pub fn record(dir: &Path, name: &str, message: &[u8]) -> Result<(), String> {
    let path = dir.join(name);
    let temporary = dir.join(format!(".{name}.{:016x}", rand::random::<u64>()));
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temporary)
        .unwrap();
    file.write_all(message).unwrap();
    file.sync_all().unwrap();
    let linked = fs::hard_link(&temporary, &path);
    fs::remove_file(&temporary).unwrap();
    match linked {
        Ok(()) => {}
        // Another task can read the record before the task that linked it syncs the directory, so this task syncs
        // it too.
        Err(error) if error.kind() == ErrorKind::AlreadyExists && fs::read(&path).unwrap() == message => {}
        Err(error) if error.kind() == ErrorKind::AlreadyExists => {
            return Err(format!("{name} holds another message or an incomplete record"));
        }
        Err(error) => panic!("{}: {error}", path.display()),
    }
    File::open(dir).unwrap().sync_all().unwrap();
    Ok(())
}

/// The file of a tree holds its Merkle levels from the leaves to the root, as `wots::levels` gives them. The rows of
/// its chains and the commitments of its keys follow.
pub struct Tree {
    file: File,
    /// The count of the keys of the tree, from the size of the file.
    pub keys: usize,
}

/// The count of the nodes of the levels below `level` in a tree with `keys` keys.
fn nodes_below(keys: usize, level: usize) -> usize {
    (0..level).map(|level| (keys >> level).max(2)).sum()
}

impl Tree {
    pub fn bytes(levels: &[Vec<Digest>], cpk: &[ChainRow], commitments: &[Digest]) -> Vec<u8> {
        let nodes = levels.iter().flatten().flatten();
        let cpk = cpk.iter().flatten().flatten();
        let commitments = commitments.iter().flatten();
        nodes.chain(cpk).chain(commitments).copied().collect()
    }

    pub fn open(dir: &Path) -> Tree {
        let path = tree_file(dir);
        let file = File::open(&path).unwrap();
        let size = |keys: usize| (Tree::rows_offset(keys) + (48 * V + 16) * keys) as u64;
        let length = file.metadata().unwrap().len();
        let keys = (0..LOG_LIFETIME)
            .map(|level| 1 << level)
            .find(|&keys| size(keys) == length);
        let keys = keys.unwrap_or_else(|| panic!("the file {} is not complete", path.display()));
        Tree { file, keys }
    }

    /// The offset of the rows in the file of a tree with `keys` keys, after its nodes and its root.
    fn rows_offset(keys: usize) -> usize {
        16 * (nodes_below(keys, LOG_LIFETIME) + 1)
    }

    fn read(&self, offset: usize, length: usize) -> Vec<u8> {
        let mut bytes = vec![0; length];
        self.file.read_exact_at(&mut bytes, offset as u64).unwrap();
        bytes
    }

    pub fn root(&self) -> Digest {
        self.read(Tree::rows_offset(self.keys) - 16, 16).try_into().unwrap()
    }

    pub fn path(&self, leaf: usize) -> Vec<u8> {
        (0..LOG_LIFETIME)
            .flat_map(|level| self.read(16 * (nodes_below(self.keys, level) + ((leaf >> level) ^ 1)), 16))
            .collect()
    }

    pub fn cpk(&self, leaf: usize) -> Vec<ChainRow> {
        self.read(Tree::rows_offset(self.keys) + 48 * V * leaf, 48 * V)
            .chunks(48)
            .map(|row| digests(row).try_into().unwrap())
            .collect()
    }

    pub fn commitment(&self, leaf: usize) -> Digest {
        let offset = Tree::rows_offset(self.keys) + 48 * V * self.keys + 16 * leaf;
        self.read(offset, 16).try_into().unwrap()
    }
}

fn digests(bytes: &[u8]) -> Vec<Digest> {
    bytes.chunks(16).map(|d| d.try_into().unwrap()).collect()
}

#[cfg(test)]
pub mod tests {
    use std::ops::Deref;
    use std::{env, panic};

    use rand::rngs::StdRng;
    use rand::{Rng, SeedableRng};

    use crate::node::store::*;
    use crate::wots;

    /// A new directory of an operator, which its drop removes.
    pub struct TempDir(PathBuf);

    impl Deref for TempDir {
        type Target = Path;

        fn deref(&self) -> &Path {
            &self.0
        }
    }

    impl AsRef<Path> for TempDir {
        fn as_ref(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    pub fn temp_dir() -> TempDir {
        let dir = env::temp_dir().join(format!("thlxmss-{}", rand::random::<u64>()));
        fs::create_dir(&dir).unwrap();
        TempDir(dir)
    }

    pub fn temp_dirs(count: usize) -> Vec<TempDir> {
        (0..count).map(|_| temp_dir()).collect()
    }

    #[test]
    fn the_file_of_a_tree_gives_the_root_and_the_path_the_rows_and_the_commitment_of_each_of_its_keys() {
        let dir = temp_dir();
        let rng = &mut StdRng::from_os_rng();
        for keys in [1, 2, 8] {
            let mut random = |count: usize| -> Vec<Digest> { (0..count).map(|_| rng.random()).collect() };
            let (leaves, commitments) = (random(keys), random(keys));
            let levels = wots::levels(&[9; 16], leaves);
            let cpk: Vec<ChainRow> = (0..V * keys).map(|_| rng.random()).collect();
            write_tree(&dir, &Tree::bytes(&levels, &cpk, &commitments));
            let tree = Tree::open(&dir);
            assert_eq!((tree.keys, tree.root()), (keys, levels[LOG_LIFETIME][0]));
            for leaf in 0..keys {
                assert_eq!(tree.path(leaf), wots::path(&levels, leaf));
                assert_eq!(tree.cpk(leaf), cpk[V * leaf..V * (leaf + 1)]);
                assert_eq!(tree.commitment(leaf), commitments[leaf]);
            }
        }
        // A file of another size is not complete.
        let bytes = fs::read(tree_file(&dir)).unwrap();
        write_tree(&dir, &bytes[..bytes.len() - 1]);
        assert!(panic::catch_unwind(|| Tree::open(&dir)).is_err());
    }
}

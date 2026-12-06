//! This module holds the files of an operator in two folders.
//!
//! - `prawns` holds the setup of the signing, which is the key share, the public key and the bottom trees. The DKG and
//!   the trusted dealer write the same bytes there for the same secrets and the same counts of keys.
//! - `mpc` holds the state of the DKG, which is the top tree and the count of the keys and the root of each bottom
//!   tree. The signing needs no file of it. If a DKG made the key, the node also checks a sign request against it.
//! - The records of the agreement on the messages stay in the directory of the operator.

use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::os::unix::fs::{DirBuilderExt, FileExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use crate::prawns::{ChainRow, Group, Key, Operator};
use crate::wots::{Digest, KEYS, LAYER_HEIGHT, LAYER_SIG_SIZE, V};

/// The folder of the signing setup.
const PRAWNS: &str = "prawns";
/// The folder of the state of the DKG.
const MPC: &str = "mpc";

fn prawns(dir: &Path, name: &str) -> PathBuf {
    dir.join(PRAWNS).join(name)
}

fn mpc(dir: &Path, name: &str) -> PathBuf {
    dir.join(MPC).join(name)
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

    /// The file of an operator holds `t`, the operator number, `P`, the seeds, the pair keys and a marker byte. The
    /// marker shows that each bottom ceremony of these seeds locks its count of keys.
    pub fn bytes(&self, t: usize) -> Vec<u8> {
        [
            &[t as u8, self.id as u8][..],
            &self.public_parameter,
            &self.sk.concat(),
            &self.k_ij.concat(),
            &[0],
        ]
        .concat()
    }

    /// Whether the file of the operator has the marker byte of `bytes`.
    pub fn counts(dir: &Path) -> bool {
        fs::metadata(prawns(dir, "operator")).unwrap().len() % 32 == 19
    }

    pub fn load(dir: &Path) -> (Group, Operator) {
        let bytes = fs::read(prawns(dir, "operator")).unwrap();
        let group = Group::new(bytes[0] as usize);
        let held = group.held(bytes[1] as usize).len();
        let end = 18 + 32 * (held + group.n);
        assert!(bytes.len() == end || bytes.len() == end + 1);
        let keys: Vec<Key> = bytes[18..end].chunks(32).map(|k| k.try_into().unwrap()).collect();
        let operator = Operator {
            id: bytes[1] as usize,
            public_parameter: bytes[2..18].try_into().unwrap(),
            sk: keys[..held].to_vec(),
            k_ij: keys[held..].to_vec(),
        };
        (group, operator)
    }
}

pub fn write_pk(dir: &Path, pk: &[u8]) {
    let file = prawns(dir, "pk");
    create_folder(&file);
    fs::write(file, pk).unwrap();
}

/// Whether the key exists, which is so when its public key is on disk.
pub fn key_exists(dir: &Path) -> bool {
    prawns(dir, "pk").exists()
}

pub fn read_pk(dir: &Path) -> Vec<u8> {
    fs::read(prawns(dir, "pk")).unwrap()
}

pub fn write_tree(dir: &Path, bottom: u32, tree: &[u8]) {
    let file = tree_file(dir, bottom);
    create_folder(&file);
    fs::write(file, tree).unwrap();
}

pub fn tree_file(dir: &Path, bottom: u32) -> PathBuf {
    prawns(dir, &format!("tree{bottom}"))
}

pub fn write_top(dir: &Path, top: &[u8]) {
    let file = mpc(dir, "top");
    create_folder(&file);
    fs::write(file, top).unwrap();
}

/// The count of the top keys, if a DKG made the key.
pub fn top_keys(dir: &Path) -> Option<usize> {
    match fs::exists(mpc(dir, "top")) {
        Ok(exists) => exists.then(|| Tree::top(dir).keys),
        Err(error) => panic!("the top tree is not readable: {error}"),
    }
}

/// Writes `message` to the new file `name` and syncs it to disk. If the file exists, it must hold
/// the same message.
pub fn record(dir: &Path, name: &str, message: &[u8]) -> Result<(), String> {
    let path = dir.join(name);
    match OpenOptions::new().write(true).create_new(true).open(&path) {
        Ok(mut file) => {
            file.write_all(message).unwrap();
            file.sync_all().unwrap();
            File::open(dir).unwrap().sync_all().unwrap();
            Ok(())
        }
        // Another task can read the file before the task that wrote it syncs it, so this task syncs
        // it too.
        Err(_) if fs::read(&path).unwrap() == message => {
            File::open(&path).unwrap().sync_all().unwrap();
            File::open(dir).unwrap().sync_all().unwrap();
            Ok(())
        }
        Err(_) => Err(format!("{name} holds another message or an incomplete record")),
    }
}

/// Locks bottom tree `bottom` to `count` keys and the root `root`, which the top key `bottom` signs. It fails if the
/// tree has another lock, so the top key signs only one root, as `signBottomOnce` of Lean.
pub fn lock(dir: &Path, bottom: u32, count: u32, root: &Digest) -> Result<(), String> {
    let name = format!("lock{bottom}");
    create_folder(&mpc(dir, &name));
    // `record` syncs the file and its folder. This sync makes the folder itself durable in the directory.
    File::open(dir).unwrap().sync_all().unwrap();
    record(&dir.join(MPC), &name, &[&count.to_le_bytes()[..], root].concat())
}

/// The count of the keys of bottom tree `bottom` in its lock on disk.
pub fn recorded(dir: &Path, bottom: u32) -> Result<Option<u32>, String> {
    match fs::read(mpc(dir, &format!("lock{bottom}"))) {
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(None),
        Err(error) => Err(format!("the lock of bottom tree {bottom} is not readable: {error}")),
        Ok(lock) if lock.len() == 20 => Ok(Some(u32::from_le_bytes(lock[..4].try_into().unwrap()))),
        Ok(_) => Err(format!("bottom tree {bottom} has an incomplete lock")),
    }
}

/// Refuses a ceremony of bottom tree `bottom` with `leaves` keys if the tree can have another count of keys.
///
/// - The root of the tree depends on its count, and the top key `bottom` signs the root. `keygen_bottom` locks the
///   count before its vote, so a locked count is the only count of the tree.
/// - Seeds with no marker byte in the file of the operator get only full bottom trees, also after a new top ceremony.
pub fn admit(dir: &Path, bottom: u32, leaves: u32) -> Result<(), String> {
    if let Some(count) = recorded(dir, bottom)?
        && count != leaves
    {
        return Err(format!(
            "bottom tree {bottom} must have the {count} keys of its earlier ceremony"
        ));
    }
    if leaves as usize != KEYS && !Operator::counts(dir) {
        return Err("a key that records no counts has only full bottom trees".into());
    }
    Ok(())
}

/// The file of a tree holds its Merkle levels from the leaves to the root, as `wots::levels` gives them. The rows of
/// its chains, the top signature of a bottom tree and the commitments of its keys follow.
pub struct Tree {
    file: File,
    /// The count of the keys of the tree. The record of the DKG gives it, and else the size of the file.
    pub keys: usize,
    /// The size of the top signature, which is zero for the top tree.
    signature: usize,
}

/// The count of the nodes of the levels below `level` in a tree with `keys` keys.
fn nodes_below(keys: usize, level: usize) -> usize {
    (0..level).map(|level| (keys >> level).max(2)).sum()
}

impl Tree {
    pub fn bytes(levels: &[Vec<Digest>], cpk: &[ChainRow], top_signature: &[u8], commitments: &[Digest]) -> Vec<u8> {
        let nodes = levels.iter().flatten().flatten();
        let cpk = cpk.iter().flatten().flatten();
        let commitments = commitments.iter().flatten();
        nodes
            .chain(cpk)
            .chain(top_signature)
            .chain(commitments)
            .copied()
            .collect()
    }

    pub fn open(dir: &Path, bottom: u32) -> Tree {
        Tree::open_file(&tree_file(dir, bottom), recorded(dir, bottom).unwrap(), LAYER_SIG_SIZE)
    }

    pub fn top(dir: &Path) -> Tree {
        Tree::open_file(&mpc(dir, "top"), None, 0)
    }

    fn open_file(path: &Path, recorded: Option<u32>, signature: usize) -> Tree {
        let file = File::open(path).unwrap();
        let size = |keys: usize| (Tree::rows_offset(keys) + (48 * V + 16) * keys + signature) as u64;
        let length = file.metadata().unwrap().len();
        let keys = match recorded {
            Some(count) => count as usize,
            None => {
                let mut counts = (0..=LAYER_HEIGHT).map(|level| 1 << level);
                counts.find(|&keys| size(keys) == length).unwrap_or(KEYS)
            }
        };
        assert_eq!(length, size(keys), "the file {} is not complete", path.display());
        Tree { file, keys, signature }
    }

    /// The offset of the rows in the file of a tree with `keys` keys, after its nodes and its root.
    fn rows_offset(keys: usize) -> usize {
        16 * (nodes_below(keys, LAYER_HEIGHT) + 1)
    }

    fn read(&self, offset: usize, length: usize) -> Vec<u8> {
        let mut bytes = vec![0; length];
        self.file.read_exact_at(&mut bytes, offset as u64).unwrap();
        bytes
    }

    pub fn path(&self, leaf: usize) -> Vec<u8> {
        (0..LAYER_HEIGHT)
            .flat_map(|level| self.read(16 * (nodes_below(self.keys, level) + ((leaf >> level) ^ 1)), 16))
            .collect()
    }

    pub fn cpk(&self, leaf: usize) -> Vec<ChainRow> {
        self.read(Tree::rows_offset(self.keys) + 48 * V * leaf, 48 * V)
            .chunks(48)
            .map(|row| digests(row).try_into().unwrap())
            .collect()
    }

    pub fn top_signature(&self) -> Vec<u8> {
        self.read(Tree::rows_offset(self.keys) + 48 * V * self.keys, self.signature)
    }

    pub fn commitment(&self, leaf: usize) -> Digest {
        let offset = Tree::rows_offset(self.keys) + 48 * V * self.keys + self.signature + 16 * leaf;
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
    use crate::wots::{self, Layer};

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
        let dir = env::temp_dir().join(format!("threshold-lean-xmss-{}", rand::random::<u64>()));
        fs::create_dir(&dir).unwrap();
        TempDir(dir)
    }

    pub fn temp_dirs(count: usize) -> Vec<TempDir> {
        (0..count).map(|_| temp_dir()).collect()
    }

    #[test]
    fn the_top_key_of_a_bottom_tree_signs_only_the_first_locked_root_of_the_tree_also_after_a_restart() {
        let dir = temp_dir();
        assert_eq!(lock(&dir, 1, 4, &[1; 16]), Ok(()));
        assert_eq!(lock(&dir, 2, 4, &[2; 16]), Ok(()));
        // A restart keeps no state in memory, so these calls stand for the calls after a restart.
        assert_eq!(lock(&dir, 1, 4, &[1; 16]), Ok(()));
        let other = Err("lock1 holds another message or an incomplete record".to_string());
        assert_eq!(
            [lock(&dir, 1, 4, &[2; 16]), lock(&dir, 1, 2, &[1; 16])],
            [other.clone(), other]
        );
        assert_eq!(recorded(&dir, 1), Ok(Some(4)));
    }

    #[test]
    fn the_file_of_a_tree_gives_the_path_the_rows_and_the_commitment_of_each_of_its_keys() {
        let dir = temp_dir();
        let rng = &mut StdRng::from_os_rng();
        // Bottom tree 1 has a lock, as after a DKG. Bottom tree 0 has none, as after the dealer. The
        // top tree has no top signature.
        lock(&dir, 1, 4, &[0; 16]).unwrap();
        for (bottom, keys) in [(Some(0), 1), (Some(1), 4), (None, 2)] {
            let mut random = |count: usize| -> Vec<Digest> { (0..count).map(|_| rng.random()).collect() };
            let (leaves, commitments) = (random(keys), random(keys));
            let layer = bottom.map_or(Layer::Top, |_| Layer::Bottom);
            let levels = wots::levels(&[9; 16], layer, bottom.unwrap_or(0), leaves);
            let cpk: Vec<ChainRow> = (0..V * keys).map(|_| rng.random()).collect();
            let size = bottom.map_or(0, |_| LAYER_SIG_SIZE);
            let top_signature: Vec<u8> = (0..size).map(|_| rng.random()).collect();
            let bytes = Tree::bytes(&levels, &cpk, &top_signature, &commitments);
            let tree = match bottom {
                Some(bottom) => {
                    write_tree(&dir, bottom, &bytes);
                    Tree::open(&dir, bottom)
                }
                None => {
                    write_top(&dir, &bytes);
                    Tree::top(&dir)
                }
            };
            assert_eq!((tree.keys, tree.top_signature()), (keys, top_signature));
            for leaf in 0..keys {
                assert_eq!(tree.path(leaf), wots::path(&levels, leaf));
                assert_eq!(tree.cpk(leaf), cpk[V * leaf..V * (leaf + 1)]);
                assert_eq!(tree.commitment(leaf), commitments[leaf]);
            }
        }
        // The lock of a tree gives its count. A file of another size is not complete.
        lock(&dir, 0, 2, &[0; 16]).unwrap();
        assert!(panic::catch_unwind(|| Tree::open(&dir, 0)).is_err());
    }
}

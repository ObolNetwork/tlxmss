//! This module holds the files of an operator.
//!
//! - `prawns` holds the setup of the signing, which is the key share, the public key and the tree. The DKG and the
//!   trusted dealer write the same bytes there for the same secrets and the same count of keys.
//! - The records of the agreement on the messages stay in the directory of the operator.

use std::collections::HashMap;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::os::unix::fs::{DirBuilderExt, FileExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::{LazyLock, Mutex};

use sha2::{Digest as _, Sha256};
use zeroize::Zeroizing;

use crate::prawns::{ChainRow, Group, Key, Operator};
use crate::ranges::{self, Ranges, Spans};
use crate::wots::{Digest, LOG_LIFETIME, N, V};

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
    pub fn write(&self, dir: &Path, group: &Group) {
        write_secret(&prawns(dir, "operator"), &self.bytes(group));
    }

    /// The file of an operator holds `t`, the operator number, `P`, the seeds and the pair keys.
    ///
    /// - At `n = 2t - 1` the header is `[t, id]`, as upstream.
    /// - Else it is `[0x80 | t, id, n]`. No upstream file has a first byte above 16.
    pub fn bytes(&self, group: &Group) -> Zeroizing<Vec<u8>> {
        let header = match group.native() {
            true => vec![group.t as u8, self.id as u8],
            false => vec![0x80 | group.t as u8, self.id as u8, group.n as u8],
        };
        [
            &header[..],
            &self.public_parameter,
            &Zeroizing::new(self.sk.concat()),
            &Zeroizing::new(self.k_ij.concat()),
        ]
        .concat()
        .into()
    }

    pub fn load(dir: &Path) -> (Group, Operator) {
        Operator::from_bytes(&Zeroizing::new(fs::read(prawns(dir, "operator")).unwrap())).unwrap()
    }

    /// The signing group, the operator number and the length of the header of the bytes of [`Operator::bytes`]. The
    /// shape must be one that the DKG supports.
    pub fn header(bytes: &[u8]) -> Result<(Group, usize, usize), String> {
        let incomplete = || "the file of the operator is not complete".to_string();
        let (&first, &id) = (
            bytes.first().ok_or_else(incomplete)?,
            bytes.get(1).ok_or_else(incomplete)?,
        );
        let (t, n, length) = match first & 0x80 {
            0 => (first as usize, (2 * first as usize).saturating_sub(1), 2),
            _ => (
                (first & 0x7f) as usize,
                *bytes.get(2).ok_or_else(incomplete)? as usize,
                3,
            ),
        };
        let group = Group::shape(n, t).map_err(|_| format!("operator {id} of a group with threshold {t} of {n}"))?;
        if id as usize >= n || (length == 3) == group.native() {
            return Err(format!("operator {id} of a group with threshold {t} of {n}"));
        }
        Ok((group, id as usize, length))
    }

    /// The group and the operator from the bytes of [`Operator::bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Result<(Group, Operator), String> {
        let (group, id, header) = Operator::header(bytes)?;
        let held = group.held(id).len();
        let end = Operator::size(&group, id);
        if bytes.len() != end {
            return Err("the file of the operator is not complete".to_string());
        }
        let keys: Zeroizing<Vec<Key>> = bytes[header + N..end]
            .chunks(32)
            .map(|k| k.try_into().unwrap())
            .collect::<Vec<Key>>()
            .into();
        let operator = Operator {
            id,
            public_parameter: bytes[header..header + N].try_into().unwrap(),
            sk: keys[..held].to_vec(),
            k_ij: keys[held..].to_vec(),
        };
        Ok((group, operator))
    }

    /// The length of [`Operator::bytes`] for operator `id` of `group`.
    pub fn size(group: &Group, id: usize) -> usize {
        let header = if group.native() { 2 } else { 3 };
        header + N + 32 * (group.held(id).len() + group.n)
    }
}

/// Writes a new secret file, readable only by its owner.
fn write_secret(file: &Path, bytes: &[u8]) {
    create_folder(file);
    OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(file)
        .and_then(|mut file| file.write_all(bytes))
        .unwrap();
}

/// The file of the PRSS keys of the held MPC terms, when the MPC has its own sharing. It is ceremony state, not part of
/// the key share: a retry of the tree after a failure needs it, and the operator deletes it after the unanimous vote on
/// the tree. No keystore holds it.
fn mpc_keys_file(dir: &Path) -> PathBuf {
    prawns(dir, "mpc_keys")
}

pub fn write_mpc_keys(dir: &Path, keys: &[Key]) {
    write_secret(&mpc_keys_file(dir), &Zeroizing::new(keys.concat()));
}

/// The PRSS keys of the held MPC terms, if the file is there.
pub fn read_mpc_keys(dir: &Path) -> Option<Zeroizing<Vec<Key>>> {
    let bytes = Zeroizing::new(fs::read(mpc_keys_file(dir)).ok()?);
    let keys: Vec<Key> = bytes.chunks(32).map(|key| key.try_into().unwrap()).collect();
    Some(keys.into())
}

/// Erases the PRSS keys of the MPC terms: it overwrites the file with zeros, syncs it, removes it and syncs its folder.
/// A missing file is erased already. A failure is returned, not ignored: the caller decides what to do with a key
/// whose temporary secrets may remain.
pub fn erase_mpc_keys(dir: &Path) -> Result<(), String> {
    let file = mpc_keys_file(dir);
    match fs::symlink_metadata(&file) {
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(()),
        Err(error) => Err(format!("{}: {error}", file.display())),
        Ok(_) => {
            wipe_file(&file)?;
            try_sync_dir(file.parent().unwrap())
        }
    }
}

/// Overwrites the regular file `file` with zeros, syncs it and removes it; a symbolic link is removed, never followed.
///
/// The overwrite reaches the blocks of the file only where the file system writes in place: a copy-on-write file
/// system, a snapshot or the wear levelling of a flash device can keep the old bytes. Keep the files that it erases on
/// storage in RAM (tmpfs) or under encryption whose key goes with the storage.
pub fn wipe_file(file: &Path) -> Result<(), String> {
    let at = |error: std::io::Error| format!("{}: {error}", file.display());
    let metadata = fs::symlink_metadata(file).map_err(at)?;
    if metadata.file_type().is_file() {
        let mut handle = OpenOptions::new().write(true).open(file).map_err(at)?;
        let zeros = vec![0; 1 << 20];
        let mut left = metadata.len();
        while left > 0 {
            let chunk = left.min(zeros.len() as u64) as usize;
            handle.write_all(&zeros[..chunk]).map_err(at)?;
            left -= chunk as u64;
        }
        handle.sync_all().map_err(at)?;
    }
    fs::remove_file(file).map_err(at)
}

/// Syncs the directory `dir`, so that the removal of a name in it is durable.
pub fn try_sync_dir(dir: &Path) -> Result<(), String> {
    File::open(dir)
        .and_then(|dir| dir.sync_all())
        .map_err(|error| format!("{}: {error}", dir.display()))
}

/// Wipes the staging directory of a ceremony: each file of its `prawns` folder is overwritten with zeros, synced and
/// removed ([`wipe_file`]), its folders are removed, and the directory is synced. The directory itself stays, empty. A
/// missing directory is wiped already.
///
/// It refuses a directory that holds anything but the `prawns` folder, before it touches anything: that is not a
/// staging directory of the ceremony. It tries every file, and returns every failure: a file that it could not
/// overwrite or remove may still hold secrets.
pub fn cleanup_staging(dir: &Path) -> Result<(), Cleanup> {
    let failed = |error: std::io::Error| Cleanup::Failed(format!("{}: {error}", dir.display()));
    // The directory itself may be a link to its storage, such as a tmpfs mount; nothing below it is followed.
    let metadata = match fs::metadata(dir) {
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(failed(error)),
        Ok(metadata) => metadata,
    };
    if !metadata.file_type().is_dir() {
        return Err(Cleanup::NotStaging(format!("{} is not a directory", dir.display())));
    }
    let entries: Vec<_> = fs::read_dir(dir)
        .and_then(|entries| entries.map(|entry| entry.map(|entry| entry.file_name())).collect())
        .map_err(failed)?;
    if let Some(other) = entries.iter().find(|name| *name != PRAWNS) {
        return Err(Cleanup::NotStaging(format!(
            "{} holds {}, which no ceremony writes: it is not a staging directory",
            dir.display(),
            other.to_string_lossy()
        )));
    }
    let mut failures = Vec::new();
    if !entries.is_empty() {
        wipe_tree(&dir.join(PRAWNS), &mut failures);
    }
    if let Err(error) = try_sync_dir(dir) {
        failures.push(error);
    }
    match failures.is_empty() {
        true => Ok(()),
        false => Err(Cleanup::Failed(failures.join("; "))),
    }
}

/// Why [`cleanup_staging`] did not wipe a directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cleanup {
    /// The directory is not a staging directory of a ceremony: nothing was touched.
    NotStaging(String),
    /// Some files or folders could not be wiped, so they may still hold secrets.
    Failed(String),
}

/// Wipes the files under `path` and removes its folders, without following symbolic links.
fn wipe_tree(path: &Path, failures: &mut Vec<String>) {
    let at = |error: std::io::Error| format!("{}: {error}", path.display());
    match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.file_type().is_dir() => {
            match fs::read_dir(path) {
                Ok(entries) => {
                    for entry in entries {
                        match entry {
                            Ok(entry) => wipe_tree(&entry.path(), failures),
                            Err(error) => failures.push(at(error)),
                        }
                    }
                }
                Err(error) => failures.push(at(error)),
            }
            if let Err(error) = try_sync_dir(path) {
                failures.push(error);
            }
            if let Err(error) = fs::remove_dir(path) {
                failures.push(at(error));
            }
        }
        Ok(_) => {
            if let Err(error) = wipe_file(path) {
                failures.push(error);
            }
        }
        Err(error) => failures.push(at(error)),
    }
}

pub fn write_pk(dir: &Path, pk: &[u8]) {
    let file = prawns(dir, "pk");
    create_folder(&file);
    fs::write(file, pk).unwrap();
}

/// The VRF seed that `seed_gen` gives, which all operators know.
pub fn write_vrf_seed(dir: &Path, seed: &[u8; 32]) {
    write_secret(&prawns(dir, "vrf_seed"), seed);
}

pub fn read_vrf_seed(dir: &Path) -> Zeroizing<[u8; 32]> {
    try_read_vrf_seed(dir).unwrap()
}

/// The VRF seed, if the key has one: the trusted dealer writes none.
pub fn try_read_vrf_seed(dir: &Path) -> Option<Zeroizing<[u8; 32]>> {
    let bytes = Zeroizing::new(fs::read(prawns(dir, "vrf_seed")).ok()?);
    Some(Zeroizing::new(bytes[..].try_into().ok()?))
}

/// The slot count and the root of the VRF tree over slots `0..slots`.
pub fn write_vrf_root(dir: &Path, slots: u32, root: &lean_vrf::VrfValue) {
    let file = prawns(dir, "vrf_root");
    create_folder(&file);
    fs::write(file, [&slots.to_le_bytes()[..], root].concat()).unwrap();
}

/// The slot count and the root of the VRF tree, if the ceremony made one.
pub fn read_vrf_root(dir: &Path) -> Option<(u32, lean_vrf::VrfValue)> {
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

/// Writes the leaves of the key to the `ranges` file, then its tree.
pub fn write_tree(dir: &Path, ranges: &Ranges, tree: &[u8]) {
    let file = tree_file(dir);
    create_folder(&file);
    fs::write(prawns(dir, "ranges"), ranges.bytes()).unwrap();
    fs::write(file, tree).unwrap();
}

pub fn tree_file(dir: &Path) -> PathBuf {
    prawns(dir, "tree")
}

/// The records that this process made or found durable, with their messages, so that a record of the same message
/// again costs no I/O. Bounded: it forgets all of them when full, and a forgotten record costs one read and one
/// directory sync again.
static DURABLE: LazyLock<Mutex<HashMap<PathBuf, Vec<u8>>>> = LazyLock::new(Mutex::default);

/// The records that [`DURABLE`] keeps at most.
const DURABLE_RECORDS: usize = 1 << 14;

/// Counts of the writes and the directory syncs of [`record`] on this thread, for the tests.
#[cfg(test)]
pub(crate) mod io_counts {
    use std::cell::Cell;

    thread_local! {
        pub static WRITES: Cell<usize> = const { Cell::new(0) };
        pub static DIR_SYNCS: Cell<usize> = const { Cell::new(0) };
    }

    pub fn get() -> (usize, usize) {
        (WRITES.get(), DIR_SYNCS.get())
    }
}

fn remember(path: PathBuf, message: &[u8]) {
    let mut durable = DURABLE.lock().unwrap();
    if durable.len() >= DURABLE_RECORDS {
        durable.clear();
    }
    durable.insert(path, message.to_vec());
}

/// Syncs the directory `dir`, which makes the names that it holds durable.
fn sync_dir(dir: &Path) {
    #[cfg(test)]
    io_counts::DIR_SYNCS.set(io_counts::DIR_SYNCS.get() + 1);
    File::open(dir).unwrap().sync_all().unwrap();
}

/// Writes `message` to the new file `name` and syncs it to disk. If the file exists, it must hold the same message, and
/// then nothing is written.
///
/// - The record appears with its whole message: a task writes and syncs a temporary file and then links it to `name`,
///   which fails if `name` exists. So a concurrent task that finds the record reads the whole message, never an empty
///   file that is still being written.
/// - On Linux, `fsync` of a file does not make its name durable (fsync(2)): a new name, here the hard link, is durable
///   once its directory is synced. So the first record of a name syncs the file data before the link, and then the
///   directory once after the link and the unlink of the temporary file. A crash before that sync loses the name,
///   never its content, and leaves at most a temporary file that nothing reads.
/// - A record of the same message again returns at once if this process made or saw it durable. Else, when the file
///   exists with the message, another task or process may have linked it and not yet synced the directory, so this
///   call syncs the directory, with no write, before it returns.
pub fn record(dir: &Path, name: &str, message: &[u8]) -> Result<(), String> {
    let path = dir.join(name);
    let other = || Err(format!("{name} holds another message or an incomplete record"));
    if let Some(known) = DURABLE.lock().unwrap().get(&path) {
        return if known[..] == *message { Ok(()) } else { other() };
    }
    match fs::read(&path) {
        Ok(bytes) if bytes == message => {}
        Ok(_) => return other(),
        Err(error) if error.kind() == ErrorKind::NotFound => {
            if !link_new(dir, name, &path, message) && fs::read(&path).unwrap() != message {
                return other();
            }
        }
        Err(error) => panic!("{}: {error}", path.display()),
    }
    sync_dir(dir);
    remember(path, message);
    Ok(())
}

/// Writes and syncs a temporary file with `message` and links it to `path`. False if `path` exists.
fn link_new(dir: &Path, name: &str, path: &Path, message: &[u8]) -> bool {
    #[cfg(test)]
    io_counts::WRITES.set(io_counts::WRITES.get() + 1);
    let temporary = dir.join(format!(".{name}.{:016x}", rand::random::<u64>()));
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temporary)
        .unwrap();
    file.write_all(message).unwrap();
    file.sync_all().unwrap();
    let linked = fs::hard_link(&temporary, path);
    fs::remove_file(&temporary).unwrap();
    match linked {
        Ok(()) => true,
        Err(error) if error.kind() == ErrorKind::AlreadyExists => false,
        Err(error) => panic!("{}: {error}", path.display()),
    }
}

/// The file of a tree holds its Merkle levels from the leaves to the root, as [`wots::Levels`] gives them: the nodes of
/// the runs of [`Ranges::spans`], level by level. The rows of its chains and the commitments of its keys follow, in the
/// order of [`Ranges::leaves`].
///
/// The `ranges` file beside it holds the leaves of the key ([`Ranges::bytes`]).
///
/// [`wots::Levels`]: crate::wots::Levels
pub struct Tree {
    file: File,
    pub ranges: Ranges,
    spans: Spans,
    /// The offset of the first node of each level.
    levels: Vec<usize>,
    /// The commitment of each key, read once at the open: a later write to the file cannot change one.
    commitments: Vec<Digest>,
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
        let length = file.metadata().unwrap().len();
        let ranges = match fs::read(prawns(dir, "ranges")) {
            Ok(bytes) => Ranges::parse(&bytes).unwrap_or_else(|error| panic!("{}: {error}", dir.display())),
            Err(error) => panic!("{}: {error}", dir.display()),
        };
        let (spans, levels, size) = Tree::layout(&ranges);
        if size != length {
            panic!("the file {} is not complete", path.display());
        }
        let mut tree = Tree {
            file,
            ranges,
            spans,
            levels,
            commitments: Vec::new(),
        };
        let at = tree.rows_offset() + ROW_SIZE * V * tree.keys();
        tree.commitments = digests(&tree.read(at, N * tree.keys()));
        tree
    }

    /// The size of the tree file of a key of `ranges`, as a ceremony stages it: `3906` bytes for each leaf and 18 for
    /// each stored node of the levels.
    pub fn size(ranges: &Ranges) -> u64 {
        Tree::layout(ranges).2
    }

    /// The runs of the levels, the offset of each level and of the root, and the size of the file of the key `ranges`.
    fn layout(ranges: &Ranges) -> (Spans, Vec<usize>, u64) {
        let spans = ranges.spans();
        let mut levels = Vec::with_capacity(spans.len());
        let mut offset = 0;
        for span in &spans {
            levels.push(offset);
            offset += N * ranges::count(span);
        }
        let size = offset as u64 + (ROW_SIZE as u64 * V as u64 + N as u64) * ranges.count();
        (spans, levels, size)
    }

    /// The offset of the rows, after the nodes and the root.
    fn rows_offset(&self) -> usize {
        self.levels[LOG_LIFETIME] + N
    }

    /// The count of the keys of the tree.
    pub fn keys(&self) -> usize {
        self.ranges.count() as usize
    }

    /// The row of `leaf`, which the key must cover.
    fn row(&self, leaf: u32) -> usize {
        self.ranges
            .offset(leaf)
            .unwrap_or_else(|| panic!("leaf {leaf} has no key"))
    }

    fn read(&self, offset: usize, length: usize) -> Vec<u8> {
        let mut bytes = vec![0; length];
        self.file.read_exact_at(&mut bytes, offset as u64).unwrap();
        bytes
    }

    pub fn root(&self) -> Digest {
        self.read(self.levels[LOG_LIFETIME], N).try_into().unwrap()
    }

    pub fn path(&self, leaf: u32) -> Vec<u8> {
        self.row(leaf);
        (0..LOG_LIFETIME)
            .flat_map(|level| {
                let position = ranges::offset(&self.spans[level], (leaf >> level) ^ 1).unwrap();
                self.read(self.levels[level] + N * position, N)
            })
            .collect()
    }

    pub fn cpk(&self, leaf: u32) -> Vec<ChainRow> {
        self.read(self.rows_offset() + ROW_SIZE * V * self.row(leaf), ROW_SIZE * V)
            .chunks(ROW_SIZE)
            .map(|row| digests(row).try_into().unwrap())
            .collect()
    }

    /// The commitment of `leaf`, from memory.
    pub fn commitment(&self, leaf: u32) -> Digest {
        self.commitments[self.row(leaf)]
    }

    /// The SHA-256 of the commitments of the keys, in the order of the leaves: what a leaf guard binds for a key opened
    /// from the files of the ceremony, which have no checksum of their own.
    pub fn commitments_sha256(&self) -> [u8; 32] {
        let mut hash = Sha256::new();
        hash.update(b"tlxmss-tree-commitments-v0");
        for commitment in &self.commitments {
            hash.update(commitment);
        }
        hash.finalize().into()
    }
}

/// The bytes of the row of one chain, its three values.
pub const ROW_SIZE: usize = 3 * N;

fn digests(bytes: &[u8]) -> Vec<Digest> {
    bytes.chunks(N).map(|d| d.try_into().unwrap()).collect()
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
        let dir = env::temp_dir().join(format!("tlxmss-{}", rand::random::<u64>()));
        fs::create_dir(&dir).unwrap();
        TempDir(dir)
    }

    pub fn temp_dirs(count: usize) -> Vec<TempDir> {
        (0..count).map(|_| temp_dir()).collect()
    }

    /// The erasure of the MPC keys overwrites them before it removes them, returns a failure instead of ignoring it,
    /// and takes a missing file as erased.
    /// Whether the tests run as root, whom a read-only folder does not stop.
    pub fn root() -> bool {
        use std::os::unix::fs::MetadataExt;
        fs::metadata("/proc/self").is_ok_and(|metadata| metadata.uid() == 0)
    }

    #[test]
    fn the_erasure_of_the_mpc_keys_reports_a_failure() {
        use std::os::unix::fs::PermissionsExt;
        if root() {
            return;
        }
        let dir = temp_dir();
        assert_eq!(erase_mpc_keys(&dir), Ok(()));
        write_mpc_keys(&dir, &[[7; 32], [8; 32]]);
        let folder = dir.join(PRAWNS);
        fs::set_permissions(&folder, fs::Permissions::from_mode(0o500)).unwrap();
        let failed = erase_mpc_keys(&dir);
        fs::set_permissions(&folder, fs::Permissions::from_mode(0o700)).unwrap();
        assert!(failed.unwrap_err().contains("Permission denied"));
        // The overwrite ran before the removal failed.
        assert_eq!(fs::read(mpc_keys_file(&dir)).unwrap(), vec![0; 64]);
        assert_eq!(erase_mpc_keys(&dir), Ok(()));
        assert!(read_mpc_keys(&dir).is_none());
    }

    #[test]
    fn a_record_of_the_same_message_again_writes_nothing_and_another_message_is_refused() {
        use std::os::unix::fs::MetadataExt;
        let dir = temp_dir();
        let stamp = |path: &Path| {
            fs::metadata(path)
                .map(|m| (m.ino(), m.mtime(), m.mtime_nsec()))
                .unwrap()
        };
        let before = io_counts::get();
        record(&dir, "acknowledgement3", &[1; 32]).unwrap();
        assert_eq!(io_counts::get(), (before.0 + 1, before.1 + 1));
        let (file, folder) = (stamp(&dir.join("acknowledgement3")), stamp(&dir));
        record(&dir, "acknowledgement3", &[1; 32]).unwrap();
        assert_eq!(io_counts::get(), (before.0 + 1, before.1 + 1));
        assert_eq!((stamp(&dir.join("acknowledgement3")), stamp(&dir)), (file, folder));
        let refused = Err("acknowledgement3 holds another message or an incomplete record".to_string());
        assert_eq!(record(&dir, "acknowledgement3", &[2; 32]), refused);
        // After a restart, which forgets what is durable, the same message costs one directory sync and no write, and
        // another message is still refused.
        DURABLE.lock().unwrap().remove(&dir.join("acknowledgement3"));
        record(&dir, "acknowledgement3", &[1; 32]).unwrap();
        assert_eq!(io_counts::get(), (before.0 + 1, before.1 + 2));
        assert_eq!(stamp(&dir), folder);
        DURABLE.lock().unwrap().remove(&dir.join("acknowledgement3"));
        assert_eq!(record(&dir, "acknowledgement3", &[2; 32]), refused);
        assert_eq!(fs::read(dir.join("acknowledgement3")).unwrap(), [1; 32]);
    }

    #[test]
    fn the_file_of_a_tree_gives_the_root_and_the_path_the_rows_and_the_commitment_of_each_of_its_keys() {
        let dir = temp_dir();
        let rng = &mut StdRng::from_os_rng();
        let cases = [
            vec![(0, 0)],
            vec![(0, 1)],
            vec![(0, 7)],
            vec![(0, 7), ((1 << 24) + 100, (1 << 24) + 107), (1 << 30, (1 << 30) + 7)],
            vec![(3, 5), (u32::MAX, u32::MAX)],
        ];
        for case in cases {
            let ranges = Ranges::new(case).unwrap();
            let keys = ranges.count() as usize;
            let mut random = |count: usize| -> Vec<Digest> { (0..count).map(|_| rng.random()).collect() };
            let (leaves, commitments) = (random(keys), random(keys));
            let levels = wots::Levels::new(&[9; N], &ranges, leaves);
            let cpk: Vec<ChainRow> = (0..V * keys).map(|_| rng.random()).collect();
            write_tree(&dir, &ranges, &Tree::bytes(&levels.nodes, &cpk, &commitments));
            let tree = Tree::open(&dir);
            assert_eq!((&tree.ranges, tree.root()), (&ranges, levels.root()));
            for (k, leaf) in ranges.leaves().enumerate() {
                assert_eq!(tree.path(leaf), levels.path(leaf));
                assert_eq!(tree.cpk(leaf), cpk[V * k..V * (k + 1)]);
                assert_eq!(tree.commitment(leaf), commitments[k]);
            }
            // The levels of a power-of-two prefix are those of the first keys.
            if let Some(count) = ranges.power_of_two_prefix() {
                assert!(levels.nodes == wots::levels(&[9; N], levels.nodes[0][..count as usize].to_vec()));
            }
        }
        // A file of another size is not complete.
        let bytes = fs::read(tree_file(&dir)).unwrap();
        fs::write(tree_file(&dir), &bytes[..bytes.len() - 1]).unwrap();
        assert!(panic::catch_unwind(|| Tree::open(&dir)).is_err());
    }
}

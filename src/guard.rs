//! This module holds the leaf guard of a signer: the durable record that keeps an operator from releasing round-2
//! parts for two messages at one leaf, in constant space per range of leaves of its key.
//!
//! - Each range of the key, a region of the leaf layout (the reserved leaves, the attestation window, a counter class),
//!   has a record of its own: a base, a window of [`WINDOW`] leaves from the base with a bit and the root of each used
//!   leaf, and the last `(leaf, root)` that it accepted.
//! - A leaf below the base is closed. A leaf in the window that is used takes only its own root again: the signature is
//!   deterministic, so an identical re-sign releases nothing new. A leaf above the window moves the base up so that the
//!   leaf is the top of the window, and closes the leaves that fall below it, used or not. The last `(leaf, root)` stays
//!   acceptable after the window moves past it.
//! - So leaves within a region may complete out of order, as long as they stay within [`WINDOW`] leaves of the
//!   highest one signed: in the attestation class that is 64 epochs, in a counter class 64 duties.
//! - A change is durable before [`LeafGuard::acquire`] returns: the record is written whole to a temporary file,
//!   synced, renamed over the record, and the directory is synced. A record that does not parse, whose checksum or
//!   range does not match, refuses to open: it is never taken as a fresh start.
//! - One process holds the guard of a directory: an exclusive lock on `leafguard.lock` refuses a second opener, so two
//!   live copies of a share cannot sign from one directory.
//! - A directory with the `acknowledgement{leaf}` records of the networked signer (`node::serve`) and no guard of a
//!   range imports them once, as used leaves with their roots, in ascending order.

use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use sha2::{Digest as _, Sha256};

use crate::ranges::Ranges;

/// The leaves above the base of a range that may complete out of order.
pub const WINDOW: u32 = 64;

/// The magic of a guard record.
const MAGIC: &[u8; 8] = b"TLXMSSLG";
/// The version of the guard record.
const VERSION: u32 = 1;
/// The size of a guard record: magic, version, first, last, base, used, has-last, last leaf, last root, the roots of
/// the window, and the SHA-256 of all of it.
pub const RECORD_SIZE: usize = 8 + 4 + 4 + 4 + 4 + 8 + 1 + 4 + 32 + 32 * WINDOW as usize + 32;
/// The name of the lock file of a directory.
const LOCK: &str = "leafguard.lock";

/// The guard state of one range of leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    pub first: u32,
    pub last: u32,
    /// The lowest leaf that is not closed: every leaf below it is refused, but the last `(leaf, root)`.
    pub base: u32,
    /// Bit `i` is set when leaf `base + i` is used.
    pub used: u64,
    /// The root of each used leaf of the window.
    roots: Box<[[u8; 32]; WINDOW as usize]>,
    /// The last `(leaf, root)` accepted.
    pub last_signed: Option<(u32, [u8; 32])>,
}

impl Region {
    fn fresh(first: u32, last: u32) -> Region {
        Region {
            first,
            last,
            base: first,
            used: 0,
            roots: Box::new([[0; 32]; WINDOW as usize]),
            last_signed: None,
        }
    }

    /// The root of a used leaf of the window.
    pub fn root(&self, leaf: u32) -> Option<[u8; 32]> {
        let offset = u64::from(leaf).checked_sub(u64::from(self.base))?;
        match offset < u64::from(WINDOW) && self.used >> offset & 1 == 1 {
            true => Some(self.roots[offset as usize]),
            false => None,
        }
    }

    /// The highest leaf used, the high-water mark, if any.
    pub fn mark(&self) -> Option<u32> {
        let window = (self.used != 0).then(|| self.base + (63 - self.used.leading_zeros()));
        window.max(self.last_signed.map(|(leaf, _)| leaf))
    }

    /// The state after accepting `root` at `leaf`, `None` if it is accepted as it is, or why it is refused.
    fn accept(&self, leaf: u32, root: &[u8; 32]) -> Result<Option<Region>, String> {
        if self.last_signed == Some((leaf, *root)) {
            return Ok(None);
        }
        if leaf < self.base {
            return Err(format!(
                "leaf {leaf} is below the window of its range, which starts at {}",
                self.base
            ));
        }
        let mut next = self.clone();
        let mut offset = u64::from(leaf - self.base);
        if offset < u64::from(WINDOW) && self.used >> offset & 1 == 1 {
            return match self.roots[offset as usize] == *root {
                true => Ok(None),
                false => Err(format!("leaf {leaf} holds another root")),
            };
        }
        if offset >= u64::from(WINDOW) {
            next.slide(offset - u64::from(WINDOW) + 1);
            offset = u64::from(WINDOW) - 1;
        }
        next.used |= 1 << offset;
        next.roots[offset as usize] = *root;
        next.last_signed = Some((leaf, *root));
        Ok(Some(next))
    }

    /// Moves the base up by `shift` leaves, closing the leaves that fall below it.
    fn slide(&mut self, shift: u64) {
        self.base += shift as u32;
        if shift >= u64::from(WINDOW) {
            self.used = 0;
            *self.roots = [[0; 32]; WINDOW as usize];
            return;
        }
        self.used >>= shift;
        self.roots.copy_within(shift as usize.., 0);
        for root in &mut self.roots[WINDOW as usize - shift as usize..] {
            *root = [0; 32];
        }
    }

    /// The state with the base raised to `floor`, `None` if it is already there.
    fn raise(&self, floor: u32) -> Option<Region> {
        if floor <= self.base {
            return None;
        }
        let mut next = self.clone();
        next.slide(u64::from(floor - self.base));
        Some(next)
    }

    /// The durable record of the range of `leaf` in `dir`, without taking the guard: `None` if it has none.
    pub fn load(dir: &Path, ranges: &Ranges, leaf: u32) -> Result<Option<Region>, String> {
        let &(first, last) = ranges
            .as_slice()
            .iter()
            .find(|(first, last)| (*first..=*last).contains(&leaf))
            .ok_or_else(|| format!("leaf {leaf} has no key"))?;
        match fs::read(dir.join(record_name(first))) {
            Ok(bytes) => Region::parse(&bytes, first, last).map(Some),
            Err(error) if error.kind() == ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error.to_string()),
        }
    }

    fn bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(RECORD_SIZE);
        bytes.extend_from_slice(MAGIC);
        for word in [VERSION, self.first, self.last, self.base] {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        bytes.extend_from_slice(&self.used.to_le_bytes());
        let (has, leaf, root) = match self.last_signed {
            Some((leaf, root)) => (1, leaf, root),
            None => (0, 0, [0; 32]),
        };
        bytes.push(has);
        bytes.extend_from_slice(&leaf.to_le_bytes());
        bytes.extend_from_slice(&root);
        for root in self.roots.iter() {
            bytes.extend_from_slice(root);
        }
        let sum: [u8; 32] = Sha256::digest(&bytes).into();
        bytes.extend_from_slice(&sum);
        bytes
    }

    fn parse(bytes: &[u8], first: u32, last: u32) -> Result<Region, String> {
        if bytes.len() != RECORD_SIZE {
            return Err(format!("the record has {} bytes, not {RECORD_SIZE}", bytes.len()));
        }
        let (body, sum) = bytes.split_at(RECORD_SIZE - 32);
        if Sha256::digest(body)[..] != *sum {
            return Err("the record checksum does not match".into());
        }
        if &body[..8] != MAGIC {
            return Err("the record is not a leaf guard".into());
        }
        let word = |at: usize| u32::from_le_bytes(body[at..at + 4].try_into().unwrap());
        if word(8) != VERSION {
            return Err(format!("the record version {} is not {VERSION}", word(8)));
        }
        if (word(12), word(16)) != (first, last) {
            return Err(format!(
                "the record is of the range [{}, {}], not [{first}, {last}]",
                word(12),
                word(16)
            ));
        }
        let base = word(20);
        let used = u64::from_le_bytes(body[24..32].try_into().unwrap());
        if base < first || u64::from(base) > u64::from(last) + 1 {
            return Err(format!("the record base {base} is outside its range"));
        }
        let last_signed = match body[32] {
            0 => None,
            1 => Some((word(33), body[37..69].try_into().unwrap())),
            _ => return Err("the record is damaged".into()),
        };
        let mut roots = Box::new([[0; 32]; WINDOW as usize]);
        for (k, root) in roots.iter_mut().enumerate() {
            *root = body[69 + 32 * k..101 + 32 * k].try_into().unwrap();
        }
        Ok(Region {
            first,
            last,
            base,
            used,
            roots,
            last_signed,
        })
    }
}

/// The leaf guard of the ranges of a key in a directory.
#[derive(Debug)]
pub struct LeafGuard {
    dir: PathBuf,
    /// The first and last leaf of each range, with its state.
    regions: Vec<(u32, u32, Mutex<Region>)>,
    /// The lock of the directory, held while the guard lives.
    _lock: File,
}

impl LeafGuard {
    /// The guard of `ranges` in `dir`, which must exist. It refuses a directory that another guard holds, and a record
    /// that does not parse.
    pub fn open(dir: &Path, ranges: &Ranges) -> Result<LeafGuard, String> {
        let display = |error: std::io::Error| format!("{}: {error}", dir.display());
        let lock = OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(dir.join(LOCK))
            .map_err(display)?;
        match lock.try_lock() {
            Ok(()) => {}
            Err(fs::TryLockError::WouldBlock) => {
                return Err(format!("{}: another signer holds the leaf records", dir.display()));
            }
            Err(fs::TryLockError::Error(error)) => return Err(display(error)),
        }
        let mut regions = Vec::with_capacity(ranges.as_slice().len());
        let mut legacy = None;
        for &(first, last) in ranges.as_slice() {
            let path = dir.join(record_name(first));
            let region = match fs::read(&path) {
                Ok(bytes) => {
                    Region::parse(&bytes, first, last).map_err(|error| format!("{}: {error}", path.display()))?
                }
                Err(error) if error.kind() == ErrorKind::NotFound => {
                    let acknowledged = legacy.get_or_insert_with(|| acknowledgements(dir));
                    let mut region = Region::fresh(first, last);
                    let mut imported = false;
                    for (leaf, root) in acknowledged.iter().filter(|(leaf, _)| (first..=last).contains(leaf)) {
                        if let Ok(Some(next)) = region.accept(*leaf, root) {
                            region = next;
                            imported = true;
                        }
                    }
                    if imported {
                        persist(dir, &region);
                    }
                    region
                }
                Err(error) => return Err(format!("{}: {error}", path.display())),
            };
            regions.push((first, last, Mutex::new(region)));
        }
        Ok(LeafGuard {
            dir: dir.to_path_buf(),
            regions,
            _lock: lock,
        })
    }

    fn region(&self, leaf: u32) -> Result<&Mutex<Region>, String> {
        self.regions
            .iter()
            .find(|(first, last, _)| (*first..=*last).contains(&leaf))
            .map(|(_, _, region)| region)
            .ok_or_else(|| format!("leaf {leaf} has no key"))
    }

    /// Accepts `root` at `leaf`, durably before it returns, or refuses it: a leaf below the window of its range, or a
    /// used leaf with another root. An identical re-sign does no I/O.
    pub fn acquire(&self, leaf: u32, root: &[u8; 32]) -> Result<(), String> {
        let mut region = self.region(leaf)?.lock().unwrap();
        if let Some(next) = region.accept(leaf, root)? {
            persist(&self.dir, &next);
            *region = next;
        }
        Ok(())
    }

    /// Raises the base of the range of `floor` to `floor`, durably: the leaves below it are closed, as after a fresh
    /// start from a floor. It never lowers a base.
    pub fn raise_floor(&self, floor: u32) -> Result<(), String> {
        let mut region = self.region(floor)?.lock().unwrap();
        if let Some(next) = region.raise(floor) {
            persist(&self.dir, &next);
            *region = next;
        }
        Ok(())
    }

    /// The state of the range of `leaf`.
    pub fn state(&self, leaf: u32) -> Result<Region, String> {
        Ok(self.region(leaf)?.lock().unwrap().clone())
    }
}

fn record_name(first: u32) -> String {
    format!("leafguard-{first}")
}

/// The `acknowledgement{leaf}` records of the networked signer in `dir`, ascending.
fn acknowledgements(dir: &Path) -> Vec<(u32, [u8; 32])> {
    let Ok(entries) = fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut found: Vec<(u32, [u8; 32])> = entries
        .filter_map(|entry| {
            let entry = entry.ok()?;
            let leaf = entry
                .file_name()
                .to_str()?
                .strip_prefix("acknowledgement")?
                .parse()
                .ok()?;
            let root = fs::read(entry.path()).ok()?.try_into().ok()?;
            Some((leaf, root))
        })
        .collect();
    found.sort();
    found
}

/// Writes the record of `region` whole to a synced temporary file, renames it over the record and syncs the directory.
/// An I/O error panics: the caller's lock is poisoned, so the guard refuses everything after it.
fn persist(dir: &Path, region: &Region) {
    #[cfg(test)]
    crate::node::store::io_counts::WRITES.set(crate::node::store::io_counts::WRITES.get() + 1);
    let name = record_name(region.first);
    let temporary = dir.join(format!(".{name}.{:016x}", rand::random::<u64>()));
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temporary)
        .unwrap_or_else(|error| panic!("{}: {error}", temporary.display()));
    file.write_all(&region.bytes())
        .and_then(|()| file.sync_all())
        .unwrap_or_else(|error| panic!("{}: {error}", temporary.display()));
    fs::rename(&temporary, dir.join(&name)).unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
    #[cfg(test)]
    crate::node::store::io_counts::DIR_SYNCS.set(crate::node::store::io_counts::DIR_SYNCS.get() + 1);
    File::open(dir)
        .and_then(|dir| dir.sync_all())
        .unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
}

#[cfg(test)]
mod tests {
    use crate::guard::*;
    use crate::node::store::io_counts;
    use crate::node::store::tests::temp_dir;

    fn ranges() -> Ranges {
        Ranges::new(vec![(0, 255), (1 << 24, (1 << 24) + 999)]).unwrap()
    }

    const A: u32 = 1 << 24;

    #[test]
    fn leaves_complete_out_of_order_within_the_window() {
        let dir = temp_dir();
        let guard = LeafGuard::open(&dir, &ranges()).unwrap();
        for leaf in [A + 10, A + 3, A + 60, A, A + 63] {
            guard.acquire(leaf, &[leaf as u8; 32]).unwrap();
        }
        let state = guard.state(A).unwrap();
        assert_eq!((state.base, state.mark()), (A, Some(A + 63)));
        assert_eq!(state.root(A + 3), Some([3; 32]));
        assert_eq!(state.root(A + 4), None);
        // A leaf of the window that was skipped is still open.
        guard.acquire(A + 4, &[4; 32]).unwrap();
        // The other range is independent.
        guard.acquire(7, &[7; 32]).unwrap();
        assert_eq!(guard.state(7).unwrap().base, 0);
    }

    #[test]
    fn a_leaf_below_the_window_is_refused() {
        let dir = temp_dir();
        let guard = LeafGuard::open(&dir, &ranges()).unwrap();
        guard.acquire(A + 100, &[1; 32]).unwrap();
        let state = guard.state(A).unwrap();
        assert_eq!(state.base, A + 100 - (WINDOW - 1));
        // Never used, but below the window now.
        assert_eq!(
            guard.acquire(A + 36, &[2; 32]),
            Err(format!(
                "leaf {} is below the window of its range, which starts at {}",
                A + 36,
                A + 37
            ))
        );
        // The bottom of the window is open.
        guard.acquire(A + 37, &[2; 32]).unwrap();
        assert_eq!(
            guard.acquire(A + 2000, &[0; 32]),
            Err(format!("leaf {} has no key", A + 2000))
        );
    }

    #[test]
    fn an_identical_re_sign_is_allowed_and_another_root_is_refused() {
        let dir = temp_dir();
        let guard = LeafGuard::open(&dir, &ranges()).unwrap();
        guard.acquire(A + 5, &[5; 32]).unwrap();
        guard.acquire(A + 2, &[2; 32]).unwrap();
        let before = io_counts::get();
        // Re-signs of the last and of an earlier used leaf of the window: no I/O.
        guard.acquire(A + 2, &[2; 32]).unwrap();
        guard.acquire(A + 5, &[5; 32]).unwrap();
        assert_eq!(io_counts::get(), before);
        assert_eq!(
            guard.acquire(A + 5, &[6; 32]),
            Err(format!("leaf {} holds another root", A + 5))
        );
        assert_eq!(
            guard.acquire(A + 2, &[6; 32]),
            Err(format!("leaf {} holds another root", A + 2))
        );
        // After the window moves past it, the last (leaf, root) is still a re-sign, any other root below is refused.
        guard.acquire(A + 300, &[3; 32]).unwrap();
        guard.acquire(A + 300, &[3; 32]).unwrap();
        assert!(guard.acquire(A + 5, &[5; 32]).is_err());
        assert!(guard.acquire(A + 300, &[4; 32]).is_err());
    }

    #[test]
    fn the_guard_persists_across_a_reopen_and_refuses_a_damaged_record_or_a_second_opener() {
        let dir = temp_dir();
        {
            let guard = LeafGuard::open(&dir, &ranges()).unwrap();
            guard.acquire(A + 70, &[7; 32]).unwrap();
            guard.acquire(A + 40, &[4; 32]).unwrap();
            guard.raise_floor(9).unwrap();
            // A second opener of the directory is refused while the first lives.
            assert!(LeafGuard::open(&dir, &ranges()).unwrap_err().contains("another signer"));
        }
        let guard = LeafGuard::open(&dir, &ranges()).unwrap();
        assert_eq!(
            guard.acquire(A + 40, &[5; 32]),
            Err(format!("leaf {} holds another root", A + 40))
        );
        guard.acquire(A + 40, &[4; 32]).unwrap();
        assert!(guard.acquire(A + 6, &[0; 32]).is_err());
        assert!(guard.acquire(8, &[0; 32]).is_err());
        guard.acquire(9, &[0; 32]).unwrap();
        let state = guard.state(A).unwrap();
        assert_eq!((state.base, state.last_signed), (A + 7, Some((A + 40, [4; 32]))));
        drop(guard);
        // A damaged record never opens as a fresh start.
        let path = dir.join(format!("leafguard-{A}"));
        let mut bytes = std::fs::read(&path).unwrap();
        bytes[30] ^= 1;
        std::fs::write(&path, &bytes).unwrap();
        assert!(LeafGuard::open(&dir, &ranges()).unwrap_err().contains("checksum"));
        std::fs::write(&path, &bytes[..100]).unwrap();
        assert!(LeafGuard::open(&dir, &ranges()).is_err());
    }

    #[test]
    fn acknowledgements_of_the_networked_signer_are_imported() {
        let dir = temp_dir();
        std::fs::write(dir.join("acknowledgement3"), [3; 32]).unwrap();
        std::fs::write(dir.join(format!("acknowledgement{}", A + 1)), [1; 32]).unwrap();
        let guard = LeafGuard::open(&dir, &ranges()).unwrap();
        assert!(guard.acquire(3, &[4; 32]).is_err());
        guard.acquire(3, &[3; 32]).unwrap();
        assert!(guard.acquire(A + 1, &[0; 32]).is_err());
        guard.acquire(A + 2, &[2; 32]).unwrap();
    }
}

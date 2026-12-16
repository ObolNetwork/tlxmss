//! This module holds the leaf guard of a signer: the durable record that keeps an operator from releasing round-2
//! parts for two messages at one leaf, in constant space per partition of the leaves of its key.
//!
//! - The leaves of a key are partitioned by the logical regions of the layouts ([`crate::layout::partitions`]): the
//!   one-offs, the attestation region and each counter class. A partition never spans two regions, whatever the
//!   canonical ranges of the key merge: two adjacent full classes are one SSZ range and two partitions.
//! - Each partition has a record of its own: a state, a floor, a base, a window of [`WINDOW`] leaves from the base with
//!   a bit and the root of each used leaf, and the last `(leaf, root)` that it accepted.
//! - A partition is enabled, pending (it awaits its recovery fence) or exhausted (its floor is its exclusive end). A
//!   pending or exhausted partition refuses both rounds; the others are unaffected.
//! - The floor is the recovery cursor that the caller installed ([`LeafGuard::raise_floor`]), from the first leaf of
//!   the partition to its exclusive end, and only grows. It is kept apart from the window: the window moves with the
//!   leaves signed, the floor only with a fence.
//! - A leaf below the base is closed. A leaf in the window that is used takes only its own root again: the signature is
//!   deterministic, so an identical re-sign releases nothing new. A leaf above the window moves the base up so that the
//!   leaf is the top of the window, and closes the leaves that fall below it, used or not. The last `(leaf, root)` stays
//!   acceptable after the window moves past it.
//! - So leaves within a region may complete out of order, as long as they stay within [`WINDOW`] leaves of the
//!   highest one signed: in the attestation class that is 64 epochs, in a counter class 64 duties.
//! - A change is durable before [`LeafGuard::acquire`] returns: the record is written whole to a temporary file,
//!   synced, renamed over the record, and the directory is synced. A record that does not parse, whose checksum does
//!   not match, or whose header names another key, public data, search, operator or partition, refuses to open in
//!   every [`Mode`]: it is never taken as a fresh start.
//! - The header of a record binds it to one share and one view of its public data: the group public key, the digest of
//!   the signer inputs (the cache's `hash_tree_root`, SHA-256 and size, the leaves and the layout), the version of the randomizer search
//!   ([`crate::wots::GRIND_VERSION`]), the operator index and the partition. A record of another validator, of another
//!   operator of the same validator, or kept under another cache or search refuses to open: a codeword is a function
//!   of the commitment and of the search, so a record that holds a root is only sound under the ones it was made with.
//! - The guard owns the single-writer rule: it takes an exclusive lock on `leafguard.lock` in the directory before it
//!   reads or writes a record, and holds it for its lifetime, so a second guard of the directory, in this or another
//!   process, refuses to open. The lock is advisory (`flock`): it binds every opener through this module.
//! - Missing state never enables signing by itself. The caller names how it opens the records ([`Mode`]):
//!   [`Mode::Provision`] the first time after the ceremony, [`Mode::Resume`] on every restart, [`Mode::Recover`] when
//!   the records are lost or may be stale. A recovered partition is pending, durably, until the caller installs its
//!   fence with [`LeafGuard::raise_floor`]; a resume keeps it pending and opens the others.
//! - Under [`Mode::Recover`], a directory with the `acknowledgement{leaf}` records of the networked signer
//!   (`node::serve`) and no guard of a partition imports them, as used leaves with their roots, in ascending order.
//! - Records leave and enter as EIP-8559 files ([`crate::interchange`]): [`LeafGuard::used_ranges`] for an export,
//!   [`LeafGuard::import_used`] for an import, a union that leaves every partition pending (recovery level 1): a
//!   duty partition with its floor past the imported leaves, the one-off partition with exactly the imported leaves
//!   marked used ([`IMPORTED_ROOT`]). The file has no roots, so an imported leaf is closed, never re-signed.

use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use sha2::{Digest as _, Sha256};

use crate::layout;
use crate::node::serve;
use crate::ranges::Ranges;
use crate::wots::{MESSAGE_LEN, Message, PUB_KEY_SIZE, PublicKey};

/// The leaves above the base of a range that may complete out of order.
pub const WINDOW: u32 = 64;

/// The magic of a guard record.
const MAGIC: &[u8; 8] = b"TLXMSSLG";
/// The version of the guard record, v0 like the other formats of this crate.
const VERSION: u32 = 0;
/// The offset of the public data digest, after the magic, the version and the public key.
const PUBLIC_DATA_AT: usize = 8 + 4 + PUB_KEY_SIZE;
/// The offset of the version of the search, after the digest of the public data.
const GRIND_AT: usize = PUBLIC_DATA_AT + 32;
/// The offset of the operator word, after the version of the search.
const OPERATOR_AT: usize = GRIND_AT + 4;
/// The offset of the state byte, after the operator, first and last words.
const STATE_AT: usize = OPERATOR_AT + 12;
/// The offset of the has-last byte, after the state byte, the floor, the base and the used bits.
const HAS_LAST_AT: usize = STATE_AT + 1 + 4 + 4 + 8;
/// The offset of the roots of the window, after the has-last byte, the last leaf and the last root.
const ROOTS_AT: usize = HAS_LAST_AT + 1 + 4 + MESSAGE_LEN;
/// The size of a guard record: magic, version, public key, public data digest, search version, operator, first, last,
/// state, floor, base, used, has-last, last leaf, last root, the roots of the window, and the SHA-256 of all of it.
pub const RECORD_SIZE: usize = ROOTS_AT + MESSAGE_LEN * WINDOW as usize + 32;
const _: () = assert!(RECORD_SIZE == 2754);
/// The root that an EIP-8559 import records at a used leaf of the one-off region, whose root the file does not carry.
/// No signing takes it ([`Region::accept`] refuses it as a root), so the leaf takes no root again, and round 1 is
/// refused there too. Its last 8 bytes are not zero, unlike an Ethereum signing root padded to 40 bytes.
pub const IMPORTED_ROOT: Message = *b"tlxmss: EIP-8559 imported leaf, no root!";
/// The partitions below it are of the one-off region, whose leaves are fixed per kind: an import marks their leaves one
/// by one instead of raising the floor.
const ONE_OFF_REGION_END: u32 = layout::ATTESTATION_BASE;
/// The name of the lock file of a directory.
const LOCK: &str = "leafguard.lock";
/// The prefix of the name of a record.
const RECORD: &str = "leafguard-";

/// How a signer opens its leaf records. There is no default: the caller states which case it is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// The first open after the ceremony: it makes the directory if necessary and a fresh record for every partition,
    /// and refuses a directory with any record (of a guard or of the networked signer).
    Provision,
    /// Every later open: a record must exist for every partition, bound to this share. A missing, damaged or foreign
    /// record refuses to open. A pending partition stays pending and refuses both rounds until its fence; the other
    /// partitions sign. It never makes the directory.
    Resume,
    /// The records are lost, or may be stale, as after a restore from a backup. It keeps the records of this share that
    /// exist, makes the missing ones, and marks every partition that is not exhausted pending, durably, before it
    /// returns: a pending partition refuses both rounds until [`LeafGuard::raise_floor`] installs its fence. A damaged
    /// or foreign record still refuses to open: move it aside first.
    Recover,
}

/// The share and the public data that a record belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Identity {
    /// The group public key.
    pub public_key: PublicKey,
    /// The operator index.
    pub operator: u32,
    /// The digest of the signer inputs ([`crate::signer`]'s `signer_inputs`): the commitment scheme and the cache's
    /// `hash_tree_root`, its SHA-256 and size, the leaves, the layout and the search version, so every reopen uses the
    /// same commitments and the same search. A signer that reads the cache and one that takes proofs agree on it.
    pub public_data: [u8; 32],
    /// The version of the randomizer search, [`crate::wots::GRIND_VERSION`].
    pub grind: u32,
}

/// The state of a partition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// It signs.
    Enabled,
    /// It awaits its recovery fence and refuses both rounds.
    Pending,
    /// Its floor is its exclusive end: every leaf is closed.
    Exhausted,
}

/// The guard state of one partition of leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    pub first: u32,
    pub last: u32,
    pub state: State,
    /// The recovery cursor installed: every leaf below it is closed. From `first` to `last + 1`, which is exhausted.
    pub floor: u64,
    /// The lowest leaf that is not closed: every leaf below it is refused, but the last `(leaf, root)`. At least the
    /// floor.
    pub base: u64,
    /// Bit `i` is set when leaf `base + i` is used.
    pub used: u64,
    /// The root of each used leaf of the window.
    roots: Box<[Message; WINDOW as usize]>,
    /// The last `(leaf, root)` accepted.
    pub last_signed: Option<(u32, Message)>,
}

impl Region {
    fn fresh(first: u32, last: u32) -> Region {
        Region {
            first,
            last,
            state: State::Enabled,
            floor: first.into(),
            base: first.into(),
            used: 0,
            roots: Box::new([[0; MESSAGE_LEN]; WINDOW as usize]),
            last_signed: None,
        }
    }

    /// Whether the partition awaits its recovery fence.
    pub fn pending(&self) -> bool {
        self.state == State::Pending
    }

    /// The exclusive end of the partition.
    fn end(&self) -> u64 {
        u64::from(self.last) + 1
    }

    /// The root of a used leaf of the window.
    pub fn root(&self, leaf: u32) -> Option<Message> {
        let offset = u64::from(leaf).checked_sub(self.base)?;
        match offset < u64::from(WINDOW) && self.used >> offset & 1 == 1 {
            true => Some(self.roots[offset as usize]),
            false => None,
        }
    }

    /// The highest leaf used, the high-water mark, if any.
    pub fn mark(&self) -> Option<u32> {
        let window = (self.used != 0).then(|| (self.base + u64::from(63 - self.used.leading_zeros())) as u32);
        window.max(self.last_signed.map(|(leaf, _)| leaf))
    }

    fn check_enabled(&self) -> Result<(), String> {
        match self.state {
            State::Enabled => Ok(()),
            State::Pending => Err(format!(
                "the range [{}, {}] awaits its recovery fence: raise its floor first",
                self.first, self.last
            )),
            State::Exhausted => Err(format!(
                "the range [{}, {}] is exhausted: its floor is its end",
                self.first, self.last
            )),
        }
    }

    /// Fails unless the partition is enabled and `leaf` is not closed: the check of round 1, which knows no root.
    fn open(&self, leaf: u32) -> Result<(), String> {
        self.check_enabled()?;
        if self.root(leaf) == Some(IMPORTED_ROOT) {
            return Err(format!("leaf {leaf} was imported as used (EIP-8559), with no root"));
        }
        if u64::from(leaf) < self.base && self.last_signed.map(|(last, _)| last) != Some(leaf) {
            return Err(format!(
                "leaf {leaf} is below the window of its range, which starts at {}",
                self.base
            ));
        }
        Ok(())
    }

    /// The state after accepting `root` at `leaf`, `None` if it is accepted as it is, or why it is refused.
    fn accept(&self, leaf: u32, root: &Message) -> Result<Option<Region>, String> {
        self.check_enabled()?;
        if *root == IMPORTED_ROOT {
            return Err("the root is reserved for leaves imported without a root".into());
        }
        if self.last_signed == Some((leaf, *root)) {
            return Ok(None);
        }
        if u64::from(leaf) < self.base {
            return Err(format!(
                "leaf {leaf} is below the window of its range, which starts at {}",
                self.base
            ));
        }
        let mut next = self.clone();
        let mut offset = u64::from(leaf) - self.base;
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
        self.base += shift;
        if shift >= u64::from(WINDOW) {
            self.used = 0;
            *self.roots = [[0; MESSAGE_LEN]; WINDOW as usize];
            return;
        }
        self.used >>= shift;
        self.roots.copy_within(shift as usize.., 0);
        for root in &mut self.roots[WINDOW as usize - shift as usize..] {
            *root = [0; MESSAGE_LEN];
        }
    }

    /// The state with the floor raised to `cursor` and the fence installed, `None` if it is already so, or why the
    /// cursor is refused. `cursor` runs from the first leaf of the partition to its exclusive end; at the end the
    /// partition is exhausted. A last `(leaf, root)` below the cursor is forgotten: the floor closes every leaf below
    /// it, a re-sign too.
    fn raise(&self, cursor: u64) -> Result<Option<Region>, String> {
        if cursor < u64::from(self.first) || cursor > self.end() {
            return Err(format!(
                "the cursor {cursor} is outside the range [{}, {}] and its end {}",
                self.first,
                self.last,
                self.end()
            ));
        }
        if self.state == State::Exhausted {
            return Ok(None);
        }
        let below = self.last_signed.is_some_and(|(leaf, _)| u64::from(leaf) < cursor);
        if cursor <= self.floor && cursor <= self.base && self.state == State::Enabled && !below {
            return Ok(None);
        }
        let mut next = self.clone();
        next.state = State::Enabled;
        next.floor = self.floor.max(cursor);
        if below {
            next.last_signed = None;
        }
        if cursor > self.base {
            next.slide(cursor - self.base);
        }
        if next.floor == self.end() {
            next.state = State::Exhausted;
        }
        Ok(Some(next))
    }

    /// The leaves that an EIP-8559 export holds as used, as ranges: the whole partition when it is pending (its record
    /// may be stale) or exhausted; else every leaf below the base, each used leaf of the window and the last signed
    /// leaf. The roots are not carried.
    fn used_ranges(&self) -> Vec<(u32, u32)> {
        if self.state != State::Enabled {
            return vec![(self.first, self.last)];
        }
        let mut used = Vec::new();
        if self.base > u64::from(self.first) {
            used.push((self.first, (self.base - 1) as u32));
        }
        for offset in (0..u64::from(WINDOW)).filter(|offset| self.used >> offset & 1 == 1) {
            let leaf = (self.base + offset) as u32;
            used.push((leaf, leaf));
        }
        if let Some((leaf, _)) = self.last_signed {
            used.push((leaf, leaf));
        }
        used
    }

    /// The state after an EIP-8559 import of `used` (inclusive ranges, any order, of any leaves), `None` if it is
    /// already so: pending unless exhausted, at recovery level 1. It never lowers the floor, never reopens a leaf and
    /// never enables the partition: the recovery fence ([`Region::raise`]) does that.
    ///
    /// - A duty partition gets its floor raised past the highest imported leaf in it. The import carries no roots, so
    ///   every leaf below that floor is closed, a re-sign too, and the gaps between imported leaves with them.
    /// - A one-off partition, whose leaves are fixed per kind, gets exactly the imported leaves marked used, each with
    ///   [`IMPORTED_ROOT`], so an unsigned fixed leaf between them (the preregistration between the proof of
    ///   possession and the exit) stays open. A used leaf keeps its own root. Only an imported leaf above the window
    ///   falls back to the floor.
    fn import(&self, used: &[(u32, u32)]) -> Option<Region> {
        if self.state == State::Exhausted {
            return None;
        }
        let clipped: Vec<(u32, u32)> = used
            .iter()
            .filter(|&&(first, last)| first <= self.last && last >= self.first)
            .map(|&(first, last)| (first.max(self.first), last.min(self.last)))
            .collect();
        let top = clipped.iter().map(|&(_, last)| last).max();
        let mut next = self.clone();
        next.state = State::Pending;
        let window_end = self.base + u64::from(WINDOW);
        if self.last < ONE_OFF_REGION_END && top.is_none_or(|top| u64::from(top) < window_end) {
            for &(first, last) in &clipped {
                for leaf in u64::from(first).max(self.base)..=u64::from(last) {
                    let offset = leaf - self.base;
                    if next.used >> offset & 1 == 0 {
                        next.used |= 1 << offset;
                        next.roots[offset as usize] = IMPORTED_ROOT;
                    }
                }
            }
        } else if let Some(top) = top {
            let cursor = u64::from(top) + 1;
            next.floor = self.floor.max(cursor);
            if next.last_signed.is_some_and(|(leaf, _)| u64::from(leaf) < cursor) {
                next.last_signed = None;
            }
            if cursor > self.base {
                next.slide(cursor - self.base);
            }
            if next.floor == self.end() {
                next.state = State::Exhausted;
            }
        }
        (next != *self).then_some(next)
    }

    /// The durable record of the partition of `leaf` of `ranges` in `dir`, of the share `identity`, without taking the
    /// guard: `None` if it has none.
    pub fn load(dir: &Path, ranges: &Ranges, identity: &Identity, leaf: u32) -> Result<Option<Region>, String> {
        let (first, last) = layout::partitions(ranges)
            .into_iter()
            .find(|(first, last)| (*first..=*last).contains(&leaf))
            .ok_or_else(|| format!("leaf {leaf} has no key"))?;
        match fs::read(dir.join(record_name(first))) {
            Ok(bytes) => Region::parse(&bytes, identity, first, last).map(Some),
            Err(error) if error.kind() == ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error.to_string()),
        }
    }

    fn bytes(&self, identity: &Identity) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(RECORD_SIZE);
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&VERSION.to_le_bytes());
        bytes.extend_from_slice(&identity.public_key);
        bytes.extend_from_slice(&identity.public_data);
        bytes.extend_from_slice(&identity.grind.to_le_bytes());
        for word in [identity.operator, self.first, self.last] {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        bytes.push(match self.state {
            State::Enabled => 0,
            State::Pending => 1,
            State::Exhausted => 2,
        });
        // The floor and the base are at most the exclusive end, below 2^32 (a partition never holds leaf 2^32 - 1).
        bytes.extend_from_slice(&(self.floor as u32).to_le_bytes());
        bytes.extend_from_slice(&(self.base as u32).to_le_bytes());
        bytes.extend_from_slice(&self.used.to_le_bytes());
        let (has, leaf, root) = match self.last_signed {
            Some((leaf, root)) => (1, leaf, root),
            None => (0, 0, [0; MESSAGE_LEN]),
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

    fn parse(bytes: &[u8], identity: &Identity, first: u32, last: u32) -> Result<Region, String> {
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
        if body[12..PUBLIC_DATA_AT] != identity.public_key {
            return Err("the record is of another public key".into());
        }
        if body[PUBLIC_DATA_AT..GRIND_AT] != identity.public_data {
            return Err("the record is of another cache or other signer inputs: reopen with the pinned cache and keystore of the key".into());
        }
        if word(GRIND_AT) != identity.grind {
            return Err(format!(
                "the record is of the randomizer search version {}, not {}",
                word(GRIND_AT),
                identity.grind
            ));
        }
        if word(OPERATOR_AT) != identity.operator {
            return Err(format!(
                "the record is of operator {}, not {}",
                word(OPERATOR_AT),
                identity.operator
            ));
        }
        if (word(OPERATOR_AT + 4), word(OPERATOR_AT + 8)) != (first, last) {
            return Err(format!(
                "the record is of the range [{}, {}], not [{first}, {last}]",
                word(OPERATOR_AT + 4),
                word(OPERATOR_AT + 8)
            ));
        }
        let damaged = || "the record is damaged".to_string();
        let state = match body[STATE_AT] {
            0 => State::Enabled,
            1 => State::Pending,
            2 => State::Exhausted,
            _ => return Err(damaged()),
        };
        let (floor, base) = (u64::from(word(STATE_AT + 1)), u64::from(word(STATE_AT + 5)));
        let used = u64::from_le_bytes(body[STATE_AT + 9..HAS_LAST_AT].try_into().unwrap());
        let end = u64::from(last) + 1;
        if floor < u64::from(first) || floor > end || base < floor || base > end {
            return Err(format!("the record floor {floor} or base {base} is outside its range"));
        }
        if (state == State::Exhausted) != (floor == end) {
            return Err(damaged());
        }
        let last_signed = match body[HAS_LAST_AT] {
            0 => None,
            1 => Some((
                word(HAS_LAST_AT + 1),
                body[HAS_LAST_AT + 5..ROOTS_AT].try_into().unwrap(),
            )),
            _ => return Err(damaged()),
        };
        let mut roots = Box::new([[0; MESSAGE_LEN]; WINDOW as usize]);
        for (k, root) in roots.iter_mut().enumerate() {
            *root = body[ROOTS_AT + MESSAGE_LEN * k..ROOTS_AT + MESSAGE_LEN * (k + 1)]
                .try_into()
                .unwrap();
        }
        Ok(Region {
            first,
            last,
            state,
            floor,
            base,
            used,
            roots,
            last_signed,
        })
    }
}

/// The leaf guard of the partitions of a key in a directory.
#[derive(Debug)]
pub struct LeafGuard {
    dir: PathBuf,
    identity: Identity,
    /// The first and last leaf of each partition, with its state.
    regions: Vec<(u32, u32, Mutex<Region>)>,
    /// The lock of the directory, held while the guard lives.
    _lock: File,
}

impl LeafGuard {
    /// The guard of the partitions of `ranges` ([`layout::partitions`]) of the share `identity` in `dir`, opened as
    /// `mode` says. It refuses a directory that another guard holds, and a record that does not parse or is of another
    /// share, public data, search or partition.
    pub fn open(dir: &Path, ranges: &Ranges, identity: &Identity, mode: Mode) -> Result<LeafGuard, String> {
        let display = |error: std::io::Error| format!("{}: {error}", dir.display());
        let partitions = layout::partitions(ranges);
        if partitions.iter().any(|&(_, last)| last == u32::MAX) {
            return Err("a guard cannot hold the leaf 2^32 - 1".into());
        }
        match mode {
            Mode::Provision | Mode::Recover => serve::create_records(dir).map_err(display)?,
            Mode::Resume => {
                if !dir.is_dir() {
                    return Err(format!(
                        "{}: the leaf records are missing; a resume needs them (recover if they are lost)",
                        dir.display()
                    ));
                }
            }
        }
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
        // Under the lock: a record of a partition that the key does not have is of another key.
        let (records, acknowledged) = scan(dir).map_err(display)?;
        if let Some(first) = records
            .iter()
            .find(|first| !partitions.iter().any(|(f, _)| f == *first))
        {
            return Err(format!(
                "{}: the record {RECORD}{first} is of a range that this key does not have",
                dir.display()
            ));
        }
        if mode == Mode::Provision && (!records.is_empty() || !acknowledged.is_empty()) {
            return Err(format!(
                "{}: the directory holds leaf records already; provision needs an empty one (resume or recover)",
                dir.display()
            ));
        }
        let mut regions = Vec::with_capacity(partitions.len());
        for &(first, last) in &partitions {
            let path = dir.join(record_name(first));
            let existing = match fs::read(&path) {
                Ok(bytes) => Some(
                    Region::parse(&bytes, identity, first, last)
                        .map_err(|error| format!("{}: {error}", path.display()))?,
                ),
                Err(error) if error.kind() == ErrorKind::NotFound => None,
                Err(error) => return Err(format!("{}: {error}", path.display())),
            };
            let region = match (mode, existing) {
                (Mode::Provision, _) => {
                    let region = Region::fresh(first, last);
                    persist(dir, identity, &region)?;
                    region
                }
                (Mode::Resume, None) => {
                    return Err(format!(
                        "{}: the record of the range [{first}, {last}] is missing; a resume needs it (recover if it is \
                         lost)",
                        path.display()
                    ));
                }
                // A pending partition stays pending, an exhausted one exhausted: each refuses its own leaves.
                (Mode::Resume, Some(region)) => region,
                (Mode::Recover, existing) => {
                    let mut region = existing.unwrap_or_else(|| {
                        let mut region = Region::fresh(first, last);
                        for (leaf, root) in acknowledged.iter().filter(|(leaf, _)| (first..=last).contains(leaf)) {
                            if let Ok(Some(next)) = region.accept(*leaf, root) {
                                region = next;
                            }
                        }
                        region
                    });
                    if region.state != State::Exhausted {
                        region.state = State::Pending;
                    }
                    persist(dir, identity, &region)?;
                    region
                }
            };
            regions.push((first, last, Mutex::new(region)));
        }
        Ok(LeafGuard {
            dir: dir.to_path_buf(),
            identity: *identity,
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

    /// The partitions of the guard, `(first, last)` each, ascending.
    pub fn partitions(&self) -> Vec<(u32, u32)> {
        self.regions.iter().map(|&(first, last, _)| (first, last)).collect()
    }

    /// Fails unless round 1 may run at `leaf`: its partition is enabled and `leaf` is not below its window (or is the
    /// last leaf signed). It does no I/O.
    pub fn check_open(&self, leaf: u32) -> Result<(), String> {
        self.region(leaf)?.lock().unwrap().open(leaf)
    }

    /// Accepts `root` at `leaf`, durably before it returns, or refuses it: a pending or exhausted partition, a leaf
    /// below the window of its partition, or a used leaf with another root. An identical re-sign does no I/O.
    pub fn acquire(&self, leaf: u32, root: &Message) -> Result<(), String> {
        let mut region = self.region(leaf)?.lock().unwrap();
        if let Some(next) = region.accept(leaf, root)? {
            persist_or_panic(&self.dir, &self.identity, &next);
            *region = next;
        }
        Ok(())
    }

    /// Raises the floor of the partition that starts at `first` to `cursor`, durably: the leaves below it are closed,
    /// the last signed leaf too if it is below, as after a fresh start from a cursor. The partition is named by its
    /// first leaf, not found by containment, so `cursor` may be its exclusive end: the partition is then exhausted and
    /// refuses every leaf. It never lowers a floor. On a pending partition it is the recovery fence: the partition
    /// takes both rounds again once it returns (unless exhausted), and the other partitions are unaffected.
    pub fn raise_floor(&self, first: u32, cursor: u64) -> Result<(), String> {
        let region = self
            .regions
            .iter()
            .find(|(f, _, _)| *f == first)
            .map(|(_, _, region)| region)
            .ok_or_else(|| format!("no range of the guard starts at leaf {first}"))?;
        let mut region = region.lock().unwrap();
        if let Some(next) = region.raise(cursor)? {
            persist_or_panic(&self.dir, &self.identity, &next);
            *region = next;
        }
        Ok(())
    }

    /// The state of the partition of `leaf`.
    pub fn state(&self, leaf: u32) -> Result<Region, String> {
        Ok(self.region(leaf)?.lock().unwrap().clone())
    }

    /// The used leaves of every partition, for an EIP-8559 export ([`crate::interchange`]): sorted, disjoint, adjacent
    /// ranges merged. A pending or exhausted partition is used whole. Export only from a stopped signer: a leaf that
    /// it signs after the export is missing from the file.
    pub fn used_ranges(&self) -> Vec<(u32, u32)> {
        let used = self
            .regions
            .iter()
            .flat_map(|(_, _, region)| region.lock().unwrap().used_ranges())
            .collect();
        merge(used)
    }

    /// Imports the used leaves of an EIP-8559 file, a union with the records: every partition that is not exhausted
    /// becomes pending, durably (recovery level 1, as [`Mode::Recover`]); a duty partition gets its floor raised past
    /// the highest imported leaf in it, the one-off partition exactly the imported leaves marked used. Leaves outside the partitions are ignored: the key cannot sign there. Nothing is ever
    /// reopened, and a second import of the same ranges changes nothing. Each partition then waits for its fence
    /// ([`LeafGuard::raise_floor`]), which keeps the imported leaves closed.
    pub fn import_used(&self, used: &[(u32, u32)]) {
        for (_, _, region) in &self.regions {
            let mut region = region.lock().unwrap();
            if let Some(next) = region.import(used) {
                persist_or_panic(&self.dir, &self.identity, &next);
                *region = next;
            }
        }
    }
}

/// `ranges` sorted, with overlapping and adjacent ranges merged.
pub(crate) fn merge(mut ranges: Vec<(u32, u32)>) -> Vec<(u32, u32)> {
    ranges.sort_unstable();
    let mut merged: Vec<(u32, u32)> = Vec::with_capacity(ranges.len());
    for (first, last) in ranges {
        match merged.last_mut() {
            Some(top) if u64::from(first) <= u64::from(top.1) + 1 => top.1 = top.1.max(last),
            _ => merged.push((first, last)),
        }
    }
    merged
}

fn record_name(first: u32) -> String {
    format!("{RECORD}{first}")
}

/// The `(leaf, root)` acknowledgements of the networked signer.
type Acknowledged = Vec<(u32, Message)>;

/// The first leaves of the guard records in `dir`, and the `acknowledgement{leaf}` records of the networked signer,
/// ascending.
fn scan(dir: &Path) -> std::io::Result<(Vec<u32>, Acknowledged)> {
    let (mut records, mut acknowledged) = (Vec::new(), Vec::new());
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        if let Some(first) = name.strip_prefix(RECORD) {
            if let Ok(first) = first.parse() {
                records.push(first);
            }
        } else if let Some(leaf) = name.strip_prefix("acknowledgement").and_then(|leaf| leaf.parse().ok())
            && let Some(root) = fs::read(entry.path()).ok().and_then(|root| root.try_into().ok())
        {
            acknowledged.push((leaf, root));
        }
    }
    acknowledged.sort();
    Ok((records, acknowledged))
}

/// [`persist`] for a change of a live guard: an I/O error panics, so the caller's lock is poisoned and the guard
/// refuses everything after it.
fn persist_or_panic(dir: &Path, identity: &Identity, region: &Region) {
    persist(dir, identity, region).unwrap_or_else(|error| panic!("{error}"));
}

/// Writes the record of `region` whole to a synced temporary file, renames it over the record and syncs the directory.
fn persist(dir: &Path, identity: &Identity, region: &Region) -> Result<(), String> {
    #[cfg(test)]
    crate::node::store::io_counts::WRITES.set(crate::node::store::io_counts::WRITES.get() + 1);
    let name = record_name(region.first);
    let temporary = dir.join(format!(".{name}.{:016x}", rand::random::<u64>()));
    fn at(path: &Path) -> impl Fn(std::io::Error) -> String + '_ {
        move |error| format!("{}: {error}", path.display())
    }
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temporary)
        .map_err(at(&temporary))?;
    file.write_all(&region.bytes(identity))
        .and_then(|()| file.sync_all())
        .map_err(at(&temporary))?;
    fs::rename(&temporary, dir.join(&name)).map_err(at(dir))?;
    #[cfg(test)]
    crate::node::store::io_counts::DIR_SYNCS.set(crate::node::store::io_counts::DIR_SYNCS.get() + 1);
    File::open(dir).and_then(|dir| dir.sync_all()).map_err(at(dir))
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
    const ME: Identity = Identity {
        public_key: [7; PUB_KEY_SIZE],
        operator: 1,
        public_data: [9; 32],
        grind: 0,
    };

    fn open(dir: &Path, mode: Mode) -> Result<LeafGuard, String> {
        LeafGuard::open(dir, &ranges(), &ME, mode)
    }

    /// A provisioned directory, its guard dropped.
    fn provisioned() -> crate::node::store::tests::TempDir {
        let dir = temp_dir();
        drop(open(&dir, Mode::Provision).unwrap());
        dir
    }

    #[test]
    fn leaves_complete_out_of_order_within_the_window() {
        let dir = temp_dir();
        let guard = open(&dir, Mode::Provision).unwrap();
        for leaf in [A + 10, A + 3, A + 60, A, A + 63] {
            guard.acquire(leaf, &[leaf as u8; MESSAGE_LEN]).unwrap();
        }
        let state = guard.state(A).unwrap();
        assert_eq!((state.base as u32, state.mark()), (A, Some(A + 63)));
        assert_eq!(state.root(A + 3), Some([3; MESSAGE_LEN]));
        assert_eq!(state.root(A + 4), None);
        // A leaf of the window that was skipped is still open.
        guard.acquire(A + 4, &[4; MESSAGE_LEN]).unwrap();
        // The other range is independent.
        guard.acquire(7, &[7; MESSAGE_LEN]).unwrap();
        assert_eq!(guard.state(7).unwrap().base as u32, 0);
    }

    #[test]
    fn a_leaf_below_the_window_is_refused_in_both_rounds() {
        let dir = temp_dir();
        let guard = open(&dir, Mode::Provision).unwrap();
        guard.acquire(A + 100, &[1; MESSAGE_LEN]).unwrap();
        let state = guard.state(A).unwrap();
        assert_eq!(state.base as u32, A + 100 - (WINDOW - 1));
        // Never used, but below the window now.
        let below = Err(format!(
            "leaf {} is below the window of its range, which starts at {}",
            A + 36,
            A + 37
        ));
        assert_eq!(guard.acquire(A + 36, &[2; MESSAGE_LEN]), below);
        assert_eq!(guard.check_open(A + 36), below);
        // The bottom of the window is open.
        guard.check_open(A + 37).unwrap();
        guard.acquire(A + 37, &[2; MESSAGE_LEN]).unwrap();
        assert_eq!(
            guard.acquire(A + 2000, &[0; MESSAGE_LEN]),
            Err(format!("leaf {} has no key", A + 2000))
        );
        // The floor closes round 1 too.
        guard.raise_floor(A, (A + 90).into()).unwrap();
        assert!(guard.check_open(A + 89).is_err());
        guard.check_open(A + 100).unwrap();
    }

    #[test]
    fn an_identical_re_sign_is_allowed_and_another_root_is_refused() {
        let dir = temp_dir();
        let guard = open(&dir, Mode::Provision).unwrap();
        guard.acquire(A + 5, &[5; MESSAGE_LEN]).unwrap();
        guard.acquire(A + 2, &[2; MESSAGE_LEN]).unwrap();
        let before = io_counts::get();
        // Re-signs of the last and of an earlier used leaf of the window: no I/O.
        guard.acquire(A + 2, &[2; MESSAGE_LEN]).unwrap();
        guard.acquire(A + 5, &[5; MESSAGE_LEN]).unwrap();
        assert_eq!(io_counts::get(), before);
        assert_eq!(
            guard.acquire(A + 5, &[6; MESSAGE_LEN]),
            Err(format!("leaf {} holds another root", A + 5))
        );
        assert_eq!(
            guard.acquire(A + 2, &[6; MESSAGE_LEN]),
            Err(format!("leaf {} holds another root", A + 2))
        );
        // After the window moves past it, the last (leaf, root) is still a re-sign, any other root below is refused.
        guard.acquire(A + 300, &[3; MESSAGE_LEN]).unwrap();
        guard.acquire(A + 300, &[3; MESSAGE_LEN]).unwrap();
        guard.check_open(A + 300).unwrap();
        assert!(guard.acquire(A + 5, &[5; MESSAGE_LEN]).is_err());
        assert!(guard.acquire(A + 300, &[4; MESSAGE_LEN]).is_err());
    }

    #[test]
    fn the_guard_persists_across_a_resume_and_refuses_a_damaged_record_or_a_second_opener() {
        let dir = temp_dir();
        {
            let guard = open(&dir, Mode::Provision).unwrap();
            guard.acquire(A + 70, &[7; MESSAGE_LEN]).unwrap();
            guard.acquire(A + 40, &[4; MESSAGE_LEN]).unwrap();
            guard.raise_floor(0, 9).unwrap();
            // A second opener of the directory is refused while the first lives, in every mode.
            for mode in [Mode::Provision, Mode::Resume, Mode::Recover] {
                assert!(open(&dir, mode).unwrap_err().contains("another signer"));
            }
        }
        let guard = open(&dir, Mode::Resume).unwrap();
        assert_eq!(
            guard.acquire(A + 40, &[5; MESSAGE_LEN]),
            Err(format!("leaf {} holds another root", A + 40))
        );
        guard.acquire(A + 40, &[4; MESSAGE_LEN]).unwrap();
        assert!(guard.acquire(A + 6, &[0; MESSAGE_LEN]).is_err());
        assert!(guard.acquire(8, &[0; MESSAGE_LEN]).is_err());
        guard.acquire(9, &[0; MESSAGE_LEN]).unwrap();
        let state = guard.state(A).unwrap();
        assert_eq!(
            (state.base as u32, state.last_signed),
            (A + 7, Some((A + 40, [4; MESSAGE_LEN])))
        );
        drop(guard);
        // A damaged record never opens as a fresh start, in any mode.
        let path = dir.join(format!("leafguard-{A}"));
        let mut bytes = std::fs::read(&path).unwrap();
        bytes[60] ^= 1;
        std::fs::write(&path, &bytes).unwrap();
        for mode in [Mode::Resume, Mode::Recover] {
            assert!(open(&dir, mode).unwrap_err().contains("checksum"));
        }
        assert!(open(&dir, Mode::Provision).unwrap_err().contains("holds leaf records"));
    }

    #[test]
    fn an_interrupted_write_is_refused_on_resume() {
        let dir = provisioned();
        let path = dir.join(format!("leafguard-{A}"));
        let bytes = std::fs::read(&path).unwrap();
        // A truncated record, a partial one and an empty one.
        for cut in [RECORD_SIZE - 1, 100, 0] {
            std::fs::write(&path, &bytes[..cut]).unwrap();
            let error = open(&dir, Mode::Resume).unwrap_err();
            assert!(error.contains(&format!("the record has {cut} bytes")), "{error}");
        }
        // The temporary file of an interrupted write is ignored: the record it would have replaced stays.
        std::fs::write(&path, &bytes).unwrap();
        std::fs::write(dir.join(format!(".leafguard-{A}.0123456789abcdef")), &bytes[..10]).unwrap();
        open(&dir, Mode::Resume).unwrap();
    }

    #[test]
    fn a_wiped_directory_or_record_is_refused_on_resume() {
        let dir = provisioned();
        // One record gone.
        std::fs::remove_file(dir.join("leafguard-0")).unwrap();
        let error = open(&dir, Mode::Resume).unwrap_err();
        assert!(error.contains("the record of the range [0, 255] is missing"), "{error}");
        // The whole directory gone: a resume does not make it.
        std::fs::remove_dir_all(&*dir).unwrap();
        let error = open(&dir, Mode::Resume).unwrap_err();
        assert!(error.contains("the leaf records are missing"), "{error}");
        assert!(!dir.exists());
        std::fs::create_dir(&*dir).unwrap();
    }

    #[test]
    fn records_of_another_share_or_range_are_refused() {
        let dir = provisioned();
        let other_key = Identity {
            public_key: [8; PUB_KEY_SIZE],
            ..ME
        };
        let other_operator = Identity { operator: 2, ..ME };
        for (identity, reason) in [
            (other_key, "another public key".to_string()),
            (other_operator, "the record is of operator 1, not 2".to_string()),
        ] {
            for mode in [Mode::Resume, Mode::Recover] {
                let error = LeafGuard::open(&dir, &ranges(), &identity, mode).unwrap_err();
                assert!(error.contains(&reason), "{error}");
            }
        }
        // An equal-range record copied from another operator of the key.
        let foreign = temp_dir();
        drop(LeafGuard::open(&foreign, &ranges(), &other_operator, Mode::Provision).unwrap());
        std::fs::copy(foreign.join("leafguard-0"), dir.join("leafguard-0")).unwrap();
        let error = open(&dir, Mode::Resume).unwrap_err();
        assert!(error.contains("the record is of operator 2, not 1"), "{error}");
        // A record of a range that the key does not have.
        let dir = provisioned();
        std::fs::copy(dir.join("leafguard-0"), dir.join("leafguard-512")).unwrap();
        let error = open(&dir, Mode::Resume).unwrap_err();
        assert!(
            error.contains("leafguard-512 is of a range that this key does not have"),
            "{error}"
        );
        // A record of another range under the name of this one.
        let dir = provisioned();
        std::fs::copy(dir.join(format!("leafguard-{A}")), dir.join("leafguard-0")).unwrap();
        let error = open(&dir, Mode::Resume).unwrap_err();
        assert!(
            error.contains(&format!("the record is of the range [{A}, {}], not [0, 255]", A + 999)),
            "{error}"
        );
    }

    #[test]
    fn a_recovered_range_refuses_both_rounds_until_its_fence_then_signs_from_the_floor() {
        let dir = temp_dir();
        let guard = open(&dir, Mode::Recover).unwrap();
        for leaf in [5, A + 5] {
            assert!(
                guard
                    .check_open(leaf)
                    .unwrap_err()
                    .contains("awaits its recovery fence")
            );
            assert!(
                guard
                    .acquire(leaf, &[1; MESSAGE_LEN])
                    .unwrap_err()
                    .contains("awaits its recovery fence")
            );
        }
        // The fence of the attestation range does not enable the reserved range.
        guard.raise_floor(A, (A + 10).into()).unwrap();
        assert!(guard.check_open(A + 9).unwrap_err().contains("below the window"));
        assert!(
            guard
                .acquire(A + 9, &[1; MESSAGE_LEN])
                .unwrap_err()
                .contains("below the window")
        );
        guard.check_open(A + 10).unwrap();
        guard.acquire(A + 10, &[1; MESSAGE_LEN]).unwrap();
        guard.acquire(A + 12, &[1; MESSAGE_LEN]).unwrap();
        assert!(guard.check_open(5).is_err());
        guard.raise_floor(0, 3).unwrap();
        guard.acquire(5, &[1; MESSAGE_LEN]).unwrap();
        drop(guard);
        // The fenced records resume.
        let guard = open(&dir, Mode::Resume).unwrap();
        assert!(guard.acquire(A + 10, &[2; MESSAGE_LEN]).is_err());
        guard.acquire(A + 11, &[2; MESSAGE_LEN]).unwrap();
    }

    #[test]
    fn a_recovery_that_stops_before_its_fence_leaves_that_partition_pending_and_resume_opens_the_others() {
        let dir = provisioned();
        {
            let guard = open(&dir, Mode::Recover).unwrap();
            guard.raise_floor(A, (A + 1).into()).unwrap();
            // The process stops before the fence of the reserved range.
        }
        // A resume opens the signer: the fenced partition signs, the pending one refuses both rounds.
        let guard = open(&dir, Mode::Resume).unwrap();
        guard.acquire(A + 1, &[1; MESSAGE_LEN]).unwrap();
        assert!(
            guard
                .check_open(3)
                .unwrap_err()
                .contains("the range [0, 255] awaits its recovery fence")
        );
        assert!(
            guard
                .acquire(3, &[1; MESSAGE_LEN])
                .unwrap_err()
                .contains("awaits its recovery fence")
        );
        assert!(guard.state(3).unwrap().pending());
        drop(guard);
        // A wipe after the recovery started is a fresh recovery, not a resume.
        std::fs::remove_dir_all(&*dir).unwrap();
        assert!(open(&dir, Mode::Resume).is_err());
        let guard = open(&dir, Mode::Recover).unwrap();
        assert!(guard.check_open(A + 1).is_err());
    }

    #[test]
    fn a_stale_restore_is_caught_by_the_lock_or_the_pending_flag_and_recovers_behind_its_fence() {
        let dir = provisioned();
        let snapshot = temp_dir();
        let copy = |from: &Path, to: &Path| {
            for entry in std::fs::read_dir(from).unwrap() {
                let entry = entry.unwrap();
                std::fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
            }
        };
        copy(&dir, &snapshot);
        let guard = open(&dir, Mode::Resume).unwrap();
        guard.acquire(A + 20, &[1; MESSAGE_LEN]).unwrap();
        // A restore of the old records over the directory of the live signer: a second signer on them is refused.
        copy(&snapshot, &dir);
        assert!(open(&dir, Mode::Resume).unwrap_err().contains("another signer"));
        drop(guard);
        // A restore of a directory in the middle of a recovery is refused on resume.
        let recovering = temp_dir();
        copy(&dir, &recovering);
        drop(open(&recovering, Mode::Recover).unwrap());
        assert!(
            open(&recovering, Mode::Resume)
                .unwrap()
                .check_open(A + 21)
                .unwrap_err()
                .contains("awaits its recovery fence")
        );
        // A byte-identical old directory cannot be told from a current one on its own: a restore goes through recover,
        // whose fence closes every leaf below the floor, whatever the stale record says.
        let guard = open(&dir, Mode::Recover).unwrap();
        assert_eq!(guard.state(A).unwrap().last_signed, None);
        guard.raise_floor(A, (A + 21).into()).unwrap();
        guard.raise_floor(0, 0).unwrap();
        assert!(guard.acquire(A + 20, &[2; MESSAGE_LEN]).is_err());
        assert!(guard.check_open(A + 20).is_err());
        guard.acquire(A + 21, &[2; MESSAGE_LEN]).unwrap();
    }

    #[test]
    fn a_fence_above_the_last_signed_leaf_of_a_restored_record_closes_it_in_both_rounds() {
        let dir = provisioned();
        let guard = open(&dir, Mode::Resume).unwrap();
        guard.acquire(A + 20, &[1; MESSAGE_LEN]).unwrap();
        drop(guard);
        let snapshot = temp_dir();
        for entry in std::fs::read_dir(&*dir).unwrap() {
            let entry = entry.unwrap();
            std::fs::copy(entry.path(), snapshot.join(entry.file_name())).unwrap();
        }
        let guard = open(&snapshot, Mode::Recover).unwrap();
        assert_eq!(guard.state(A).unwrap().last_signed, Some((A + 20, [1; MESSAGE_LEN])));
        guard.raise_floor(A, (A + 21).into()).unwrap();
        assert_eq!(guard.state(A).unwrap().last_signed, None);
        assert!(guard.check_open(A + 20).unwrap_err().contains("below the window"));
        assert!(
            guard
                .acquire(A + 20, &[1; MESSAGE_LEN])
                .unwrap_err()
                .contains("below the window")
        );
        guard.acquire(A + 21, &[1; MESSAGE_LEN]).unwrap();
        // A floor at or below the last signed leaf keeps it, so its identical re-sign stays allowed.
        guard.raise_floor(A, (A + 21).into()).unwrap();
        guard.acquire(A + 21, &[1; MESSAGE_LEN]).unwrap();
    }

    #[test]
    fn provision_refuses_a_directory_with_records() {
        let dir = provisioned();
        assert!(open(&dir, Mode::Provision).unwrap_err().contains("holds leaf records"));
        let dir = temp_dir();
        std::fs::write(dir.join("acknowledgement3"), [3; MESSAGE_LEN]).unwrap();
        assert!(open(&dir, Mode::Provision).unwrap_err().contains("holds leaf records"));
        // A provision makes the directory, which a resume then needs.
        let dir = temp_dir();
        let nested = dir.join("a/b");
        drop(open(&nested, Mode::Provision).unwrap());
        open(&nested, Mode::Resume).unwrap();
    }

    #[test]
    fn acknowledgements_of_the_networked_signer_are_imported_on_recover() {
        let dir = temp_dir();
        std::fs::write(dir.join("acknowledgement3"), [3; MESSAGE_LEN]).unwrap();
        std::fs::write(dir.join(format!("acknowledgement{}", A + 1)), [1; MESSAGE_LEN]).unwrap();
        let guard = open(&dir, Mode::Recover).unwrap();
        guard.raise_floor(0, 0).unwrap();
        guard.raise_floor(A, (A).into()).unwrap();
        assert!(guard.acquire(3, &[4; MESSAGE_LEN]).is_err());
        guard.acquire(3, &[3; MESSAGE_LEN]).unwrap();
        assert!(guard.acquire(A + 1, &[0; MESSAGE_LEN]).is_err());
        guard.acquire(A + 2, &[2; MESSAGE_LEN]).unwrap();
    }

    /// Three adjacent full classes: one canonical range, three partitions.
    fn merged_classes() -> Ranges {
        use crate::layout::{CLASS_REGION, RARE_BASE};
        Ranges::new(vec![
            (0, 15),
            (A, A + 12_599),
            (RARE_BASE, RARE_BASE + 3 * CLASS_REGION - 1),
        ])
        .unwrap()
    }

    #[test]
    fn adjacent_classes_merged_into_one_range_keep_a_guard_each() {
        use crate::layout::{CLASS_REGION, RARE_BASE};
        let (ranges, dir) = (merged_classes(), temp_dir());
        assert_eq!(ranges.as_slice().len(), 3);
        let (proposer, ptc) = (RARE_BASE, RARE_BASE + 2 * CLASS_REGION);
        let guard = LeafGuard::open(&dir, &ranges, &ME, Mode::Recover).unwrap();
        assert_eq!(guard.partitions().len(), 5);
        // The fence of the proposer class does not enable PTC.
        guard.raise_floor(proposer, (proposer + 1).into()).unwrap();
        assert!(guard.check_open(ptc).unwrap_err().contains("awaits its recovery fence"));
        guard.raise_floor(ptc, ptc.into()).unwrap();
        // A PTC leaf does not move the window of the proposer class.
        guard.acquire(ptc + 500, &[1; MESSAGE_LEN]).unwrap();
        guard.acquire(proposer + 1, &[2; MESSAGE_LEN]).unwrap();
        assert_eq!(guard.state(proposer).unwrap().base as u32, proposer + 1);
        // The preferences class between them is still pending.
        assert!(guard.check_open(proposer + CLASS_REGION).is_err());
        // A floor names its partition: the first leaf of PTC is not a cursor of the preferences class by containment.
        assert!(guard.raise_floor(proposer + 1, ptc.into()).is_err());
    }

    #[test]
    fn a_cursor_at_the_exclusive_end_exhausts_its_partition_and_resume_and_recover_keep_it() {
        let dir = temp_dir();
        let guard = open(&dir, Mode::Recover).unwrap();
        // Past the end is refused; the end itself exhausts the one-offs.
        assert!(guard.raise_floor(0, 257).unwrap_err().contains("outside the range"));
        guard.raise_floor(0, 256).unwrap();
        guard.raise_floor(A, A.into()).unwrap();
        let state = guard.state(3).unwrap();
        assert_eq!((state.state, state.floor, state.base), (State::Exhausted, 256, 256));
        assert!(guard.check_open(255).unwrap_err().contains("exhausted"));
        assert!(guard.acquire(255, &[1; MESSAGE_LEN]).unwrap_err().contains("exhausted"));
        // A lower cursor never reopens it.
        guard.raise_floor(0, 3).unwrap();
        assert_eq!(guard.state(3).unwrap().state, State::Exhausted);
        guard.acquire(A + 1, &[1; MESSAGE_LEN]).unwrap();
        drop(guard);
        for mode in [Mode::Resume, Mode::Recover] {
            let guard = open(&dir, mode).unwrap();
            assert_eq!(guard.state(3).unwrap().state, State::Exhausted);
            assert!(guard.check_open(5).is_err());
        }
        // After the recover the attestation range is pending again, the one-offs stay exhausted.
        let guard = open(&dir, Mode::Resume).unwrap();
        assert!(guard.state(A).unwrap().pending());
    }

    #[test]
    fn records_kept_under_another_cache_or_search_are_refused() {
        let dir = provisioned();
        for (identity, reason) in [
            (
                Identity {
                    public_data: [1; 32],
                    ..ME
                },
                "another cache",
            ),
            (Identity { grind: 1, ..ME }, "randomizer search version 0, not 1"),
        ] {
            for mode in [Mode::Resume, Mode::Recover] {
                let error = LeafGuard::open(&dir, &ranges(), &identity, mode).unwrap_err();
                assert!(error.contains(reason), "{error}");
            }
        }
    }
}

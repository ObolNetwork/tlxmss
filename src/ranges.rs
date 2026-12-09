//! This module holds the leaves that a key covers: a sorted list of disjoint inclusive ranges `[(first, last), ...]`
//! of leaf indices of the tree of height 32. The ceremony builds the one-time keys of exactly these leaves; every
//! subtree without one of them is a public surrogate (`wots::surrogate`).
//!
//! - The public rows of the keys are stored range by range, in the order of [`Ranges::leaves`], so the row of a leaf is
//!   at [`Ranges::offset`]. This is the only place that turns a leaf index into a row number.
//! - The canonical form, which the descriptor of a ceremony and the cache bind: nonempty ranges with `first <= last`,
//!   sorted, disjoint, with adjacent ranges merged, at most [`MAX_RANGES`] of them and at most `wots::MAX_KEYS` leaves
//!   in all. [`Ranges::new`] sorts and merges adjacent ranges, and refuses overlaps.
//! - A key of the first `2^k` leaves is the range `[(0, 2^k - 1)]`, the key of the single prefix, whose tree, cache and
//!   ceremony keep the bytes of the earlier formats.
//! - The MPC costs the same for each built leaf wherever it is. A range that does not start or end on a power-of-two
//!   boundary only adds, at each of its two edges and at each of the 32 levels, at most one public surrogate node,
//!   hashed in the clear: at most 64 hashes for each range.

use std::fmt;

use crate::wots::{LOG_LIFETIME, MAX_KEYS};

/// The runs of the nodes of each level of a tree, from [`Ranges::spans`].
pub type Spans = Vec<Vec<(u32, u32)>>;

/// The most ranges of a key, the limit of the `ranges` list of the SSZ cache.
pub const MAX_RANGES: usize = 16;

/// The leaves of a key, in canonical form.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Ranges(Vec<(u32, u32)>);

impl Ranges {
    /// The canonical form of `ranges`: sorted, with adjacent ranges merged. It refuses an empty list, a range with
    /// `first > last`, overlapping ranges, more than [`MAX_RANGES`] ranges after the merge, or more than `MAX_KEYS`
    /// leaves.
    pub fn new(mut ranges: Vec<(u32, u32)>) -> Result<Ranges, String> {
        if ranges.is_empty() {
            return Err("a key covers at least one range of leaves".into());
        }
        if let Some((first, last)) = ranges.iter().find(|(first, last)| first > last) {
            return Err(format!("the range [{first}, {last}] is empty"));
        }
        ranges.sort();
        let mut merged: Vec<(u32, u32)> = Vec::with_capacity(ranges.len());
        for (first, last) in ranges {
            match merged.last_mut() {
                Some(previous) if first <= previous.1 => {
                    return Err(format!(
                        "the ranges [{}, {}] and [{first}, {last}] overlap",
                        previous.0, previous.1
                    ));
                }
                Some(previous) if first == previous.1 + 1 => previous.1 = last,
                _ => merged.push((first, last)),
            }
        }
        if merged.len() > MAX_RANGES {
            return Err(format!(
                "a key covers at most {MAX_RANGES} ranges, not {}",
                merged.len()
            ));
        }
        let ranges = Ranges(merged);
        if ranges.count() > MAX_KEYS as u64 {
            return Err(format!(
                "a key covers at most {MAX_KEYS} leaves, not {}",
                ranges.count()
            ));
        }
        Ok(ranges)
    }

    /// The first `count` leaves, `[(0, count - 1)]`.
    pub fn prefix(count: u32) -> Result<Ranges, String> {
        match count {
            0 => Err("a key covers at least one leaf".into()),
            count => Ranges::new(vec![(0, count - 1)]),
        }
    }

    /// The count of the leaves when the key is the single prefix of a power of two `[(0, 2^k - 1)]`, the shape of the
    /// earlier formats.
    pub fn power_of_two_prefix(&self) -> Option<u32> {
        match self.0[..] {
            [(0, last)] if (last as u64 + 1).is_power_of_two() => Some(last + 1),
            _ => None,
        }
    }

    pub fn as_slice(&self) -> &[(u32, u32)] {
        &self.0
    }

    /// The count of the leaves, at most `MAX_KEYS`.
    pub fn count(&self) -> u64 {
        self.0.iter().map(|&(first, last)| (last - first) as u64 + 1).sum()
    }

    pub fn contains(&self, leaf: u32) -> bool {
        self.offset(leaf).is_some()
    }

    /// The row of `leaf` among the leaves of the key, range by range, or none if the key does not cover it.
    pub fn offset(&self, leaf: u32) -> Option<usize> {
        offset(&self.0, leaf)
    }

    /// The leaves, range by range.
    pub fn leaves(&self) -> impl Iterator<Item = u32> + '_ {
        self.0.iter().flat_map(|&(first, last)| first..=last)
    }

    /// The runs of the nodes of the tree that the levels hold, from level 0 (the leaves) to `LOG_LIFETIME` (the root).
    /// A level below the root holds each node whose subtree has a leaf of the key, and its sibling, which is a
    /// surrogate if its subtree has none. So each run starts at an even index and ends at an odd one.
    ///
    /// For the prefix `[(0, 2^k - 1)]` these are the nodes of `wots::levels`: `0..2^(k - level)` below level `k`, and
    /// the node 0 and its surrogate 1 from level `k` up.
    pub fn spans(&self) -> Spans {
        let mut spans = Vec::with_capacity(LOG_LIFETIME + 1);
        let mut built = self.0.clone();
        for _ in 0..LOG_LIFETIME {
            let stored = merge(built.iter().map(|&(first, last)| (first & !1, last | 1)));
            built = merge(stored.iter().map(|&(first, last)| (first >> 1, last >> 1)));
            spans.push(stored);
        }
        spans.push(vec![(0, 0)]);
        spans
    }

    /// The bytes of the ranges, `first` and `last` of each as a little-endian `u32`.
    pub fn bytes(&self) -> Vec<u8> {
        let pairs = self.0.iter().flat_map(|&(first, last)| [first, last]);
        pairs.flat_map(u32::to_le_bytes).collect()
    }

    /// The ranges of [`Ranges::bytes`], which must be canonical.
    pub fn parse(bytes: &[u8]) -> Result<Ranges, String> {
        if bytes.is_empty() || !bytes.len().is_multiple_of(8) {
            return Err("the ranges are malformed".into());
        }
        let word = |k: usize| u32::from_le_bytes(bytes[4 * k..4 * k + 4].try_into().unwrap());
        Ranges::canonical((0..bytes.len() / 8).map(|k| (word(2 * k), word(2 * k + 1))).collect())
    }

    /// The ranges, which must be canonical already, as a file or a message binds them.
    pub fn canonical(ranges: Vec<(u32, u32)>) -> Result<Ranges, String> {
        let checked = Ranges::new(ranges.clone())?;
        match checked.0 == ranges {
            true => Ok(checked),
            false => Err("the ranges are not sorted, or have adjacent ranges that are not merged".into()),
        }
    }
}

impl fmt::Display for Ranges {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let ranges: Vec<String> = self
            .0
            .iter()
            .map(|(first, last)| format!("[{first}, {last}]"))
            .collect();
        write!(f, "{}", ranges.join(", "))
    }
}

/// The position of `j` in the sorted runs `runs`, counting the members of the runs before it.
pub fn offset(runs: &[(u32, u32)], j: u32) -> Option<usize> {
    let mut before = 0;
    for &(first, last) in runs {
        if j < first {
            return None;
        }
        if j <= last {
            return Some(before + (j - first) as usize);
        }
        before += (last - first) as usize + 1;
    }
    None
}

/// The count of the members of the runs.
pub fn count(runs: &[(u32, u32)]) -> usize {
    runs.iter().map(|&(first, last)| (last - first) as usize + 1).sum()
}

/// The sorted runs merged where they overlap or touch.
fn merge(runs: impl Iterator<Item = (u32, u32)>) -> Vec<(u32, u32)> {
    let mut merged: Vec<(u32, u32)> = vec![];
    for (first, last) in runs {
        match merged.last_mut() {
            Some(previous) if first as u64 <= previous.1 as u64 + 1 => previous.1 = previous.1.max(last),
            _ => merged.push((first, last)),
        }
    }
    merged
}

#[cfg(test)]
mod tests {
    use crate::ranges::*;

    #[test]
    fn the_canonical_form_sorts_and_merges_and_refuses_overlaps_empties_and_too_many() {
        let ranges = Ranges::new(vec![(16, 23), (0, 7), (8, 9)]).unwrap();
        assert_eq!(ranges.as_slice(), [(0, 9), (16, 23)]);
        assert_eq!(
            (ranges.count(), ranges.offset(16), ranges.offset(10)),
            (18, Some(10), None)
        );
        assert_eq!(ranges.leaves().count(), 18);
        assert!(Ranges::new(vec![]).is_err());
        assert!(Ranges::new(vec![(5, 4)]).is_err());
        assert!(Ranges::new(vec![(0, 7), (7, 9)]).is_err());
        let many: Vec<(u32, u32)> = (0..17).map(|k| (4 * k, 4 * k + 1)).collect();
        assert!(Ranges::new(many[..16].to_vec()).is_ok());
        assert!(Ranges::new(many).is_err());
        assert!(Ranges::new(vec![(0, MAX_KEYS - 1)]).is_ok());
        assert!(Ranges::new(vec![(0, MAX_KEYS)]).is_err());
        assert!(Ranges::new(vec![(u32::MAX, u32::MAX)]).is_ok());
        // The bytes of a canonical list parse back; a list that is not canonical does not.
        assert_eq!(Ranges::parse(&ranges.bytes()), Ok(ranges));
        assert!(Ranges::canonical(vec![(8, 9), (0, 7)]).is_err());
        assert!(Ranges::parse(&[0; 7]).is_err());
    }

    #[test]
    fn only_a_power_of_two_prefix_is_the_prefix_of_the_earlier_formats() {
        assert_eq!(Ranges::prefix(16).unwrap().power_of_two_prefix(), Some(16));
        assert_eq!(Ranges::prefix(1).unwrap().power_of_two_prefix(), Some(1));
        assert_eq!(Ranges::prefix(12).unwrap().power_of_two_prefix(), None);
        assert_eq!(Ranges::new(vec![(1, 2)]).unwrap().power_of_two_prefix(), None);
        assert_eq!(Ranges::new(vec![(0, 1), (4, 5)]).unwrap().power_of_two_prefix(), None);
    }

    #[test]
    fn the_spans_of_a_prefix_are_the_dense_levels_and_an_unaligned_range_adds_one_sibling_at_each_edge() {
        let spans = Ranges::prefix(8).unwrap().spans();
        assert_eq!(spans.len(), LOG_LIFETIME + 1);
        assert_eq!(spans[..4], [vec![(0, 7)], vec![(0, 3)], vec![(0, 1)], vec![(0, 1)]]);
        assert!(spans[3..LOG_LIFETIME].iter().all(|span| *span == [(0, 1)]));
        let spans = Ranges::new(vec![(5, 10), (1 << 30, (1 << 30) + 1)]).unwrap().spans();
        assert_eq!(spans[0], [(4, 11), (1 << 30, (1 << 30) + 1)]);
        assert_eq!(spans[1], [(2, 5), (1 << 29, (1 << 29) + 1)]);
        assert_eq!(spans[2], [(0, 3), (1 << 28, (1 << 28) + 1)]);
        assert_eq!(spans[30], [(0, 1)]);
        assert_eq!(spans[LOG_LIFETIME], [(0, 0)]);
        // The last leaf of the tree.
        let spans = Ranges::new(vec![(u32::MAX, u32::MAX)]).unwrap().spans();
        assert_eq!(spans[0], [(u32::MAX - 1, u32::MAX)]);
        assert_eq!(spans[31], [(0, 1)]);
    }
}

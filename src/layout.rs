//! This module is a deterministic leaf layout of a distributed validator: which leaf of the tree of height 32 signs which
//! duty. Its id is [`DV_V1`]; the numbers below are those of this version and may change in a later one. All operators
//! of a cluster must use the same layout, the same parameters and the same inputs, so they sign each duty at the same
//! leaf and never sign two messages at one leaf.
//!
//! ```text
//! leaf 0                          proof of possession (EIP-8483)
//! leaves 1 .. 2^8 - 1             reserved one-offs: preregistration, exits
//! leaves 2^24 .. 2^30 - 1         attestations: epoch e at A + (e - anchor_epoch), A = 2^24
//! leaves 2^30 + k·2^16 ..         rare-duty class k, a dense counter region of 2^16 leaves:
//!                                   k = 0 proposer (block, payload envelope)        planned
//!                                   k = 1 proposer preferences                      just in time
//!                                   k = 2 PTC (payload timeliness committee)        planned
//!                                   k = 3 aggregate (aggregate and proof)           planned
//! ```
//!
//! - `anchor_epoch` is the first epoch of the layout, the epoch of the fork that brings post-quantum validator keys. It
//!   is a parameter, not a constant of this crate, because that fork has no epoch yet; every cluster of a network must
//!   pass the same value. A duty before it has no leaf.
//! - A key covers [`Layout::key_ranges`] of its start epoch and lifetime: the reserved leaves, the attestation leaves of
//!   its epochs, and the first [`Layout::class_leaves`] leaves of the region of each class of [`Layout::classes`] (by
//!   default all four, 2^14 leaves each, at most 2^16). A key can omit a class, such as the aggregate class on a
//!   devnet without aggregation; a duty of an omitted class is refused. The caller computes the start epoch, for example
//!   from the hashed timestamp of the cluster definition, so that keys of the same cluster do not all expire at once.
//! - Each leaf is a one-time key that the ceremony builds, at the same MPC cost wherever it is. The regions are
//!   power-of-two aligned and far apart; the unaligned edges of the attestation window add only public surrogate
//!   hashes (`ranges` module).
//!
//! # Rare duties
//!
//! A rare duty takes the next leaf of its class: `2^30 + k·2^16 + counter`, where `counter` is the count of leaves of
//! the class that the validator's earlier rare duties took. The counter only grows; a leaf that a duty took and did not
//! sign (a missed or failed duty) is skipped, never reused. The operators must agree on the counters. Each class is one
//! of two kinds, and the two never mix:
//!
//! - **Planned** classes (proposer, PTC, aggregate) have duties that the beacon state assigns ahead: the proposer
//!   lookahead, the PTC seats and the aggregator selection of an epoch. [`Layout::plan`] gives their leaves from the
//!   set of the duties of a planning period, sorted canonically by slot and kind, so operators with the same set get
//!   the same leaves whatever order they learned them in. A planned duty never takes a leaf in signing order.
//! - **Just-in-time** classes (proposer preferences) have duties that are not assigned ahead. [`Layout::allocate`] gives
//!   their leaves in the signing order that the operators agree on, as charon's QBFT decides each duty; the counter is
//!   part of the state that the decided duties fix.
//!
//! [`Layout::plan`] refuses a just-in-time duty and [`Layout::allocate`] refuses a planned one. Aggregator selection is
//! not a leaf: it must come from the VRF of the key (`lean_vrf`), as a one-time key cannot sign a selection proof every
//! epoch. Sync committee messages (one per slot for 256 epochs) need a class of their own if the post-quantum fork
//! keeps that committee.
//!
//! # Sizing
//!
//! For `N` active validators and a lifetime of `L` epochs, one validator expects about `32 L / N` proposals (2 leaves
//! each: block and envelope, plus about one preferences leaf), `512 · 32 L / N` PTC seats and, with 16 aggregators per
//! committee of size `N / 2048`, about `32768 L / N` aggregates. For 3 years (`L` = 246,544) at `N` = 1,000,000: about
//! 16 proposer, 8 preferences, 4,040 PTC and 8,080 aggregate leaves. The default of 2^14 = 16,384 leaves per class covers
//! about twice that, so down to about `N` = 500,000 validators (`N` = 250,000 for PTC); the region of 2^16 covers four
//! times fewer validators again, with a larger key. Fewer validators (after consolidation) mean more rare duties per
//! validator: pick `class_leaves` for the expected validator count. A class that runs out refuses its duty; the key must
//! be rotated before that.
//!
//! A 3-year key with all four classes has 256 + 246,544 + 4 × 16,384 = 312,336 leaves (about 2^18.25): 1.27 times an
//! attestation-only key.

use crate::ranges::Ranges;

/// The id of this layout.
pub const DV_V1: &str = "dv-v1";

/// The leaf of the proof of possession (EIP-8483).
pub const POP_LEAF: u32 = 0;

/// The end of the reserved one-off leaves, `0..RESERVED_END`.
pub const RESERVED_END: u32 = 1 << 8;

/// `A`, the leaf of the attestation of `anchor_epoch`.
pub const ATTESTATION_BASE: u32 = 1 << 24;

/// The first rare-duty leaf, and the end of the attestation region.
pub const RARE_BASE: u32 = 1 << 30;

/// The size of the region of each rare-duty class, a power of two.
pub const CLASS_REGION: u32 = 1 << 16;

/// The default count of leaves of each rare-duty class that a key covers.
pub const DEFAULT_CLASS_LEAVES: u32 = 1 << 14;

/// The classes of rare duties, each with a counter region of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RareClass {
    /// Block proposals and payload envelopes.
    Proposer = 0,
    /// Proposer preferences.
    Preferences = 1,
    /// Payload timeliness committee attestations.
    Ptc = 2,
    /// Aggregates and proofs.
    Aggregate = 3,
}

/// The count of rare-duty classes.
pub const CLASSES: usize = 4;

/// All rare-duty classes, in the order of their regions.
pub const ALL_CLASSES: [RareClass; CLASSES] = [
    RareClass::Proposer,
    RareClass::Preferences,
    RareClass::Ptc,
    RareClass::Aggregate,
];

/// How the duties of a class get their leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Allocation {
    /// Assigned ahead by the beacon state: leaves from the canonical plan of a period, [`Layout::plan`].
    Planned,
    /// Not assigned ahead: leaves in agreed signing order, [`Layout::allocate`].
    JustInTime,
}

impl RareClass {
    /// The first leaf of the region of the class.
    pub fn base(self) -> u32 {
        RARE_BASE + self as u32 * CLASS_REGION
    }

    pub fn allocation(self) -> Allocation {
        match self {
            RareClass::Preferences => Allocation::JustInTime,
            RareClass::Proposer | RareClass::Ptc | RareClass::Aggregate => Allocation::Planned,
        }
    }
}

/// The kinds of rare duties.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DutyKind {
    Proposal,
    PayloadEnvelope,
    ProposerPreferences,
    Ptc,
    Aggregate,
}

impl DutyKind {
    pub fn class(self) -> RareClass {
        match self {
            DutyKind::Proposal | DutyKind::PayloadEnvelope => RareClass::Proposer,
            DutyKind::ProposerPreferences => RareClass::Preferences,
            DutyKind::Ptc => RareClass::Ptc,
            DutyKind::Aggregate => RareClass::Aggregate,
        }
    }
}

/// A rare duty: the slot that it is for and its kind. Duties sort by slot, then kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Duty {
    pub slot: u64,
    pub kind: DutyKind,
}

/// The counter of each rare-duty class, in the order of [`ALL_CLASSES`]: the leaves of the class that earlier duties
/// took.
pub type Counters = [u32; CLASSES];

/// The `dv-v1` layout from `anchor_epoch`, with `class_leaves` leaves of each rare-duty class of `classes` in a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub anchor_epoch: u64,
    pub class_leaves: u32,
    /// Whether a key covers each class, in the order of [`ALL_CLASSES`].
    pub classes: [bool; CLASSES],
}

impl Layout {
    /// The layout with all classes and the default of [`DEFAULT_CLASS_LEAVES`] leaves for each.
    pub fn dv_v1(anchor_epoch: u64) -> Layout {
        Layout {
            anchor_epoch,
            class_leaves: DEFAULT_CLASS_LEAVES,
            classes: [true; CLASSES],
        }
    }

    /// The layout with `class_leaves` leaves, a power of two up to [`CLASS_REGION`], for each class of `classes`.
    pub fn with_classes(anchor_epoch: u64, class_leaves: u32, classes: &[RareClass]) -> Result<Layout, String> {
        if !class_leaves.is_power_of_two() || class_leaves > CLASS_REGION {
            return Err(format!(
                "the leaves of a class are a power of two up to {CLASS_REGION}, not {class_leaves}"
            ));
        }
        Ok(Layout {
            anchor_epoch,
            class_leaves,
            classes: ALL_CLASSES.map(|class| classes.contains(&class)),
        })
    }

    pub fn id(&self) -> &'static str {
        DV_V1
    }

    /// Whether the key covers `class`.
    pub fn has_class(&self, class: RareClass) -> bool {
        self.classes[class as usize]
    }

    /// The epochs since the anchor, refusing an epoch before it.
    fn since_anchor(&self, epoch: u64) -> Result<u64, String> {
        epoch
            .checked_sub(self.anchor_epoch)
            .ok_or_else(|| format!("epoch {epoch} is before the anchor epoch {}", self.anchor_epoch))
    }

    /// The leaf of the attestation of `epoch`, `A + (epoch - anchor_epoch)`, below the rare-duty regions.
    pub fn attestation_leaf(&self, epoch: u64) -> Result<u32, String> {
        let leaf = self.since_anchor(epoch)?.checked_add(ATTESTATION_BASE as u64);
        match leaf.filter(|&leaf| leaf < RARE_BASE as u64) {
            Some(leaf) => Ok(leaf as u32),
            None => Err(format!("epoch {epoch} is past the attestation region")),
        }
    }

    /// The leaf of the rare duty of `class` that takes the counter value `counter`, within the leaves of the class
    /// that a key covers.
    pub fn rare_leaf(&self, class: RareClass, counter: u32) -> Result<u32, String> {
        if !self.has_class(class) {
            return Err(format!("the key has no {class:?} class"));
        }
        match counter < self.class_leaves {
            true => Ok(class.base() + counter),
            false => Err(format!(
                "the {class:?} class has used its {} leaves; rotate the key",
                self.class_leaves
            )),
        }
    }

    /// The leaves of a key that starts at `start_epoch` and lasts `lifetime` epochs: the reserved leaves, the
    /// attestation leaves `A + (start - anchor) ..` of its epochs, and the first `class_leaves` leaves of the region of
    /// each class of the key. It refuses a start before the anchor, an empty lifetime, and a lifetime past the
    /// attestation region.
    pub fn key_ranges(&self, start_epoch: u64, lifetime: u64) -> Result<Ranges, String> {
        if lifetime == 0 {
            return Err("the lifetime is at least one epoch".into());
        }
        let last_epoch = start_epoch
            .checked_add(lifetime - 1)
            .ok_or("the lifetime overflows the epochs")?;
        let attestations = (self.attestation_leaf(start_epoch)?, self.attestation_leaf(last_epoch)?);
        let rare = ALL_CLASSES
            .into_iter()
            .filter(|&class| self.has_class(class))
            .map(|class| (class.base(), class.base() + self.class_leaves - 1));
        Ranges::new([vec![(POP_LEAF, RESERVED_END - 1), attestations], rare.collect()].concat())
    }

    /// The leaves of the planned duties `duties` of one planning period, from the counters `counters` before it, and
    /// the counters after it. The duties are sorted by slot and kind and repeats removed, so the operators get the same
    /// leaves from the same set; each takes the next leaf of its class. It refuses the whole set if one duty is of a
    /// just-in-time class or of a class that the key omits, or if a class runs out.
    pub fn plan(&self, counters: &Counters, duties: &[Duty]) -> Result<(Vec<(Duty, u32)>, Counters), String> {
        let mut duties = duties.to_vec();
        duties.sort();
        duties.dedup();
        self.take(counters, &duties, Allocation::Planned)
    }

    /// The leaves of the just-in-time duties `duties`, in their agreed signing order, from the counters `counters`
    /// before them, and the counters after them. Each duty takes the next leaf of its class; repeating a duty gives it
    /// a second leaf, so the caller passes each decided duty once. It refuses the whole list if one duty is of a
    /// planned class or of a class that the key omits, or if a class runs out.
    pub fn allocate(&self, counters: &Counters, duties: &[Duty]) -> Result<(Vec<(Duty, u32)>, Counters), String> {
        self.take(counters, duties, Allocation::JustInTime)
    }

    /// The next leaf of the class of each duty, in order, for the classes of `allocation` only.
    fn take(
        &self,
        counters: &Counters,
        duties: &[Duty],
        allocation: Allocation,
    ) -> Result<(Vec<(Duty, u32)>, Counters), String> {
        let mut counters = *counters;
        let allocated = duties
            .iter()
            .map(|&duty| {
                let class = duty.kind.class();
                if class.allocation() != allocation {
                    return Err(format!(
                        "a {:?} duty is of the {:?} class {class:?}, not {allocation:?}",
                        duty.kind,
                        class.allocation()
                    ));
                }
                let leaf = self.rare_leaf(class, counters[class as usize])?;
                counters[class as usize] += 1;
                Ok((duty, leaf))
            })
            .collect::<Result<_, String>>()?;
        Ok((allocated, counters))
    }
}

/// The regions do not overlap, and the last one ends within `MAX_KEYS` leaves of the tree.
const _: () = assert!(POP_LEAF < RESERVED_END && RESERVED_END <= ATTESTATION_BASE && ATTESTATION_BASE < RARE_BASE);
const _: () = assert!(RARE_BASE as u64 + CLASSES as u64 * CLASS_REGION as u64 <= 1 << 31);
const _: () = assert!(RARE_BASE.is_multiple_of(CLASS_REGION) && DEFAULT_CLASS_LEAVES <= CLASS_REGION);

#[cfg(test)]
mod tests {
    use crate::layout::*;

    const ANCHOR: u64 = 500_000;

    fn duty(kind: DutyKind, slot: u64) -> Duty {
        Duty { slot, kind }
    }

    #[test]
    fn a_key_covers_the_reserved_leaves_its_attestation_window_and_a_prefix_of_each_rare_class() {
        let layout = Layout::dv_v1(ANCHOR);
        assert_eq!(layout.id(), "dv-v1");
        let ranges = layout.key_ranges(ANCHOR + 1000, 64).unwrap();
        let a = ATTESTATION_BASE + 1000;
        let class = |k: u32| (RARE_BASE + (k << 16), RARE_BASE + (k << 16) + (1 << 14) - 1);
        assert_eq!(
            ranges.as_slice(),
            [(0, 255), (a, a + 63), class(0), class(1), class(2), class(3)]
        );
        assert_eq!(ranges.count(), 256 + 64 + 4 * (1 << 14));
        for epoch in [ANCHOR + 1000, ANCHOR + 1063] {
            assert!(ranges.contains(layout.attestation_leaf(epoch).unwrap()));
        }
        assert!(!ranges.contains(layout.attestation_leaf(ANCHOR + 1064).unwrap()));
        assert!(!ranges.contains(layout.attestation_leaf(ANCHOR + 999).unwrap()));
        for class in ALL_CLASSES {
            assert!(ranges.contains(layout.rare_leaf(class, 0).unwrap()));
            assert!(ranges.contains(layout.rare_leaf(class, (1 << 14) - 1).unwrap()));
            assert!(layout.rare_leaf(class, 1 << 14).is_err());
            assert!(!ranges.contains(class.base() + (1 << 14)));
        }
        // The same inputs give the same ranges.
        assert_eq!(layout.key_ranges(ANCHOR + 1000, 64).unwrap(), ranges);
        // The whole region of each class: the four regions touch and merge into one range.
        let full = Layout::with_classes(ANCHOR, 1 << 16, &ALL_CLASSES).unwrap();
        let ranges = full.key_ranges(ANCHOR, 1).unwrap();
        assert_eq!(ranges.as_slice()[2], (RARE_BASE, RARE_BASE + 4 * (1 << 16) - 1));
        assert!(Layout::with_classes(ANCHOR, 1 << 17, &ALL_CLASSES).is_err());
        assert!(Layout::with_classes(ANCHOR, 3, &ALL_CLASSES).is_err());
    }

    #[test]
    fn a_key_without_the_aggregate_class_omits_its_region_and_refuses_its_duties() {
        let classes = [RareClass::Proposer, RareClass::Preferences, RareClass::Ptc];
        let layout = Layout::with_classes(ANCHOR, 1 << 14, &classes).unwrap();
        let ranges = layout.key_ranges(ANCHOR, 64).unwrap();
        assert_eq!(ranges.as_slice().len(), 5);
        assert!(!ranges.contains(RareClass::Aggregate.base()));
        assert_eq!(ranges.count(), 256 + 64 + 3 * (1 << 14));
        assert!(layout.rare_leaf(RareClass::Aggregate, 0).is_err());
        assert!(layout.plan(&[0; CLASSES], &[duty(DutyKind::Aggregate, 3)]).is_err());
        assert!(layout.plan(&[0; CLASSES], &[duty(DutyKind::Ptc, 3)]).is_ok());
    }

    #[test]
    fn a_key_of_three_years_has_about_two_to_the_18_leaves() {
        let epochs = 3 * 36525 * 225 / 100 + 1;
        assert_eq!(epochs, 246_544);
        let ranges = Layout::dv_v1(ANCHOR).key_ranges(ANCHOR, epochs).unwrap();
        assert_eq!(ranges.count(), 256 + 246_544 + 4 * 16_384);
        assert_eq!(ranges.count(), 312_336);
    }

    #[test]
    fn epochs_before_the_anchor_and_lifetimes_past_the_attestation_region_are_refused() {
        let layout = Layout::dv_v1(ANCHOR);
        assert!(layout.attestation_leaf(ANCHOR - 1).is_err());
        assert!(layout.key_ranges(ANCHOR - 1, 10).is_err());
        assert!(layout.key_ranges(ANCHOR, 0).is_err());
        assert!(layout.key_ranges(u64::MAX, 2).is_err());
        assert!(layout.key_ranges(ANCHOR, u64::MAX).is_err());
        assert_eq!(layout.attestation_leaf(ANCHOR), Ok(ATTESTATION_BASE));
        // The attestation region ends at the first rare-duty leaf, 2^30 - 2^24 epochs after the anchor.
        let epochs = (RARE_BASE - ATTESTATION_BASE) as u64;
        assert_eq!(layout.attestation_leaf(ANCHOR + epochs - 1), Ok(RARE_BASE - 1));
        assert!(layout.attestation_leaf(ANCHOR + epochs).is_err());
        assert!(layout.key_ranges(ANCHOR, epochs).is_ok());
        assert!(layout.key_ranges(ANCHOR, epochs + 1).is_err());
        assert!(layout.key_ranges(ANCHOR + 1, epochs).is_err());
        assert!(Layout::dv_v1(0).attestation_leaf(u64::MAX).is_err());
    }

    #[test]
    fn a_plan_is_canonical_for_a_set_of_planned_duties_and_refuses_a_just_in_time_one() {
        let layout = Layout::with_classes(ANCHOR, 4, &ALL_CLASSES).unwrap();
        let duties = [
            duty(DutyKind::Aggregate, 33),
            duty(DutyKind::PayloadEnvelope, 40),
            duty(DutyKind::Ptc, 35),
            duty(DutyKind::Proposal, 40),
            duty(DutyKind::Aggregate, 33),
        ];
        let (planned, counters) = layout.plan(&[0, 0, 0, 2], &duties).unwrap();
        let (p, t, g) = (
            RareClass::Proposer.base(),
            RareClass::Ptc.base(),
            RareClass::Aggregate.base(),
        );
        assert_eq!(
            planned,
            [
                (duty(DutyKind::Aggregate, 33), g + 2),
                (duty(DutyKind::Ptc, 35), t),
                (duty(DutyKind::Proposal, 40), p),
                (duty(DutyKind::PayloadEnvelope, 40), p + 1),
            ]
        );
        assert_eq!(counters, [2, 0, 1, 3]);
        // Any order of the same set gives the same plan.
        let mut reversed = duties.to_vec();
        reversed.reverse();
        assert_eq!(layout.plan(&[0, 0, 0, 2], &reversed).unwrap(), (planned, counters));
        // A planned class does not take leaves in signing order, and a plan takes no just-in-time duty.
        assert!(layout.allocate(&counters, &[duty(DutyKind::Proposal, 41)]).is_err());
        let mixed = [duty(DutyKind::Ptc, 41), duty(DutyKind::ProposerPreferences, 64)];
        assert!(layout.plan(&counters, &mixed).is_err());
        // A class that runs out refuses the whole plan.
        let over: Vec<Duty> = (0..3).map(|slot| duty(DutyKind::Aggregate, 100 + slot)).collect();
        assert!(layout.plan(&counters, &over).is_err());
    }

    #[test]
    fn just_in_time_duties_take_leaves_in_signing_order_and_refuse_a_planned_one() {
        let layout = Layout::with_classes(ANCHOR, 4, &ALL_CLASSES).unwrap();
        let f = RareClass::Preferences.base();
        let signing = [
            duty(DutyKind::ProposerPreferences, 96),
            duty(DutyKind::ProposerPreferences, 64),
        ];
        let (allocated, counters) = layout.allocate(&[5, 1, 0, 0], &signing).unwrap();
        assert_eq!(allocated, [(signing[0], f + 1), (signing[1], f + 2)]);
        assert_eq!(counters, [5, 3, 0, 0]);
        // The order is the signing order: reversed, the leaves swap.
        let (swapped, _) = layout.allocate(&[5, 1, 0, 0], &[signing[1], signing[0]]).unwrap();
        assert_eq!(swapped, [(signing[1], f + 1), (signing[0], f + 2)]);
        assert!(
            layout
                .allocate(&counters, &[signing[0], duty(DutyKind::Ptc, 70)])
                .is_err()
        );
        let (_, counters) = layout.allocate(&counters, &[signing[0]]).unwrap();
        assert!(layout.allocate(&counters, &[signing[0]]).is_err());
    }
}

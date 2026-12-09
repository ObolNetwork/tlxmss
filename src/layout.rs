//! This module is a deterministic leaf layout of a distributed validator: which leaf of the tree of height 32 signs which
//! duty. Its id is [`DV_V1`]. All operators of a cluster must use the same layout, the same `anchor_epoch` and the same
//! inputs, so they sign each duty at the same leaf and never sign two messages at one leaf.
//!
//! ```text
//! leaf 0                     proof of possession (EIP-8483)
//! leaves 1 .. 2^8 - 1        reserved one-offs: preregistration, exits
//! leaves 2^24 .. 2^30 - 1    attestations: epoch e at A + (e - anchor_epoch), A = 2^24
//! leaves 2^30 .. 2^31 - 1    rare duties: RARE_PER_EPOCH leaves for each epoch from C = 2^30
//! ```
//!
//! - `anchor_epoch` is the first epoch of the layout, the epoch of the fork that brings post-quantum validator keys. It
//!   is a parameter, not a constant of this crate, because that fork has no epoch yet; every cluster of a network must
//!   pass the same value. A duty before it has no leaf.
//! - A key covers [`Layout::key_ranges`] of its start epoch and lifetime: the reserved leaves, the attestation leaves of
//!   its epochs and the rare-duty leaves of its epochs. The caller computes the start epoch, for example from the hashed
//!   timestamp of the cluster definition, so that keys of the same cluster do not all expire at once.
//! - Each leaf is a one-time key that the ceremony builds, at the same MPC cost wherever it is. The regions are far
//!   apart, so a key of one region never shares a leaf with another; their unaligned edges add only public surrogate
//!   hashes (`ranges` module).
//!
//! # The rare-duty budget
//!
//! Rare duties are those that a validator signs in a few epochs only: block proposals, execution payload envelopes
//! (ePBS, self-built), proposer preferences, payload timeliness committee (PTC) attestations and aggregates. Each epoch
//! has [`RARE_PER_EPOCH`] = 8 leaves. One validator, in one epoch, needs at most:
//!
//! - 1 proposal, 1 payload envelope and 1 proposer-preferences message for the slot it proposes (two proposals in one
//!   epoch are possible but very rare at any realistic validator count);
//! - 1 aggregate: a validator attests in one committee per epoch, so it aggregates at most once;
//! - 1 or 2 PTC attestations: one per slot of its PTC seats, and two seats in one epoch are already rare.
//!
//! So 5–6 in the worst realistic epoch, and 8 leaves leave 2–3 for a second proposal or a later duty kind. Aggregator
//! selection is not a leaf: it must come from the VRF of the key (`lean_vrf`), as a one-time key cannot sign a selection
//! proof every epoch. Sync committee messages (one per slot for 256 epochs) do not fit this budget and need a region of
//! their own if the post-quantum fork keeps that committee.
//!
//! The budget is the cost of the layout: every epoch of the key builds 8 rare-duty leaves, used or not, so a key has
//! `256 + 9 × lifetime` leaves. For 3 years (246,544 epochs of 384 s) that is 246,544 attestation leaves, 1,972,352
//! rare-duty leaves and 256 reserved leaves, 2,219,152 in all (about 2^21.1), against 2^18 for attestations alone: about
//! 8.5 times the MPC traffic, ceremony time and cache size of an attestation-only key.
//!
//! # Allocation
//!
//! [`Layout::allocate`] gives the rare-duty leaves of an epoch from the list of its duties `(epoch, kind, slot)`, which
//! must be known before the first of them is signed. It sorts the list canonically, so the operators get the same leaves
//! if and only if they pass the same set. Charon's QBFT provides that agreement: the operators decide on the duties of
//! an epoch, and the leaf of each follows. A duty added to an epoch after a signature in it renumbers the leaves after
//! it, so the list of an epoch must be final before its first rare-duty signature.

use crate::ranges::Ranges;

/// The id of this layout.
pub const DV_V1: &str = "dv-v1";

/// The leaf of the proof of possession (EIP-8483).
pub const POP_LEAF: u32 = 0;

/// The end of the reserved one-off leaves, `0..RESERVED_END`.
pub const RESERVED_END: u32 = 1 << 8;

/// `A`, the leaf of the attestation of `anchor_epoch`.
pub const ATTESTATION_BASE: u32 = 1 << 24;

/// `C`, the first rare-duty leaf of `anchor_epoch`, and the end of the attestation region.
pub const RARE_BASE: u32 = 1 << 30;

/// The end of the rare-duty region, exclusive.
pub const RARE_END: u64 = 1 << 31;

/// The rare-duty leaves of each epoch; see the module documentation.
pub const RARE_PER_EPOCH: u32 = 8;

/// The kinds of rare duties, in the order that [`Layout::allocate`] gives them leaves within an epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DutyKind {
    Proposal = 0,
    PayloadEnvelope = 1,
    ProposerPreferences = 2,
    Ptc = 3,
    Aggregate = 4,
}

/// A rare duty: the epoch in which it is signed, its kind and the slot that it is for (the slot of the block, of the
/// PTC seat or of the aggregate; proposer preferences may be for a slot of a later epoch).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Duty {
    pub epoch: u64,
    pub kind: DutyKind,
    pub slot: u64,
}

/// The `dv-v1` layout from `anchor_epoch`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub anchor_epoch: u64,
}

impl Layout {
    pub fn dv_v1(anchor_epoch: u64) -> Layout {
        Layout { anchor_epoch }
    }

    pub fn id(&self) -> &'static str {
        DV_V1
    }

    /// The epochs since the anchor, refusing an epoch before it.
    fn since_anchor(&self, epoch: u64) -> Result<u64, String> {
        epoch
            .checked_sub(self.anchor_epoch)
            .ok_or_else(|| format!("epoch {epoch} is before the anchor epoch {}", self.anchor_epoch))
    }

    /// The leaf of the attestation of `epoch`, `A + (epoch - anchor_epoch)`, below `C`.
    pub fn attestation_leaf(&self, epoch: u64) -> Result<u32, String> {
        let leaf = self.since_anchor(epoch)?.checked_add(ATTESTATION_BASE as u64);
        match leaf.filter(|&leaf| leaf < RARE_BASE as u64) {
            Some(leaf) => Ok(leaf as u32),
            None => Err(format!("epoch {epoch} is past the attestation region")),
        }
    }

    /// The first rare-duty leaf of `epoch`, `C + RARE_PER_EPOCH × (epoch - anchor_epoch)`, with the whole budget of the
    /// epoch below the end of the region.
    pub fn rare_base(&self, epoch: u64) -> Result<u32, String> {
        let since = self.since_anchor(epoch)?;
        let first = since
            .checked_mul(RARE_PER_EPOCH as u64)
            .and_then(|offset| offset.checked_add(RARE_BASE as u64))
            .filter(|first| first + RARE_PER_EPOCH as u64 <= RARE_END);
        first
            .map(|first| first as u32)
            .ok_or_else(|| format!("epoch {epoch} is past the rare-duty region"))
    }

    /// The leaves of a key that starts at `start_epoch` and lasts `lifetime` epochs: the reserved leaves, the
    /// attestation leaves `A + (start - anchor) ..` and the rare-duty leaves `C + RARE_PER_EPOCH × (start - anchor) ..`
    /// of its epochs. It refuses a start before the anchor, an empty lifetime, and a lifetime past either region.
    pub fn key_ranges(&self, start_epoch: u64, lifetime: u64) -> Result<Ranges, String> {
        if lifetime == 0 {
            return Err("the lifetime is at least one epoch".into());
        }
        let last_epoch = start_epoch
            .checked_add(lifetime - 1)
            .ok_or("the lifetime overflows the epochs")?;
        let attestations = (self.attestation_leaf(start_epoch)?, self.attestation_leaf(last_epoch)?);
        let rare = (
            self.rare_base(start_epoch)?,
            self.rare_base(last_epoch)? + RARE_PER_EPOCH - 1,
        );
        Ranges::new(vec![(POP_LEAF, RESERVED_END - 1), attestations, rare])
    }

    /// The rare-duty leaf of each duty of `duties`, the duties sorted by epoch, kind and slot with repeats removed. The
    /// `k`-th duty of an epoch gets the leaf `rare_base(epoch) + k`; an epoch with more than [`RARE_PER_EPOCH`] duties,
    /// or before the anchor, is refused.
    pub fn allocate(&self, duties: &[Duty]) -> Result<Vec<(Duty, u32)>, String> {
        let mut duties = duties.to_vec();
        duties.sort();
        duties.dedup();
        let mut allocated: Vec<(Duty, u32)> = Vec::with_capacity(duties.len());
        let mut k = 0;
        for (i, duty) in duties.iter().enumerate() {
            k = match i > 0 && duties[i - 1].epoch == duty.epoch {
                true => k + 1,
                false => 0,
            };
            if k >= RARE_PER_EPOCH {
                return Err(format!(
                    "epoch {} has more than {RARE_PER_EPOCH} rare duties",
                    duty.epoch
                ));
            }
            allocated.push((*duty, self.rare_base(duty.epoch)? + k));
        }
        Ok(allocated)
    }
}

#[cfg(test)]
mod tests {
    use crate::layout::*;

    const ANCHOR: u64 = 500_000;

    fn duty(epoch: u64, kind: DutyKind, slot: u64) -> Duty {
        Duty { epoch, kind, slot }
    }

    #[test]
    fn a_key_covers_the_reserved_leaves_and_the_attestation_and_rare_duty_leaves_of_its_epochs() {
        let layout = Layout::dv_v1(ANCHOR);
        assert_eq!(layout.id(), "dv-v1");
        let ranges = layout.key_ranges(ANCHOR + 1000, 64).unwrap();
        let a = ATTESTATION_BASE + 1000;
        let c = RARE_BASE + 8 * 1000;
        assert_eq!(ranges.as_slice(), [(0, 255), (a, a + 63), (c, c + 8 * 64 - 1)]);
        assert_eq!(ranges.count(), 256 + 9 * 64);
        // Each leaf of each epoch is in the key and in its own region.
        for epoch in [ANCHOR + 1000, ANCHOR + 1063] {
            let attestation = layout.attestation_leaf(epoch).unwrap();
            assert!(ranges.contains(attestation) && (ATTESTATION_BASE..RARE_BASE).contains(&attestation));
            let rare = layout.rare_base(epoch).unwrap();
            assert!((rare..rare + RARE_PER_EPOCH).all(|leaf| ranges.contains(leaf) && leaf >= RARE_BASE));
        }
        assert!(!ranges.contains(layout.attestation_leaf(ANCHOR + 1064).unwrap()));
        assert!(!ranges.contains(layout.rare_base(ANCHOR + 999).unwrap() + 7));
        // The same inputs give the same ranges.
        assert_eq!(layout.key_ranges(ANCHOR + 1000, 64).unwrap(), ranges);
    }

    #[test]
    fn a_key_of_three_years_has_about_two_to_the_21_leaves() {
        let epochs = 3 * 36525 * 225 / 100;
        assert_eq!(epochs, 246_543);
        let ranges = Layout::dv_v1(ANCHOR).key_ranges(ANCHOR, epochs + 1).unwrap();
        assert_eq!(ranges.count(), 256 + 246_544 + 8 * 246_544);
        assert_eq!(ranges.count(), 2_219_152);
    }

    #[test]
    fn epochs_before_the_anchor_and_lifetimes_past_a_region_are_refused() {
        let layout = Layout::dv_v1(ANCHOR);
        assert!(layout.attestation_leaf(ANCHOR - 1).is_err());
        assert!(layout.key_ranges(ANCHOR - 1, 10).is_err());
        assert!(layout.key_ranges(ANCHOR, 0).is_err());
        assert!(layout.key_ranges(u64::MAX, 2).is_err());
        assert!(layout.key_ranges(ANCHOR, u64::MAX).is_err());
        // At the anchor, the attestation leaf is A and the rare-duty leaves start at C; the two ranges do not touch.
        assert_eq!(layout.attestation_leaf(ANCHOR), Ok(ATTESTATION_BASE));
        assert_eq!(layout.rare_base(ANCHOR), Ok(RARE_BASE));
        // The rare-duty region ends first: its last epoch is 2^27 - 1 after the anchor, whose last leaf is 2^31 - 1.
        let last = ANCHOR + (1 << 27) - 1;
        assert_eq!(layout.rare_base(last), Ok((RARE_END - 8) as u32));
        assert!(layout.rare_base(last + 1).is_err());
        let ranges = layout.key_ranges(ANCHOR, 1 << 27).unwrap();
        assert_eq!(ranges.as_slice()[2], (RARE_BASE, (RARE_END - 1) as u32));
        assert!(layout.key_ranges(ANCHOR, (1 << 27) + 1).is_err());
        assert!(layout.key_ranges(ANCHOR + 1, 1 << 27).is_err());
        // The attestation region alone would end at C - 1, 2^30 - 2^24 epochs after the anchor.
        let last = ANCHOR + (RARE_BASE - ATTESTATION_BASE) as u64 - 1;
        assert_eq!(layout.attestation_leaf(last), Ok(RARE_BASE - 1));
        assert!(layout.attestation_leaf(last + 1).is_err());
        // An anchor of 0 and a huge epoch do not overflow.
        assert!(Layout::dv_v1(0).rare_base(u64::MAX).is_err());
        assert!(Layout::dv_v1(0).attestation_leaf(u64::MAX).is_err());
    }

    #[test]
    fn the_allocation_is_deterministic_and_refuses_an_epoch_over_its_budget() {
        let layout = Layout::dv_v1(ANCHOR);
        let e = ANCHOR + 7;
        let duties = [
            duty(e, DutyKind::Aggregate, 32 * e + 3),
            duty(e, DutyKind::Proposal, 32 * e + 9),
            duty(e + 1, DutyKind::Ptc, 32 * e + 40),
            duty(e, DutyKind::PayloadEnvelope, 32 * e + 9),
            duty(e, DutyKind::Proposal, 32 * e + 9),
        ];
        let allocated = layout.allocate(&duties).unwrap();
        let c = RARE_BASE + 8 * 7;
        assert_eq!(
            allocated,
            [
                (duty(e, DutyKind::Proposal, 32 * e + 9), c),
                (duty(e, DutyKind::PayloadEnvelope, 32 * e + 9), c + 1),
                (duty(e, DutyKind::Aggregate, 32 * e + 3), c + 2),
                (duty(e + 1, DutyKind::Ptc, 32 * e + 40), c + 8),
            ]
        );
        // Any order of the same set gives the same leaves.
        let mut reversed = duties.to_vec();
        reversed.reverse();
        assert_eq!(layout.allocate(&reversed).unwrap(), allocated);
        // Eight duties fit an epoch, nine do not.
        let full: Vec<Duty> = (0..8).map(|k| duty(e, DutyKind::Ptc, 32 * e + k)).collect();
        assert_eq!(layout.allocate(&full).unwrap().last().unwrap().1, c + 7);
        let over = [full, vec![duty(e, DutyKind::Aggregate, 32 * e)]].concat();
        assert!(layout.allocate(&over).is_err());
        assert!(layout.allocate(&[duty(ANCHOR - 1, DutyKind::Proposal, 0)]).is_err());
    }

    /// The regions do not overlap, and the last one ends within `MAX_KEYS` leaves of the tree.
    const _: () = assert!(POP_LEAF < RESERVED_END && RESERVED_END <= ATTESTATION_BASE);
    const _: () = assert!(ATTESTATION_BASE < RARE_BASE && (RARE_BASE as u64) < RARE_END);
    const _: () = assert!(RARE_END <= 1 << 31);
}

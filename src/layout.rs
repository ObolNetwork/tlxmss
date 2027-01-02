//! This module holds the deterministic leaf layouts of a distributed validator: which leaf of the tree of height 32
//! signs which duty. A layout has a name and a version, [`GASPER_V0`] for the consensus-specs `pq` branch and
//! [`ORBIT_V0`] for `pq-orbit`; the numbers below are those of version 0 and may change in a later one. All operators
//! of a cluster must use the same layout, the same parameters and the same inputs, so they sign each duty at the same
//! leaf and never sign two messages at one leaf.
//!
//! ```text
//!                                 gasper-v0                         orbit-v0
//! leaf 0                          proof of possession (EIP-8483)    proof of possession (EIP-8483)
//! leaf 1                          deposit proof (EIP-8394)          deposit proof (EIP-8394)
//! leaf 2                          voluntary exit                    voluntary exit
//! leaves 3 ..                     spare, to 2^8 - 1                 spare, to 2^4 - 1
//! leaves 2^24 .. 2^30 - 1         attestations: epoch e at          as gasper-v0, every role;
//!                                 A + (e - anchor_epoch), A = 2^24  signed only when selected
//! leaves 2^30 + k·2^16 ..         rare-duty class k, a dense counter region of 2^16 leaves:
//!                                   k = 0 proposer (block, payload envelope)        planned
//!                                   k = 1 proposer preferences                      just in time
//!                                   k = 2 PTC (payload timeliness committee)        planned, gasper-v0 only
//!                                   k = 3 aggregate (aggregate and proof)           planned, gasper-v0 only
//!                                   k = 4 orbit attestation                         planned, orbit-v0 only, off
//!                                                                                   by default
//! leaves 2^31 ..                  none                              PTC window: epoch e at
//!                                                                   2^31 + (e - start_epoch)
//! ```
//!
//! - The one-off region has a fixed leaf per kind ([`OneOff`], [`Layout::one_off_leaf`]): leaf 0 the EIP-8483 proof
//!   of possession, leaf 1 the EIP-8394 deposit proof of possession, leaf 2 the voluntary exit; the leaves
//!   from 3 are spare. The specs verify a signature at any leaf, so the fixed leaves are this layout's rule, not the
//!   chain's. The proof of possession and the exit sign one canonical message each, so a re-sign is idempotent and the
//!   leaf guard refuses any other message. The deposit proof ([`crate::deposit`]) binds the key's deposit configuration
//!   and is signed once: at leaf 1 for a key with none, again only for the identical configuration. A re-bind (a
//!   different configuration) goes to a spare leaf from 3 to [`REBIND_LAST_LEAF`] only behind an explicit flag
//!   ([`crate::steps::Signer::one_off_shares`]); the earlier proof stays valid for whoever holds it, so a re-bind only
//!   helps if it was never published ([`REBIND_WARNING`]).
//! - `anchor_epoch` is the first epoch of the layout, the epoch of the fork that brings post-quantum validator keys. It
//!   is a parameter, not a constant of this crate, because that fork has no epoch yet; every cluster of a network must
//!   pass the same value. A duty before it has no leaf.
//! - A key covers [`Layout::key_ranges`] of its start epoch and lifetime: the one-off leaves, its attestation leaves,
//!   and the first [`Layout::class_leaves`] leaves of the region of each class of [`Layout::classes`] (by default every
//!   class of the layout, with [`default_class_leaves`] of the lifetime each: 2^14 for 3 years, 1,024 for 8 weeks, from
//!   2^8 to 2^16). A key can omit a class; a duty of an omitted class is
//!   refused. The caller computes the start epoch, for example from the hashed timestamp of the cluster definition, so
//!   that keys of the same cluster do not all expire at once. [`MAINNET_LIFETIME_EPOCHS`] (about 3 years) and
//!   [`DEVNET_LIFETIME_EPOCHS`] (about 8 weeks) are the usual lifetimes.
//! - Each leaf is a one-time key that the ceremony builds, at the same MPC cost wherever it is. The regions are
//!   power-of-two aligned and far apart; the unaligned edges of the attestation window add only public surrogate
//!   hashes (`ranges` module).
//!
//! # orbit-v0
//!
//! pq-orbit has two attesting roles, which [`Role`] names: a **core** validator attests every epoch, an **orbit**
//! validator only in the epochs in which it is drawn into the orbit. A validator moves between them as the core is
//! updated each epoch (balance, tie-breaking, churn), so the role describes a validator when its key is made, not a
//! lasting entitlement. In orbit-v0 every key, of either role, has the epoch-indexed attestation window of gasper-v0,
//! and a validator signs the leaf of an epoch only in an epoch that it is selected to attest: an unused epoch costs a
//! leaf, and promotions, demotions and a small candidate pool need nothing else.
//!
//! The counted attestation class ([`RareClass::Attestation`], class 4) stays in the layout, for keys that trade the
//! window for a counter, but it is off by default for both roles; [`Layout::with_classes`] or
//! [`Layout::with_class_leaves`] enables it. A key that counts its attestations runs out when its selections exceed
//! the class: with `C` candidates for an orbit of 1,024 a validator expects `min(1, 1024 / C)` draws an epoch, and
//! with `C <= 1024` it is drawn every epoch. Izar has no aggregation, so orbit-v0 has no aggregate class.
//!
//! orbit-v0's classes at v1.7.5 (`PTC_SIZE` 64, core 5,120) depend on the network the key is made for ([`Profile`],
//! [`Layout::orbit_v0_plan`]): a proposer and a preferences class sized from the proposal rate of a maximum-balance
//! validator on a large network ([`mainnet_counted_class_leaves`]: 378 leaves each for 8 weeks, 7,387 for 3 years), or
//! from the 8-week paces of a small devnet ([`orbit_class_leaves`]: 4,096 and 2,048), where rare duties are far more
//! frequent. Both profiles have a **PTC window** of one leaf per epoch of the key ([`ptc_window_leaves`],
//! [`Layout::ptc_leaf`]) in its own region from [`PTC_WINDOW_BASE`]: the leaf of epoch `e` is
//! `PTC_WINDOW_BASE + (e − start_epoch)`, with no counter, for a key of any lifetime. A validator holds at most one PTC
//! seat per epoch whatever the sizes, and a core validator holds one in about 28 % of epochs at v1.7.5 (about 3,580 in
//! 8 weeks, 70,000 in 3 years), more on small networks, so a counter class would run out. A cluster that wants smaller,
//! faster keys uses [`ORBIT_V0_MINIMAL`]: the same regions without the PTC window, so its keys never vote in the PTC,
//! which earns no rewards.
//!
//! A leaf guard ([`crate::guard`]) keeps a window of 64 leaves per partition, so attestations may complete out of order
//! within 64 epochs, and counted duties within 64 duties.
//!
//! # Rare duties
//!
//! A rare duty takes the next leaf of its class: `base + counter`, where `counter` is the count of leaves of the class
//! that the validator's earlier duties took. The counter only grows; a leaf that a duty took and did not sign (a missed
//! or failed duty) is skipped, never reused. The operators must agree on the counters. Each class is one of two kinds,
//! and the two never mix:
//!
//! - **Planned** classes (proposer, PTC, aggregate, orbit attestation) have duties that the beacon state assigns ahead:
//!   the proposer lookahead, the PTC seats, the aggregator selection and the orbit of an epoch. [`Layout::plan`] gives
//!   their leaves from the set of the duties of a planning period, sorted canonically by slot and kind, so operators
//!   with the same set get the same leaves whatever order they learned them in. A planned duty never takes a leaf in
//!   signing order.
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
//! times fewer validators again, with a larger key. The expected counts are linear in `L`, so the default scales with
//! the lifetime ([`default_class_leaves`]): the next power of two of `ceil(L × 2^14 / 246,544)`, at least 2^8 and at most
//! 2^16, which keeps the same margin at the same `N`. Fewer validators (after consolidation) mean more rare duties per
//! validator: pick `class_leaves` for the expected validator count ([`Layout::with_classes`] overrides the default). A
//! class that runs out refuses its duty; the key must be rotated before that. A devnet of few validators has more rare
//! duties per validator: raise `class_leaves` for it if 1,024 per class over 8 weeks is not enough.
//!
//! A 3-year gasper-v0 key with all four classes has 256 + 246,544 + 4 × 16,384 = 312,336 leaves (about 2^18.25): 1.27
//! times an attestation-only key. An 8-week key ([`DEVNET_LIFETIME_EPOCHS`]) has 256 + 12,600 + 4 × 1,024 = 16,952
//! leaves at its default class size, against 78,392 at 2^14 per class. An orbit-v0 key of either role has the one-offs,
//! the attestation window, the two counted classes and the PTC window: for 8 weeks 16 + 12,600 + 378 + 378 + 12,600 =
//! 25,972 leaves under the mainnet profile and 16 + 12,600 + 4,096 + 2,048 + 12,600 = 31,360 under the devnet one; for
//! 3 years 16 + 246,544 + 2 × 7,387 + 246,544 = 507,878 (mainnet). Without the PTC window, subtract the lifetime.

use crate::ranges::Ranges;

/// The name of the layout for the consensus-specs `pq` branch (Gasper, every validator attests every epoch).
pub const GASPER_V0: &str = "gasper-v0";

/// The name of the layout for the consensus-specs `pq-orbit` branch (core and orbit attesters, no aggregation).
pub const ORBIT_V0: &str = "orbit-v0";

/// The name of orbit-v0 without the PTC window: the same regions, and keys that never vote in the payload timeliness
/// committee (which earns no rewards), about half the leaves. A cluster chooses it to make keys faster.
pub const ORBIT_V0_MINIMAL: &str = "orbit-v0-minimal";

/// The leaf of the proof of possession (EIP-8483), a canonical message.
pub const POP_LEAF: u32 = 0;

/// The leaf of the EIP-8394 deposit proof of possession ([`crate::deposit`]), signed once.
pub const DEPOSIT_PROOF_LEAF: u32 = 1;

/// The leaf of the voluntary exit, a canonical message.
pub const EXIT_LEAF: u32 = 2;

/// The first spare one-off leaf.
pub const FIRST_SPARE_LEAF: u32 = 3;

/// The last leaf that a re-bind of the deposit proof may take, in both layouts: the one-offs of orbit-v0 end here,
/// and in gasper-v0 a leaf of 64 or more would slide the 64-leaf window of the leaf guard past the fixed leaves.
pub const REBIND_LAST_LEAF: u32 = ORBIT_ONE_OFF_END - 1;

/// What a re-bind of the deposit proof warns: the earlier proof is not revoked.
pub const REBIND_WARNING: &str = "a re-bind does not revoke the earlier deposit proof: while the key is unused, \
     whoever holds the earlier proof can deposit or preregister its configuration, which then binds the key for good \
     (a preregistration needs no ETH and names no payer); a re-bind only helps if the earlier proof was never \
     published";

/// A kind of one-off message, each at a fixed leaf of the one-off region.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OneOff {
    /// The EIP-8483 registration proof of possession, at [`POP_LEAF`].
    ProofOfPossession,
    /// The EIP-8394 deposit proof of possession, at [`DEPOSIT_PROOF_LEAF`].
    DepositProof,
    /// The voluntary exit, at [`EXIT_LEAF`].
    Exit,
    /// The spare leaf `FIRST_SPARE_LEAF + n`.
    Spare(u32),
}

impl OneOff {
    /// The leaf of the one-off, whatever the layout; `None` for a spare past the leaves of the tree.
    pub fn leaf(self) -> Option<u32> {
        match self {
            OneOff::ProofOfPossession => Some(POP_LEAF),
            OneOff::DepositProof => Some(DEPOSIT_PROOF_LEAF),
            OneOff::Exit => Some(EXIT_LEAF),
            OneOff::Spare(n) => FIRST_SPARE_LEAF.checked_add(n),
        }
    }

    /// The one-off of `leaf`, a spare for a leaf from [`FIRST_SPARE_LEAF`].
    pub fn of_leaf(leaf: u32) -> OneOff {
        match leaf {
            POP_LEAF => OneOff::ProofOfPossession,
            DEPOSIT_PROOF_LEAF => OneOff::DepositProof,
            EXIT_LEAF => OneOff::Exit,
            _ => OneOff::Spare(leaf - FIRST_SPARE_LEAF),
        }
    }
}

/// The end of the one-off leaves of the layout named `name`, if this crate knows it.
pub fn one_off_end_of(name: &str) -> Option<u32> {
    match name {
        GASPER_V0 => Some(GASPER_ONE_OFF_END),
        ORBIT_V0 | ORBIT_V0_MINIMAL => Some(ORBIT_ONE_OFF_END),
        _ => None,
    }
}

/// The end of the one-off leaves of gasper-v0, `0..GASPER_ONE_OFF_END` with the proof of possession.
pub const GASPER_ONE_OFF_END: u32 = 1 << 8;

/// The end of the one-off leaves of orbit-v0, `0..ORBIT_ONE_OFF_END` with the proof of possession.
pub const ORBIT_ONE_OFF_END: u32 = 1 << 4;

/// `A`, the leaf of the attestation of `anchor_epoch`.
pub const ATTESTATION_BASE: u32 = 1 << 24;

/// The first rare-duty leaf, and the end of the attestation region.
pub const RARE_BASE: u32 = 1 << 30;

/// The size of the region of each rare-duty class, a power of two.
pub const CLASS_REGION: u32 = 1 << 16;

/// The first leaf of orbit-v0's PTC window, past the class regions: epoch `e` of a key at
/// `PTC_WINDOW_BASE + (e − start_epoch)`. Its own region, the upper half of the tree, holds a window of any lifetime
/// the attestation region allows, so long keys keep their PTC window.
pub const PTC_WINDOW_BASE: u32 = 1 << 31;

/// The count of leaves of each rare-duty class that a key of [`MAINNET_LIFETIME_EPOCHS`] covers by default; the default
/// of other lifetimes scales from it ([`default_class_leaves`]).
pub const MAINNET_CLASS_LEAVES: u32 = 1 << 14;

/// The least default count of leaves of a class, for short lifetimes.
pub const MIN_CLASS_LEAVES: u32 = 1 << 8;

/// A key lifetime of about 3 years, in epochs of 6.4 minutes.
pub const MAINNET_LIFETIME_EPOCHS: u64 = 246_544;

/// A key lifetime of about 8 weeks for devnets, in epochs of 6.4 minutes.
pub const DEVNET_LIFETIME_EPOCHS: u64 = 12_600;

/// The default count of leaves of each rare-duty class (the orbit attestations among them) of a key of
/// `lifetime_epochs`: [`MAINNET_CLASS_LEAVES`] scaled by the lifetime, `ceil(lifetime × 2^14 / 246,544)`, rounded up to a
/// power of two, from [`MIN_CLASS_LEAVES`] to [`CLASS_REGION`]. That is 2^14 for 3 years and 1,024 for the devnet
/// lifetime of 12,600 epochs.
pub const fn default_class_leaves(lifetime_epochs: u64) -> u32 {
    let scaled = (lifetime_epochs as u128 * MAINNET_CLASS_LEAVES as u128).div_ceil(MAINNET_LIFETIME_EPOCHS as u128);
    if scaled <= MIN_CLASS_LEAVES as u128 {
        MIN_CLASS_LEAVES
    } else if scaled >= CLASS_REGION as u128 {
        CLASS_REGION
    } else {
        (scaled as u32).next_power_of_two()
    }
}

/// The family of a layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// [`GASPER_V0`].
    Gasper,
    /// [`ORBIT_V0`], for a validator of the role.
    Orbit(Role),
}

/// The attesting role of a validator under pq-orbit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// Attests every epoch: epoch-indexed attestation leaves.
    Core,
    /// Attests in the epochs of its orbit, known two epochs ahead: the planned attestation class.
    Orbit,
}

/// The classes of counted duties, each with a counter region of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RareClass {
    /// Block proposals and payload envelopes.
    Proposer = 0,
    /// Proposer preferences.
    Preferences = 1,
    /// Payload timeliness committee attestations.
    Ptc = 2,
    /// Aggregates and proofs (gasper-v0).
    Aggregate = 3,
    /// The attestations of an orbit validator (orbit-v0).
    Attestation = 4,
}

/// The count of classes.
pub const CLASSES: usize = 5;

/// All classes, in the order of their counters.
pub const ALL_CLASSES: [RareClass; CLASSES] = [
    RareClass::Proposer,
    RareClass::Preferences,
    RareClass::Ptc,
    RareClass::Aggregate,
    RareClass::Attestation,
];

/// How the duties of a class get their leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Allocation {
    /// Assigned ahead by the beacon state: leaves from the canonical plan of a period, [`Layout::plan`].
    Planned,
    /// Not assigned ahead: leaves in agreed signing order, [`Layout::allocate`].
    JustInTime,
    /// One leaf per epoch of the key, fixed by the epoch ([`Layout::ptc_leaf`]): the PTC of orbit-v0. No counter.
    EpochWindow,
}

impl RareClass {
    /// The first leaf of the region of the class.
    pub fn base(self) -> u32 {
        RARE_BASE + self as u32 * CLASS_REGION
    }

    pub fn allocation(self) -> Allocation {
        match self {
            RareClass::Preferences => Allocation::JustInTime,
            _ => Allocation::Planned,
        }
    }
}

/// The kinds of counted duties.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DutyKind {
    Proposal,
    PayloadEnvelope,
    ProposerPreferences,
    Ptc,
    Aggregate,
    /// The attestation of an orbit validator; its slot is the first slot of its epoch.
    Attestation,
}

impl DutyKind {
    pub fn class(self) -> RareClass {
        match self {
            DutyKind::Proposal | DutyKind::PayloadEnvelope => RareClass::Proposer,
            DutyKind::ProposerPreferences => RareClass::Preferences,
            DutyKind::Ptc => RareClass::Ptc,
            DutyKind::Aggregate => RareClass::Aggregate,
            DutyKind::Attestation => RareClass::Attestation,
        }
    }
}

/// A counted duty: the slot that it is for and its kind. Duties sort by slot, then kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Duty {
    pub slot: u64,
    pub kind: DutyKind,
}

/// The counter of each class, in the order of [`ALL_CLASSES`]: the leaves of the class that earlier duties took.
pub type Counters = [u32; CLASSES];

/// The proposer class of an orbit-v0 key of [`DEVNET_LIFETIME_EPOCHS`]: 4,096 leaves, 2,048 proposals (block and
/// payload envelope) in 8 weeks. It covers equal-balance networks down to about 200 validators, and it sets the pace of
/// the paced proposer counter, so the pause of proposals after a signer's recovery fence (about 25 epochs).
pub const PROPOSER_PACE_LEAVES: u32 = 1 << 12;

/// The proposer preferences class of an orbit-v0 key of [`DEVNET_LIFETIME_EPOCHS`]: 2,048 leaves.
pub const PREFERENCES_PACE_LEAVES: u32 = 1 << 11;

/// The network sizing of an orbit-v0 key's counted classes (proposer, preferences), chosen from the network the key is
/// made for. Rare duties are far more frequent on a small devnet than on a large network, so one size for both either
/// wastes key generation on large networks or runs out on small ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    /// A large network (mainnet and its public testnets): counted classes sized from the proposal rate of a
    /// maximum-balance validator on [`MAINNET_TOTAL_STAKE_ETH`], with [`MAINNET_PROPOSER_MARGIN`]
    /// ([`mainnet_counted_class_leaves`]).
    Mainnet,
    /// A devnet of few validators: the 8-week paces [`PROPOSER_PACE_LEAVES`] and [`PREFERENCES_PACE_LEAVES`]
    /// ([`orbit_class_leaves`]).
    Devnet,
}

/// The total active stake, in ETH, that [`Profile::Mainnet`] sizes for. A lower total means more proposals per
/// validator: at 25M ETH the margin below falls from 2 to about 1.4.
pub const MAINNET_TOTAL_STAKE_ETH: u64 = 35_000_000;

/// The effective balance, in ETH, of the validator that [`Profile::Mainnet`] sizes for: the Izar maximum (EIP-7251's
/// 2,048 ETH typical consolidated validator gets four times the margin).
pub const MAINNET_SIZING_BALANCE_ETH: u64 = 8_192;

/// The margin of [`Profile::Mainnet`] over the expected count of proposer leaves.
pub const MAINNET_PROPOSER_MARGIN: u64 = 2;

/// The least count of leaves of a counted class, twice the paced counter's burst window of 8 leaves.
pub const MIN_COUNTED_CLASS_LEAVES: u32 = 16;

/// The leaves of a counted class (proposer, preferences) of a [`Profile::Mainnet`] key of `lifetime_epochs`:
///
/// `ceil(MARGIN × 2 × 32 × L × b / S)`, with `MARGIN` = [`MAINNET_PROPOSER_MARGIN`], 2 leaves a proposal (block and
/// payload envelope), 32 slots an epoch, `L` the lifetime, `b` = [`MAINNET_SIZING_BALANCE_ETH`] and `S` =
/// [`MAINNET_TOTAL_STAKE_ETH`] (proposers are drawn by effective balance, EIP-8558), from
/// [`MIN_COUNTED_CLASS_LEAVES`] to [`CLASS_REGION`]. That is 378 leaves for 8 weeks, 2,463 for a year and 7,387 for 3
/// years. The preferences class takes the same size (one leaf per proposal, so twice the margin). Linear in the
/// lifetime, not rounded to a power of two: a class need not be aligned.
pub const fn mainnet_counted_class_leaves(lifetime_epochs: u64) -> u32 {
    let numerator =
        MAINNET_PROPOSER_MARGIN as u128 * 2 * 32 * lifetime_epochs as u128 * MAINNET_SIZING_BALANCE_ETH as u128;
    let leaves = numerator.div_ceil(MAINNET_TOTAL_STAKE_ETH as u128);
    if leaves <= MIN_COUNTED_CLASS_LEAVES as u128 {
        MIN_COUNTED_CLASS_LEAVES
    } else if leaves >= CLASS_REGION as u128 {
        CLASS_REGION
    } else {
        leaves as u32
    }
}

/// The leaves of the counted classes (proposer, preferences) of an orbit-v0 key of `lifetime_epochs` under `profile`.
pub const fn profile_class_leaves(lifetime_epochs: u64, profile: Profile) -> (u32, u32) {
    match profile {
        Profile::Mainnet => {
            let leaves = mainnet_counted_class_leaves(lifetime_epochs);
            (leaves, leaves)
        }
        Profile::Devnet => (
            orbit_class_leaves(lifetime_epochs, PROPOSER_PACE_LEAVES),
            orbit_class_leaves(lifetime_epochs, PREFERENCES_PACE_LEAVES),
        ),
    }
}

/// The leaves of a counted class (proposer, preferences) of an orbit-v0 key of `lifetime_epochs`, from its pace over
/// [`DEVNET_LIFETIME_EPOCHS`] (`pace_leaves`, [`PROPOSER_PACE_LEAVES`] or [`PREFERENCES_PACE_LEAVES`]):
///
/// - from 8 weeks on: the larger of [`default_class_leaves`] and the pace, so 4,096 / 2,048 for 8 weeks and 2^14 / 2^14
///   for 3 years;
/// - shorter keys (test and short devnet keys) keep the 8-week key's leaves per epoch: the next power of two of
///   `ceil(pace × lifetime / 12,600)`, at least 1.
///
/// The size follows from the lifetime alone, so every operator derives the same ranges.
pub const fn orbit_class_leaves(lifetime_epochs: u64, pace_leaves: u32) -> u32 {
    if lifetime_epochs >= DEVNET_LIFETIME_EPOCHS {
        let default = default_class_leaves(lifetime_epochs);
        if default > pace_leaves { default } else { pace_leaves }
    } else {
        let scaled = (lifetime_epochs as u128 * pace_leaves as u128).div_ceil(DEVNET_LIFETIME_EPOCHS as u128) as u32;
        if scaled <= 1 { 1 } else { scaled.next_power_of_two() }
    }
}

/// The leaves of the PTC window of an orbit-v0 key of `lifetime_epochs`: one leaf per epoch of the key, in its own
/// region from [`PTC_WINDOW_BASE`], so a key of any lifetime the attestation region allows has one.
///
/// One leaf per epoch is exact because a validator holds at most one PTC seat per epoch, whatever `PTC_SIZE` and the
/// core size are (consensus-specs v1.7.5, `specs/izar/beacon-chain.md`): Izar's `get_active_validator_indices` returns
/// the attesting set (EIP-8558), so the beacon committees of an epoch partition that set and each attester sits in one
/// slot's committees; `compute_ptc` draws a slot's seats from that slot's committees only (with repeats, the same
/// validator). `PTC_SIZE` went from 32 (v1.7.3) to 64 (v1.7.5) and orb-devnet-2 sweeps its core size without changing
/// this. If a later spec lets a validator sit in two slots' committees of an epoch, two PTC duties of one epoch map to
/// one leaf: the leaf guard refuses the second message (safe), and the window must change
/// (`the_ptc_window_gives_each_epoch_of_the_key_one_leaf` pins this).
pub const fn ptc_window_leaves(lifetime_epochs: u64) -> u32 {
    let max = (RARE_BASE - ATTESTATION_BASE) as u64; // the longest lifetime the attestation region allows
    if lifetime_epochs >= max {
        max as u32
    } else {
        lifetime_epochs as u32
    }
}

/// A layout of [`Kind`] from `anchor_epoch`, with the classes of a key and the count of leaves of each.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub kind: Kind,
    pub anchor_epoch: u64,
    /// The leaves of each class that a key covers, in the order of [`ALL_CLASSES`]: at most [`CLASS_REGION`], but for
    /// orbit-v0's PTC window ([`ptc_window_leaves`]).
    pub class_leaves: [u32; CLASSES],
    /// Whether a key covers each class, in the order of [`ALL_CLASSES`].
    pub classes: [bool; CLASSES],
}

impl Layout {
    /// The gasper-v0 layout with its four classes and, for each, the default leaves of a key of `lifetime_epochs`
    /// ([`default_class_leaves`]).
    pub fn gasper_v0(anchor_epoch: u64, lifetime_epochs: u64) -> Layout {
        Layout::of(Kind::Gasper, anchor_epoch, lifetime_epochs)
    }

    /// The orbit-v0 layout of a validator of `role` at generation, with the epoch-indexed attestation window, the
    /// proposer, preferences and PTC classes, and the leaves of a key of `lifetime_epochs` for each under
    /// [`Profile::Devnet`], the PTC window included ([`Layout::orbit_v0_plan`] with the devnet profile). The orbit
    /// attestation class is off by default for both roles: every validator attests at its epoch leaf, and only when
    /// selected.
    pub fn orbit_v0(anchor_epoch: u64, role: Role, lifetime_epochs: u64) -> Layout {
        Layout::orbit_v0_plan(anchor_epoch, role, lifetime_epochs, Profile::Devnet, true)
    }

    /// The orbit-v0 layout of a key of `lifetime_epochs` made for a network of `profile`: the counted classes of
    /// [`profile_class_leaves`], and the PTC window ([`ptc_window_leaves`]) unless `ptc` is false, which is
    /// [`ORBIT_V0_MINIMAL`] (a cluster that makes smaller keys: they never vote in the PTC). Every operator derives the
    /// same ranges from the same inputs.
    pub fn orbit_v0_plan(anchor_epoch: u64, role: Role, lifetime_epochs: u64, profile: Profile, ptc: bool) -> Layout {
        let mut layout = Layout::of(Kind::Orbit(role), anchor_epoch, lifetime_epochs);
        let (proposer, preferences) = profile_class_leaves(lifetime_epochs, profile);
        layout.class_leaves[RareClass::Proposer as usize] = proposer;
        layout.class_leaves[RareClass::Preferences as usize] = preferences;
        layout.class_leaves[RareClass::Ptc as usize] = if ptc { ptc_window_leaves(lifetime_epochs) } else { 0 };
        layout.classes[RareClass::Ptc as usize] = layout.class_leaves[RareClass::Ptc as usize] > 0;
        layout
    }

    fn of(kind: Kind, anchor_epoch: u64, lifetime_epochs: u64) -> Layout {
        let mut class_leaves = [default_class_leaves(lifetime_epochs); CLASSES];
        if matches!(kind, Kind::Orbit(_)) {
            let (proposer, preferences) = profile_class_leaves(lifetime_epochs, Profile::Devnet);
            class_leaves[RareClass::Proposer as usize] = proposer;
            class_leaves[RareClass::Preferences as usize] = preferences;
            class_leaves[RareClass::Ptc as usize] = ptc_window_leaves(lifetime_epochs);
        }
        let layout = Layout {
            kind,
            anchor_epoch,
            class_leaves,
            classes: [false; CLASSES],
        };
        Layout {
            classes: ALL_CLASSES.map(|class| layout.default_class(class)),
            ..layout
        }
    }

    /// Whether the layout can have `class`: the aggregate class is gasper-v0's, the attestation class orbit-v0's.
    fn allows(&self, class: RareClass) -> bool {
        match class {
            RareClass::Aggregate => self.kind == Kind::Gasper,
            RareClass::Attestation => matches!(self.kind, Kind::Orbit(_)),
            _ => true,
        }
    }

    /// Whether the layout has `class` by default: every class it allows but the orbit attestation counter.
    fn default_class(&self, class: RareClass) -> bool {
        self.allows(class) && class != RareClass::Attestation && self.class_leaves[class as usize] > 0
    }

    /// The first leaf of the region of `class` under this layout: the PTC window of orbit-v0 from [`PTC_WINDOW_BASE`],
    /// every other class from [`RareClass::base`].
    pub fn class_base(&self, class: RareClass) -> u32 {
        match (self.kind, class) {
            (Kind::Orbit(_), RareClass::Ptc) => PTC_WINDOW_BASE,
            _ => class.base(),
        }
    }

    /// How the duties of `class` get their leaves under this layout: the PTC of orbit-v0 is an epoch window
    /// ([`Layout::ptc_leaf`]), every other class as [`RareClass::allocation`].
    pub fn allocation(&self, class: RareClass) -> Allocation {
        match (self.kind, class) {
            (Kind::Orbit(_), RareClass::Ptc) => Allocation::EpochWindow,
            _ => class.allocation(),
        }
    }

    /// The leaf of the PTC duty of `epoch` of an orbit-v0 key that starts at `start_epoch`:
    /// `PTC_WINDOW_BASE + (epoch − start)`,
    /// one leaf per epoch of the key (at most one PTC seat per validator per epoch, [`ptc_window_leaves`]). It refuses
    /// a key without the PTC window, a gasper-v0 layout (counted PTC), an epoch before the start and one past the window.
    pub fn ptc_leaf(&self, epoch: u64, start_epoch: u64) -> Result<u32, String> {
        if self.allocation(RareClass::Ptc) != Allocation::EpochWindow {
            return Err(format!("{} counts its PTC duties; it has no PTC window", self.id()));
        }
        if !self.has_class(RareClass::Ptc) {
            return Err("the key has no PTC window".into());
        }
        let since = epoch
            .checked_sub(start_epoch)
            .ok_or_else(|| format!("epoch {epoch} is before the key's start epoch {start_epoch}"))?;
        match since < self.limit(RareClass::Ptc) as u64 {
            true => Ok(PTC_WINDOW_BASE + since as u32),
            false => Err(format!("epoch {epoch} is past the PTC window of the key")),
        }
    }

    /// The layout with `class_leaves` leaves, a power of two up to [`CLASS_REGION`], for each class of `classes`, the
    /// orbit attestation class among them, and no other class. A class that the layout does not have is refused.
    pub fn with_classes(self, class_leaves: u32, classes: &[RareClass]) -> Result<Layout, String> {
        if !class_leaves.is_power_of_two() || class_leaves > CLASS_REGION {
            return Err(format!(
                "the leaves of a class are a power of two up to {CLASS_REGION}, not {class_leaves}"
            ));
        }
        if let Some(class) = classes.iter().find(|&&class| !self.allows(class)) {
            return Err(format!("{} has no {class:?} class", self.id()));
        }
        Ok(Layout {
            class_leaves: ALL_CLASSES.map(|class| match classes.contains(&class) {
                true => class_leaves,
                false => self.class_leaves[class as usize],
            }),
            classes: ALL_CLASSES.map(|class| classes.contains(&class)),
            ..self
        })
    }

    /// The layout with `class` covered by `leaves` leaves, 1 to [`CLASS_REGION`], the other classes as they are. A
    /// class that the layout does not have is refused.
    pub fn with_class_leaves(self, class: RareClass, leaves: u32) -> Result<Layout, String> {
        let max = match self.allocation(class) {
            Allocation::EpochWindow => RARE_BASE - ATTESTATION_BASE,
            _ => CLASS_REGION,
        };
        if !(1..=max).contains(&leaves) {
            return Err(format!("the leaves of a class are 1 to {max}, not {leaves}"));
        }
        if !self.allows(class) {
            return Err(format!("{} has no {class:?} class", self.id()));
        }
        let (mut class_leaves, mut classes) = (self.class_leaves, self.classes);
        class_leaves[class as usize] = leaves;
        classes[class as usize] = true;
        Ok(Layout {
            class_leaves,
            classes,
            ..self
        })
    }

    /// The name of the layout.
    pub fn id(&self) -> &'static str {
        match self.kind {
            Kind::Gasper => GASPER_V0,
            Kind::Orbit(_) if self.has_class(RareClass::Ptc) => ORBIT_V0,
            Kind::Orbit(_) => ORBIT_V0_MINIMAL,
        }
    }

    /// The end of the one-off leaves, `0..end` with the proof of possession.
    pub fn one_off_end(&self) -> u32 {
        match self.kind {
            Kind::Gasper => GASPER_ONE_OFF_END,
            Kind::Orbit(_) => ORBIT_ONE_OFF_END,
        }
    }

    /// Whether the key covers `class`.
    pub fn has_class(&self, class: RareClass) -> bool {
        self.classes[class as usize]
    }

    /// The fixed leaf of the one-off `kind`, refusing a spare past the one-off region of the layout.
    pub fn one_off_leaf(&self, kind: OneOff) -> Result<u32, String> {
        match kind.leaf().filter(|&leaf| leaf < self.one_off_end()) {
            Some(leaf) => Ok(leaf),
            None => Err(format!(
                "{kind:?} is past the one-off leaves of {}, 0 to {}",
                self.id(),
                self.one_off_end() - 1
            )),
        }
    }

    /// The epochs since the anchor, refusing an epoch before it.
    fn since_anchor(&self, epoch: u64) -> Result<u64, String> {
        epoch
            .checked_sub(self.anchor_epoch)
            .ok_or_else(|| format!("epoch {epoch} is before the anchor epoch {}", self.anchor_epoch))
    }

    /// The leaf of the attestation of `epoch`, `A + (epoch - anchor_epoch)`, below the rare-duty regions, for every
    /// layout and role: under orbit-v0 a validator signs at it only in the epochs that it is selected to attest.
    pub fn attestation_leaf(&self, epoch: u64) -> Result<u32, String> {
        self.epoch_leaf(epoch)
    }

    fn epoch_leaf(&self, epoch: u64) -> Result<u32, String> {
        let leaf = self.since_anchor(epoch)?.checked_add(ATTESTATION_BASE as u64);
        match leaf.filter(|&leaf| leaf < RARE_BASE as u64) {
            Some(leaf) => Ok(leaf as u32),
            None => Err(format!("epoch {epoch} is past the attestation region")),
        }
    }

    /// The count of leaves of `class` that a key covers, if it covers the class.
    pub fn limit(&self, class: RareClass) -> u32 {
        self.class_leaves[class as usize]
    }

    /// The leaf of the duty of `class` that takes the counter value `counter`, within the leaves of the class that a
    /// key covers.
    pub fn rare_leaf(&self, class: RareClass, counter: u32) -> Result<u32, String> {
        if !self.has_class(class) {
            return Err(format!("the key has no {class:?} class"));
        }
        match counter < self.limit(class) {
            true => Ok(self.class_base(class) + counter),
            false => Err(format!(
                "the {class:?} class has used its {} leaves; rotate the key",
                self.limit(class)
            )),
        }
    }

    /// The leaves of a key that starts at `start_epoch` and lasts `lifetime` epochs: the one-off leaves, the
    /// attestation leaves `A + (start - anchor) ..` of its epochs, and the first leaves of the region of each class of
    /// the key ([`Layout::class_leaves`]). It
    /// refuses a start before the anchor, an empty lifetime, and a lifetime past the attestation region.
    pub fn key_ranges(&self, start_epoch: u64, lifetime: u64) -> Result<Ranges, String> {
        if lifetime == 0 {
            return Err("the lifetime is at least one epoch".into());
        }
        let last_epoch = start_epoch
            .checked_add(lifetime - 1)
            .ok_or("the lifetime overflows the epochs")?;
        let attestations = vec![(self.epoch_leaf(start_epoch)?, self.epoch_leaf(last_epoch)?)];
        let rare = ALL_CLASSES
            .into_iter()
            .filter(|&class| self.has_class(class))
            .map(|class| (self.class_base(class), self.class_base(class) + self.limit(class) - 1));
        Ranges::new([vec![(POP_LEAF, self.one_off_end() - 1)], attestations, rare.collect()].concat())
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
                if self.allocation(class) != allocation {
                    return Err(format!(
                        "a {:?} duty is of the {:?} class {class:?}, not {allocation:?}",
                        duty.kind,
                        self.allocation(class)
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

/// The boundaries of the logical regions of the layouts: the start of the attestation region, of each class region, the
/// end of the last one and the start of orbit-v0's PTC window. Below the first are the one-offs.
fn region_boundaries() -> impl Iterator<Item = u64> {
    let classes = (0..=CLASSES as u64).map(|k| u64::from(RARE_BASE) + k * u64::from(CLASS_REGION));
    std::iter::once(u64::from(ATTESTATION_BASE))
        .chain(classes)
        .chain(std::iter::once(u64::from(PTC_WINDOW_BASE)))
}

/// The partitions of the leaves of `ranges` by logical region: each range split at every region boundary inside it, so
/// a partition never spans the one-offs, the attestation region or two classes, whatever the canonical form merges.
/// Two adjacent full classes are one range of the key and two partitions. A leaf guard keeps one record per
/// partition, so a recovery fence or the window of one class never moves another. Ascending.
pub fn partitions(ranges: &Ranges) -> Vec<(u32, u32)> {
    let mut partitions = Vec::new();
    for &(first, last) in ranges.as_slice() {
        let mut start = u64::from(first);
        for boundary in region_boundaries().filter(|&b| b > u64::from(first) && b <= u64::from(last)) {
            partitions.push((start as u32, (boundary - 1) as u32));
            start = boundary;
        }
        partitions.push((start as u32, last));
    }
    partitions
}

/// Fails unless the leaves of `ranges` fit the layout `name` ([`check_key_ranges`]), and a key of [`ORBIT_V0_MINIMAL`]
/// covers no leaf of the PTC window, the check before a key of a named layout is generated.
pub fn check_layout_ranges(name: &str, ranges: &Ranges) -> Result<(), String> {
    one_off_end_of(name).ok_or_else(|| format!("the layout {name:?} is not known"))?;
    check_key_ranges(ranges)?;
    if name == ORBIT_V0_MINIMAL && ranges.as_slice().iter().any(|&(_, last)| last >= PTC_WINDOW_BASE) {
        return Err(format!("a key of {ORBIT_V0_MINIMAL} has no PTC window"));
    }
    Ok(())
}

/// Fails unless the leaves of `ranges` fit the regions of the layouts, the check before a key is generated: every
/// partition ([`partitions`]) is in one region, the one-offs start at the proof of possession and end below
/// [`GASPER_ONE_OFF_END`], a class partition starts at the base of its class (a counter takes leaves from the base),
/// a PTC window partition starts at [`PTC_WINDOW_BASE`], and no leaf lies between the regions.
pub fn check_key_ranges(ranges: &Ranges) -> Result<(), String> {
    for (first, last) in partitions(ranges) {
        let refuse = |why: &str| Err(format!("the leaf range [{first}, {last}] {why}"));
        if last < ATTESTATION_BASE {
            if first != POP_LEAF || last >= GASPER_ONE_OFF_END {
                return refuse("is not a prefix of the one-off leaves");
            }
        } else if first >= ATTESTATION_BASE && last < RARE_BASE {
            // Any epochs of the attestation region.
        } else if first >= PTC_WINDOW_BASE {
            if first != PTC_WINDOW_BASE {
                return refuse("does not start at the base of the PTC window");
            }
        } else if first >= RARE_BASE {
            let class = (first - RARE_BASE) / CLASS_REGION;
            if class as usize >= CLASSES {
                return refuse("is past the class regions");
            }
            if first != RARE_BASE + class * CLASS_REGION {
                return refuse("does not start at the base of its class");
            }
        } else {
            return refuse("is outside the regions of the layouts");
        }
    }
    Ok(())
}

/// The regions do not overlap, and the last one ends within `MAX_KEYS` leaves of the tree.
const _: () = assert!(POP_LEAF < ORBIT_ONE_OFF_END && ORBIT_ONE_OFF_END <= GASPER_ONE_OFF_END);
const _: () = assert!(GASPER_ONE_OFF_END <= ATTESTATION_BASE && ATTESTATION_BASE < RARE_BASE);
const _: () = assert!(RARE_BASE as u64 + CLASSES as u64 * CLASS_REGION as u64 <= PTC_WINDOW_BASE as u64);
const _: () = assert!(PTC_WINDOW_BASE as u64 + (RARE_BASE - ATTESTATION_BASE) as u64 <= 1 << 32);
const _: () = assert!(RARE_BASE.is_multiple_of(CLASS_REGION) && MIN_CLASS_LEAVES <= MAINNET_CLASS_LEAVES);
const _: () = assert!(MAINNET_CLASS_LEAVES <= CLASS_REGION && MIN_CLASS_LEAVES.is_power_of_two());

#[cfg(test)]
mod tests {
    use crate::layout::*;

    const ANCHOR: u64 = 500_000;
    /// The lifetime of the layouts of the tests, whose classes have 2^14 leaves by default.
    const LIFE: u64 = MAINNET_LIFETIME_EPOCHS;

    const GASPER_CLASSES: [RareClass; 4] = [
        RareClass::Proposer,
        RareClass::Preferences,
        RareClass::Ptc,
        RareClass::Aggregate,
    ];

    fn duty(kind: DutyKind, slot: u64) -> Duty {
        Duty { slot, kind }
    }

    #[test]
    fn a_key_covers_the_reserved_leaves_its_attestation_window_and_a_prefix_of_each_rare_class() {
        let layout = Layout::gasper_v0(ANCHOR, LIFE);
        assert_eq!(layout.id(), "gasper-v0");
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
        for class in GASPER_CLASSES {
            assert!(ranges.contains(layout.rare_leaf(class, 0).unwrap()));
            assert!(ranges.contains(layout.rare_leaf(class, (1 << 14) - 1).unwrap()));
            assert!(layout.rare_leaf(class, 1 << 14).is_err());
            assert!(!ranges.contains(class.base() + (1 << 14)));
        }
        // The same inputs give the same ranges.
        assert_eq!(layout.key_ranges(ANCHOR + 1000, 64).unwrap(), ranges);
        // The whole region of each class: the four regions touch and merge into one range.
        let full = Layout::gasper_v0(ANCHOR, LIFE)
            .with_classes(1 << 16, &GASPER_CLASSES)
            .unwrap();
        let ranges = full.key_ranges(ANCHOR, 1).unwrap();
        assert_eq!(ranges.as_slice()[2], (RARE_BASE, RARE_BASE + 4 * (1 << 16) - 1));
        assert!(
            Layout::gasper_v0(ANCHOR, LIFE)
                .with_classes(1 << 17, &GASPER_CLASSES)
                .is_err()
        );
        assert!(
            Layout::gasper_v0(ANCHOR, LIFE)
                .with_classes(3, &GASPER_CLASSES)
                .is_err()
        );
    }

    #[test]
    fn a_key_without_the_aggregate_class_omits_its_region_and_refuses_its_duties() {
        let classes = [RareClass::Proposer, RareClass::Preferences, RareClass::Ptc];
        let layout = Layout::gasper_v0(ANCHOR, LIFE).with_classes(1 << 14, &classes).unwrap();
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
        let ranges = Layout::gasper_v0(ANCHOR, LIFE).key_ranges(ANCHOR, epochs).unwrap();
        assert_eq!(ranges.count(), 256 + 246_544 + 4 * 16_384);
        assert_eq!(ranges.count(), 312_336);
    }

    /// The vectors of `default_class_leaves`, which charon's `eth2util/dvlayout` mirrors.
    #[test]
    fn the_default_class_leaves_scale_with_the_lifetime() {
        for (lifetime, leaves) in [
            (0, 256),
            (1, 256),
            (3_852, 256),
            (3_853, 512),
            (DEVNET_LIFETIME_EPOCHS, 1_024),
            (MAINNET_LIFETIME_EPOCHS / 2, 8_192),
            (MAINNET_LIFETIME_EPOCHS, 16_384),
            (MAINNET_LIFETIME_EPOCHS + 1, 32_768),
            (2 * MAINNET_LIFETIME_EPOCHS, 32_768),
            (4 * MAINNET_LIFETIME_EPOCHS - 1, 65_536),
            (4 * MAINNET_LIFETIME_EPOCHS, 65_536),
            (u64::MAX, 65_536),
        ] {
            assert_eq!(default_class_leaves(lifetime), leaves, "lifetime {lifetime}");
        }
    }

    #[test]
    fn a_devnet_key_has_classes_of_1024_leaves() {
        let layout = Layout::gasper_v0(ANCHOR, DEVNET_LIFETIME_EPOCHS);
        assert_eq!(layout.class_leaves, [1_024; CLASSES]);
        let ranges = layout.key_ranges(ANCHOR, DEVNET_LIFETIME_EPOCHS).unwrap();
        assert_eq!(ranges.count(), 256 + 12_600 + 4 * 1_024);
        assert_eq!(ranges.count(), 16_952);
        assert!(layout.rare_leaf(RareClass::Proposer, 1_023).is_ok());
        assert!(layout.rare_leaf(RareClass::Proposer, 1_024).is_err());

        // An orbit-v0 key of either role: the epoch window, proposer 4,096, preferences 2,048 and the PTC window.
        for role in [Role::Core, Role::Orbit] {
            let orbit = Layout::orbit_v0(ANCHOR, role, DEVNET_LIFETIME_EPOCHS);
            assert_eq!(orbit.limit(RareClass::Proposer), 4_096);
            assert_eq!(orbit.limit(RareClass::Preferences), 2_048);
            assert_eq!(orbit.limit(RareClass::Ptc), 12_600);
            let count = orbit.key_ranges(ANCHOR, DEVNET_LIFETIME_EPOCHS).unwrap().count();
            assert_eq!(count, 16 + 12_600 + 4_096 + 2_048 + 12_600);
            assert_eq!(count, 31_360);
        }

        // An override keeps its size whatever the lifetime.
        let wide = layout.with_classes(1 << 14, &GASPER_CLASSES).unwrap();
        assert_eq!(wide.key_ranges(ANCHOR, DEVNET_LIFETIME_EPOCHS).unwrap().count(), 78_392);
    }

    #[test]
    fn epochs_before_the_anchor_and_lifetimes_past_the_attestation_region_are_refused() {
        let layout = Layout::gasper_v0(ANCHOR, LIFE);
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
        assert!(Layout::gasper_v0(0, LIFE).attestation_leaf(u64::MAX).is_err());
    }

    #[test]
    fn a_plan_is_canonical_for_a_set_of_planned_duties_and_refuses_a_just_in_time_one() {
        let layout = Layout::gasper_v0(ANCHOR, LIFE)
            .with_classes(4, &GASPER_CLASSES)
            .unwrap();
        let duties = [
            duty(DutyKind::Aggregate, 33),
            duty(DutyKind::PayloadEnvelope, 40),
            duty(DutyKind::Ptc, 35),
            duty(DutyKind::Proposal, 40),
            duty(DutyKind::Aggregate, 33),
        ];
        let (planned, counters) = layout.plan(&[0, 0, 0, 2, 0], &duties).unwrap();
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
        assert_eq!(counters, [2, 0, 1, 3, 0]);
        // Any order of the same set gives the same plan.
        let mut reversed = duties.to_vec();
        reversed.reverse();
        assert_eq!(layout.plan(&[0, 0, 0, 2, 0], &reversed).unwrap(), (planned, counters));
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
        let layout = Layout::gasper_v0(ANCHOR, LIFE)
            .with_classes(4, &GASPER_CLASSES)
            .unwrap();
        let f = RareClass::Preferences.base();
        let signing = [
            duty(DutyKind::ProposerPreferences, 96),
            duty(DutyKind::ProposerPreferences, 64),
        ];
        let (allocated, counters) = layout.allocate(&[5, 1, 0, 0, 0], &signing).unwrap();
        assert_eq!(allocated, [(signing[0], f + 1), (signing[1], f + 2)]);
        assert_eq!(counters, [5, 3, 0, 0, 0]);
        // The order is the signing order: reversed, the leaves swap.
        let (swapped, _) = layout.allocate(&[5, 1, 0, 0, 0], &[signing[1], signing[0]]).unwrap();
        assert_eq!(swapped, [(signing[1], f + 1), (signing[0], f + 2)]);
        assert!(
            layout
                .allocate(&counters, &[signing[0], duty(DutyKind::Ptc, 70)])
                .is_err()
        );
        let (_, counters) = layout.allocate(&counters, &[signing[0]]).unwrap();
        assert!(layout.allocate(&counters, &[signing[0]]).is_err());
    }

    /// A core validator of orbit-v0 attests at epoch-indexed leaves as in gasper-v0; its key has the 16 one-off leaves
    /// (the fixed proof of possession, deposit proof and exit, then spares) and no aggregate class. It may add the
    /// counted attestation class, whose leaves are apart from the epoch-indexed ones.
    #[test]
    fn a_core_key_of_orbit_v0_has_epoch_indexed_attestations_and_no_aggregate_class() {
        let layout = Layout::orbit_v0(ANCHOR, Role::Core, LIFE);
        assert_eq!(layout.id(), "orbit-v0");
        let ranges = layout.key_ranges(ANCHOR + 1000, 64).unwrap();
        let a = ATTESTATION_BASE + 1000;
        let class = |k: u32| (RARE_BASE + (k << 16), RARE_BASE + (k << 16) + (1 << 14) - 1);
        // A 3-year key (the devnet profile): proposer and preferences of 2^14, and the PTC window of the key's lifetime
        // in its own region past the classes.
        let ptc = (PTC_WINDOW_BASE, PTC_WINDOW_BASE + LIFE as u32 - 1);
        assert_eq!(ranges.as_slice(), [(0, 15), (a, a + 63), class(0), class(1), ptc]);
        assert_eq!(layout.attestation_leaf(ANCHOR + 1000), Ok(a));
        assert_eq!(layout.one_off_leaf(OneOff::ProofOfPossession), Ok(0));
        assert_eq!(layout.one_off_leaf(OneOff::DepositProof), Ok(1));
        assert_eq!(layout.one_off_leaf(OneOff::Exit), Ok(2));
        assert_eq!(layout.one_off_leaf(OneOff::Spare(0)), Ok(3));
        assert_eq!(layout.one_off_leaf(OneOff::Spare(12)), Ok(15));
        assert!(layout.one_off_leaf(OneOff::Spare(13)).is_err());
        assert!(layout.one_off_leaf(OneOff::Spare(u32::MAX)).is_err());
        assert_eq!(OneOff::of_leaf(15), OneOff::Spare(12));
        assert_eq!(OneOff::of_leaf(2), OneOff::Exit);
        assert!(layout.rare_leaf(RareClass::Aggregate, 0).is_err());
        assert!(layout.rare_leaf(RareClass::Attestation, 0).is_err());
        assert!(layout.plan(&[0; CLASSES], &[duty(DutyKind::Aggregate, 3)]).is_err());
        assert!(layout.plan(&[0; CLASSES], &[duty(DutyKind::Attestation, 64)]).is_err());
        assert!(layout.with_classes(1 << 10, &[RareClass::Aggregate]).is_err());
        // A key may cover both attestation schemes.
        let both = layout
            .with_classes(
                1 << 14,
                &[
                    RareClass::Proposer,
                    RareClass::Preferences,
                    RareClass::Ptc,
                    RareClass::Attestation,
                ],
            )
            .unwrap();
        let ranges = both.key_ranges(ANCHOR + 1000, 64).unwrap();
        assert_eq!(
            ranges.as_slice(),
            [
                (0, 15),
                (a, a + 63),
                class(0),
                class(1),
                class(4),
                (PTC_WINDOW_BASE, PTC_WINDOW_BASE + (1 << 14) - 1)
            ]
        );
        assert!(ranges.contains(both.attestation_leaf(ANCHOR + 1063).unwrap()));
        assert!(ranges.contains(both.rare_leaf(RareClass::Attestation, 0).unwrap()));
        // gasper-v0 has the same fixed one-off leaves, spares to 255, and no orbit attestation class.
        let gasper = Layout::gasper_v0(ANCHOR, LIFE);
        assert_eq!(gasper.one_off_leaf(OneOff::Exit), Ok(2));
        assert_eq!(gasper.one_off_leaf(OneOff::Spare(252)), Ok(255));
        assert!(gasper.one_off_leaf(OneOff::Spare(253)).is_err());
        assert_eq!(one_off_end_of("gasper-v0"), Some(256));
        assert_eq!(one_off_end_of("orbit-v0"), Some(16));
        assert_eq!(one_off_end_of("orbit-v0-minimal"), Some(16));
        assert_eq!(one_off_end_of("other"), None);
        assert!(
            Layout::gasper_v0(ANCHOR, LIFE)
                .with_classes(1 << 10, &[RareClass::Attestation])
                .is_err()
        );
    }

    /// Every orbit-v0 key has the epoch window, whatever its role at generation, so a validator promoted to the core
    /// or demoted to the orbit signs at the same leaves. The counted attestation class is off by default, and an
    /// override covers it like any class.
    #[test]
    fn an_orbit_key_of_orbit_v0_attests_by_epoch_and_counts_only_when_its_class_is_enabled() {
        let core = Layout::orbit_v0(ANCHOR, Role::Core, LIFE);
        let orbit = Layout::orbit_v0(ANCHOR, Role::Orbit, LIFE);
        assert_eq!(core.key_ranges(ANCHOR, 100), orbit.key_ranges(ANCHOR, 100));
        assert_eq!(orbit.attestation_leaf(ANCHOR + 7), Ok(ATTESTATION_BASE + 7));
        assert!(!orbit.has_class(RareClass::Attestation));
        assert!(orbit.rare_leaf(RareClass::Attestation, 0).is_err());
        assert!(
            orbit.has_class(RareClass::Ptc),
            "every key of the devnet profile has the PTC window"
        );
        // A key that counts its orbit attestations, sized like the others by one override.
        let o = RareClass::Attestation.base();
        assert_eq!(o, RARE_BASE + (4 << 16));
        let counted = orbit
            .with_classes(1 << 10, &[RareClass::Proposer, RareClass::Ptc, RareClass::Attestation])
            .unwrap();
        assert_eq!(counted.limit(RareClass::Attestation), 1 << 10);
        let ranges = counted.key_ranges(ANCHOR + 5000, 64).unwrap();
        let a = ATTESTATION_BASE + 5000;
        let prefix = |base: u32| (base, base + (1 << 10) - 1);
        assert_eq!(
            ranges.as_slice(),
            [
                (0, 15),
                (a, a + 63),
                prefix(RARE_BASE),
                prefix(o),
                prefix(PTC_WINDOW_BASE)
            ]
        );
        // The orbit of epochs 7 and 9, learned two epochs ahead in any order: one leaf each. A PTC seat takes no counter
        // in orbit-v0 (its epoch window), so the plan refuses it.
        let attest = |epoch: u64| duty(DutyKind::Attestation, 32 * epoch);
        assert!(
            counted
                .plan(&[0, 0, 0, 0, 4], &[attest(9), duty(DutyKind::Ptc, 300)])
                .is_err()
        );
        let (planned, counters) = counted.plan(&[0, 0, 0, 0, 4], &[attest(9), attest(7)]).unwrap();
        assert_eq!(planned, [(attest(7), o + 4), (attest(9), o + 5)]);
        assert_eq!(counters, [0, 0, 0, 0, 6]);
        // One class sized alone; the class refuses once it has used its leaves.
        let sized = counted.with_class_leaves(RareClass::Attestation, 1000).unwrap();
        assert_eq!(sized.rare_leaf(RareClass::Attestation, 999), Ok(o + 999));
        assert!(sized.rare_leaf(RareClass::Attestation, 1000).is_err());
        assert!(sized.plan(&[0, 0, 0, 0, 1000], &[attest(20)]).is_err());
        assert!(sized.allocate(&counters, &[attest(10)]).is_err());
        assert!(orbit.with_class_leaves(RareClass::Attestation, 0).is_err());
        assert!(
            orbit
                .with_class_leaves(RareClass::Attestation, CLASS_REGION + 1)
                .is_err()
        );
        assert!(orbit.with_class_leaves(RareClass::Aggregate, 8).is_err());
        assert!(orbit.key_ranges(ANCHOR - 1, 10).is_err());
    }

    /// The vectors of the orbit-v0 class sizes, which charon's `eth2util/dvlayout` mirrors: the paced proposer and
    /// preferences classes and the PTC window.
    #[test]
    fn the_orbit_v0_class_sizes_follow_the_lifetime() {
        for (lifetime, proposer, preferences, ptc) in [
            (0, 1, 1, 0),
            (8, 4, 2, 8),
            (64, 32, 16, 64),
            (1_000, 512, 256, 1_000),
            (DEVNET_LIFETIME_EPOCHS, 4_096, 2_048, 12_600),
            (25_200, 4_096, 2_048, 25_200),
            (65_536, 8_192, 8_192, 65_536),
            (65_537, 8_192, 8_192, 65_537),
            (MAINNET_LIFETIME_EPOCHS, 16_384, 16_384, 246_544),
        ] {
            assert_eq!(
                orbit_class_leaves(lifetime, PROPOSER_PACE_LEAVES),
                proposer,
                "proposer {lifetime}"
            );
            assert_eq!(
                orbit_class_leaves(lifetime, PREFERENCES_PACE_LEAVES),
                preferences,
                "preferences {lifetime}"
            );
            assert_eq!(ptc_window_leaves(lifetime), ptc, "ptc {lifetime}");
            let layout = Layout::orbit_v0(ANCHOR, Role::Core, lifetime);
            assert_eq!(layout.has_class(RareClass::Ptc), ptc > 0, "ptc class {lifetime}");
        }
        assert_eq!(
            Layout::gasper_v0(ANCHOR, DEVNET_LIFETIME_EPOCHS).limit(RareClass::Ptc),
            1_024
        );
    }

    /// The vectors of the mainnet profile, which charon's `eth2util/dvlayout` mirrors: `ceil(2 × 2 × 32 × L × 8,192 /
    /// 35,000,000)` leaves for proposer and preferences alike, linear in the lifetime, from 16 to 2^16.
    #[test]
    fn the_mainnet_profile_sizes_the_counted_classes_from_the_proposal_rate() {
        for (lifetime, leaves) in [
            (1, 16),
            (500, 16),
            (DEVNET_LIFETIME_EPOCHS, 378),
            (82_181, 2_463),
            (MAINNET_LIFETIME_EPOCHS, 7_387),
            (10_000_000, CLASS_REGION),
        ] {
            assert_eq!(mainnet_counted_class_leaves(lifetime), leaves, "mainnet {lifetime}");
            assert_eq!(profile_class_leaves(lifetime, Profile::Mainnet), (leaves, leaves));
        }
        // The expected leaves of a maximum-balance validator are half the class: the margin is 2 at 35M ETH.
        let expected = |lifetime: u64| 2.0 * 32.0 * lifetime as f64 * 8_192.0 / 35_000_000.0;
        for lifetime in [DEVNET_LIFETIME_EPOCHS, 82_181, MAINNET_LIFETIME_EPOCHS] {
            let ratio = mainnet_counted_class_leaves(lifetime) as f64 / expected(lifetime);
            assert!((2.0..2.01).contains(&ratio), "margin {ratio} at {lifetime}");
        }
        // The devnet profile keeps the 8-week paces.
        assert_eq!(
            profile_class_leaves(DEVNET_LIFETIME_EPOCHS, Profile::Devnet),
            (4_096, 2_048)
        );
        // An 8-week mainnet key with and without the PTC window, and the devnet key.
        let count = |profile, ptc| {
            Layout::orbit_v0_plan(0, Role::Core, DEVNET_LIFETIME_EPOCHS, profile, ptc)
                .key_ranges(0, DEVNET_LIFETIME_EPOCHS)
                .unwrap()
                .count()
        };
        assert_eq!(count(Profile::Mainnet, true), 16 + 12_600 + 378 + 378 + 12_600);
        assert_eq!(count(Profile::Mainnet, false), 16 + 12_600 + 378 + 378);
        assert_eq!(count(Profile::Devnet, true), 31_360);
        assert_eq!(count(Profile::Devnet, false), 18_760);
        let minimal = Layout::orbit_v0_plan(0, Role::Core, DEVNET_LIFETIME_EPOCHS, Profile::Mainnet, false);
        assert_eq!(minimal.id(), ORBIT_V0_MINIMAL);
        assert!(!minimal.has_class(RareClass::Ptc));
        assert!(minimal.ptc_leaf(5, 0).is_err());
        let full = Layout::orbit_v0_plan(0, Role::Core, DEVNET_LIFETIME_EPOCHS, Profile::Mainnet, true);
        assert_eq!(full.id(), ORBIT_V0);
        // The named check refuses a minimal key that covers the PTC window, and passes the full key under its name.
        let full_ranges = full.key_ranges(0, DEVNET_LIFETIME_EPOCHS).unwrap();
        check_layout_ranges(ORBIT_V0, &full_ranges).unwrap();
        assert!(check_layout_ranges(ORBIT_V0_MINIMAL, &full_ranges).is_err());
        check_layout_ranges(
            ORBIT_V0_MINIMAL,
            &minimal.key_ranges(0, DEVNET_LIFETIME_EPOCHS).unwrap(),
        )
        .unwrap();
        assert!(check_layout_ranges("orbit-v9", &full_ranges).is_err());
    }

    /// Every region of every profile's keys stays in its own region, for short and long keys: the one-offs below 2^4,
    /// the attestation window in `[2^24, 2^30)`, each counted class in its 2^16 region from its base, and the PTC window
    /// from 2^31 within the tree of height 32; so the ranges are disjoint and the key check passes.
    #[test]
    fn the_regions_of_every_profile_are_disjoint_and_fit_the_tree() {
        for profile in [Profile::Mainnet, Profile::Devnet] {
            for ptc in [true, false] {
                for lifetime in [8, DEVNET_LIFETIME_EPOCHS, 65_537, 82_181, MAINNET_LIFETIME_EPOCHS] {
                    let layout = Layout::orbit_v0_plan(ANCHOR, Role::Core, lifetime, profile, ptc);
                    let ranges = layout.key_ranges(ANCHOR + 3, lifetime).unwrap();
                    check_key_ranges(&ranges).unwrap();
                    let parts = partitions(&ranges);
                    assert_eq!(parts.len(), if ptc { 5 } else { 4 }, "{profile:?} {ptc} {lifetime}");
                    assert_eq!(parts[0], (0, ORBIT_ONE_OFF_END - 1));
                    assert!(parts[1].0 >= ATTESTATION_BASE && parts[1].1 < RARE_BASE);
                    for (k, part) in parts[2..4].iter().enumerate() {
                        let base = RARE_BASE + k as u32 * CLASS_REGION;
                        assert!(part.0 == base && part.1 < base + CLASS_REGION);
                    }
                    if ptc {
                        assert_eq!(parts[4], (PTC_WINDOW_BASE, PTC_WINDOW_BASE + lifetime as u32 - 1));
                    }
                }
            }
        }
    }

    /// The PTC window of orbit-v0 gives each epoch of the key one leaf, `base + (epoch − start)`, and no counter: at most
    /// one PTC seat per validator per epoch (consensus-specs v1.7.5, specs/izar/beacon-chain.md: Izar's
    /// `get_active_validator_indices` is the attesting set, each attester sits in one slot's committees of an epoch, and
    /// `compute_ptc` draws a slot's seats from that slot's committees). If a later spec breaks that, two PTC duties of
    /// one epoch share a leaf and the guard refuses the second message; update [`ptc_window_leaves`] then.
    #[test]
    fn the_ptc_window_gives_each_epoch_of_the_key_one_leaf() {
        let start = ANCHOR + 100;
        let layout = Layout::orbit_v0(ANCHOR, Role::Core, DEVNET_LIFETIME_EPOCHS);
        assert_eq!(layout.allocation(RareClass::Ptc), Allocation::EpochWindow);
        let base = PTC_WINDOW_BASE;
        assert_eq!(layout.class_base(RareClass::Ptc), base);
        assert_eq!(layout.ptc_leaf(start, start), Ok(base));
        assert_eq!(layout.ptc_leaf(start + 7, start), Ok(base + 7));
        assert_eq!(
            layout.ptc_leaf(start + DEVNET_LIFETIME_EPOCHS - 1, start),
            Ok(base + 12_599)
        );
        assert!(layout.ptc_leaf(start + DEVNET_LIFETIME_EPOCHS, start).is_err());
        assert!(layout.ptc_leaf(start - 1, start).is_err());
        let ranges = layout.key_ranges(start, DEVNET_LIFETIME_EPOCHS).unwrap();
        for epoch in [start, start + 6_000, start + DEVNET_LIFETIME_EPOCHS - 1] {
            assert!(ranges.contains(layout.ptc_leaf(epoch, start).unwrap()));
        }
        // PTC duties take no counter in orbit-v0; gasper-v0 still plans them.
        assert!(layout.plan(&[0; CLASSES], &[duty(DutyKind::Ptc, 3)]).is_err());
        // A 3-year key keeps its PTC window (its own region past the classes); a key that opted out has none.
        let long = Layout::orbit_v0(ANCHOR, Role::Core, MAINNET_LIFETIME_EPOCHS);
        assert_eq!(
            long.ptc_leaf(start + MAINNET_LIFETIME_EPOCHS - 1, start),
            Ok(base + MAINNET_LIFETIME_EPOCHS as u32 - 1)
        );
        assert!(
            Layout::orbit_v0_plan(ANCHOR, Role::Core, DEVNET_LIFETIME_EPOCHS, Profile::Devnet, false)
                .ptc_leaf(start, start)
                .is_err()
        );
        let gasper = Layout::gasper_v0(ANCHOR, DEVNET_LIFETIME_EPOCHS);
        assert!(gasper.ptc_leaf(start, start).is_err());
        assert!(gasper.plan(&[0; CLASSES], &[duty(DutyKind::Ptc, 3)]).is_ok());
    }

    /// The partitions of the ranges of a key follow the regions, whatever the canonical form merges, and the check
    /// before key generation refuses a range that does not fit them.
    #[test]
    fn partitions_split_merged_classes_and_the_key_check_refuses_ranges_that_do_not_fit_the_regions() {
        let full = Layout::orbit_v0(0, Role::Core, DEVNET_LIFETIME_EPOCHS)
            .with_classes(
                CLASS_REGION,
                &[RareClass::Proposer, RareClass::Preferences, RareClass::Ptc],
            )
            .unwrap();
        let ranges = full.key_ranges(0, DEVNET_LIFETIME_EPOCHS).unwrap();
        assert_eq!(ranges.as_slice().len(), 4);
        let class = |k: u32| (RARE_BASE + k * CLASS_REGION, RARE_BASE + (k + 1) * CLASS_REGION - 1);
        assert_eq!(
            partitions(&ranges),
            [
                (0, 15),
                (ATTESTATION_BASE, ATTESTATION_BASE + 12_599),
                class(0),
                class(1),
                (PTC_WINDOW_BASE, PTC_WINDOW_BASE + CLASS_REGION - 1)
            ]
        );
        check_key_ranges(&ranges).unwrap();
        for layout in [
            Layout::gasper_v0(ANCHOR, LIFE),
            Layout::orbit_v0(ANCHOR, Role::Orbit, DEVNET_LIFETIME_EPOCHS),
        ] {
            check_key_ranges(&layout.key_ranges(ANCHOR, 64).unwrap()).unwrap();
        }
        for bad in [
            vec![(1, 15)],
            vec![(0, 256)],
            vec![(0, 15), (300, 400)],
            vec![(RARE_BASE + 5, RARE_BASE + 10)],
            // A range across two classes that starts inside the first.
            vec![(RARE_BASE + 100, RARE_BASE + CLASS_REGION + 3)],
            vec![(RARE_BASE + 5 * CLASS_REGION, RARE_BASE + 5 * CLASS_REGION)],
            vec![(ATTESTATION_BASE - 1, ATTESTATION_BASE)],
            // A PTC window that does not start at its base.
            vec![(PTC_WINDOW_BASE + 3, PTC_WINDOW_BASE + 9)],
        ] {
            let ranges = Ranges::new(bad.clone()).unwrap();
            assert!(check_key_ranges(&ranges).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn a_devnet_key_of_gasper_v0_lasts_about_8_weeks() {
        assert_eq!(DEVNET_LIFETIME_EPOCHS, 8 * 7 * 225);
        let ranges = Layout::gasper_v0(ANCHOR, LIFE)
            .key_ranges(ANCHOR, DEVNET_LIFETIME_EPOCHS)
            .unwrap();
        assert_eq!(ranges.count(), 256 + 12_600 + 4 * 16_384);
    }
}

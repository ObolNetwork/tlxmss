module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingStateTargets
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayFailedRun
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayKey
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MarkedCutsRound2

/-!
# The tree of the staged hop, the frame

`BottomContract (hopInduction C)` compares `bottomMonitored b` with `treeR pk b`.

- A saved tree gives the saved result on the two sides (`bottom_saved`).
- After a bare `treeR`, the facts of the staged side hold again (`inner_treeR`). The proof uses
  the step `treeR_inv` of the pending-query induction, the step `findsAll_tree` of the saved
  searches and `keyFamily_run`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedTreeProof

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA StateA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.StagedCoupling
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (BottomTree)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The saved tree -/

theorem leftRun_bottom_saved (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) (s : LeftWorld C)
    (x : Option BottomTree) (h : s.monitor.signer.trees b = some x) :
    leftRun answers (bottomMonitored b) s = pure (x, s) := by
  simp [bottomMonitored, Tsig.bottomOnce, h, leftRun, answersRun]

theorem rightRun_treeR_saved (answers : Answers) (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT))
    (w : StagedRun.World C) (kept : Option (BottomTree × Digest)) (h : w.r.trees b = some kept) :
    rightRun answers (treeR pk b) w = pure (kept, w) := by
  simp [treeR, h, rightRun, answersRun]

/-- A saved tree gives the saved optional result on the two sides, also after an eviction from
the cache of the staged signer, since `treeR` reads only its own slot. -/
theorem bottom_saved {d : PendingInduction C} {answers : Answers} {pk : PublicKeyA} {b : Fin (2 ^ LAYER_HEIGHT)}
    {s : LeftWorld C} {w : StagedRun.World C} (hrel : Rel d answers pk s w) (kept : Option (BottomTree × Digest))
    (h : w.r.trees b = some kept) :
    RelTriple (leftRun answers (bottomMonitored b) s) (rightRun answers (treeR pk b) w) fun x y =>
      x.1 = y.1.map Prod.fst ∧ Rel d answers pk x.2 y.2 := by
  have hl : s.monitor.signer.trees b = some (kept.map Prod.fst) := by
    rw [hrel.shared.1.trees b, h]
    rfl
  rw [leftRun_bottom_saved answers b s _ hl, rightRun_treeR_saved answers pk b w kept h]
  exact relTriple_pure_pure ⟨rfl, hrel⟩

/-! ## The staged side after a bare `treeR` -/

/-- A result of the left side under the answers has a record that agrees. -/
theorem leftRun_agrees {answers : Answers} {α : Type} (m : MonitorM C α) {s : LeftWorld C}
    (hs : s.cache.AgreesWithFn answers) {z : α × LeftWorld C} (hz : z ∈ support (leftRun answers m s)) :
    z.2.cache.AgreesWithFn answers := by
  simp only [leftRun, support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact (answersSupport answers _ _ s.cache hs y hy).2

/-- After a bare `treeR`, the facts of the staged side and the invariant of the pending-query
induction hold again. Only the slot of the tree changes in the state of `R`, and the key of the
signer stays the same. -/
theorem inner_treeR {answers : Answers} {pk : PublicKeyA} {b : Fin (2 ^ LAYER_HEIGHT)} {w : StagedRun.World C}
    (hin : Inner answers pk .idle w.r.log w)
    (hinv : (hopInduction C).Inv pk .idle w.r.log ⟨false, w.r, w.signer, w.log, w.cache⟩)
    {z : Option (BottomTree × Digest) × StagedRun.World C} (hz : z ∈ support (rightRun answers (treeR pk b) w)) :
    Inner answers pk .idle z.2.r.log z.2 ∧
      (hopInduction C).Inv pk .idle z.2.r.log ⟨false, z.2.r, z.2.signer, z.2.log, z.2.cache⟩ ∧
      (z.2.r = w.r ∨ (w.r.trees b = none ∧ z.2.r = { w.r with trees := Function.update w.r.trees b (some z.1) })) ∧
      z.2.r.trees b = some z.1 ∧ z.2.signer.key = w.signer.key := by
  obtain ⟨hz', hagree⟩ := rightRun_support _ w hin.agrees z hz
  obtain ⟨hinv', -, -, -⟩ := ExposureProof.treeR_inv (J := ExposureProof.withBit false w) hinv b false hz'
  obtain ⟨hst, hslot⟩ := ExposureProof.treeR_state pk b hz'
  obtain ⟨initial, hkeygen, hfamily⟩ := hin.family
  have hfamily' := ReplayKey.keyFamily_run initial (treeR pk b) w hfamily z hz'
  have hkey : z.2.signer.key = w.signer.key := hfamily'.1.trans hfamily.1.symm
  refine ⟨⟨hagree, hinv'.1.1, hinv'.1.2, ReplayFailed.findsAll_tree pk b w ⟨hin.replay, hin.findAll⟩ z hz',
    ⟨initial, hkey ▸ hkeygen, hfamily'⟩, (hopInduction C).content _ _ _ _ hinv'⟩, hinv', hst, hslot, hkey⟩

end ThresholdLeanXmss.Reduction.StagedTreeProof

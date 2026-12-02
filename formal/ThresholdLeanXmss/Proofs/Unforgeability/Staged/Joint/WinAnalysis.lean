module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.TracedCoupling
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.FreshBound
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Run
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerAssembly

/-!
# The split of a win and the joint target

A win of the instrumented run is in the first lane, a guess of a seed, or a fresh event.

With the fuel of the joint program and the fresh bound, one coupling then gives the joint target.

That coupling is the aligned coupling of the middle experiment with the joint experiment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec ENNReal OracleComp.ProgramLogic.Relational
open XmssSecurity.FirstLaneOracleSimulation
open EthLib.Cryptography
open LeanXmssStaged

/-! ## The split of a win -/

/-- A win of the traced game is a signature or an opening.

The reason is that `verifyA` rejects each `tree` and each `found`. -/
theorem signature_or_opening_of_win (a : AdvD) (run : LaneRun) (hrun : run ∈ support (laneRun a))
    (hwon : run.2.2.2.2 = true) :
    (∃ s, run.2.2.2.1.signature = .signature s) ∨
      ∃ e seed, run.2.2.2.1.signature = .opening e seed := by
  by_contra hnone
  push Not at hnone
  unfold laneRun SufCma.runIn at hrun
  simp only [SufCma.randomOracleModel, pure_bind] at hrun
  have hbody := support_simulateQ_run'_subset _ _ _ hrun
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbody
  obtain ⟨keys, -, z, -, won, hwon', rfl⟩ := hbody
  rw [checkForgery_eq_false _ _ hnone, support_pure, Set.mem_singleton_iff] at hwon'
  subst hwon'
  exact Bool.false_ne_true hwon

/-- A win of the instrumented run splits into four cases.

They are the first lane, a hidden seed guess, a winning opening at the true seed, or a fresh event.
-/
theorem winSplits_freshEvent : WinSplits FreshEvent := by
  intro a x hx hwin
  have hlane : laneOfInstrumented x ∈ support (laneRun a) := by
    rw [support_eq_of_evalDistEq (laneRun_evalDistEq_instrumentedRun startLaw startLaw_left a),
      support_map]
    exact ⟨x, hx, rfl⟩
  rcases signature_or_opening_of_win a _ hlane hwin with ⟨s, hsig⟩ | ⟨e, seed, hsig⟩
  · by_cases hguess : NoSeedGuess x
    · rcases lanes_of_win starts a x hx hwin s hsig hguess with hfirst | ⟨-, hcached | hstructural⟩
      · exact Or.inl hfirst
      · exact Or.inr (Or.inr (Or.inr
          ⟨hwin, Or.inl (guardedSelection_of_noSeedGuess hcached.1 hcached.2)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hwin, Or.inr (Or.inl hstructural)⟩))
    · rcases (seedGuess_iff _ _ _).1 (not_not.1 hguess) with hhidden | hmatch
      · exact Or.inr (Or.inl hhidden)
      · exact Or.inr (Or.inr (Or.inr ⟨hwin, Or.inr (Or.inr (Or.inl hmatch))⟩))
  · by_cases hseed : seed = x.1.1.1.1.2.key.seed .bottom e
    · exact Or.inr (Or.inr (Or.inl ⟨hwin, e, hseed ▸ hsig⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hwin, Or.inr (Or.inr (Or.inr ⟨e, seed, hsig, hseed⟩))⟩))

/-! ## The joint target -/

/-- The aligned coupling of the middle experiment with the joint experiment.

On each pair, the enforced joint trace has a hit, or the good case of the post holds. -/
def JointProgramAligned : Prop :=
  ∀ q (adversary : AdvD), Bounded q adversary →
    RelTriple (eagerExperiment (rightProgramTraced adversary))
      (eagerExperiment (jointProgram adversary))
      (fun y w => CombinedHit w.1 (enforceHazardTrace (q + 172 + 290 + 1) w.2.2) ∨
        -- The middle table is the left part of the joint table.
        --
        -- The middle trace embeds in the joint trace.
        (y.1 = w.1 ∘ Sum.inl ∧ Embeds y.2.2 w.2.2 ∧
          -- A guess of a seed of the middle run is a joint hit.
          (MiddleSeedGuess y.2.1 →
            CombinedHit w.1 (enforceHazardTrace (q + 172 + 290 + 1) w.2.2))))

/-- The joint target follows from the aligned coupling alone.

The win split, the joint fuel and the fresh bound `(q + 172) / 2^128` need no other hypothesis.
The fresh bound takes the own-query bound and `q < 2^127` from the target. -/
theorem targetJoint_of_jointProgramAligned (haligned : JointProgramAligned) : TargetJoint :=
  targetJoint_of_alignedCoupling jointProgram FreshEvent winSplits_freshEvent
    jointProgram_hazardCount_le haligned fun q a hbounded hq =>
      freshEvent_startLaw_le q a hbounded.1 hq

end LeanXmssStaged.CappedChain

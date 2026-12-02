module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Program
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLaneRun
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawSource

/-!
# The joint target from two couplings on the instrumented run

The first coupling and the fresh lane are on the instrumented run of the canonical start law.

The run of the eager game is a projection of it, with the same win.

A win costs the shared fuel `q + 463` of the joint world, or it is a fresh event.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec ENNReal OracleComp.ProgramLogic.Relational
open XmssSecurity.FirstLaneOracleSimulation
open EthLib.Cryptography
open LeanXmssStaged

/-! ## The arithmetic of the joint target -/

/-- The joint target follows from a bound of the win. The win costs at most `q + 463` and `q + 172`.

They are the shared fuel and the fresh charge. Adding the two charges gives
`(2q + 635) / 2^128 ≤ (q + slackTarget) / 2^127`.
-/
theorem targetJoint_of_win_le
    (hwin : ∀ q (adversary : AdvD), Bounded q adversary → q < 2 ^ 127 →
      Pr{let run ← laneRun adversary}[run.2.2.2.2 = true] ≤
        ((q + 172 + 290 + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
          ((q + 172 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128) :
    TargetJoint := by
  unfold TargetJoint
  rw [← stronglyUnforgeable_eager_iff lazyEagerGamesAgree]
  intro q adversary hhash hrequests
  rw [advantage_eq_laneRun]
  by_cases hq : q < 2 ^ 127
  · calc _ ≤ _ := hwin q adversary ⟨hhash, hrequests⟩ hq
      _ = ((q : ℝ≥0∞) + q + (635 : ℕ)) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
          push_cast
          ring
      _ ≤ (2 * (q : ℝ≥0∞) + (2 * slackTarget : ℕ)) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
          refine mul_le_mul' ?_ le_rfl
          calc (q : ℝ≥0∞) + q + (635 : ℕ) ≤ (q : ℝ≥0∞) + q + (2 * slackTarget : ℕ) :=
                add_le_add le_rfl
                  (by exact_mod_cast (show 635 ≤ 2 * slackTarget by unfold slackTarget; omega))
            _ = _ := by ring
      _ = _ := by
          rw [inv_two_pow_127]
          push_cast
          ring
  · exact (prEvent_le_one _).trans (one_le_joint (not_lt.mp hq))

/-! ## The run of the eager game as a projection of the instrumented run -/

/-- The run of the eager game in an instrumented result.

It is the key, the public key, the trace, the forgery and the win. -/
def laneOfInstrumented (x : Instrumented) : LaneRun :=
  (x.1.1.1.1.2.key, x.1.1.1.1.1, x.2.2, x.1.1.1.2.1.1, x.1.1.1.2.2)

/-- The run of the eager game is a projection of the instrumented run.

This holds at each start law, with the law of the actual start. -/
theorem laneRun_evalDistEq_instrumentedRun (j : StartLaw)
    (hj : (Prod.fst <$> j) =ᵈ ((simulateQ XmssSecurity.HashSpec.romImpl WarmKeys).run ∅))
    (a : AdvD) : laneRun a =ᵈ laneOfInstrumented <$> instrumentedRun j a := by
  have h := (publicTransport j hj (withTrace a.main) checkTraced).map laneOf
  rw [Functor.map_map, Functor.map_map, ← instrumentedRun_traced, Functor.map_map] at h
  exact (laneRunIsStagedRun a).trans h

/-- The win of the eager game has the probability of the win of the instrumented run. -/
theorem prEvent_laneRun_eq (j : StartLaw)
    (hj : (Prod.fst <$> j) =ᵈ ((simulateQ XmssSecurity.HashSpec.romImpl WarmKeys).run ∅))
    (a : AdvD) (event : LaneRun → Prop) :
    Pr{let run ← laneRun a}[event run] =
      Pr{let x ← instrumentedRun j a}[event (laneOfInstrumented x)] := by
  rw [(laneRun_evalDistEq_instrumentedRun j hj a).prEvent_eq event, prEvent_map]

/-! ## The joint target from two couplings -/

/-- The fresh lane on the instrumented run of the canonical start law, at `(q + 172) / 2^128`.
-/
def FreshBoundInstrumented (fresh : Instrumented → Prop) : Prop :=
  ∀ q (adversary : AdvD), Bounded q adversary → q < 2 ^ 127 →
    Pr{let x ← instrumentedRun startLaw adversary}[fresh x] ≤
      ((q + 172 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128

/-- The joint target from two couplings in a chain, on the instrumented run.

The first coupling turns a win into a guess of the middle run or a fresh event. -/
theorem targetJoint_of_instrumentedCouplings {β γ : Type} (middle : AdvD → ProbComp β)
    (program : AdvD → OracleComp JointWorld γ) (guess : ℕ → β → Prop)
    (fresh : Instrumented → Prop)
    (hfirst : ∀ q (adversary : AdvD), Bounded q adversary →
      RelTriple (instrumentedRun startLaw adversary) (middle adversary)
        (fun x y => x.1.1.1.2.2 = true → guess q y ∨ fresh x))
    -- The second coupling turns a guess of the middle run into a hit of the enforced joint trace.
    (hsecond : ∀ q (adversary : AdvD), Bounded q adversary →
      RelTriple (middle adversary) (eagerExperiment (program adversary))
        (fun y w => guess q y → CombinedHit w.1 (enforceHazardTrace (q + 172 + 290 + 1) w.2.2)))
    (hfresh : FreshBoundInstrumented fresh) : TargetJoint := by
  refine targetJoint_of_win_le fun q adversary hbounded hq => ?_
  rw [prEvent_laneRun_eq startLaw startLaw_left adversary]
  exact (prEvent_le_add_of_relTriple (hfirst q adversary hbounded) fun _ _ h => h).trans
    (add_le_add ((prEvent_le_of_relTriple (hsecond q adversary hbounded) fun _ _ h => h).trans
      (jointHit_le q (program adversary))) (hfresh q adversary hbounded hq))

end LeanXmssStaged.CappedChain

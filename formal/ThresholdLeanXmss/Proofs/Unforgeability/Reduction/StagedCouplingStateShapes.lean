module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingState

/-!
# The two runs are the two runners under the answers

`shapes` proves `Shapes C`. Each of its four equations is an equation of programs, with no
probability argument. `leftRun_simulateQ` and `rightRun_simulateQ` move the run of the adversary to
its queries.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA StateA schemeA)
open ThresholdLeanXmss.Tprf

variable {C : Committee}

theorem leftObserve_shape (answers : Answers) {α : Type} (program : Program C α) :
    runAnswers answers (idealOver deferredSource fun publicParam =>
      (fun x => (⟨dealerOut x.1, x.2.1, x.2.2.log, x.2.2.stop⟩ : Observation C α)) <$>
        runMonitored publicParam program) = leftObserve answers program := by
  simp only [leftObserve, ← leftRun_simulateQ]
  simp [runAnswers, answersRun, idealOver, runMonitored, leftStart, leftRun]
  rfl

theorem leftComplete_shape (answers : Answers) (A : Tsig.Adversary HashSpec C) :
    runAnswers answers (idealOver deferredSource fun publicParam => completeMonitored publicParam A) =
      leftComplete answers A := by
  simp only [leftComplete, ← leftRun_simulateQ]
  simp [runAnswers, answersRun, idealOver, completeMonitored, runMonitored, leftStart, leftRun, leftCheck, DRun.view]
  rfl

theorem rightObserve_shape (answers : Answers) {α : Type} (program : Program C α) :
    runAnswers answers (observeStaged program) = rightObserve answers program := by
  simp only [rightObserve, ← rightRun_simulateQ]
  simp [runAnswers, answersRun, observeStaged, runRWith, rightStart, startRun, rightRun, StagedRun.signerImpl]

theorem rightComplete_shape (answers : Answers) (A : Tsig.Adversary HashSpec C) :
    (fun trace : StagedTrace C => (⟨trace.view, trace.shadow, trace.state.alternative⟩ : Completion C)) <$>
      runAnswers answers (stagedShadow A) = rightComplete answers A := by
  simp only [rightComplete, ← rightRun_simulateQ]
  simp [runAnswers, answersRun, stagedShadow, runR, rightStart, startRun, rightRun, rightCheck, completionOf,
    StagedRun.signerImpl]

/-- The two runs are the two runners under the answers. -/
theorem shapes : Shapes C where
  leftObserve answers _ program p := by rw [leftObserve_shape]
  leftComplete answers A p := by rw [leftComplete_shape]
  rightObserve answers _ program p := by rw [rightObserve_shape]
  rightComplete answers A p := by rw [← rightComplete_shape, prEvent_map]

end ThresholdLeanXmss.Reduction.StagedCoupling

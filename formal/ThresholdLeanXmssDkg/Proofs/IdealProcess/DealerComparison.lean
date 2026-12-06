module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Probability
public import ThresholdLeanXmssDkg.Proofs.Signing.ForgeryTest

/-!
# Security preservation through the hidden-stream ideal process

The comparison with the dealer's top-session game adapts the reduction of Gurkan and others in
Lemmas 3 to 5. The DKG game reaches this comparison through the ideal ceremony bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

section Steps

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The DKG forgery game exceeds the ideal hidden-stream forgery probability by at most the
hidden-stream security error, the real game's hash term and its AES PRF advantage. -/
private theorem dkgForgeryGame_le_idealHidden [SampleableType E]
    (computes : RowCircuitsCompute circuits (fixedHash C Th)) (bounded : RowCircuitsBounded circuits)
    (operators : C.n ≤ 32) (size : 0 < settings.batchSize) (D : Coalition C)
    (A : DkgForger HashSpec C E) (q r s : ℕ)
    (hq : DkgForgerHashBounded circuits settings ceremonies A q) (hr : DkgForgerRequestBounded A r)
    (hs : DkgForgerTopBounded A s) :
    accepts (baseCache Th) (dkgForgeryGame (romHash C aes) K circuits settings D ceremonies A) ≤
      streamAccepts (baseCache Th)
          (idealCeremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
            (A.toCeremony (romHash C aes).toHash D).liftStreams) +
        ceremonyIdealError C E circuits settings ceremonies (signBudget C q (r + s)) +
        keyHitError C (signBudget C q (r + s)) +
        streamAdvantage aes (romHash C aes) (baseCache Th) D
          (fun h => ceremonyGame h K circuits settings D ceremonies
            (A.toCeremony (romHash C aes).toHash D).liftStreams) := by
  set X := signAux (romHash C aes).toHash.lanes D
  set B := A.toCeremony (romHash C aes).toHash D
  set Q := signBudget C q (r + s)
  have budget : CeremonyHashBounded circuits settings ceremonies B Q :=
    forgerBudgetLifts aes circuits settings ceremonies D A q r s hq hr hs
  have hhidden := dkgSecurityHidden aes Th K circuits settings ceremonies computes bounded
    operators size D _ B Q budget
  have hb := (treeGenProgram_hashBounded circuits bounded settings B ceremonies Q).1 budget
  have unkeyed := treeGenProgram_keyedCellsFree (C := C) circuits settings.batchSize bounded
  have sep := treeGenProgram_separated (C := C) circuits settings.batchSize bounded
  have general : ∀ (Y : MpcAux HashSpec (treeGenProgram C circuits settings.batchSize bounded)),
      (X.toMpc (circuits := circuits) (size := settings.batchSize) (bounded := bounded)).toAux
        (romHash C aes).toHash = Y →
      ∀ B' : MpcAdversary HashSpec (treeGenProgram C circuits settings.batchSize bounded) E Y,
      MpcHashBounded settings.mode ceremonies B' Q →
        streamGap (baseCache Th) (mpcGame (treeGenProgram C circuits settings.batchSize bounded)
            (romHash C aes) K settings.mode D ceremonies B')
          (mpcGame (treeGenProgram C circuits settings.batchSize bounded)
            (hiddenHash (romHash C aes) D) K settings.mode D ceremonies B'.liftStreams) ≤
        keyHitError C Q + streamAdvantage aes (romHash C aes) (baseCache Th) D
          (fun h => mpcGame (treeGenProgram C circuits settings.batchSize bounded) h K
            settings.mode D ceremonies B'.liftStreams) := by
    rintro Y rfl B' hB'
    exact mpcGame_streamGap_le aes Th K (treeGenProgram C circuits settings.batchSize bounded)
      unkeyed.keyCellsFree settings.mode ceremonies
      (mpcHitBounded_noMonitor_of_mpcSeedHides aes K _ unkeyed settings.mode ceremonies Th
        (mpcSeedHides_noMonitor aes Th K _ sep settings.mode ceremonies))
      operators D _ B' Q hB'
  have hgap := general _ (X.toMpc_toAux _) B.toMpc hb
  rw [← TreeGeneration.CeremonyAdversary.liftStreams_toMpc] at hgap
  simp only [mpcGame_treeGenProgram circuits bounded settings] at hgap
  unfold streamGap at hgap
  have h₁ := le_abs_self (accepts (baseCache Th)
      (ceremonyGame (romHash C aes) K circuits settings D ceremonies B) -
    streamAccepts (baseCache Th)
      (ceremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies B.liftStreams))
  have h₂ := le_abs_self (streamAccepts (baseCache Th)
      (ceremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies B.liftStreams) -
    streamAccepts (baseCache Th)
      (idealCeremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        B.liftStreams))
  unfold dkgForgeryGame
  linarith

/-- **Ideal forgery comparison**. Top-session forgery at `dkgReductionTop` bounds ideal
hidden-stream forgery up to `idealSeedError` at the forger's query budget. The reduction
follows Gurkan and others. Its game formulation has no separate source. -/
def IdealHiddenForgeryIsTop : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      streamAccepts (baseCache Th)
          (idealCeremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
            (A.toCeremony (romHash C aes).toHash D).liftStreams) ≤
        accepts (baseCache Th) (topForgeryGame (Tsig.romHash C) D
            (dkgReductionTop D K circuits settings ceremonies aes A)) +
          idealSeedError C q

/-- The hidden-stream ceremony bound, the seed coupling and top session emulation give
security preservation with the hash and request costs of the named reduction. -/
theorem dkgSecurityPreservation_of_hiddenSteps [SampleableType E]
    (ideal : IdealHiddenForgeryIsTop aes Th K circuits settings ceremonies)
    (top : C.n ≤ 32 → topSessionEmulation (C := C) Th)
    (hash : DkgReductionTopHash aes K circuits settings ceremonies) :
    DkgSecurityPreservation aes Th K circuits settings ceremonies := by
  intro computes bounded _ operators size D A q r s hq hr hs
  have htop := hash D A q hq
  refine ⟨dkgReduction_hash_of_top D K circuits settings ceremonies aes A q r s hr hs htop,
    dkgReduction_request D K circuits settings ceremonies aes A r s hr hs, ?_⟩
  have h₁ := dkgForgeryGame_le_idealHidden aes Th K circuits settings ceremonies computes bounded
    operators size D A q r s hq hr hs
  have h₂ := ideal D A q hq
  have h₃ := top operators D (dkgReductionTop D K circuits settings ceremonies aes A)
    (q + ceremonies * genReductionCalls C) htop
  unfold dkgPreservationError streamTerms dkgReduction
  linarith

end Steps

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

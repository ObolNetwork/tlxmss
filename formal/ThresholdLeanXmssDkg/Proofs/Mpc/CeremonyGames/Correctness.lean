module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CopyManyMain

/-!
# The fault probability with hidden streams

For a separated family, the seed generation error, the ceremony errors and the copy hash collision
bound control the fault probability. Each check contributes once.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- For a separated family and an adversary within its hash budget, `sessionCorrectTightError`
bounds acceptance of the fault game. -/
private theorem streamAccepts_le_tight [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
    [SampleableType E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode) (sessions : ℕ) (hE : 2 < Fintype.card E)

 (D : Coalition C) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q) :
    streamAccepts (baseCache Th) (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode D sessions A.liftStreams) ≤
      sessionCorrectTightError C E F sessions q := by
  have h := mpcFaultGame_le_tight aes Th K F sep mode sessions hE
    (hybridCopyBound_of_main aes Th K F mode sessions
      (readMainCopyCount (sep := sep) aes K F mode sessions)) D A q
    budget (fun _ => zeroSeed) (fun _ => zeroSeed)
  have ha : (sessions : ℝ≥0∞) * MpcFamily.emulationError F E ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (MpcFamily.emulationError_ne_top F)
  have seed : 0 ≤ seedGenHashError C q := by
    unfold seedGenHashError
    positivity
  have copy : 0 ≤ mpcCopyError F sessions q := by
    unfold mpcCopyError
    positivity
  rw [streamAccepts_eq_world]
  refine le_trans (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨by simp,
    ENNReal.add_ne_top.2 ⟨ha, by simp⟩⟩) h) ?_
  rw [ENNReal.toReal_add (by simp) (ENNReal.add_ne_top.2 ⟨ha, by simp⟩),
    ENNReal.toReal_add ha (by simp), ENNReal.toReal_ofReal seed, ENNReal.toReal_ofReal copy]
  unfold sessionCorrectTightError
  linarith

/-- Under the committee and hash budgets, the fault probability of a separated family is at most
`sessionCorrectTightError` when the field admits a challenge other than zero and one. -/
theorem mpcCorrectnessHidden_tight [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
    [SampleableType E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode) (sessions : ℕ) (hE : 2 < Fintype.card E) :
    C.n ≤ 32 → ∀ (D : Coalition C) (X : MpcAux HashSpec F) (A : MpcAdversary HashSpec F E X)
          (q : ℕ), MpcHashBounded mode sessions A q →
            streamAccepts (baseCache Th)
                (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode D sessions
                  A.liftStreams) ≤
              sessionCorrectTightError C E F sessions q :=
  fun _ D _ A q budget =>
    streamAccepts_le_tight aes Th K F sep mode sessions hE D A q budget

end ThresholdLeanXmss.Mpc

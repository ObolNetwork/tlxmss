module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HonestCallsHit
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.SeedHideTight

/-!
# Ceremony games on the byte oracle

The error bounds cover completeness, correctness and the difference between the real and ideal
games for families whose clear calls avoid the specified cells.
-/

@[expose] public section

set_option autoImplicit false

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

variable {C : Committee} {E : Type} [Field E] [Fintype E] [Algebra Bit E]

/-- **`MpcCompletenessByte`** for each family that calls no stream cell in the clear. -/
theorem mpcCompletenessByte (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode) :
    MpcCompletenessByte aes Th K F mode :=
  mpcCompletenessByte_of_keyBad aes Th K F mode (honestKeyBadBounded aes Th K F mode keyed)

section Keyed

variable [DecidableEq E] [SampleableType E] (aes : Aes) (Th : HashInput → HashOutput)
  (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)

/-- **Security on the byte oracle**. For a separated family that opens its output, the gap under
the committee and query bounds is at most the emulation error plus the key-hit and AES terms of
both games. -/
def MpcSecurityByte : Prop :=
  F.Separated → F.OpensOutput Th → C.n ≤ 32 →
    ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ),
      MpcHashBounded mode sessions A q →
        |accepts (baseCache Th) (mpcGame F (romHash C aes) K mode D sessions A) -
            accepts (baseCache Th) (mpcIdealGame F (romHash C aes) K mode D sessions A)| ≤
          mpcSecurityError F E sessions q + keyHitError C q + idealKeyHitError C q +
            streamAdvantage aes (romHash C aes) (baseCache Th) D
              (fun h => mpcGame F h K mode D sessions A.liftStreams) +
            streamAdvantage aes (romHash C aes) (baseCache Th) D
              (fun h => mpcIdealGame F h K mode D sessions A.liftStreams)

/-- **Correctness on the byte oracle**. For a separated family under the committee and query
bounds, the probability of a wrong output or split vote is at most the correctness error plus
the key-hit and AES terms. -/
def MpcCorrectnessByte : Prop :=
  F.Separated → C.n ≤ 32 →
    ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ),
      MpcHashBounded mode sessions A q →
        accepts (baseCache Th) (mpcFaultGame F (romHash C aes) K mode D sessions A) ≤
          mpcCorrectnessError F E sessions q + keyHitError C q +
            streamAdvantage aes (romHash C aes) (baseCache Th) D
              (fun h => mpcFaultGame F h K mode D sessions A.liftStreams)

/-- **`MpcSecurityByte`** for each family that calls no keyed cell in the clear. -/
theorem mpcSecurityByte (unkeyed : F.KeyedCellsFree) :
    MpcSecurityByte aes Th K F mode sessions := fun sep opens operators D X A q budget =>
  mpcSecurity_keyedHit_of_seedHides aes K F unkeyed mode sessions Th
    (mpcSeedHides_noMonitor aes Th K F sep mode sessions)
    (idealSeedHides aes Th K F sep mode sessions) sep opens operators D X A q budget

/-- **`MpcCorrectnessByte`** for each family that calls no keyed cell in the clear. -/
theorem mpcCorrectnessByte (unkeyed : F.KeyedCellsFree) :
    MpcCorrectnessByte aes Th K F mode sessions := fun sep operators D X A q budget =>
  mpcCorrectness_keyedHit_of_seedHides aes K F unkeyed mode sessions Th
    (mpcSeedHides_wrongOutput aes Th K F sep mode sessions) sep operators D X A q budget

end Keyed

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.ByteGames
public import ThresholdLeanXmssDkg.Proofs.Correctness.Statement

/-!
# Proofs: the correctness of tree generation

Each honest output of a ceremony is the tree of the dealer, and the votes do not split, except with
the probability bound of `DkgCorrectness`.

The proof applies the generic correctness theorem of the MPC programs to the tree generation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

variable {C : Committee} {E : Type}

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] (aes : Aes)
  (Th : HashInput → HashOutput) (K : Constants C E) (circuits : TreeGeneration.RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- Against a static coalition of at most `t - 1` of at most 32 operators and a hash-bounded
adversary, the honest outputs are the trees of the dealer, within the bound of `DkgCorrectness`.

The model is the byte oracle with the table of the fixed function `Th`. -/
theorem dkgCorrectness :
    DkgCorrectness aes Th K circuits settings ceremonies := by
  intro computes bounded operators size D X A q budget
  have hb := (treeGenProgram_hashBounded circuits bounded settings A ceremonies q).1 budget
  have general : ∀ (Y : MpcAux HashSpec (treeGenProgram C circuits settings.batchSize bounded)),
      (X.toMpc (circuits := circuits) (size := settings.batchSize) (bounded := bounded)).toAux
        (romHash C aes).toHash = Y →
      ∀ B : MpcAdversary HashSpec (treeGenProgram C circuits settings.batchSize bounded) E Y,
      MpcHashBounded settings.mode ceremonies B q →
        accepts (TreeGeneration.baseCache Th) (mpcFaultGame (treeGenProgram C circuits
            settings.batchSize bounded) (romHash C aes) K settings.mode D ceremonies B) ≤
          mpcCorrectnessError (treeGenProgram C circuits settings.batchSize bounded) E ceremonies q +
            keyHitError C q +
            streamAdvantage aes (romHash C aes) (TreeGeneration.baseCache Th) D
              (fun h => mpcFaultGame (treeGenProgram C circuits settings.batchSize bounded) h K
                settings.mode D ceremonies B.liftStreams) := by
    rintro Y rfl B hB
    exact mpcCorrectnessByte aes Th K (treeGenProgram C circuits settings.batchSize bounded)
      settings.mode ceremonies (treeGenProgram_keyedCellsFree circuits settings.batchSize bounded)
      (treeGenProgram_separated circuits settings.batchSize bounded) operators D
      (X.toMpc (circuits := circuits) (size := settings.batchSize) (bounded := bounded)) B q hB
  have h := general _ (X.toMpc_toAux _) A.toMpc hb
  rw [streamAdvantage_faultGames_treeGenProgram aes Th K circuits settings ceremonies computes
      bounded size D A,
    treeGenByteFaultGamesAgree aes Th K circuits settings ceremonies computes bounded size D A,
    treeGenProgram_correctnessError_eq E circuits settings bounded] at h
  exact h

end ThresholdLeanXmss.Dkg

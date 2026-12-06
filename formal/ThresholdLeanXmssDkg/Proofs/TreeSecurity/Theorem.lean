module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.ByteGames
public import ThresholdLeanXmssDkg.Proofs.TreeSecurity.Statement

/-!
# Proofs: the security of tree generation

The real ceremonies and the dealer of each tree accept within the bound of `DkgTreeSecurity`.

The proof applies the generic security theorem of the MPC programs to the tree generation.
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

/-- The real ceremonies and the dealer of each tree accept within the bound of `DkgTreeSecurity`,
for a static coalition of at most `t - 1` of at most 32 operators and a hash-bounded adversary.

The model is the byte oracle with the table of the fixed function `Th`. -/
theorem dkgTreeSecurity :
    DkgTreeSecurity aes Th K circuits settings ceremonies := by
  intro computes bounded operators size D X A q budget
  have hb := (treeGenProgram_hashBounded circuits bounded settings A ceremonies q).1 budget
  have general : ∀ (Y : MpcAux HashSpec (treeGenProgram C circuits settings.batchSize bounded)),
      (X.toMpc (circuits := circuits) (size := settings.batchSize) (bounded := bounded)).toAux
        (romHash C aes).toHash = Y →
      ∀ B : MpcAdversary HashSpec (treeGenProgram C circuits settings.batchSize bounded) E Y,
      MpcHashBounded settings.mode ceremonies B q →
        |accepts (TreeGeneration.baseCache Th) (mpcGame (treeGenProgram C circuits settings.batchSize
            bounded) (romHash C aes) K settings.mode D ceremonies B) -
          accepts (TreeGeneration.baseCache Th) (mpcIdealGame (treeGenProgram C circuits
            settings.batchSize bounded) (romHash C aes) K settings.mode D ceremonies B)| ≤
        mpcSecurityError (treeGenProgram C circuits settings.batchSize bounded) E ceremonies q +
          keyHitError C q + idealKeyHitError C q +
          streamAdvantage aes (romHash C aes) (TreeGeneration.baseCache Th) D
            (fun h => mpcGame (treeGenProgram C circuits settings.batchSize bounded) h K
              settings.mode D ceremonies B.liftStreams) +
          streamAdvantage aes (romHash C aes) (TreeGeneration.baseCache Th) D
            (fun h => mpcIdealGame (treeGenProgram C circuits settings.batchSize bounded) h K
              settings.mode D ceremonies B.liftStreams) := by
    rintro Y rfl B hB
    exact mpcSecurityByte aes Th K (treeGenProgram C circuits settings.batchSize bounded)
      settings.mode ceremonies (treeGenProgram_keyedCellsFree circuits settings.batchSize bounded)
      (treeGenProgram_separated circuits settings.batchSize bounded)
      (treeGenProgram_opensOutput circuits bounded settings Th computes size) operators D
      (X.toMpc (circuits := circuits) (size := settings.batchSize) (bounded := bounded)) B q hB
  have h := general _ (X.toMpc_toAux _) A.toMpc hb
  rw [streamAdvantage_idealGames_treeGenProgram aes Th K circuits settings ceremonies computes
      bounded size D A,
    treeGenByteIdealGamesAgree aes Th K circuits settings ceremonies computes bounded size D A,
    treeGenProgram_securityError_eq E circuits settings bounded] at h
  rw [← TreeGeneration.CeremonyAdversary.liftStreams_toMpc] at h
  simp only [mpcGame_treeGenProgram circuits bounded settings] at h
  exact h

end ThresholdLeanXmss.Dkg

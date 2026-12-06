module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.ByteClaims
public import ThresholdLeanXmssDkg.Proofs.Completeness.Statement

/-!
# Proofs: the completeness of tree generation

With no corrupt operator, the outputs of one ceremony are within the bounds of `DkgCompleteness`
of the outputs of the dealer.

The proof applies the generic completeness theorem of the MPC programs to the tree generation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- With no corrupt operator and at most 32 operators, the probability that one ceremony leaves an
operator without its keys or the tree, and the gap of each test against the outputs of the dealer,
are within the bounds of `DkgCompleteness`.

The model is the byte oracle with the table of the fixed function `Th`. -/
theorem dkgCompleteness [Fintype E] [Field E] [Algebra Bit E] (aes : Aes)
    (Th : HashInput → HashOutput) (K : Constants C E) (circuits : TreeGeneration.RowCircuits)
    (settings : Settings) : DkgCompleteness aes Th K circuits settings := by
  intro computes bounded operators size tree
  have generic := mpcCompletenessByte aes Th K _
    (treeGenProgram_keyedCellsFree circuits settings.batchSize bounded).keyCellsFree settings.mode
    (treeGenProgram_separated circuits settings.batchSize bounded) operators tree
  have outputs : honestSessionOutputs (treeGenProgram C circuits settings.batchSize bounded) aes Th K
      settings.mode tree = TreeGeneration.honestCeremonyOutputs aes Th K circuits settings tree := by
    unfold honestSessionOutputs TreeGeneration.honestCeremonyOutputs
    rw [honestSession_treeGenProgram]
  have runs : ∀ h : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)),
      honestSession (treeGenProgram C circuits settings.batchSize bounded) h K settings.mode tree =
        TreeGeneration.honestCeremony h K circuits settings tree :=
    fun h => honestSession_treeGenProgram circuits bounded settings K h tree
  simp only [outputs, runs, treeGenProgram_completenessError_eq] at generic
  refine ⟨generic.1, fun test => ?_⟩
  rw [← dealerSessionOutputs_treeGenProgram circuits bounded settings aes Th computes size tree]
  exact generic.2 test

end ThresholdLeanXmss.Dkg

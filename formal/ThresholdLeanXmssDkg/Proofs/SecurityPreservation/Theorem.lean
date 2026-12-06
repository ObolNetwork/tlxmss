module

public import ThresholdLeanXmssDkg.Proofs.Signing.Probability
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentBound
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoProbability
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Ideal
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Reduction

/-!
# Proofs: the security preservation of the DKG

A forger against the system with the DKG gives the forger `dkgReduction` against the trusted
dealer, with the fixed error, the stream advantage and the binding term.

The proof joins the seed coupling, the emulation of the top sessions and the two cost clauses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- The win of a DKG forger is at most the win of `dkgReduction` against the trusted dealer plus
the other terms of `DkgSecurityPreservation`, for a static coalition of at most `t - 1` of
`n = 2t - 1` operators with `2 ≤ n ≤ 32`, on the byte oracle with the table of the fixed `Th`.

The hypothesis of two operators carries the hash clause of `dkgReductionTop`.

The test `QueryCount.singleton_refutes` shows that this clause is false for one operator. -/
theorem dkgSecurityPreservation [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
    [SampleableType E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ) :
    DkgSecurityPreservation aes Th K circuits settings ceremonies := by
  intro computes bounded two operators
  exact securityPreservation_of_seedEvents aes Th K circuits settings ceremonies
    (Commitments.rare (operators.trans (by decide)) aes Th K circuits settings ceremonies)
    (Echo.lateOpeningRareRaw aes Th K circuits settings ceremonies operators)
    (QueryCount.idealRestSeedGenCounted aes K circuits settings ceremonies)
    (QueryCount.dkgReductionTopHash_of_two_le aes K circuits settings ceremonies two)
    computes bounded two operators

end ThresholdLeanXmss.Dkg

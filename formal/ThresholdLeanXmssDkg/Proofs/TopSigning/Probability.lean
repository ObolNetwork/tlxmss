module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Statement
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Cost
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Answer
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Rounds

/-!
# Hash budget of the reduction to top signing

The bound charges the forger's byte queries and the work of simulating its ceremonies.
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

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (K : Constants C E) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **The reduction hash bound** charges the forger's calls and at most `genReductionCalls C`
additional calls per simulated ceremony. -/
def DkgReductionTopHash : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      ∀ pub, IsQueryBoundP ((dkgReductionTop D K circuits settings ceremonies aes A).main pub)
        (IsTopForgerHash HashSpec C) (q + ceremonies * genReductionCalls C)

end Steps

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

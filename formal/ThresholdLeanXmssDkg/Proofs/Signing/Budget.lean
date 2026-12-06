module

public import ThresholdLeanXmssDkg.Proofs.Signing.Reduction

/-!
# Hash budget for the signing adversary

The ceremony game charges the forger's own calls, its signing requests and the final forgery
test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

variable (C)

/-- **The signing budget** adds one signing answer budget per request and one for the forgery
test to the forger's own hash calls. -/
def signBudget (q r : ℕ) : ℕ := q + (r + 1) * signAnswerCalls C

end ThresholdLeanXmss.Dkg.TreeGeneration

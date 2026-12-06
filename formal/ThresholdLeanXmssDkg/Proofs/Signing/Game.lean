module

public import ThresholdLeanXmssDkg.Proofs.Signing.Sign

/-!
# Cost of a signing oracle answer

One budget covers ordinary signing requests and the final forgery test after the key calls are
counted.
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

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The cost of the honest operators of the signing -/

/-- **The answer budget** covers randomizer searches, Merkle paths and leaves, signing parts,
chain evaluations and verification. -/
def signAnswerCalls (C : Committee) : ℕ :=
  3 * 2 ^ 32 + 4 * 2 ^ (LAYER_HEIGHT + 1) + 4 * (V + 2) * (termCount C + C.n) + 2 ^ 10

end ThresholdLeanXmss.Dkg.TreeGeneration

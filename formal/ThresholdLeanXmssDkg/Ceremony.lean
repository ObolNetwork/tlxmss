module

public import ThresholdLeanXmssDkg.Setup
public import ThresholdLeanXmssDkg.Run

/-!
# The DKG: the ceremonies of the trees

A ceremony runs one PRSS setup and then the batches of its jobs by MPC.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-- The digest of the `k`-th 128 bits of an output. -/
def digestAt (bits : List Bit) (k : ℕ) : Digest := digestOfBits (bits.drop (128 * k))

end ThresholdLeanXmss.Dkg

module

public import ThresholdLeanXmssDkg.Proofs.Signing.Budget

/-!
# The forgery test without a held top tree
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Base (listEquivByteArray)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- With no held top tree the forgery test loses. It is the main step of the fact that a forger
that starts no ceremony of the top tree never wins the forgery game with the DKG. -/
theorem signTest_of_heldTree_top (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4)
    (D : Coalition C) (pub : HeldPublic C) (st : SignState C) (forgery : Tsig.Forgery)
    (h : heldTree D pub .top = none) : signTest lanes D pub st forgery = pure false := by
  unfold signTest
  rw [h]
  cases heldParam D pub <;> rfl

end ThresholdLeanXmss.Dkg.TreeGeneration

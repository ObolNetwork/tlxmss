module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Probability

/-!
# Quorum encoding limit for the parts comparison

The four bytes of `Tsig.quorumBytes` encode 32 operator bits. Quorums that differ only beyond
those bits give the same mask input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashInput HashOutput)

variable {C : Committee}

variable (Th : HashInput → HashOutput)

/-- **The bounded parts comparison** applies when each operator has a bit in the quorum
encoding. Otherwise two quorums can use the same mask cell. -/
def TopPartsHopSmall : Prop := C.n ≤ 32 → TopPartsHop (C := C) Th

/-- The bounded parts comparison, row comparison, joint law and hidden call bound imply top
session emulation when the quorum fits its encoding. -/
theorem topSessionEmulation_of_open_small (parts : TopPartsHopSmall (C := C) Th)
    (rows : TopRowsHop (C := C) Th) (joint : TopJointIdentity (C := C) Th)
    (calls : TopHiddenCallBound (C := C) Th) (operators : C.n ≤ 32) :
    topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_open Th (parts operators) rows joint calls

end ThresholdLeanXmss.Dkg.TreeGeneration

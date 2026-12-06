module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Joint
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.SearchReplay

/-!
# Top session emulation from the game comparisons

The parts and row comparisons combine with the joint event law and the hidden query bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

open EthLib.Cryptography.HashSig (HashInput HashOutput)

variable {C : Committee}

/-- The parts and row comparisons, the joint event law and the hidden query bound imply top
session emulation. -/
theorem topSessionEmulation_of_open (Th : HashInput → HashOutput) (parts : TopPartsHop (C := C) Th)
    (rows : TopRowsHop (C := C) Th)
    (joint : TopJointIdentity (C := C) Th) (calls : TopHiddenCallBound (C := C) Th) :
    topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_steps Th parts (topSearchHop Th) rows (topSpareHop Th)
    (topWinIdentity_of_joint Th joint) (topBindIdentity_of_joint Th joint) (topHitBound_of_calls Th calls)

end ThresholdLeanXmss.Dkg.TreeGeneration

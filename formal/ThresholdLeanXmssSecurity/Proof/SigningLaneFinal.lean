import ThresholdLeanXmssSecurity.Proof.SigningReleasedAlign
import ThresholdLeanXmssSecurity.Proof.SigningSignedSeparation
import ThresholdLeanXmssSecurity.Proof.SigningLaneInputLogged
import ThresholdLeanXmssSecurity.Proof.SigningLane2TraceLink

/-!
# Signing from the single capped lane

Actual released-selection alignment and signed-cache separation give the
released-partner link (`releasedLink`).
-/

open ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.SigningLaneFinal

variable {C : Committee} (prims : Primitives)

/-- The released-partner link for the actual signing game. -/
theorem releasedLink : SigningLinkPaidProof.ReleasedLink prims (C := C) :=
  SigningReleasedLinkProof.releasedLink_of_alignment_separation prims
    (SigningReleasedAlignProof.releasedSelectionAlignment prims)
    (SigningSignedSeparationProof.signedCacheSeparation prims)

end ThresholdLeanXmssSecurity.SigningLaneFinal

/-- info: 'ThresholdLeanXmssSecurity.SigningLaneFinal.releasedLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.SigningLaneFinal.releasedLink

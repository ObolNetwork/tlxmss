module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Proof
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Aligned

/-!
# Proofs: threshold leanXMSS is strongly unforgeable

The adversary corrupts at most `t - 1` of at most 32 operators adaptively.

It makes at most `q` own permutation calls and at most `r ≤ 2^64` operator requests.

It forges with probability at most `(q + securitySlack C r) / 2^127` in the random-permutation
model.

The source is PRAWNS, Definition 3.2, as `doc/sign.md`, Section 4.2, adapts it.
-/

@[expose] public section

namespace ThresholdLeanXmss

/-- Threshold leanXMSS with the trusted dealer is strongly unforgeable with adaptive corruption.

The adversary makes at most `q` calls of the permutation or of its inverse.

It makes at most `2^64` requests to the operators, and the committee has at most 32 operators. -/
theorem stronglyUnforgeable (C : Committee) : ThresholdLeanXmssStronglyUnforgeable C :=
  Reduction.stronglyUnforgeable_of_jointProgramAligned C
    LeanXmssStaged.CappedChain.jointProgramAligned

end ThresholdLeanXmss

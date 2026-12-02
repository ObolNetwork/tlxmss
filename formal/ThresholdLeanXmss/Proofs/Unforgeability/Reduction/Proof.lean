module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Composition
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedHop
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.RealIdentity
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.DistinguisherBudget
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Canonical
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedReplay
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReductionBudgetMain
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.SchemeMapped
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Transfer
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Cost
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Proof
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.WinAnalysis

/-!
# The end theorem

`openStatements` fills the 16 named statements of the reduction contract with their proofs.
With `Tprf.simulationClaim` and the staged target at 127 bits, `OpenStatements.stronglyUnforgeable`
gives the end claim `ThresholdLeanXmssStronglyUnforgeable C 127`.
The staged target follows from the aligned coupling `JointProgramAligned`.
-/

@[expose] public section

set_option autoImplicit false

namespace ThresholdLeanXmss.Reduction

open StagedCoupling

/-- The open statements of the reduction contract, each from its proof. -/
theorem openStatements (C : Committee) : OpenStatements C :=
  ⟨RealIdentity.realIdentity, distinguisherBudget, HopProof.idealLeShadow, ExposureProof.exposureInvariant,
    StagedRun.signLogged, StagedRun.signLeaf, ReplayFacts.canonicalInvariant, StagedRun.admissibleInvariant,
    StagedRun.alternativeWins, @reductionHashBudget C, @reductionRequestBudget C, schemeIsMapped, gameTransfer,
    dealerCost C, replyCost C, checkCost C⟩

/-- The end claim at 127 bits of threshold leanXMSS from the aligned coupling of the staged
signer, with the simulation claim and the reduction contract. -/
theorem stronglyUnforgeable_of_jointProgramAligned (C : Committee)
    (haligned : LeanXmssStaged.CappedChain.JointProgramAligned) :
    ThresholdLeanXmssStronglyUnforgeable C 127 :=
  (openStatements C).stronglyUnforgeable (Tprf.simulationClaim C)
    (LeanXmssStaged.CappedChain.targetJoint_of_jointProgramAligned haligned)

end ThresholdLeanXmss.Reduction

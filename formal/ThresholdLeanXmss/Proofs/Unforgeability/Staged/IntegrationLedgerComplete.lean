module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerAssembly
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawSource
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerCoupling
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerGhostCount
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepAgrees
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerFinish
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawEncoding
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawStructural
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawWords
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLaneRun

/-!
# Proofs: the joint start of the canonical start law

The canonical start law has the joint start.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged

/-- The canonical start law has the joint start. -/
theorem jointStart_startLaw : JointStart startLaw :=
  jointStart_startLaw_of_markedStart markedStart_startLaw

end LeanXmssStaged.CappedChain

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStart
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawSource
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawWordsReplay

/-!
# Proofs: the marked start of the canonical start law

The law of the words of a warm cache gives the marked start of a run of `WarmKeys`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec)
open XmssSecurity.CappedChain

/-- A run of `WarmKeys` has the marked start. -/
theorem markedStart_startLaw : MarkedStart ((simulateQ HashSpec.romImpl WarmKeys).run ∅) viewOf :=
  markedStart_of_sourceWordsLaw sourceWordsLaw

end LeanXmssStaged.CappedChain

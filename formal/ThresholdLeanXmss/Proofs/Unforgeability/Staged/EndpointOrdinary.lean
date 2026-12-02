module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointTree

/-!
# Proofs: a `find` of the eager signer keeps the start of a step

A `find` draws nothing and reveals nothing.
So the monitored state and the record stay as they are.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Digest HashSpec SecretKey)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- A `find` adds no entry to the record. -/
theorem releaseEntries_append_find (l : SLog) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (reply : Option AnswerA) :
    releaseEntries (l ++ [⟨.find e m, reply⟩]) = releaseEntries l := by
  simp [releaseEntries]

end LeanXmssStaged.CappedChain

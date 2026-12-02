module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepOwn
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointOrdinary

/-!
# Proofs: a request of the adversary, and the adaptive step at a `find`

A request runs the instrumented signer on the left and `rightAnswer` on the right.
A `find` makes no draw and no binding on either side. Both replies read the bound message and the
kept result, which the relation makes equal.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Digest FirstLaneOracleSimulation.ActionTrace
    FirstLaneOracleSimulation.eagerTraceImpl FirstLaneOracleSimulation.hazardCount
    SigningCacheTrace)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## A request on both sides -/

/-- A request of the count is a request of the instrumented signer, with the log and the ledger
appended. -/
theorem countImpl_request (v : View) (q : RequestA) (left : CountState) :
    (countImpl v (.inr q)).run left =
      (fun x => (x.1.1.1, ((x.1.1.2, left.1.2.1 ++ [⟨q, x.1.1.1⟩], left.1.2.2 ++ x.1.2), x.2))) <$>
        (ledgerRequest v left.1.1 q).run left.2 := by
  simp only [countImpl, ledgerImpl.eq_2, StateT.run_mk, StateT.run_map, Functor.map_map]

/-- A request of the right-hand program is `rightAnswer`, with the log appended. -/
theorem rightImpl_request (r : RightStart) (table : GlobalChainValueIndex → Digest) (q : RequestA)
    (right : RightState) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((rightImpl r (.inr q)).run right)).run =
      (fun z => ((z.1.1, { z.1.2 with log := right.log ++ [⟨q, z.1.1⟩] }), z.2)) <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (rightAnswer r right q)).run := by
  rw [rightImpl.eq_2, StateT.run, simulateQ_map, WriterT.run_map]

/-! ## A `find` -/

/-- A `find` couples, with equal replies and no change of the caches. -/
theorem rightStep_find (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (used : ℕ) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (left : CountState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hrel : RightRelLedger v table pk initial r left right trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple ((countImpl v (.inr (.find e m))).run left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((rightImpl r (.inr (.find e m))).run right)).run)
      (StepPostLedger v table pk initial r used (.inr (.find e m)) trace) := by
  obtain ⟨⟨hstart, hbound, hfound, hlog, hparam, hseed⟩, hledger, hlinked⟩ := hrel
  let reply : Option AnswerA := if left.1.1.bound e ≠ some m then none
    else (left.1.1.found e).map fun result => .found result.1 result.2
  have hrequest : (ledgerRequest v left.1.1 (.find e m)).run left.2 =
      pure (((reply, left.1.1), []), left.2) := by
    simp only [ledgerRequest, newBinding, schemeEager_sign_find, simulateQ_pure, StateT.run_pure,
      map_pure]
    rfl
  rw [countImpl_request, rightImpl_request, hrequest, rightAnswer.eq_3]
  simp only [simulateQ_pure, WriterT.run_pure', map_pure]
  refine relTriple_pure_pure ?_
  have hreply : reply =
      if right.bound e = some m then (right.found e).map (fun f => AnswerA.found f.1 f.2)
      else none := by
    simp only [reply, ← hbound, ← hfound]
    split_ifs <;> simp_all
  have hx : (((reply, left.1.1), ([] : SigningCacheTrace)), left.2) ∈
      support ((ledgerRequest v left.1.1 (.find e m)).run left.2) := by
    rw [hrequest]
    exact (mem_support_pure_iff _ _).2 rfl
  have hinv := hledger.request hstart.2.2.1 (.find e m) _ hx
  refine Or.inl ⟨hreply, ⟨⟨⟨hinv.1, hstart.2.1, hstart.2.2.1, hstart.2.2.2.1, ?_, ?_⟩, hbound,
    hfound, ?_, hparam, hseed⟩, hinv, ?_⟩, ?_⟩
  · simpa using hstart.2.2.2.2.1
  · rw [releaseEntries_append_find]
    simpa using hstart.2.2.2.2.2
  · change left.1.2.1 ++ _ = right.log ++ _
    rw [show left.1.2.1 = right.log from hlog, hreply]
  · simpa using hlinked
  · simpa [stepCost] using hcount

end LeanXmssStaged.CappedChain

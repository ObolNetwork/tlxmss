module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepOwn

/-!
# Proofs: the check of the forgery couples, with ordered limits

The check runs on the same forgery and log on both sides. Each of its calls is one oracle call of
`oracleStep`, with the state of the instrumented signer fixed. So the encoding clause and the
ledger stay on the good branch. The check makes at most 172 hash calls.
So its hazards stay within the count limit, and a hit within that limit is a hit of the enforced
trace.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (FirstLaneOracleSimulation.eagerTraceImpl HashSpec OracleWorld
    relTriple_simulateQ_bind_bounded_firstLane)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The budget of the check: its remaining hash calls. -/
def CheckBudget {α : Type} (computation : OracleComp OracleWorld α) (fuel : ℕ)
    (_ : QueryCache HashSpec) : Prop :=
  IsQueryBoundP computation (fun t => t.isRight = true) fuel

/-- The check of the forgery couples with the ledger, at each pair of ordered limits. -/
theorem rightTerminalOrderedLedger : RightTerminalOrderedLedger := by
  intro countLimit hitLimit hlimits v table pk initial r y used fuel left right trace hfuel hrel
    hcount htotal
  have hlog : left.1.2.1 = right.log := hrel.1.2.2.2.1
  let check := SufCma.checkForgery schemeEager pk (y, left.1.2.1)
  have key := relTriple_simulateQ_bind_bounded_firstLane table HashSpec.romImpl
    (globalFirstLaneVerifierImpl r.view r.edgeHigh) (fun b c => pure (b, c))
    (fun b s => pure (b, s)) oracleCost
    (fun c causal tr => RightRelLedger v table pk initial r (left.1, c) { right with causal } tr)
    (fun _ _ => True) CheckBudget
    (by
      intro input next fuel' c result hbudget _
      simp only [CheckBudget, isQueryBoundP_query_bind_iff] at hbudget
      cases input with
      | inl n => exact ⟨Nat.zero_le _, by simpa [CheckBudget, oracleCost] using hbudget.2 result.1⟩
      | inr x =>
          refine ⟨by have := hbudget.1; simp only [oracleCost]; simp at this; omega, ?_⟩
          simpa [CheckBudget, oracleCost] using hbudget.2 result.1)
    (by
      intro used' input c causal tr hrel' hcount' _
      refine relTriple_post_mono (oracleStep v table pk initial r used' input (left.1, c)
        { right with causal } tr hrel' hcount') ?_
      rintro a z (⟨h1, h2, h3⟩ | h)
      · exact Or.inl ⟨h1, h2, h3, trivial⟩
      · exact Or.inr h)
    countLimit hitLimit
    (by
      intro value used' fuel' c causal tr _ hrel' hcount' _ htotal'
      simp only [simulateQ_pure, WriterT.run_pure']
      refine relTriple_pure_pure (Or.inl ⟨rfl, by simpa using hrel', ?_⟩)
      simp only [List.empty_eq, List.append_nil]
      omega)
    used 172 check left.2 right.causal (checkQueryBound _ _ _) trace hrel hcount trivial
    (by omega) hlimits
  simp only [Prod.mk.eta, bind_pure] at key
  have hleft : leftFinishLedger pk y left =
      (fun x => (((y, left.1.2.1), x.1), (left.1, x.2))) <$>
        (simulateQ HashSpec.romImpl check).run left.2 := rfl
  have hright : (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (rightFinish r pk y right)).run =
      (fun z => ((((y, right.log), z.1.1), { right with causal := z.1.2 }), z.2)) <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((simulateQ (globalFirstLaneVerifierImpl r.view r.edgeHigh) check).run
            right.causal)).run := by
    rw [rightFinish, ← hlog, simulateQ_map, WriterT.run_map]
  rw [hleft, hright]
  refine relTriple_map (relTriple_post_mono key ?_)
  rintro a z (⟨h1, h2, h3⟩ | h)
  · refine Or.inl ⟨?_, h2, h3⟩
    rw [h1, hlog]
  · exact Or.inr h

end LeanXmssStaged.CappedChain

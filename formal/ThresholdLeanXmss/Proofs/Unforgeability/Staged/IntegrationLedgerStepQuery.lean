module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedger
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationProject

/-!
# Proofs: the encoding actions of an own hash call of the right-hand program

A fresh bottom encoding input emits one query action with the output of the call.
A cached input and an input at no leaf index emit no encoding action.
The encoding clause holds after the matching change of the cache of the source.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (CappedEncodingMonitor.validActions
    CappedEncodingMonitor.validObservedSignLeafIndices
    CappedEncodingMonitor.validObservedSignLeafIndices_append Digest EncodingActionTrace
    EncodingMonitor.observedSignLeafIndices FirstLaneOracleSimulation.ActionTrace
    FirstLaneOracleSimulation.eagerImpl FirstLaneOracleSimulation.eagerTraceImpl
    FirstLaneOracleSimulation.encodingQuery FirstLaneOracleSimulation.traceFragment HashInput
    HashOutput HashSpec LeafIndex OracleWorld SecretKey SigningCacheTrace encodingInputLeafIndex?)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The actions of the right-hand call -/

/-- An own call at no leaf index emits no encoding action. -/
theorem ownQuery_encodingActions_none (r : RightStart) (table : GlobalChainValueIndex → Digest)
    (input : HashInput) (state : GlobalCausalHashState)
    (hleaf : encodingInputLeafIndex? r.view.secretKey.parameter input = none)
    (y : (OracleWorld.Range (.inr input) × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hy : y ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (globalFirstLaneOracleExecution r.view r.edgeHigh (.inr input) state)).run) :
    y.2.encodingActions = [] := by
  rw [globalFirstLaneOracleExecution,
    globalFirstLaneAttackerHashQueryFromHighRun_eq_none _ _ _ _ hleaf,
    simulate_firstLaneEagerTrace_liftRevealProbe, support_map] at hy
  obtain ⟨z, -, rfl⟩ := hy
  exact encodingActions_liftGlobalChainTrace _

/-- An own call at a cached encoding input answers from the cache and emits no action. -/
theorem ownQuery_encodingActions_cached (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (input : HashInput) (state : GlobalCausalHashState)
    (e : LeafIndex) (hleaf : encodingInputLeafIndex? r.view.secretKey.parameter input = some e)
    (output : HashOutput) (hcache : state.cache input = some output)
    (y : (OracleWorld.Range (.inr input) × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hy : y ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (globalFirstLaneOracleExecution r.view r.edgeHigh (.inr input) state)).run) :
    y.1.1 = output ∧ y.2.encodingActions = [] := by
  rw [globalFirstLaneOracleExecution,
    globalFirstLaneAttackerHashQueryFromHighRun_eq_some _ _ _ _ _ hleaf,
    globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached _ _ _ _ _ hcache] at hy
  simp only [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨rfl, rfl⟩

/-- An own call at a fresh encoding input emits the query action with its output. -/
theorem ownQuery_encodingActions_fresh (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (input : HashInput) (state : GlobalCausalHashState)
    (e : LeafIndex) (hleaf : encodingInputLeafIndex? r.view.secretKey.parameter input = some e)
    (hcache : state.cache input = none)
    (y : (OracleWorld.Range (.inr input) × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hy : y ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (globalFirstLaneOracleExecution r.view r.edgeHigh (.inr input) state)).run) :
    y.2.encodingActions = [.query e y.1.1] := by
  rw [globalFirstLaneOracleExecution,
    globalFirstLaneAttackerHashQueryFromHighRun_eq_some _ _ _ _ _ hleaf,
    globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh _ _ _ _ hcache] at hy
  simp [globalFirstLaneFreshEncodingQuery, FirstLaneOracleSimulation.encodingQuery,
    FirstLaneOracleSimulation.eagerTraceImpl, FirstLaneOracleSimulation.eagerImpl,
    FirstLaneOracleSimulation.traceFragment] at hy
  obtain ⟨output, -, rfl⟩ := hy
  rfl

/-! ## The encoding clause on the source cache -/

/-- The encoding clause reads the cache only at encoding inputs. -/
theorem EncodingLinked.congr_cache {secretKey : SecretKey} {bs : SigningCacheTrace}
    {c c' : QueryCache HashSpec} {actions : EncodingActionTrace}
    (h : EncodingLinked secretKey bs c actions)
    (hc : ∀ u e, encodingInputLeafIndex? secretKey.parameter u = some e → c' u = c u) :
    EncodingLinked secretKey bs c' actions where
  fresh := h.fresh
  unsigned := fun e he u output hleaf hbase hcur =>
    h.unsigned e he u output hleaf hbase ((hc u e hleaf).symm.trans hcur)
  before := h.before
  after := fun hnodup entry hentry signature signed target targetOutput hsignature hfresh hsigned
      hleaf hfinal hcur =>
    h.after hnodup entry hentry signature signed target targetOutput hsignature hfresh hsigned
      hleaf hfinal ((hc target _ hleaf).symm.trans hcur)
  valid := h.valid

/-- A fresh encoding input with its query action keeps the encoding clause. -/
theorem EncodingLinked.query_fresh {secretKey : SecretKey} {bs : SigningCacheTrace}
    {c : QueryCache HashSpec} {actions : EncodingActionTrace}
    (h : EncodingLinked secretKey bs c actions) (u : HashInput) (e : LeafIndex) (o : HashOutput)
    (hleaf : encodingInputLeafIndex? secretKey.parameter u = some e) :
    EncodingLinked secretKey bs (c.cacheQuery u o) (actions ++ [.query e o]) where
  fresh := h.fresh.append_actions _
  unsigned := by
    intro e' he' u' o' hleaf' hbase hcur
    by_cases hu : u' = u
    · subst hu
      obtain rfl : e = e' := Option.some.inj (hleaf.symm.trans hleaf')
      rw [QueryCache.cacheQuery_self] at hcur
      obtain rfl := Option.some.inj hcur
      exact ⟨actions, [], by simp⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hu] at hcur
      obtain ⟨before, after, hb⟩ := h.unsigned e' he' u' o' hleaf' hbase hcur
      exact ⟨before, after ++ [.query e o], by simp [hb]⟩
  before := by
    intro entry hentry signature signed target targetOutput hsignature hfresh hsigned hleaf'
      hinitial
    obtain ⟨before, middle, after, hb⟩ :=
      h.before entry hentry signature signed target targetOutput hsignature hfresh hsigned
        hleaf' hinitial
    exact ⟨before, middle, after ++ [.query e o], by simp [hb]⟩
  after := by
    intro hnodup entry hentry signature signed target targetOutput hsignature hfresh hsigned
      hleaf' hfinal hcur
    by_cases ht : target = u
    · subst ht
      have he : e = entry.request.leafIndex := Option.some.inj (hleaf.symm.trans hleaf')
      subst he
      rw [QueryCache.cacheQuery_self] at hcur
      obtain rfl := Option.some.inj hcur
      obtain ⟨signed', before, after, hsigned', hb⟩ := h.fresh entry hentry signature hsignature
        hfresh
      obtain rfl : signed' = signed := Option.some.inj (hsigned'.symm.trans hsigned)
      exact ⟨before, after, [], by simp [hb]⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ ht] at hcur
      obtain ⟨before, middle, after, hb⟩ :=
        h.after hnodup entry hentry signature signed target targetOutput hsignature hfresh hsigned
          hleaf' hfinal hcur
      exact ⟨before, middle, after ++ [.query e o], by simp [hb]⟩
  valid := by
    simp only [CappedEncodingMonitor.validObservedSignLeafIndices_append]
    convert h.valid using 1
    simp only [CappedEncodingMonitor.validObservedSignLeafIndices,
      CappedEncodingMonitor.validActions]
    split_ifs <;> simp [EncodingMonitor.observedSignLeafIndices]

end LeanXmssStaged.CappedChain

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepQuery
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointOwnHash

/-!
# Proofs: the adaptive step at a coin and at an own hash call

A coin has the same draw on both sides and changes no state.
An own hash call is `ownHashStep` on the projection of the right-hand call to its chain actions.
The encoding actions of the full call keep the encoding clause on the good branch.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.randomOracle_run_cache_eq Digest FirstLaneOracleSimulation.ActionTrace
    FirstLaneOracleSimulation.ActionTrace.chainActions_append
    FirstLaneOracleSimulation.ActionTrace.encodingActions_append
    FirstLaneOracleSimulation.CombinedHit FirstLaneOracleSimulation.eagerImpl
    FirstLaneOracleSimulation.eagerTraceImpl FirstLaneOracleSimulation.hazardCount
    FirstLaneOracleSimulation.hazardCount_append FirstLaneOracleSimulation.traceFragment
    FirstLaneOracleSimulation.uniformQuery HashInput HashOutput HashSpec OracleWorld
    RevealProbeOracleSimulation.eagerTraceImpl encodingInputLeafIndex?
    exists_encodingInput_of_encodingInputLeafIndex?_eq_some
    relTriple_of_evalDist_map_eq_with_support_general relTriple_trans_exists
    relTriple_with_support romImpl_query_cache_le)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The postcondition of one adaptive step with the ledger. -/
def StepPostLedger (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (used : ℕ) (input : AdversarySpec.Domain)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (x : AdversarySpec.Range input × CountState)
    (y : (AdversarySpec.Range input × RightState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  (x.1 = y.1.1 ∧ RightRelLedger v table pk initial r x.2 y.1.2 (trace ++ y.2) ∧
      FirstLaneOracleSimulation.hazardCount (trace ++ y.2) ≤ used + stepCost input) ∨
    (FirstLaneOracleSimulation.CombinedHit table (trace ++ y.2) ∧
      FirstLaneOracleSimulation.hazardCount (trace ++ y.2) ≤ used + stepCost input)

/-- A coupling with a projection of a computation is a coupling with the computation. -/
theorem relTriple_of_map_right {α β γ : Type} {oa : ProbComp α} {ob : ProbComp β}
    {oc : ProbComp γ} {R : α → γ → Prop} (g : β → γ) (h : RelTriple oa oc R)
    (hmap : g <$> ob =ᵈ oc) :
    RelTriple oa ob (fun a b => R a (g b) ∧ b ∈ support ob) := by
  classical
  have h2 := relTriple_of_evalDist_map_eq_with_support_general oc ob id g
    (by rw [id_map]; exact hmap.symm)
  refine relTriple_post_mono (relTriple_trans_exists h h2) ?_
  rintro a b ⟨c, hR, hc, -, hb⟩
  exact ⟨hc ▸ hR, hb⟩

/-! ## One oracle call with the ledger fixed -/

/-- The hazard cost of an oracle call: one for a hash call, zero for a coin. -/
def oracleCost : OracleWorld.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The postcondition of one oracle call. The state of the instrumented signer stays `L`. -/
def OraclePostLedger (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (used : ℕ) (t : OracleWorld.Domain)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) (L : LedgerState)
    (R : RightState) (a : OracleWorld.Range t × QueryCache HashSpec)
    (y : (OracleWorld.Range t × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  (a.1 = y.1.1 ∧
      RightRelLedger v table pk initial r (L, a.2) { R with causal := y.1.2 } (trace ++ y.2) ∧
      FirstLaneOracleSimulation.hazardCount (trace ++ y.2) ≤ used + oracleCost t) ∨
    (FirstLaneOracleSimulation.CombinedHit table (trace ++ y.2) ∧
      FirstLaneOracleSimulation.hazardCount (trace ++ y.2) ≤ used + oracleCost t)

/-- A coin couples with equal draws and no change of the states. -/
theorem oracleStep_coin (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (used : ℕ) (n : ℕ) (left : CountState)
    (right : RightState) (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hrel : RightRelLedger v table pk initial r left right trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple ((HashSpec.romImpl (.inl n)).run left.2)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneOracleExecution r.view r.edgeHigh (.inl n) right.causal)).run)
      (OraclePostLedger v table pk initial r used (.inl n) trace left.1 right) := by
  have hleft : (HashSpec.romImpl (.inl n)).run left.2 =
      (fun o => (o, left.2)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
    simp [unifFwdImpl, StateT.run]
    rfl
  have hright : (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (globalFirstLaneOracleExecution r.view r.edgeHigh (.inl n) right.causal)).run =
      (fun o => ((o, right.causal), [])) <$>
        (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
    simp [StateT.run, globalFirstLaneOracleExecution, globalFirstLaneUniformImpl,
      FirstLaneOracleSimulation.uniformQuery, FirstLaneOracleSimulation.eagerTraceImpl,
      FirstLaneOracleSimulation.eagerImpl, FirstLaneOracleSimulation.traceFragment]
  rw [hleft, hright]
  refine relTriple_map (relTriple_post_mono (relTriple_refl _) ?_)
  rintro a b rfl
  refine Or.inl ⟨rfl, ?_, ?_⟩
  · simpa using hrel
  · simpa [oracleCost] using hcount

/-! ## An own hash call -/

/-- The cache of the source changes at most at the queried input. -/
theorem randomOracle_run_cache (x : HashInput) (c : QueryCache HashSpec)
    (a : HashOutput × QueryCache HashSpec) (ha : a ∈ support ((randomOracle x).run c)) :
    c ≤ a.2 ∧ (∀ o, c x = some o → a = (o, c)) ∧ (c x = none → a.2 = c.cacheQuery x a.1) := by
  refine ⟨romImpl_query_cache_le (.inr x) c a ha, fun o hc => ?_, fun hc => ?_⟩
  · rw [QueryImpl.withCaching_run_some _ hc, support_pure] at ha
    exact ha
  · exact Bridge.randomOracle_run_cache_eq x c a.2 a.1 ha

/-- An own hash call couples, with the ledger.

It is `ownHashStep` with the projection of `ownHashProjects`. The encoding actions of the call
are a query action exactly at a fresh encoding input, with the output of the source. -/
theorem oracleStep_hash (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (used : ℕ) (x : HashInput) (left : CountState)
    (right : RightState) (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hrel : RightRelLedger v table pk initial r left right trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple ((HashSpec.romImpl (.inr x)).run left.2)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneOracleExecution r.view r.edgeHigh (.inr x) right.causal)).run)
      (OraclePostLedger v table pk initial r used (.inr x) trace left.1 right) := by
  obtain ⟨⟨hstart, hbound, hfound, hlog, hparam, hseed⟩, hledger, hlinked⟩ := hrel
  let s : GlobalMonitoredCausalState := ⟨right.causal, trace.chainActions⟩
  let w : StableRight := ((r.view, table), r.edgeHigh)
  have hmap : (fun y => globalMonitoredCausalResult s (y.1, y.2.chainActions)) <$>
      (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneOracleExecution r.view r.edgeHigh (.inr x) right.causal)).run =ᵈ
      (monitorGlobalCausalTrace fun causalState =>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl w.1.2)
          ((globalCausalAttackerHashQueryFromHigh (globalChainValueHighTableOfEdges w.2)
            w.1.1.secretKey x).run causalState)).run).run s := by
    rw [monitorGlobalCausalTrace_run, ← Functor.map_map]
    exact (ownHashProjects r table x right.causal).map _
  have h := relTriple_of_map_right _
    (relTriple_with_support (ownHashStep v w pk initial left.1.1 left.2 left.1.2.1 s x hstart))
    hmap
  rw [← romImpl_apply_inr] at h
  refine relTriple_post_mono h ?_
  rintro a y ⟨⟨hpost, ha, -⟩, hy⟩
  have hone := oracleExecution_hazardCount_le_one r table _ right.causal y hy
  have hhazard : FirstLaneOracleSimulation.hazardCount (trace ++ y.2) ≤
      used + oracleCost (.inr x) := by
    rw [FirstLaneOracleSimulation.hazardCount_append]
    change _ ≤ used + 1
    omega
  rcases hpost with ⟨heq, hstart'⟩ | hbad
  swap
  · refine Or.inr ⟨Or.inr ?_, hhazard⟩
    rw [FirstLaneOracleSimulation.ActionTrace.chainActions_append]
    exact GlobalMonitoredCausalState.bad_implies_runObserved table _ hbad
  obtain ⟨hle, hcached, hfresh⟩ := randomOracle_run_cache x left.2 a ha
  have hP : r.view.secretKey.parameter = v.secretKey.parameter :=
    programmedGlobal_secretKey_parameter_eq v w hstart.2.1 hstart.2.2.1 hstart.2.2.2.1
  obtain ⟨-, -, -, -, hfiltered, -⟩ := hstart.2.2.2.2.1
  have hagree := hfiltered.1
  have hlinked' : EncodingLinked v.secretKey left.1.2.2 a.2 (trace ++ y.2).encodingActions := by
    rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
    have hleafR : encodingInputLeafIndex? r.view.secretKey.parameter x =
        encodingInputLeafIndex? v.secretKey.parameter x := by rw [hP]
    cases hleaf : encodingInputLeafIndex? v.secretKey.parameter x with
    | none =>
        rw [ownQuery_encodingActions_none r table x right.causal (hleafR.trans hleaf) y hy,
          List.append_nil]
        refine hlinked.congr_cache fun u e hu => ?_
        have hux : u ≠ x := by
          rintro rfl
          rw [hleaf] at hu
          cases hu
        cases hc : left.2 x with
        | some o => rw [(hcached o hc)]
        | none => rw [hfresh hc, QueryCache.cacheQuery_of_ne _ _ hux]
    | some e =>
        have hcomparable : GlobalSigningComparableHashInput v.secretKey.parameter x := by
          obtain ⟨⟨message, randomness⟩, hinput⟩ :=
            exists_encodingInput_of_encodingInputLeafIndex?_eq_some _ x e hleaf
          exact ⟨e, message, randomness, hinput.symm⟩
        have hsame := hagree x hcomparable
        cases hc : left.2 x with
        | some o =>
            rw [hc] at hsame
            obtain ⟨-, hnil⟩ := ownQuery_encodingActions_cached r table x right.causal e
              (hleafR.trans hleaf) o hsame.symm y hy
            rw [hnil, List.append_nil, hcached o hc]
            exact hlinked
        | none =>
            rw [hc] at hsame
            rw [ownQuery_encodingActions_fresh r table x right.causal e (hleafR.trans hleaf)
              hsame.symm y hy, hfresh hc]
            have heq' : a.1 = y.1.1 := heq
            rw [heq']
            exact hlinked.query_fresh x e y.1.1 hleaf
  refine Or.inl ⟨heq, ⟨⟨?_, hbound, hfound, hlog, hparam, hseed⟩, hledger.mono hle, hlinked'⟩,
    hhazard⟩
  rw [FirstLaneOracleSimulation.ActionTrace.chainActions_append]
  exact hstart'

/-! ## The adaptive step at an oracle call -/

/-- One oracle call couples, with the ledger fixed. -/
theorem oracleStep (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (used : ℕ) (t : OracleWorld.Domain) (left : CountState)
    (right : RightState) (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hrel : RightRelLedger v table pk initial r left right trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple ((HashSpec.romImpl t).run left.2)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneOracleExecution r.view r.edgeHigh t right.causal)).run)
      (OraclePostLedger v table pk initial r used t trace left.1 right) := by
  cases t with
  | inl n => exact oracleStep_coin v table pk initial r used n left right trace hrel hcount
  | inr x => exact oracleStep_hash v table pk initial r used x left right trace hrel hcount

/-- A coin or an own hash call of the adversary couples, with the ledger. -/
theorem rightStep_oracle (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (used : ℕ) (t : OracleWorld.Domain) (left : CountState)
    (right : RightState) (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hrel : RightRelLedger v table pk initial r left right trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple ((countImpl v (.inl t)).run left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((rightImpl r (.inl t)).run right)).run)
      (StepPostLedger v table pk initial r used (.inl t) trace) := by
  have hleft : (countImpl v (.inl t)).run left =
      (fun a => (a.1, (left.1, a.2))) <$> (HashSpec.romImpl t).run left.2 := by
    simp only [countImpl, ledgerImpl, StateT.run_mk, StateT.run_lift, bind_pure_comp]
    rw [StateT.run_map, Functor.map_map]
    rfl
  have hright : (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((rightImpl r (.inl t)).run right)).run =
      (fun y => ((y.1.1, { right with causal := y.1.2 }), y.2)) <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (globalFirstLaneOracleExecution r.view r.edgeHigh t right.causal)).run := by
    rw [rightImpl.eq_1, StateT.run, simulateQ_map, WriterT.run_map]
  rw [hleft, hright]
  have h := oracleStep v table pk initial r used t left right trace hrel hcount
  cases t <;> exact relTriple_map h

end LeanXmssStaged.CappedChain

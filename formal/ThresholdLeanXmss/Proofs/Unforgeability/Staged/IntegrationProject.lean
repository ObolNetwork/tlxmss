module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationTrace

/-!
# Proofs: the projections of the trace of the right-hand program

An own hash call of the right-hand program is the monitored call, with the encoding actions dropped.
A reveal of the right-hand program is the reveal of the hidden-value world, with chain actions only.
The binding of the right-hand program is the binding of the eager signer on its own cache.
Its trace has sign attempts only, so it has no chain action and no hazard.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Digest FirstLaneOracleSimulation.ActionTrace
    FirstLaneOracleSimulation.ActionTrace.chainActions
    FirstLaneOracleSimulation.ActionTrace.encodingActions FirstLaneOracleSimulation.IsHazardQuery
    FirstLaneOracleSimulation.eagerImpl FirstLaneOracleSimulation.eagerTraceImpl
    FirstLaneOracleSimulation.encodingSignAttemptQuery FirstLaneOracleSimulation.hazardCount
    FirstLaneOracleSimulation.liftProbComp FirstLaneOracleSimulation.probeQuery
    FirstLaneOracleSimulation.revealQuery
    FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp
    FirstLaneOracleSimulation.simulate_eagerTrace_support_hazardCount_le
    FirstLaneOracleSimulation.traceFragment FirstLaneOracleSimulation.uniformQuery HashInput
    HashSpec LeafIndex OracleWorld RevealProbeOracleSimulation.ActionTrace
    RevealProbeOracleSimulation.World RevealProbeOracleSimulation.eagerImpl
    RevealProbeOracleSimulation.eagerTraceImpl RevealProbeOracleSimulation.traceFragment
    encodingInputLeafIndex? uniformHashOutput uniformSampleImpl_hash_eq)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The own hash call -/

/-- An own hash call of the right-hand program is the monitored call of `OwnHashStep`. -/
theorem ownHashProjects : OwnHashProjects := by
  intro r table input state
  refine EvalDistEq.of_eq ?_
  rw [← globalFirstLaneErase_attackerHashQueryFromHigh
    (globalChainValueHighTableOfEdges r.edgeHigh) r.view.secretKey input state]
  exact simulate_globalFirstLaneEagerTrace_chainProjection table _

/-- An oracle call of the adversary in the right-hand program makes at most one hazard query. -/
theorem oracleExecution_hazardBound (r : RightStart) (t : OracleWorld.Domain)
    (state : GlobalCausalHashState) :
    (globalFirstLaneOracleExecution r.view r.edgeHigh t state).IsQueryBoundP
      FirstLaneOracleSimulation.IsHazardQuery 1 := by
  cases t with
  | inl n =>
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (globalFirstLaneUniformQuery_hazardBound n) fun _ _ =>
          OracleComp.isQueryBoundP_pure (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0).mono
            (by omega)
  | inr input => exact globalFirstLaneAttackerHashQueryFromHigh_hazardBound _ _ input state

/-- An oracle call of the adversary in the right-hand program has at most one hazard. -/
theorem oracleExecution_hazardCount_le_one (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (t : OracleWorld.Domain)
    (state : GlobalCausalHashState)
    (y : (OracleWorld.Range t × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hy : y ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (globalFirstLaneOracleExecution r.view r.edgeHigh t state)).run) :
    FirstLaneOracleSimulation.hazardCount y.2 ≤ 1 :=
  FirstLaneOracleSimulation.simulate_eagerTrace_support_hazardCount_le table _ 1
    (oracleExecution_hazardBound r t state) y hy

/-! ## The reveals -/

/-- A lifted computation of the hidden-value world has its eager trace there, as chain
actions. -/
theorem simulate_firstLaneEagerTrace_liftRevealProbe {α : Type}
    (table : GlobalChainValueIndex → Digest)
    (computation : OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex) α) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneLiftRevealProbe computation)).run =
      Prod.map id liftGlobalChainTrace <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table) computation).run := by
  rw [globalFirstLaneLiftRevealProbe, ← QueryImpl.simulateQ_compose]
  symm
  apply QueryImpl.mapLog_run_simulateQ_of_query
  · rfl
  · intro left right
    simp [liftGlobalChainTrace]
  · intro input
    cases input <;>
      simp [globalFirstLaneRevealProbeImpl, FirstLaneOracleSimulation.eagerTraceImpl,
        FirstLaneOracleSimulation.eagerImpl, FirstLaneOracleSimulation.traceFragment,
        FirstLaneOracleSimulation.uniformQuery, FirstLaneOracleSimulation.probeQuery,
        FirstLaneOracleSimulation.revealQuery, RevealProbeOracleSimulation.eagerTraceImpl,
        RevealProbeOracleSimulation.eagerImpl, RevealProbeOracleSimulation.traceFragment,
        liftGlobalChainTrace, WriterT.run_tell]

/-- The reveals of `revealNew` are the reveals of the new coordinates, with the values of the
table. -/
theorem simulate_eagerTrace_revealNew (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (revealNew indices state)).run =
      pure (globalIndicesRevealResult table
          (indices.filter fun index => (state.revealed index).isNone) state,
        liftGlobalChainTrace (globalIndicesRevealTrace table
          (indices.filter fun index => (state.revealed index).isNone))) := by
  rw [revealNew, simulateQ_map, WriterT.run_map, simulate_firstLaneEagerTrace_liftRevealProbe,
    simulate_eagerTrace_revealGlobalIndices]
  simp

/-- A reveal trace has no hazard. -/
theorem hazardCount_liftGlobalChainTrace_reveal (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) :
    FirstLaneOracleSimulation.hazardCount
      (liftGlobalChainTrace (globalIndicesRevealTrace table indices)) = 0 := by
  induction indices with
  | nil => rfl
  | cons index indices ih =>
      simpa [globalIndicesRevealTrace, liftGlobalChainTrace,
        FirstLaneOracleSimulation.hazardCount] using ih

/-- A lifted chain trace has no encoding action. -/
theorem encodingActions_liftGlobalChainTrace
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    (liftGlobalChainTrace trace).encodingActions = [] := by
  induction trace with
  | nil => rfl
  | cons action trace ih =>
      simp [liftGlobalChainTrace, FirstLaneOracleSimulation.ActionTrace.encodingActions]

/-! ## The binding -/

/-- Each action of the trace is a sign attempt of the encoding monitor. -/
def SignAttemptsOnly (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) :
    Prop :=
  ∀ action ∈ trace, ∃ leafIndex output, action = .encoding (.sign leafIndex output)

theorem SignAttemptsOnly.chainActions_eq_nil
    {trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex}
    (h : SignAttemptsOnly trace) : trace.chainActions = [] := by
  induction trace with
  | nil => rfl
  | cons action trace ih =>
      obtain ⟨leafIndex, output, rfl⟩ := h action List.mem_cons_self
      simpa [FirstLaneOracleSimulation.ActionTrace.chainActions] using
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem SignAttemptsOnly.hazardCount_eq_zero
    {trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex}
    (h : SignAttemptsOnly trace) : FirstLaneOracleSimulation.hazardCount trace = 0 := by
  induction trace with
  | nil => rfl
  | cons action trace ih =>
      obtain ⟨leafIndex, output, rfl⟩ := h action List.mem_cons_self
      simpa [FirstLaneOracleSimulation.hazardCount] using
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)

-- The three cases of a hash call of the signer are rewritten one at a time.
-- A `simp` or a `split` through the match makes the kernel check recurse too deep.
theorem rightSignerImpl_cached (r : RightStart) (input : HashInput)
    (state : GlobalCausalHashState) (output : OracleWorld.Range (.inr input))
    (hcache : state.cache input = some output) :
    (rightSignerImpl r (.inr input)).run state = pure (output, state) := by
  rw [rightSignerImpl.eq_2, StateT.run, hcache]

theorem rightSignerImpl_encoding (r : RightStart) (input : HashInput)
    (state : GlobalCausalHashState) (leafIndex : LeafIndex) (hcache : state.cache input = none)
    (hleaf : encodingInputLeafIndex? r.view.secretKey.parameter input = some leafIndex) :
    (rightSignerImpl r (.inr input)).run state =
      (globalFirstLaneFreshEncodingQuery .sign leafIndex input state :
        OracleComp GlobalFirstLaneWorld
          (OracleWorld.Range (.inr input) × GlobalCausalHashState)) := by
  rw [rightSignerImpl.eq_2, StateT.run, hcache, hleaf]

theorem rightSignerImpl_fresh (r : RightStart) (input : HashInput)
    (state : GlobalCausalHashState) (hcache : state.cache input = none)
    (hleaf : encodingInputLeafIndex? r.view.secretKey.parameter input = none) :
    (rightSignerImpl r (.inr input)).run state =
      ((fun output => (output, state.setCache (state.cache.cacheQuery input output))) <$>
        FirstLaneOracleSimulation.liftProbComp uniformHashOutput :
          OracleComp GlobalFirstLaneWorld
            (OracleWorld.Range (.inr input) × GlobalCausalHashState)) := by
  rw [rightSignerImpl.eq_2, StateT.run, hcache, hleaf]
  rfl

/-- One call of the signer of the right-hand program is a call of the random oracle on its
cache. -/
theorem rightSignerImpl_eagerTrace (r : RightStart) (table : GlobalChainValueIndex → Digest)
    (input : OracleWorld.Domain) (state : GlobalCausalHashState) :
    (fun x => (x.1.1, x.1.2.cache)) <$> (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((rightSignerImpl r input).run state)).run =
      (HashSpec.romImpl input).run state.cache := by
  cases input with
  | inl n =>
      rw [show (rightSignerImpl r (.inl n)).run state =
          FirstLaneOracleSimulation.uniformQuery n >>= fun output => pure (output, state) from rfl]
      simp [unifFwdImpl, FirstLaneOracleSimulation.uniformQuery,
        FirstLaneOracleSimulation.eagerTraceImpl, FirstLaneOracleSimulation.eagerImpl,
        FirstLaneOracleSimulation.traceFragment]
  | inr input =>
      rw [HashSpec.romImpl_apply_inr]
      cases hcache : state.cache input with
      | some output =>
          rw [rightSignerImpl_cached r input state output hcache,
            QueryImpl.withCaching_run_some _ hcache]
          simp
      | none =>
          rw [QueryImpl.withCaching_run_none _ hcache, uniformSampleImpl_hash_eq]
          cases hleaf : encodingInputLeafIndex? r.view.secretKey.parameter input with
          | some leafIndex =>
              rw [rightSignerImpl_encoding r input state leafIndex hcache hleaf]
              simp [globalFirstLaneFreshEncodingQuery,
                FirstLaneOracleSimulation.encodingSignAttemptQuery,
                FirstLaneOracleSimulation.eagerTraceImpl, FirstLaneOracleSimulation.eagerImpl,
                FirstLaneOracleSimulation.traceFragment]
              rfl
          | none =>
              rw [rightSignerImpl_fresh r input state hcache hleaf]
              simp [FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp]
              rfl

/-- A run of the signer of the right-hand program is a run of the random oracle on its cache. -/
theorem rightSigner_eagerTrace_run {α : Type} (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (oa : OracleComp OracleWorld α)
    (state : GlobalCausalHashState) :
    (fun x => (x.1.1, x.1.2.cache)) <$> (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (rightSignerImpl r) oa).run state)).run =
      (simulateQ HashSpec.romImpl oa).run state.cache := by
  induction oa using OracleComp.inductionOn generalizing state with
  | pure a => simp
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
        map_bind]
      rw [← rightSignerImpl_eagerTrace r table input state, bind_map_left]
      refine bind_congr fun x => ?_
      rw [← ih x.1.1 x.1.2]
      simp [Functor.map_map]

/-- One call of the signer of the right-hand program has sign attempts only, and it changes only
the cache of the state. -/
theorem rightSignerImpl_eagerTrace_support (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (input : OracleWorld.Domain)
    (state : GlobalCausalHashState)
    (x : (OracleWorld.Range input × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hx : x ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((rightSignerImpl r input).run state)).run) :
    SignAttemptsOnly x.2 ∧ x.1.2 = state.setCache x.1.2.cache := by
  cases input with
  | inl n =>
      rw [show (rightSignerImpl r (.inl n)).run state =
          FirstLaneOracleSimulation.uniformQuery n >>= fun output => pure (output, state) from rfl]
        at hx
      simp [FirstLaneOracleSimulation.uniformQuery, FirstLaneOracleSimulation.eagerTraceImpl,
        FirstLaneOracleSimulation.eagerImpl, FirstLaneOracleSimulation.traceFragment] at hx
      obtain ⟨y, rfl⟩ := hx
      exact ⟨by simp [SignAttemptsOnly], rfl⟩
  | inr input =>
      cases hcache : state.cache input with
      | some output =>
          rw [rightSignerImpl_cached r input state output hcache] at hx
          simp at hx
          subst hx
          exact ⟨by simp [SignAttemptsOnly], rfl⟩
      | none =>
          cases hleaf : encodingInputLeafIndex? r.view.secretKey.parameter input with
          | some leafIndex =>
              rw [rightSignerImpl_encoding r input state leafIndex hcache hleaf] at hx
              simp [globalFirstLaneFreshEncodingQuery,
                FirstLaneOracleSimulation.encodingSignAttemptQuery,
                FirstLaneOracleSimulation.eagerTraceImpl, FirstLaneOracleSimulation.eagerImpl,
                FirstLaneOracleSimulation.traceFragment] at hx
              obtain ⟨output, -, rfl⟩ := hx
              exact ⟨by simp [SignAttemptsOnly], rfl⟩
          | none =>
              rw [rightSignerImpl_fresh r input state hcache hleaf] at hx
              simp [FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp] at hx
              obtain ⟨output, -, rfl⟩ := hx
              exact ⟨by simp [SignAttemptsOnly], rfl⟩

/-- A run of the signer of the right-hand program has sign attempts only, and it changes only the
cache of the state. -/
theorem rightSigner_eagerTrace_run_support {α : Type} (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (oa : OracleComp OracleWorld α)
    (state : GlobalCausalHashState)
    (x : (α × GlobalCausalHashState) × FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hx : x ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((simulateQ (rightSignerImpl r) oa).run state)).run) :
    SignAttemptsOnly x.2 ∧ x.1.2 = state.setCache x.1.2.cache := by
  induction oa using OracleComp.inductionOn generalizing state x with
  | pure a =>
      simp at hx
      subst hx
      exact ⟨by simp [SignAttemptsOnly], rfl⟩
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
        mem_support_bind_iff, support_map, Set.mem_image] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      obtain ⟨hy1, hy2⟩ := rightSignerImpl_eagerTrace_support r table input state y hy
      obtain ⟨hz1, hz2⟩ := ih y.1.1 y.1.2 z hz
      refine ⟨fun action haction => ?_, ?_⟩
      · rcases List.mem_append.1 haction with h | h
        exacts [hy1 action h, hz1 action h]
      · change z.1.2 = state.setCache z.1.2.cache
        rw [hz2, hy2]
        rfl

/-- The draws of the right-hand program are the draws of the eager signer, with its bound
messages and its kept results. -/
theorem rightBindingDraws_eq (r : RightStart) (s : RightState) (st : StateE) (q : RequestA)
    (hbound : st.bound = s.bound) (hfound : st.found = s.found)
    (hparam : st.key.publicParam = r.key.publicParam) (hseed : st.key.seed = r.key.seed) :
    rightBindingDraws r s q =
      (fun st' : StateE => (st'.bound, st'.found)) <$> bindingDraws st q := by
  have hsearch : ∀ e m, (search Xmss.Unforgeability.H st.toStateA e m :
      OracleComp HashSpec (Option Found)) = searchOfKey Xmss.Unforgeability.H r.key e m := by
    intro e m
    simp only [search, searchOfKey, Xmss.randomizerBase, IdealKey.prf, hparam, hseed]
  cases q with
  | tree b => simp [rightBindingDraws, bindingDraws, hbound, hfound]
  | find e m => simp [rightBindingDraws, bindingDraws, hbound, hfound]
  | opening e m | sign e m =>
      simp only [rightBindingDraws, bindingDraws, StateA.refuses, StateE.bindWith, hbound]
      by_cases hrefuse : Option.any (fun x => x != m) (s.bound e) = true
      · simp [hrefuse, hbound, hfound]
      · by_cases hbind : s.bound e = some m
        · simp [hbind, hbound, hfound]
        · simp only [hrefuse, hbind, ite_false, hsearch, liftM_bind, liftM_pure]
          simp [StateA.bind, hbound, hfound, bind_pure_comp]

/-- The binding of the right-hand program has the draws of `bindingDraws` on its own cache. -/
theorem bindingProjects : BindingProjects := by
  intro r table s st q hbound hfound hparam hseed
  refine ⟨EvalDistEq.of_eq ?_, fun x hx => ?_⟩
  · rw [rightSigner_eagerTrace_run, rightBindingDraws_eq r s st q hbound hfound hparam hseed,
      simulateQ_map, StateT.run_map]
  · obtain ⟨htrace, hstate⟩ := rightSigner_eagerTrace_run_support r table _ s.causal x hx
    exact ⟨htrace.chainActions_eq_nil, htrace.hazardCount_eq_zero, hstate⟩

end LeanXmssStaged.CappedChain

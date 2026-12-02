module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointOrdinary
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointOwnHash
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSearch

/-!
# Proofs: an `opening` of the eager signer keeps the start of a step

The search of a new binding queries only inputs at which the two caches agree.
So the source cache and the monitored cache make the same draws.
An `opening` reveals no chain value, so the monitored state changes only its cache.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.OnlyQueries Digest HashCachesAgreeOn HashInput HashSpec OracleWorld
    SecretKey relTriple_with_support)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## One hash computation on two caches -/

/-- A hash computation makes the same draws on two caches that agree at its inputs.

Each input is a comparable input, or an input that the base cache does not have. -/
theorem relTriple_run_of_onlyQueries {δ : Type} (inputs : HashInput → Prop)
    (leftBase : QueryCache HashSpec) {computation : OracleComp HashSpec δ}
    (hqueries : Bridge.OnlyQueries (fun u => inputs u ∨ leftBase u = none) computation)
    (left right : QueryCache HashSpec) (hagrees : HashCachesAgreeOn inputs left right)
    (hfiltered : FilteredCacheExtensionRelation leftBase left right) :
    RelTriple
      ((simulateQ HashSpec.romImpl (liftM computation : OracleComp OracleWorld δ)).run left)
      ((simulateQ HashSpec.romImpl (liftM computation : OracleComp OracleWorld δ)).run right)
      (fun x y => x.1 = y.1 ∧ HashCachesAgreeOn inputs x.2 y.2 ∧ left ≤ x.2 ∧ right ≤ y.2 ∧
        FilteredCacheExtensionRelation leftBase x.2 y.2) := by
  rw [QueryImpl.simulateQ_add_liftM_right]
  induction hqueries generalizing left right with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure]
      exact relTriple_pure_pure ⟨rfl, hagrees, le_rfl, le_rfl, hfiltered⟩
  | query input hinput next _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have hcurrent : left input = right input := by
        rcases hinput with hinput | hinput
        · exact hagrees input hinput
        · rcases hfiltered input with h | ⟨hleft, hright⟩
          · exact h
          · rw [hleft, hinput, hright]
      apply relTriple_bind (relTriple_randomOracle_run_of_current_eq_filtered inputs leftBase
        left right input hcurrent hagrees hfiltered)
      rintro a b ⟨heq, hagrees', hleft, hright, hfiltered'⟩
      rw [heq]
      refine relTriple_post_mono (ih b.1 a.2 b.2 hagrees' hfiltered') ?_
      rintro x y ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, hleft.trans h3, hright.trans h4, h5⟩

/-! ## The monitored state after an `opening` -/

/-- An `opening` adds no entry to the record. -/
theorem releaseEntries_append_opening (l : SLog) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (reply : Option AnswerA) :
    releaseEntries (l ++ [⟨.opening e m, reply⟩]) = releaseEntries l := by
  simp [releaseEntries]

/-- An `opening` reveals no chain value. -/
theorem signStepNext_opening (table : GlobalChainValueIndex → Digest) (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (e : Xmss.LeafIndex) (m : Xmss.Message) (reply : Option AnswerA)
    (state : GlobalMonitoredCausalState) :
    signStepNext table cache secretKey (.opening e m) reply state = state := by
  simp [signStepNext, signReleaseIndices, globalIndicesRevealResult, globalIndicesRevealTrace]

/-- The monitored relation holds after the same draws on both caches. -/
theorem _root_.XmssSecurity.CappedChain.GlobalMonitoredFilteredStateRelation.setCache {v : View}
    {right : View × (GlobalChainValueIndex → Digest)} {c : QueryCache HashSpec}
    {s : GlobalMonitoredCausalState} (h : GlobalMonitoredFilteredStateRelation v right c s)
    {c' cs' : QueryCache HashSpec} (hle : c ≤ c') (hright : s.causal.cache ≤ cs')
    (hagrees : HashCachesAgreeOn (GlobalSigningComparableHashInput v.secretKey.parameter) c' cs')
    (hfiltered : FilteredCacheExtensionRelation v.cache c' cs') :
    GlobalMonitoredFilteredStateRelation v right c' ⟨s.causal.setCache cs', s.trace⟩ := by
  obtain ⟨monitor, hobserved, hmonitorAgrees, hrevealed, hcausal, hretained⟩ := h
  exact ⟨monitor, hobserved, hmonitorAgrees, hrevealed,
    ⟨hagrees, hfiltered, hcausal.2.2.1.trans hle, hcausal.2.2.2.1, hcausal.2.2.2.2⟩,
    fun input hmerkle output houtput => hright (hretained input hmerkle output houtput)⟩

/-! ## `opening` -/

/-- An `opening` of the eager signer keeps the start of a step. -/
theorem ordinaryStepAt_opening (e : Xmss.LeafIndex) (m : Xmss.Message) :
    OrdinaryStepAt (.opening e m) := by
  intro v w pk initial st c l s hstart
  obtain ⟨hsource, hstable, hview, hright, hmonitor, hcovered⟩ := hstart
  have hstep := sourceStepAt_opening e m v pk initial st c l hsource
  have hparam : toDigest st.key.publicParam = v.secretKey.parameter := by
    rw [hsource.2.2.1]
    exact hsource.2.2.2.2.1
  obtain ⟨-, -, -, -, hcausal, -⟩ := id hmonitor
  have hcore : RelTriple
      ((simulateQ HashSpec.romImpl (schemeEager.sign st (.opening e m))).run c)
      ((simulateQ HashSpec.romImpl (bindingDraws st (.opening e m))).run s.causal.cache)
      (fun x y => x.1.2.bound = y.1.bound ∧ x.1.2.found = y.1.found ∧
        x.1.1 = OrdinaryReply v st y.1 (.opening e m) ∧ c ≤ x.2 ∧
        GlobalMonitoredFilteredStateRelation v w.1 x.2 ⟨s.causal.setCache y.2, s.trace⟩) := by
    cases hr : st.refuses e m with
    | true =>
        have hsign : schemeEager.sign st (.opening e m) = pure (none, st) := by
          change liftM (answerEager Xmss.Unforgeability.H st (.opening e m)) = _
          simp only [answerEager, answerEagerWith, hr, ite_true]
          rfl
        rw [hsign]
        simp only [bindingDraws, hr, ite_true, simulateQ_pure, StateT.run_pure]
        exact relTriple_pure_pure ⟨rfl, rfl, by simp [OrdinaryReply, hr], le_rfl, hmonitor⟩
    | false =>
        have hqueries : Bridge.OnlyQueries
            (fun u => GlobalSigningComparableHashInput v.secretKey.parameter u ∨ v.cache u = none)
            (st.bindWith (search Xmss.Unforgeability.H) e m) := by
          by_cases hb : st.bound e = some m
          · have hbind : st.bindWith (search Xmss.Unforgeability.H) e m = pure st := by
              simp only [StateE.bindWith, hb, ite_true]
            rw [hbind]
            exact .pure st
          · rw [bindWith_search_new Xmss.Unforgeability.H st e m hb]
            exact (search_onlyQueries e m v st.toStateA hview hparam).map _
        have hdraws := relTriple_run_of_onlyQueries _ v.cache hqueries c s.causal.cache hcausal.1
          hcausal.2.1
        rw [schemeEager_sign_opening st e m hr]
        simp only [bindingDraws, hr, Bool.false_eq_true, ite_false, simulateQ_map, StateT.run_map]
        rw [← id_map ((simulateQ HashSpec.romImpl (liftM (st.bindWith
          (search Xmss.Unforgeability.H) e m) : OracleComp OracleWorld StateE)).run
          s.causal.cache)]
        apply relTriple_map
        refine relTriple_post_mono hdraws ?_
        rintro x y ⟨heq, hagrees, hle, hrightLe, hfiltered⟩
        exact ⟨congrArg StateA.bound (congrArg StateE.toStateA heq), congrArg StateE.found heq,
          by simp [OrdinaryReply, hr], hle, hmonitor.setCache hle hrightLe hagrees hfiltered⟩
  refine relTriple_post_mono (relTriple_with_support hcore) ?_
  rintro x y ⟨⟨hbound, hfound, hreply, hle, hrelation⟩, hx, -⟩
  refine ⟨hbound, hfound, hreply, (fun e' m' h => by cases h), ?_⟩
  rw [signStepNext_opening]
  refine ⟨(hstep x hx).2, hstable, hview, hright, hrelation, ?_⟩
  rw [releaseEntries_append_opening]
  exact GlobalMonitoredCausalStateCovered.mono
    (state := ⟨s.causal.setCache y.2, s.trace⟩) hcovered
    fun index hindex => Released.mono_cache hle hindex

end LeanXmssStaged.CappedChain

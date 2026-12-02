module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepFind
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepTrials
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSignAfter

/-!
# Proofs: the trial loop of a new binding on both sides

On the right, each fresh trial of the search is a sign attempt with its output. A rejected trial
has no valid digest, so the binding has at most one valid sign attempt, at its own leaf index.
Each encoding input that the run adds to the cache has its sign attempt.
On the left, the selected trial is in the cache after the search.
A new binding with these facts keeps the encoding clause.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.queryH_eq CappedEncodingMonitor.ActionValid
    CappedEncodingMonitor.validActions CappedEncodingMonitor.validObservedSignLeafIndices
    CappedEncodingMonitor.validObservedSignLeafIndices_append Concrete.CacheView.encodingInput
    Digest EncodingActionTrace EncodingMonitor.observedSignLeafIndices
    FirstLaneOracleSimulation.ActionTrace FirstLaneOracleSimulation.ActionTrace.encodingActions
    FirstLaneOracleSimulation.ActionTrace.encodingActions_append
    FirstLaneOracleSimulation.eagerImpl FirstLaneOracleSimulation.eagerTraceImpl
    FirstLaneOracleSimulation.encodingSignAttemptQuery
    FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp
    FirstLaneOracleSimulation.traceFragment FirstLaneOracleSimulation.uniformQuery HashInput
    HashOutput HashSpec LeafIndex OracleWorld PublicParameter SecretKey SigningCacheEntry
    SigningCacheTrace SigningCacheTrace.leafIndices SigningCacheTrace.leafIndices_append
    TargetSum.ValidDigest encodingInputLeafIndex? encodingInputLeafIndex?_encodingInput
    exists_encodingInput_of_encodingInputLeafIndex?_eq_some truncateHash)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## One hash call of the right-hand signer -/

/-- In one hash call of the right-hand signer, a cached input changes nothing. A fresh input is
written with its output. A fresh encoding input is a sign attempt with its output. -/
theorem rightSignerImpl_inr_support (r : RightStart) (table : GlobalChainValueIndex → Digest)
    (x : HashInput) (state : GlobalCausalHashState)
    (y : (OracleWorld.Range (.inr x) × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hy : y ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((rightSignerImpl r (.inr x)).run state)).run) :
    (state.cache x ≠ none → y.1.2.cache = state.cache ∧ y.2.encodingActions = []) ∧
    (state.cache x = none → y.1.2.cache = state.cache.cacheQuery x y.1.1 ∧
      (∀ l, encodingInputLeafIndex? r.view.secretKey.parameter x = some l →
        y.2.encodingActions = [.sign l y.1.1]) ∧
      (encodingInputLeafIndex? r.view.secretKey.parameter x = none →
        y.2.encodingActions = [])) := by
  cases hcache : state.cache x with
  | some output =>
      rw [rightSignerImpl_cached r x state output hcache] at hy
      simp only [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  | none =>
      refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
      cases hleaf : encodingInputLeafIndex? r.view.secretKey.parameter x with
      | some l =>
          rw [rightSignerImpl_encoding r x state l hcache hleaf] at hy
          simp [globalFirstLaneFreshEncodingQuery,
            FirstLaneOracleSimulation.encodingSignAttemptQuery,
            FirstLaneOracleSimulation.eagerTraceImpl, FirstLaneOracleSimulation.eagerImpl,
            FirstLaneOracleSimulation.traceFragment] at hy
          obtain ⟨output, -, rfl⟩ := hy
          refine ⟨rfl, fun l' hl' => ?_, fun h => by simp at h⟩
          obtain rfl := Option.some.inj hl'
          rfl
      | none =>
          rw [rightSignerImpl_fresh r x state hcache hleaf] at hy
          simp [FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp] at hy
          obtain ⟨output, -, rfl⟩ := hy
          exact ⟨rfl, ⟨fun l h => by simp at h, fun _ => rfl⟩⟩

/-- A coin of the right-hand signer changes nothing and emits nothing. -/
theorem rightSignerImpl_inl_support (r : RightStart) (table : GlobalChainValueIndex → Digest)
    (n : ℕ) (state : GlobalCausalHashState)
    (y : (OracleWorld.Range (.inl n) × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hy : y ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((rightSignerImpl r (.inl n)).run state)).run) :
    y.1.2 = state ∧ y.2 = [] := by
  rw [show (rightSignerImpl r (.inl n)).run state =
      FirstLaneOracleSimulation.uniformQuery n >>= fun output => pure (output, state) from rfl]
    at hy
  simp [FirstLaneOracleSimulation.uniformQuery, FirstLaneOracleSimulation.eagerTraceImpl,
    FirstLaneOracleSimulation.eagerImpl, FirstLaneOracleSimulation.traceFragment] at hy
  obtain ⟨o, rfl⟩ := hy
  exact ⟨rfl, rfl⟩

/-- A run of the right-hand signer only extends its cache. -/
theorem rightSigner_run_cache_le {α : Type} (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (oa : OracleComp OracleWorld α)
    (state : GlobalCausalHashState)
    (z : (α × GlobalCausalHashState) × FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hz : z ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((simulateQ (rightSignerImpl r) oa).run state)).run) :
    state.cache ≤ z.1.2.cache := by
  have h : (z.1.1, z.1.2.cache) ∈ support ((simulateQ HashSpec.romImpl oa).run state.cache) := by
    rw [← rightSigner_eagerTrace_run r table oa state, support_map]
    exact ⟨z, hz, rfl⟩
  exact le_of_mem_support_romImpl oa h

/-! ## The new encoding inputs of a run -/

/-- Each encoding input that a run of the right-hand signer adds has its sign attempt. -/
theorem rightSigner_run_newEncoding {α : Type} (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (oa : OracleComp OracleWorld α)
    (state : GlobalCausalHashState)
    (z : (α × GlobalCausalHashState) × FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hz : z ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((simulateQ (rightSignerImpl r) oa).run state)).run)
    (u : HashInput) (l : LeafIndex) (o : HashOutput)
    (hleaf : encodingInputLeafIndex? r.view.secretKey.parameter u = some l)
    (hnone : state.cache u = none) (hsome : z.1.2.cache u = some o) :
    ∃ before after, z.2.encodingActions = before ++ [.sign l o] ++ after := by
  induction oa using OracleComp.inductionOn generalizing state z with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      rw [hnone] at hsome
      cases hsome
  | query_bind t next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
        mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, w, hw, rfl⟩ := hz
      change w.1.2.cache u = some o at hsome
      change ∃ before after, (y.2 ++ w.2).encodingActions = _
      rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
      cases hmid : y.1.2.cache u with
      | none =>
          obtain ⟨before, after, h⟩ := ih y.1.1 y.1.2 w hw hmid hsome
          exact ⟨y.2.encodingActions ++ before, after, by rw [h]; simp⟩
      | some o' =>
          have hle := rightSigner_run_cache_le r table _ y.1.2 w hw
          have ho : o' = o := Option.some.inj ((hle hmid).symm.trans hsome)
          subst ho
          cases t with
          | inl n =>
              obtain ⟨hstate, -⟩ := rightSignerImpl_inl_support r table n state y hy
              rw [hstate, hnone] at hmid
              cases hmid
          | inr x =>
              obtain ⟨-, hfresh⟩ := rightSignerImpl_inr_support r table x state y hy
              by_cases hx : state.cache x = none
              · obtain ⟨hcache, hsign, -⟩ := hfresh hx
                have hux : u = x := by
                  by_contra hne
                  rw [hcache, QueryCache.cacheQuery_of_ne _ _ hne, hnone] at hmid
                  cases hmid
                subst hux
                rw [hcache, QueryCache.cacheQuery_self] at hmid
                obtain rfl := Option.some.inj hmid
                rw [hsign l hleaf]
                exact ⟨[], w.2.encodingActions, rfl⟩
              · obtain ⟨hcache, -⟩ := (rightSignerImpl_inr_support r table x state y hy).1 hx
                rw [hcache, hnone] at hmid
                cases hmid

/-! ## The valid sign attempts of the trial loop -/

/-- The hash of the right-hand signer on the oracle of the hash alone. -/
noncomputable def rightSignerHash (r : RightStart) :
    QueryImpl HashSpec (StateT GlobalCausalHashState (OracleComp GlobalFirstLaneWorld)) :=
  fun x => rightSignerImpl r (.inr x)

/-- A lifted hash computation runs on the right-hand signer as on its hash. -/
theorem simulateQ_rightSigner_liftM {α : Type} (r : RightStart) (oa : OracleComp HashSpec α) :
    simulateQ (rightSignerImpl r) (liftM oa : OracleComp OracleWorld α) =
      simulateQ (rightSignerHash r) oa := by
  rw [← liftComp_eq_liftM]
  exact QueryImpl.simulateQ_liftComp_right_eq_of_apply _ _ (fun _ => rfl) oa

/-- A trial loop has at most one valid sign attempt, at its leaf index.

Each trial queries an encoding input of the leaf index `l`. A trial that the test rejects has no
valid digest. -/
theorem rightTrials_validSigns {κ β : Type} (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (trial : ℕ → κ)
    (test : κ → OracleComp HashSpec (Option β)) (input : κ → HashInput)
    (g : HashOutput → Option β) (l : LeafIndex)
    (htest : ∀ k, test k = liftM (HashSpec.query (input k)) >>= fun u => pure (g u))
    (hleaf : ∀ k, encodingInputLeafIndex? r.view.secretKey.parameter (input k) = some l)
    (hg : ∀ u, g u = none → ¬ TargetSum.ValidDigest (truncateHash u)) :
    ∀ (fuel c : ℕ) (state : GlobalCausalHashState)
      (z : (Option (κ × β) × GlobalCausalHashState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
      z ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (rightSignerHash r) (Wots.findFirst trial test c fuel)).run state)).run →
      (CappedEncodingMonitor.validObservedSignLeafIndices z.2.encodingActions).Sublist [l]
  | 0, c, state, z, hz => by
      rw [show Wots.findFirst trial test c 0 = pure none from rfl] at hz
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact List.nil_sublist _
  | fuel + 1, c, state, z, hz => by
      rw [show Wots.findFirst trial test c (fuel + 1) = (test (trial c) >>= fun res =>
        match res with
        | some x => pure (some (trial c, x))
        | none => Wots.findFirst trial test (c + 1) fuel) from rfl, htest, bind_assoc] at hz
      simp only [pure_bind, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        WriterT.run_bind', mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, w, hw, rfl⟩ := hz
      change (CappedEncodingMonitor.validObservedSignLeafIndices
        (y.2 ++ w.2).encodingActions).Sublist [l]
      obtain ⟨hcached, hfresh⟩ := rightSignerImpl_inr_support r table (input (trial c)) state y hy
      have hy' : y.2.encodingActions = [] ∨ y.2.encodingActions = [.sign l y.1.1] := by
        by_cases hx : state.cache (input (trial c)) = none
        · exact Or.inr ((hfresh hx).2.1 l (hleaf _))
        · exact Or.inl (hcached hx).2
      rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
        CappedEncodingMonitor.validObservedSignLeafIndices_append]
      cases hgy : g y.1.1 with
      | some x =>
          simp only [hgy, simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure,
            Set.mem_singleton_iff] at hw
          subst hw
          have hsub : (CappedEncodingMonitor.validObservedSignLeafIndices
              y.2.encodingActions).Sublist [l] := by
            rcases hy' with h | h
            · rw [h]
              exact List.nil_sublist _
            · rw [h]
              simp only [CappedEncodingMonitor.validObservedSignLeafIndices,
                CappedEncodingMonitor.validActions]
              split_ifs <;> simp [EncodingMonitor.observedSignLeafIndices]
          have h0 : CappedEncodingMonitor.validObservedSignLeafIndices [] = [] := rfl
          simpa [FirstLaneOracleSimulation.ActionTrace.encodingActions, h0] using hsub
      | none =>
          simp only [hgy] at hw
          have hrest := rightTrials_validSigns r table trial test input g l htest hleaf hg fuel
            (c + 1) y.1.2 w hw
          have hnil :
              CappedEncodingMonitor.validObservedSignLeafIndices y.2.encodingActions = [] := by
            rcases hy' with h | h
            · simp [h, CappedEncodingMonitor.validObservedSignLeafIndices,
                CappedEncodingMonitor.validActions, EncodingMonitor.observedSignLeafIndices]
            · simp [h, CappedEncodingMonitor.validObservedSignLeafIndices,
                CappedEncodingMonitor.validActions, CappedEncodingMonitor.ActionValid,
                hg _ hgy, EncodingMonitor.observedSignLeafIndices]
          rw [hnil, List.nil_append]
          exact hrest

/-- The input of a randomizer base is at no leaf index. -/
theorem rndInput_leaf_none (p : PublicParameter) (e : Xmss.LeafIndex) (payload : Array UInt64) :
    encodingInputLeafIndex? p
      (Hash.Keccak.lanesBytes (Xmss.thInput (ofParam p) (.rnd .bottom e) payload)) = none := by
  by_contra hsome
  obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨y, hy⟩ := exists_encodingInput_of_encodingInputLeafIndex?_eq_some p _ e' he'
  rw [lanesBytes_thInput, toList_encode_rnd] at hy
  exact not_keygenAddressed_rnd _ _ _ _ (hy ▸ keygenAddressed_encodingInput p e' y)

/-- The search of a binding on the right has at most one valid sign attempt, at its leaf
index. -/
theorem rightSearch_validSigns (r : RightStart) (table : GlobalChainValueIndex → Digest)
    (e : Xmss.LeafIndex) (m : Xmss.Message) (state : GlobalCausalHashState)
    (z : (Option Found × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hz : z ∈ support (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((simulateQ (rightSignerImpl r)
        (liftM (searchOfKey Xmss.Unforgeability.H r.key e m) :
          OracleComp OracleWorld (Option Found))).run state)).run) :
    (CappedEncodingMonitor.validObservedSignLeafIndices z.2.encodingActions).Sublist
      [toLeafIndex e] := by
  rw [simulateQ_rightSigner_liftM] at hz
  simp only [searchOfKey, Xmss.randomizerBase, IdealKey.prf, Xmss.Internal.findCodeword,
    Xmss.hashTrials, Bridge.queryH_eq, bind_assoc, pure_bind] at hz
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
    mem_support_bind_iff, support_map, Set.mem_image] at hz
  obtain ⟨y, hy, w, hw, rfl⟩ := hz
  change (CappedEncodingMonitor.validObservedSignLeafIndices
    (y.2 ++ w.2).encodingActions).Sublist [toLeafIndex e]
  have hbase : y.2.encodingActions = [] := by
    obtain ⟨hcached, hfresh⟩ := rightSignerImpl_inr_support r table _ state y hy
    by_cases hx : state.cache (Hash.Keccak.lanesBytes (Xmss.thInput r.key.publicParam
      (.rnd .bottom e) ((r.key.seed .bottom e).toArray ++ m.toArray))) = none
    · exact (hfresh hx).2.2 (rndInput_leaf_none _ e _)
    · exact (hcached hx).2
  rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append, hbase, List.nil_append]
  refine rightTrials_validSigns r table _ _
    (fun rho => Hash.Keccak.lanesBytes (Xmss.thInput r.key.publicParam (.msg .bottom e) m.toArray
      ++ rho.toArray)) (fun u => Xmss.codeword? (Xmss.halfOf 0 (ofOutput u))) (toLeafIndex e)
    (fun rho => by simp) (fun rho => ?_) (fun u hu => ?_) _ 0 y.1.2 w hw
  · have h := trialInput_eq r.view.secretKey.parameter (toLeafIndex e) (toMessage m)
      (toRandomness rho)
    rw [ofLeafIndex_toLeafIndex, ofMessage_toMessage, ofRandomizer_toRandomness] at h
    exact h ▸ encodingInputLeafIndex?_encodingInput _ _ _
  · rintro ⟨enc, henc⟩
    rw [Xmss.Unforgeability.halfOf_zero_ofOutput, codeword?_ofDigest, henc] at hu
    cases hu

/-! ## The selected trial on the left -/

/-- A replayed search with a result has its selected trial in the cache. -/
theorem cached_of_search {c : QueryCache HashSpec} {st : StateA} {e : Xmss.LeafIndex}
    {m : Xmss.Message} {p : PublicParameter} (hP : st.key.publicParam = ofParam p)
    {ρ : Xmss.Randomizer} {y : Vector (Fin Xmss.Constants.CHAIN_LENGTH) Xmss.Constants.V}
    (h : Resolves c (search Xmss.Unforgeability.H st e m) (some (ρ, y))) :
    ∃ out, c (Concrete.CacheView.encodingInput p (toLeafIndex e)
      (toMessage m, toRandomness ρ)) = some out := by
  simp only [search, hP] at h
  obtain ⟨base, -, h⟩ := h.of_bind
  simp only [Xmss.Internal.findCodeword] at h
  have htest := findFirst_resolves_some _ _ _ _ h
  simp only [Xmss.hashTrials, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, Bridge.queryH_eq] at htest
  obtain ⟨out, hout, -⟩ := htest.query_inv
  have hinput := trialInput_eq p (toLeafIndex e) (toMessage m) (toRandomness ρ)
  rw [ofLeafIndex_toLeafIndex, ofMessage_toMessage, ofRandomizer_toRandomness] at hinput
  exact ⟨out, hinput ▸ hout⟩

/-! ## The encoding clause after a new binding -/

/-- A new binding with its sign attempts keeps the encoding clause.

The entry `E` is at a new leaf index. A fresh selection has its sign attempt in the new actions.
These actions have at most one valid sign attempt, at the leaf index of `E`. -/
theorem EncodingLinked.bind {secretKey : SecretKey} {bs : SigningCacheTrace}
    {c c'' : QueryCache HashSpec} {actions suffix : EncodingActionTrace}
    (h : EncodingLinked secretKey bs c actions) (E : SigningCacheEntry)
    (hinitial : E.initialCache = c)
    (hnew : E.request.leafIndex ∉ bs.leafIndices)
    (hother : ∀ u e', encodingInputLeafIndex? secretKey.parameter u = some e' →
      e' ≠ E.request.leafIndex → c'' u = c u)
    (hsame : ∀ u, encodingInputLeafIndex? secretKey.parameter u = some E.request.leafIndex →
      c'' u = E.finalCache u)
    (hfresh : ∀ signature, E.signature = some signature →
      c (Concrete.CacheView.encodingInput secretKey.parameter E.request.leafIndex
        (E.request.message, signature.randomness)) = none →
      ∃ o before after, E.finalCache (Concrete.CacheView.encodingInput secretKey.parameter
          E.request.leafIndex (E.request.message, signature.randomness)) = some o ∧
        suffix = before ++ [.sign E.request.leafIndex o] ++ after)
    (hvalid : (CappedEncodingMonitor.validObservedSignLeafIndices suffix).Sublist
      [E.request.leafIndex]) :
    EncodingLinked secretKey (bs ++ [E]) c'' (actions ++ suffix) where
  fresh := by
    intro entry hentry signature hsignature hfreshInput
    rcases List.mem_append.1 hentry with hentry | hentry
    · exact h.fresh.append_actions suffix entry hentry signature hsignature hfreshInput
    · obtain rfl := List.mem_singleton.1 hentry
      rw [hinitial] at hfreshInput
      obtain ⟨o, before, after, ho, hsuffix⟩ := hfresh signature hsignature hfreshInput
      exact ⟨o, actions ++ before, after, ho, by rw [hsuffix]; simp⟩
  unsigned := by
    intro l hl u o hleaf hbase hcur
    have hl' : l ∉ bs.leafIndices := fun hmem => hl (by simp [hmem])
    have hne : l ≠ E.request.leafIndex := fun heq =>
      hl (by simp [heq, SigningCacheTrace.leafIndices])
    rw [hother u l hleaf hne] at hcur
    obtain ⟨before, after, hb⟩ := h.unsigned l hl' u o hleaf hbase hcur
    exact ⟨before, after ++ suffix, by rw [hb]; simp⟩
  before := by
    intro entry hentry signature signed target targetOutput hsignature hfreshInput hsigned
      hleaf hinit
    rcases List.mem_append.1 hentry with hentry | hentry
    · obtain ⟨before, middle, after, hb⟩ := h.before entry hentry signature signed target
        targetOutput hsignature hfreshInput hsigned hleaf hinit
      exact ⟨before, middle, after ++ suffix, by rw [hb]; simp⟩
    · obtain rfl := List.mem_singleton.1 hentry
      rw [hinitial] at hfreshInput hinit
      obtain ⟨before, after, hb⟩ := h.unsigned _ hnew target targetOutput hleaf rfl hinit
      obtain ⟨o, before', after', ho, hsuffix⟩ := hfresh signature hsignature hfreshInput
      obtain rfl : o = signed := Option.some.inj (ho.symm.trans hsigned)
      exact ⟨before, after ++ before', after', by rw [hb, hsuffix]; simp⟩
  after := by
    intro hnodup entry hentry signature signed target targetOutput hsignature hfreshInput hsigned
      hleaf hfinal hcur
    have hnodup' : bs.leafIndices.Nodup := by
      rw [SigningCacheTrace.leafIndices_append] at hnodup
      exact (List.nodup_append.1 hnodup).1
    rcases List.mem_append.1 hentry with hentry | hentry
    · have hne : entry.request.leafIndex ≠ E.request.leafIndex := by
        intro heq
        exact hnew (heq ▸ List.mem_map.2 ⟨entry, hentry, rfl⟩)
      rw [hother target _ hleaf hne] at hcur
      obtain ⟨before, middle, after, hb⟩ := h.after hnodup' entry hentry signature signed target
        targetOutput hsignature hfreshInput hsigned hleaf hfinal hcur
      exact ⟨before, middle, after ++ suffix, by rw [hb]; simp⟩
    · obtain rfl := List.mem_singleton.1 hentry
      rw [hsame target hleaf, hfinal] at hcur
      cases hcur
  valid := by
    rw [CappedEncodingMonitor.validObservedSignLeafIndices_append,
      SigningCacheTrace.leafIndices_append]
    exact h.valid.append (by simpa [SigningCacheTrace.leafIndices] using hvalid)

end LeanXmssStaged.CappedChain

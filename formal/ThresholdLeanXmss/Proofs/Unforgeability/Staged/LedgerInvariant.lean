module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Ledger
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Reordering

/-!
# Proofs: the binding ledger keeps its prefix invariant

Each request of the instrumented signer makes the step of the ledger.
Each prefix of an instrumented run has the prefix invariant of the ledger.
Own hash calls and the check of the forgery only extend the cache.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.materializePrecomputation Concrete.precomputedSignWithEncoding
    HashSpec OracleWorld Signature SigningCacheTrace romImpl_query_cache_le xmssRom_cache_le)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-- The signature that the kept result of a leaf index selects, as an entry of the ledger has it. -/
def selectedSignature (v : View) (e : Xmss.LeafIndex) (found : Option Found) : Option Signature :=
  found.map fun f => Concrete.precomputedSignWithEncoding
    (Concrete.materializePrecomputation v.cache v.secretKey) (toLeafIndex e) (toRandomness f.1)
    (fun i => f.2[i.val])

/-! ## One request -/

/-- A leaf index with a binding is bound to the message of a request that it does not refuse. -/
theorem bound_eq_of_not_refuses {st : StateE} {e : Xmss.LeafIndex} {m : Xmss.Message}
    (hsome : (st.bound e).isSome) (hr : st.refuses e m = false) : st.bound e = some m := by
  obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hsome
  simp only [StateA.refuses, hm', Option.any_some, bne_eq_false_iff_eq] at hr
  rw [hm', hr]

/-- A request with no new binding keeps the bindings and the kept results. -/
theorem answerEager_of_newBinding_none (st : StateE) (q : RequestA) (hq : newBinding st q = none)
    (result : Option AnswerA × StateE)
    (h : result ∈ support (answerEager Xmss.Unforgeability.H st q :
      OracleComp XmssSecurity.HashSpec _)) :
    result.2.bound = st.bound ∧ result.2.found = st.found := by
  cases q with
  | tree b =>
      simp only [answerEager, answerEagerWith, mem_support_bind_iff] at h
      obtain ⟨⟨answer, next⟩, hnext, h⟩ := h
      rw [support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨(answerA_tree_of_mem st.toStateA b _ hnext).2.1, rfl⟩
  | find e m =>
      simp only [answerEager, answerEagerWith] at h
      split at h <;>
      · rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, rfl⟩
  | opening e m =>
      simp only [newBinding] at hq
      have hsome : (st.bound e).isSome := by
        by_contra hnone
        simp [Option.not_isSome_iff_eq_none.mp hnone] at hq
      simp only [answerEager, answerEagerWith] at h
      split at h
      · rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, rfl⟩
      · rename_i hr
        have hb := bound_eq_of_not_refuses hsome (by simpa using hr)
        simp only [StateE.bindWith, hb, ite_true, pure_bind, support_pure,
          Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, rfl⟩
  | sign e m =>
      simp only [newBinding] at hq
      have hsome : (st.bound e).isSome := by
        by_contra hnone
        simp [Option.not_isSome_iff_eq_none.mp hnone] at hq
      simp only [answerEager, answerEagerWith] at h
      split at h
      · rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, rfl⟩
      · rename_i hr
        have hb := bound_eq_of_not_refuses hsome (by simpa using hr)
        simp only [StateE.bindWith, hb, ite_true, pure_bind, mem_support_bind_iff] at h
        obtain ⟨⟨signed, secretKey⟩, -, h⟩ := h
        rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, rfl⟩

/-- A new binding is an `opening` or a `sign` at a leaf index with no binding. -/
theorem newBinding_eq_some {st : StateE} {q : RequestA} {e : Xmss.LeafIndex} {m : Xmss.Message}
    (h : newBinding st q = some (e, m)) :
    st.bound e = none ∧ (q = .opening e m ∨ q = .sign e m) := by
  cases q with
  | opening e' m' =>
      simp only [newBinding] at h
      split at h
      · rename_i hn
        cases h
        exact ⟨Option.isNone_iff_eq_none.mp hn, Or.inl rfl⟩
      · cases h
  | sign e' m' =>
      simp only [newBinding] at h
      split at h
      · rename_i hn
        cases h
        exact ⟨Option.isNone_iff_eq_none.mp hn, Or.inr rfl⟩
      · cases h
  | tree b => cases h
  | find e' m' => cases h

/-- The reply, state and cache of one request of the instrumented signer are a result of the
eager signer.

With no new binding, it writes no entry and keeps the bindings. A new binding writes the entry of
its search, from the cache before the request to a cache `post` before the cache after it. -/
theorem mem_support_ledgerRequest {v : View} {st : StateE} {q : RequestA}
    {c : QueryCache HashSpec}
    {x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec}
    (hx : x ∈ support ((ledgerRequest v st q).run c)) :
    (x.1.1, x.2) ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st q)).run c) ∧
      ((newBinding st q = none ∧ x.1.2 = [] ∧ x.1.1.2.bound = st.bound ∧
          x.1.1.2.found = st.found) ∨
        ∃ e m found post, newBinding st q = some (e, m) ∧ c ≤ post ∧ post ≤ x.2 ∧
          x.1.2 = [searchedEntry v e m found c post] ∧
          x.1.1.2.bound = Function.update st.bound e (some m) ∧
          x.1.1.2.found = Function.update st.found e found) := by
  refine ⟨?_, ?_⟩
  · rw [← ledgerRequest_erase v st q c, support_map]
    exact ⟨x, hx, rfl⟩
  unfold ledgerRequest at hx
  split at hx
  · rename_i e m hnew
    right
    simp only [StateT.run_bind, StateT.run_get, pure_bind, mem_support_bind_iff,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨next, post⟩, hnext, ⟨reply, c₂⟩, hreply, rfl⟩ := hx
    obtain ⟨hpost, hresolves⟩ := run_hash_resolves _ c _ hnext
    obtain ⟨hnone, hq⟩ := newBinding_eq_some hnew
    have hb : st.bound e ≠ some m := by simp [hnone]
    rw [bindWith_search_new Xmss.Unforgeability.H st e m hb, map_eq_bind_pure_comp] at hresolves
    obtain ⟨found, -, hfound⟩ := hresolves.of_bind
    have hnext' := hfound.pure_inv
    simp only at hnext'
    subst hnext'
    refine ⟨e, m, found, post, hnew, hpost, xmssRom_cache_le _ post (reply, c₂) hreply,
      by simp, ?_⟩
    rcases hq with rfl | rfl
    · simp only [afterBinding, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hreply
      obtain ⟨rfl, rfl⟩ := hreply
      exact ⟨rfl, rfl⟩
    · simp only [afterBinding, simulateQ_map, StateT.run_map, support_map,
        Set.mem_image] at hreply
      obtain ⟨r, -, hr⟩ := hreply
      simp only [Prod.mk.injEq] at hr
      obtain ⟨⟨-, rfl⟩, -⟩ := hr
      exact ⟨rfl, rfl⟩
  · rename_i hnew
    left
    simp only [StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hmem := mem_support_of_mem_support_simulateQ_run _ _ _ hy
    have hmem' : y.1 ∈ support (answerEager Xmss.Unforgeability.H st q :
        OracleComp XmssSecurity.HashSpec _) := by
      simpa only [schemeEager, ← liftComp_eq_liftM, support_liftComp] using hmem
    exact ⟨hnew, rfl, answerEager_of_newBinding_none st q hnew y.1 hmem'⟩

/-- A `sign` that returns a signature binds its message, and its kept result selects it. -/
theorem signReply_selected {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} (hsource : SourceAt v pk initial st c l)
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st (.sign e m))).run c))
    (t : Xmss.Signature) (ht : x.1.1 = some (.signature t)) :
    x.1.2.bound e = some m ∧ selectedSignature v e (x.1.2.found e) = some (toSignature t) := by
  cases hr : st.refuses e m with
  | true =>
      have hsign : schemeEager.sign st (.sign e m) = pure (none, st) := by
        change liftM (answerEager Xmss.Unforgeability.H st (.sign e m)) = _
        simp only [answerEager, answerEagerWith, hr, ite_true]
        rfl
      rw [hsign] at hx
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx
      cases ht
  | false =>
      rw [schemeEager_sign_sign st e m hr] at hx
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_map,
        StateT.run_map, support_map, Set.mem_image] at hx
      obtain ⟨a, ha, r, hr', rfl⟩ := hx
      obtain ⟨-, hresolves⟩ := run_hash_resolves _ c a ha
      have hbound := bindWith_bound st e m a.2 a.1 hresolves
      have hopen := (sourceStepAt_opening e m v pk initial st c l hsource
        ((some (.opening e (st.key.seed .bottom e)), a.1), a.2) (by
          rw [schemeEager_sign_opening st e m hr]
          simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image]
          exact ⟨a, ha, rfl⟩)).2
      obtain ⟨-, hreply, -⟩ := signAfterSearch v pk initial a.1 a.2 _ hopen hv e m hbound r hr'
      refine ⟨hbound, ?_⟩
      change r.1.1.toOption.map AnswerA.signature = some (.signature t) at ht
      change selectedSignature v e (a.1.found e) = _
      rw [ht] at hreply
      have hnr : a.1.refuses e m = false := by simp [StateA.refuses, hbound]
      simp only [OrdinaryReply, hnr, Bool.false_or] at hreply
      split_ifs at hreply
      cases hf : a.1.found e with
      | none => simp [hf] at hreply
      | some f =>
          simp only [hf, Option.map_some, Option.some.injEq, AnswerA.signature.injEq] at hreply
          simp [selectedSignature, hreply]

/-! ## The prefix invariant -/

/-- The invariant of a prefix of the instrumented run.

The source relation and `ledgerPrefix` hold. Each entry has a bound leaf index.
Each bound leaf index has an entry with its message and the signature of its kept result. -/
def LedgerInvariant (v : View) (pk : PublicKeyA) (initial st : StateE) (c : QueryCache HashSpec)
    (l : SLog) (bs : SigningCacheTrace) : Prop :=
  SourceAt v pk initial st c l ∧ ledgerPrefix l bs c ∧
    (∀ b ∈ bs, ∃ e, b.request.leafIndex = toLeafIndex e ∧ (st.bound e).isSome) ∧
    ∀ e m, st.bound e = some m → ∃ b ∈ bs, b.request = ⟨toLeafIndex e, toMessage m⟩ ∧
      b.signature = selectedSignature v e (st.found e)

/-- `ledgerPrefix` holds in each larger cache, so a verification keeps it. -/
theorem ledgerPrefix.mono {l : SLog} {bs : SigningCacheTrace} {c c' : QueryCache HashSpec}
    (h : ledgerPrefix l bs c) (hle : c ≤ c') : ledgerPrefix l bs c' :=
  ⟨h.1, fun b hb => ⟨(h.2.1 b hb).1.trans hle, (h.2.1 b hb).2.trans hle⟩, h.2.2⟩

/-- An own hash call keeps the invariant, since it only extends the cache. -/
theorem LedgerInvariant.mono {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c c' : QueryCache HashSpec} {l : SLog} {bs : SigningCacheTrace}
    (h : LedgerInvariant v pk initial st c l bs) (hle : c ≤ c') :
    LedgerInvariant v pk initial st c' l bs :=
  ⟨h.1.mono hle, h.2.1.mono hle, h.2.2⟩

/-- A request of the instrumented signer keeps the invariant. -/
theorem LedgerInvariant.request {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} {bs : SigningCacheTrace}
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen)
    (h : LedgerInvariant v pk initial st c l bs) (q : RequestA)
    (x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec)
    (hx : x ∈ support ((ledgerRequest v st q).run c)) :
    LedgerInvariant v pk initial x.1.1.2 x.2 (l ++ [⟨q, x.1.1.1⟩]) (bs ++ x.1.2) := by
  obtain ⟨hrun, hcases⟩ := mem_support_ledgerRequest hx
  have hsource := (sourceStep q v pk initial st c l h.1 _ hrun).2
  have hle : c ≤ x.2 := xmssRom_cache_le _ c (x.1.1, x.2) hrun
  obtain ⟨hsrc, ⟨hnodup, hcaches, hlog⟩, hleaves, hcover⟩ := h
  have hpart : ((bs ++ x.1.2).map fun t => t.request.leafIndex).Nodup ∧
      (bs ++ x.1.2).CachesLe x.2 ∧
      (∀ b ∈ bs ++ x.1.2, ∃ e, b.request.leafIndex = toLeafIndex e ∧ (x.1.1.2.bound e).isSome) ∧
      ∀ e m, x.1.1.2.bound e = some m → ∃ b ∈ bs ++ x.1.2,
        b.request = ⟨toLeafIndex e, toMessage m⟩ ∧
        b.signature = selectedSignature v e (x.1.1.2.found e) := by
    rcases hcases with ⟨-, hnil, hbound, hfound⟩ |
      ⟨e, m, found, post, hnew, -, hpost, hentry, hbound, hfound⟩
    · rw [hnil, List.append_nil, hbound, hfound]
      exact ⟨hnodup, (ledgerPrefix.mono ⟨hnodup, hcaches, hlog⟩ hle).2.1, hleaves, hcover⟩
    · obtain ⟨hnone, -⟩ := newBinding_eq_some hnew
      have hold : ∀ b ∈ bs, ∃ e', b.request.leafIndex = toLeafIndex e' ∧ e' ≠ e ∧
          (st.bound e').isSome := by
        intro b hb
        obtain ⟨e', hleaf, hsome⟩ := hleaves b hb
        refine ⟨e', hleaf, ?_, hsome⟩
        rintro rfl
        simp [hnone] at hsome
      rw [hentry, hbound, hfound]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton _, ?_⟩
        intro a ha b hb heq
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp ha
        obtain ⟨e', hleaf, hne, -⟩ := hold b' hb'
        apply hne
        have h' := congrArg ofLeafIndex (hleaf.symm.trans (heq.trans hb))
        simpa [searchedEntry, ofLeafIndex_toLeafIndex] using h'
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact ⟨(hcaches b hb).1.trans hle, (hcaches b hb).2.trans hle⟩
        · simp only [List.mem_singleton] at hb
          subst hb
          exact ⟨hle, hpost⟩
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨e', hleaf, hne, hsome⟩ := hold b hb
          exact ⟨e', hleaf, by simpa [Function.update_of_ne hne] using hsome⟩
        · simp only [List.mem_singleton] at hb
          subst hb
          exact ⟨e, rfl, by simp⟩
      · intro e' m' hb'
        by_cases he : e' = e
        · subst he
          simp only [Function.update_self, Option.some.injEq] at hb'
          subst hb'
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl,
            by simp [searchedEntry, selectedSignature]⟩
        · rw [Function.update_of_ne he] at hb'
          obtain ⟨b, hb, hreq, hsig⟩ := hcover e' m' hb'
          exact ⟨b, List.mem_append_left _ hb, hreq, by rw [Function.update_of_ne he]; exact hsig⟩
  refine ⟨hsource, ⟨hpart.1, hpart.2.1, ?_⟩, hpart.2.2.1, hpart.2.2.2⟩
  intro e m t hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · obtain ⟨b, hb, hreq, hsig⟩ := hlog e m t hmem
    exact ⟨b, List.mem_append_left _ hb, hreq, hsig⟩
  · simp only [List.mem_singleton, Sigma.mk.injEq] at hmem
    obtain ⟨rfl, hreply⟩ := hmem
    have ht : x.1.1.1 = some (.signature t) := (eq_of_heq hreply).symm
    obtain ⟨hb, hsel⟩ := signReply_selected hsrc hv e m _ hrun t ht
    obtain ⟨b, hbmem, hreq, hsig⟩ := hpart.2.2.2 e m hb
    exact ⟨b, hbmem, hreq, hsig.trans hsel⟩

/-- Each prefix of an instrumented run keeps the invariant.

The statement holds for each program, so it holds at each prefix of the run of the adversary. -/
theorem LedgerInvariant.run {v : View} {pk : PublicKeyA} {initial : StateE}
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen) {α : Type}
    (oa : OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (s : LedgerState) (c : QueryCache HashSpec)
    (h : LedgerInvariant v pk initial s.1 c s.2.1 s.2.2)
    (z : (α × LedgerState) × QueryCache HashSpec)
    (hz : z ∈ support (((simulateQ (ledgerImpl v) oa).run s).run c)) :
    LedgerInvariant v pk initial z.1.2.1 z.2 z.1.2.2.1 z.1.2.2.2 := by
  induction oa using OracleComp.inductionOn generalizing s c z with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hz
      obtain ⟨⟨⟨a, s₁⟩, c₁⟩, hfirst, hz⟩ := hz
      refine ih a s₁ c₁ ?_ z hz
      rcases t with t | q
      · simp only [ledgerImpl, StateT.run_lift, StateT.run_bind,
          mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfirst
        obtain ⟨⟨a', c'⟩, hmem, hpair⟩ := hfirst
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpair
        exact h.mono (romImpl_query_cache_le _ c _ hmem)
      · simp only [ledgerImpl, StateT.run_mk, StateT.run_map,
          support_map, Set.mem_image] at hfirst
        obtain ⟨x, hx, hpair⟩ := hfirst
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpair
        exact h.request hv q x hx

/-- The ledger of each instrumented prepared run has `ledgerPrefix` with its log and its final
cache, after the check of the forgery. -/
theorem ledgerPrefix_ledgerPreparedRun {j : StartLaw} (hj : Starts j) {α β : Type}
    (main : PublicKeyA → OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × SLog → OracleComp OracleWorld β)
    (z : (((((PublicKeyA × StateE) × (α × SLog) × β) × QueryCache HashSpec) × View) ×
      SigningCacheTrace))
    (hz : z ∈ support (ledgerPreparedRun j main post)) :
    ledgerPrefix z.1.1.1.2.1.2 z.2 z.1.1.2 := by
  simp only [ledgerPreparedRun, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨⟨x, v⟩, hx, ⟨⟨y, s⟩, c⟩, hrun, ⟨b, c'⟩, hpost, rfl⟩ := hz
  have hs := (hj.2.2 _ hx).1
  have hv : v ∈ support trajectoryProgrammedGlobalChainKeygen := by
    rw [← OracleComp.support_eq_of_evalDistEq hj.2.1, support_map]
    exact ⟨(x, v), hx, rfl⟩
  have hnone := (keyGenFromIdeal_resolves _ _ _ hs.2.2.2.2.2.1).2.2.1
  have hstart : LedgerInvariant v x.1.1 x.1.2 x.1.2 x.2 [] [] := by
    refine ⟨hs, ⟨List.nodup_nil, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩,
      fun _ h => by simp at h, fun e m hb => ?_⟩
    have h' := congrFun hnone e
    simp only at h'
    change x.1.2.toStateA.bound e = some m at hb
    simp [h'] at hb
  have hend := LedgerInvariant.run hv (main x.1.1) (x.1.2, [], []) x.2 hstart _ hrun
  exact hend.2.1.mono (xmssRom_cache_le _ c (b, c') hpost)

end LeanXmssStaged.CappedChain

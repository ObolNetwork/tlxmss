module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SourceContract

/-!
# Proofs: each request of the eager signer replays `answerA`

A run of a request extends the cache, and the new cache replays the whole reply of `answerA`.
It also replays the kept result of each binding of the next state.
The prepared key generation gives the part of the source relation that does not read the view.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.sequenceFin HashSpec OracleWorld topLifetime)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves cache_le_of_run resolves_of_run)

/-! ## Runs and replays -/

-- `Proofs/Unforgeability/Staged/Reordering.lean` has the same fact as `run_liftM_hash`.
/-- A run of a hash computation extends the cache and fixes its result there. -/
theorem run_hash_resolves {δ : Type} (computation : OracleComp HashSpec δ)
    (cache : QueryCache HashSpec) (result : δ × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ HashSpec.romImpl
      (liftM computation : OracleComp OracleWorld δ)).run cache)) :
    cache ≤ result.2 ∧ Resolves result.2 computation result.1 := by
  rw [QueryImpl.simulateQ_add_liftM_right] at h
  exact ⟨cache_le_of_run computation cache result h, resolves_of_run computation cache result h⟩

/-- A run of a hash computation that the cache replays gives its value and draws nothing. -/
theorem run_eq_of_resolves {δ : Type} {computation : OracleComp HashSpec δ} {value : δ}
    {cache : QueryCache HashSpec} (h : Resolves cache computation value)
    (result : δ × QueryCache HashSpec)
    (hresult : result ∈ support ((simulateQ HashSpec.romImpl
      (liftM computation : OracleComp OracleWorld δ)).run cache)) :
    result = (value, cache) := by
  rw [QueryImpl.simulateQ_add_liftM_right] at hresult
  induction h with
  | pure value =>
      simpa only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] using hresult
  | query input answer hanswer next value _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hresult
      obtain ⟨step, hstep, htail⟩ := hresult
      rw [QueryImpl.withCaching_run_some _ hanswer, mem_support_pure_iff] at hstep
      subst hstep
      exact ih htail

/-- A replay of a log holds in each larger cache. -/
theorem RefPrefix.mono {c c' : QueryCache HashSpec} {s t : StateA} {l : SLog}
    (h : RefPrefix c s l t) (hle : c ≤ c') : RefPrefix c' s l t := by
  induction h with
  | nil => exact .nil _
  | snoc _ hstep ih => exact .snoc ih (hstep.mono hle)

/-! ## The requests with a deterministic hash or with the oracle -/

/-- The reply of `answerA` to an `opening` that it does not refuse. -/
theorem answerA_opening (st : StateA) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (hr : st.refuses e m = false) :
    answerA Xmss.Unforgeability.H st (.opening e m) =
      pure (some (.opening e (st.key.seed .bottom e)), st.bind e m) := by
  simp only [answerA, hr, Bool.false_eq_true, ite_false]

/-- The eager signer answers an `opening` that it does not refuse with the seed of its leaf
index. -/
theorem schemeEager_sign_opening (st : StateE) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (hr : st.refuses e m = false) :
    schemeEager.sign st (.opening e m) =
      (fun next => (some (.opening e (st.key.seed .bottom e)), next)) <$>
        (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) : OracleComp OracleWorld
            StateE) := by
  change liftM (answerEager Xmss.Unforgeability.H st (.opening e m)) = _
  simp only [answerEager, answerEagerWith, hr, Bool.false_eq_true, ite_false, bind_pure_comp,
    liftM_map]

/-! ## The replay of `find` and `opening` -/

/-- The eager signer answers a `find` from the kept result, with no hash call. -/
theorem schemeEager_sign_find (st : StateE) (e : Xmss.LeafIndex) (m : Xmss.Message) :
    schemeEager.sign st (.find e m) =
      pure (if st.bound e ≠ some m then none
        else (st.found e).map fun result => .found result.1 result.2, st) := by
  change liftM (answerEager Xmss.Unforgeability.H st (.find e m)) = _
  rw [answerEager_find]
  rfl

/-- A `find` of the eager signer replays `answerA`, from a state whose cache replays the kept
result of each binding. It draws nothing. -/
theorem schemeEager_find_replays (st : StateE) (c : QueryCache HashSpec)
    (hbound : ∀ e m, st.bound e = some m →
      Resolves c (search Xmss.Unforgeability.H st.toStateA e m) (st.found e))
    (e : Xmss.LeafIndex) (m : Xmss.Message)
    (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st (.find e m))).run c)) :
    c ≤ x.2 ∧
      Resolves x.2 (answerA Xmss.Unforgeability.H st.toStateA (.find e m))
        (x.1.1, x.1.2.toStateA) ∧
      ∀ e' m', x.1.2.bound e' = some m' →
        Resolves x.2 (search Xmss.Unforgeability.H st.toStateA e' m') (x.1.2.found e') := by
  rw [schemeEager_sign_find] at hx
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
  subst hx
  refine ⟨le_rfl, ?_, hbound⟩
  by_cases hb : st.bound e = some m
  · simp only [answerA, hb, ne_eq, not_true_eq_false, ite_false]
    exact (hbound e m hb).bind (.pure _)
  · simp only [answerA, hb, ne_eq, not_false_eq_true, ite_true]
    exact .pure _

/-- An `opening` of the eager signer replays `answerA`, from a state whose cache replays the
kept result of each binding. It draws only the search of a new binding. -/
theorem schemeEager_opening_replays (st : StateE) (c : QueryCache HashSpec)
    (hbound : ∀ e m, st.bound e = some m →
      Resolves c (search Xmss.Unforgeability.H st.toStateA e m) (st.found e))
    (e : Xmss.LeafIndex) (m : Xmss.Message)
    (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st (.opening e m))).run c)) :
    c ≤ x.2 ∧
      Resolves x.2 (answerA Xmss.Unforgeability.H st.toStateA (.opening e m))
        (x.1.1, x.1.2.toStateA) ∧
      ∀ e' m', x.1.2.bound e' = some m' →
        Resolves x.2 (search Xmss.Unforgeability.H st.toStateA e' m') (x.1.2.found e') := by
  cases hr : st.refuses e m with
  | true =>
      have hsign : schemeEager.sign st (.opening e m) = pure (none, st) := by
        change liftM (answerEager Xmss.Unforgeability.H st (.opening e m)) = _
        simp only [answerEager, answerEagerWith, hr, ite_true]
        rfl
      rw [hsign] at hx
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨le_rfl, ?_, hbound⟩
      simp only [answerA, hr, ite_true]
      exact .pure _
  | false =>
      rw [schemeEager_sign_opening st e m hr] at hx
      simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [answerA_opening st.toStateA e m hr]
      by_cases hb : st.bound e = some m
      · have hbind : st.bindWith (search Xmss.Unforgeability.H) e m = pure st := by
          simp only [StateE.bindWith, hb, ite_true]
        rw [hbind] at hy
        change y ∈ support ((simulateQ HashSpec.romImpl (pure st)).run c) at hy
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        have hsame : st.toStateA.bind e m = st.toStateA := by
          unfold StateA.bind
          rw [Function.update_eq_self_iff.mpr hb.symm]
        rw [hsame]
        exact ⟨le_rfl, .pure _, hbound⟩
      · rw [bindWith_search_new Xmss.Unforgeability.H st e m hb, liftM_map] at hy
        simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hy
        obtain ⟨found, hfound, rfl⟩ := hy
        obtain ⟨hle, hsearch⟩ := run_hash_resolves _ c found hfound
        refine ⟨hle, .pure _, fun e' m' hb' => ?_⟩
        by_cases he : e' = e
        · subst he
          have hm : m = m' := by
            simpa only [StateA.bind, Function.update_self, Option.some.injEq] using hb'
          subst hm
          simpa only [Function.update_self] using hsearch
        · have hb'' : st.bound e' = some m' := by
            simpa only [StateA.bind, Function.update_of_ne he] using hb'
          simpa only [Function.update_of_ne he] using (hbound e' m' hb'').mono hle

/-! ## The replay of `tree` and `sign` -/

/-- A `tree` of the eager signer replays `answerA`, from each state and cache.

It keeps the kept results. From a cache that replays it, it draws nothing. -/
theorem schemeEager_tree_replays (st : StateE) (c : QueryCache HashSpec)
    (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT))
    (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st (.tree b))).run c)) :
    c ≤ x.2 ∧ x.1.2.found = st.found ∧
      Resolves x.2 (answerA Xmss.Unforgeability.H st.toStateA (.tree b))
        (x.1.1, x.1.2.toStateA) ∧
      ∀ r, Resolves c (answerA Xmss.Unforgeability.H st.toStateA (.tree b)) r → x.2 = c := by
  have hsign : schemeEager.sign st (.tree b) =
      (fun r : Option AnswerA × StateA => (r.1, ({ st with toStateA := r.2 } : StateE))) <$>
        (liftM (answerA Xmss.Unforgeability.H st.toStateA (.tree b)) :
          OracleComp OracleWorld (Option AnswerA × StateA)) := by
    change liftM (answerEager Xmss.Unforgeability.H st (.tree b)) = _
    simp only [answerEager, answerEagerWith, bind_pure_comp, liftM_map]
  rw [hsign] at hx
  simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hle, hresolves⟩ := run_hash_resolves _ c y hy
  exact ⟨hle, rfl, hresolves, fun r hr => congrArg Prod.snd (run_eq_of_resolves hr y hy)⟩

/-- With one `P`, the search of `find` is the search of `sign`. -/
theorem search_eq_signSearch_of_param (st : StateA)
    (h : st.secretKey.publicParam = st.key.publicParam) (e : Xmss.LeafIndex) (m : Xmss.Message) :
    search Xmss.Unforgeability.H st e m = signSearch Xmss.Unforgeability.H st e m := by
  simp only [search, signSearch, h, UInt32.ofNat_toNat]

/-- A `sign` of the eager signer replays `answerA`, from a state with one `P` whose cache
replays the kept result of each binding.

The cache after it replays the kept result of each binding of the next state. -/
theorem schemeEager_sign_replays (st : StateE) (c : QueryCache HashSpec)
    (hparam : st.secretKey.publicParam = st.key.publicParam)
    (hbound : ∀ e m, st.bound e = some m →
      Resolves c (search Xmss.Unforgeability.H st.toStateA e m) (st.found e))
    (e : Xmss.LeafIndex) (m : Xmss.Message)
    (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st (.sign e m))).run c)) :
    c ≤ x.2 ∧
      Resolves x.2 (answerA Xmss.Unforgeability.H st.toStateA (.sign e m))
        (x.1.1, x.1.2.toStateA) ∧
      ∀ e' m', x.1.2.bound e' = some m' →
        Resolves x.2 (search Xmss.Unforgeability.H st.toStateA e' m') (x.1.2.found e') := by
  change x ∈ support ((simulateQ HashSpec.romImpl
    (liftM (answerEager Xmss.Unforgeability.H st (.sign e m)))).run c) at hx
  obtain ⟨hle, hrun⟩ := run_hash_resolves _ c x hx
  refine ⟨hle, ?_⟩
  cases hr : st.refuses e m with
  | true =>
      simp only [answerEager, answerEagerWith, hr, ite_true] at hrun
      rw [← hrun.pure_inv]
      refine ⟨?_, fun e' m' hb' => (hbound e' m' hb').mono hle⟩
      simp only [answerA, hr, ite_true]
      exact .pure _
  | false =>
      simp only [answerEager, answerEagerWith, hr, Bool.false_eq_true, ite_false] at hrun
      obtain ⟨next, hnext, hrun⟩ := hrun.of_bind
      obtain ⟨⟨result, secretKey⟩, hsigned, hrun⟩ := hrun.of_bind
      rw [← hrun.pure_inv]
      simp only [answerA, hr, Bool.false_eq_true, ite_false, signWithTrials_eq_signFrom,
        bind_assoc]
      rw [← search_eq_signSearch_of_param st.toStateA hparam e m]
      by_cases hb : st.bound e = some m
      · simp only [StateE.bindWith, hb, ite_true] at hnext
        have hst := hnext.pure_inv
        subst hst
        have hsame : st.toStateA.bind e m = st.toStateA := by
          unfold StateA.bind
          rw [Function.update_eq_self_iff.mpr hb.symm]
        rw [hsame]
        exact ⟨((hbound e m hb).mono hle).bind (hsigned.bind (.pure _)),
          fun e' m' hb' => (hbound e' m' hb').mono hle⟩
      · rw [bindWith_search_new Xmss.Unforgeability.H st e m hb, map_eq_bind_pure_comp] at hnext
        obtain ⟨found, hfound, hnext⟩ := hnext.of_bind
        have hst := hnext.pure_inv
        subst hst
        simp only [Function.update_self] at hsigned
        refine ⟨hfound.bind (hsigned.bind (.pure _)), fun e' m' hb' => ?_⟩
        by_cases he : e' = e
        · subst he
          have hm : m = m' := by
            simpa only [StateA.bind, Function.update_self, Option.some.injEq] using hb'
          subst hm
          simpa only [Function.update_self] using hfound
        · have hb'' : st.bound e' = some m' := by
            simpa only [StateA.bind, Function.update_of_ne he] using hb'
          simpa only [Function.update_of_ne he] using (hbound e' m' hb'').mono hle

/-! ## The start, without the view -/

/-- The part of `SourceAt` that does not read the view of the model key generation. -/
def SourceReplays (pk : PublicKeyA) (initial st : StateE) (c : QueryCache HashSpec) (l : SLog) :
    Prop :=
  st.key = initial.key ∧ st.secretKey.publicParam = st.key.publicParam ∧
  Resolves c (keyGenFromIdeal Xmss.Unforgeability.H initial.key) (pk, initial.toStateA) ∧
  RefPrefix c initial.toStateA l st.toStateA ∧
  (∀ e m, st.bound e = some m →
    Resolves c (search Xmss.Unforgeability.H st.toStateA e m) (st.found e)) ∧
  ∀ b, ∃ r, Resolves c (answerA Xmss.Unforgeability.H st.toStateA (.tree b)) r

/-- A run of hash computations in order extends the cache and fixes each result there. -/
theorem run_sequenceFin_hash {δ : Type} {n : Nat} (computations : Fin n → OracleComp HashSpec δ)
    (cache : QueryCache HashSpec) (result : (Fin n → δ) × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ HashSpec.romImpl (Concrete.sequenceFin fun i =>
      (liftM (computations i) : OracleComp OracleWorld δ))).run cache)) :
    cache ≤ result.2 ∧ ∀ i, Resolves result.2 (computations i) (result.1 i) := by
  induction n generalizing cache with
  | zero =>
      simp only [Concrete.sequenceFin, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at h
      subst h
      exact ⟨le_rfl, fun i => i.elim0⟩
  | succ n ih =>
      simp only [Concrete.sequenceFin, simulateQ_bind, StateT.run_bind, simulateQ_pure,
        StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at h
      obtain ⟨head, hhead, tail, htail, rfl⟩ := h
      obtain ⟨hle, hresolves⟩ := run_hash_resolves _ cache head hhead
      obtain ⟨hle', hrest⟩ := ih (fun i => computations i.succ) head.2 tail htail
      refine ⟨hle.trans hle', fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact hresolves.mono hle'
      | succ i => exact hrest i

/-- A replay of key generation gives a state with the ideal key, its `P`, no binding and no kept
tree. -/
theorem keyGenFromIdeal_resolves (key : IdealKey) (c : QueryCache HashSpec)
    (result : PublicKeyA × StateA)
    (h : Resolves c (keyGenFromIdeal Xmss.Unforgeability.H key) result) :
    result.2.key = key ∧ result.2.secretKey.publicParam = key.publicParam ∧
      (result.2.bound = fun _ => none) ∧ result.2.secretKey.cache = [] := by
  simp only [keyGenFromIdeal] at h
  obtain ⟨keys, hkeys, h⟩ := h.of_bind
  obtain ⟨ends, -, h⟩ := h.of_bind
  obtain ⟨commitments, -, h⟩ := h.of_bind
  have hresult := h.pure_inv
  subst hresult
  simp only [Xmss.Internal.keyGenFrom] at hkeys
  obtain ⟨publicParam, hpublicParam, hkeys⟩ := hkeys.of_bind
  obtain ⟨top, -, hkeys⟩ := hkeys.of_bind
  have hkeys' := hkeys.pure_inv
  subst hkeys'
  refine ⟨rfl, ?_, rfl, rfl⟩
  have hparam : Xmss.publicParamOf (key.prf Xmss.Unforgeability.H) = pure key.publicParam := by
    simp only [Xmss.publicParamOf, IdealKey.prf, bind_pure_comp, map_pure]
    rfl
  rw [hparam] at hpublicParam
  exact hpublicParam.pure_inv.symm

-- The hash computation stays a variable here.
-- A hypothesis on the support of the run of key generation makes Lean unfold key generation.
/-- A run of a draw, then of a hash computation from it, fixes the hash computation in its cache. -/
theorem run_sample_hash_resolves {κ γ β : Type} (sample : ProbComp κ)
    (generate : κ → OracleComp HashSpec γ) (f : γ → β) (cache : QueryCache HashSpec)
    (result : β × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ HashSpec.romImpl
      (f <$> ((liftM sample : OracleComp OracleWorld κ) >>= fun k =>
        (liftM (generate k) : OracleComp OracleWorld γ)))).run cache)) :
    ∃ k g, result.1 = f g ∧ Resolves result.2 (generate k) g := by
  simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
    mem_support_bind_iff, support_map, Set.mem_image] at h
  obtain ⟨generated, ⟨sampled, -, hgenerated⟩, rfl⟩ := h
  exact ⟨sampled.1, generated.1, rfl,
    (run_hash_resolves (generate sampled.1) sampled.2 generated hgenerated).2⟩

/-- A run of key generation fixes key generation in its cache. -/
theorem keyGenE_run_resolves (cache : QueryCache HashSpec) (keys : Input)
    (h : keys ∈ support ((simulateQ HashSpec.romImpl keyGenE).run cache)) :
    ∃ key, Resolves keys.2 (keyGenFromIdeal Xmss.Unforgeability.H key)
      (keys.1.1, keys.1.2.toStateA) := by
  obtain ⟨key, generated, hkeys, hgen⟩ := run_sample_hash_resolves sampleIdealKey
    (keyGenFromIdeal Xmss.Unforgeability.H)
    (fun keys => (keys.1, ({ toStateA := keys.2, found := fun _ => none } : StateE))) cache keys h
  refine ⟨key, ?_⟩
  rw [hkeys]
  exact hgen

/-- A run of the private fetches extends the cache and fixes each `tree` of the state there. -/
theorem warmTrees_run_resolves (st : StateE) (cache : QueryCache HashSpec)
    (result : Vector (Option AnswerA × StateE) topLifetime × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ HashSpec.romImpl
      (Xmss.ofFnInOrder topLifetime fun b => schemeEager.sign st (.tree b))).run cache)) :
    cache ≤ result.2 ∧
      ∀ b : Fin topLifetime, ∃ r,
        Resolves result.2 (answerA Xmss.Unforgeability.H st.toStateA (.tree b)) r := by
  rw [HashSig.ofFnInOrder_eq_map_sequenceFin] at h
  simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at h
  obtain ⟨raw, hraw, rfl⟩ := h
  obtain ⟨hle, htree⟩ := run_sequenceFin_hash
    (fun b : Fin topLifetime => answerEager Xmss.Unforgeability.H st (.tree b)) cache raw hraw
  refine ⟨hle, fun b => ?_⟩
  have h := htree b
  simp only [answerEager, answerEagerWith] at h
  obtain ⟨r, hr, -⟩ := h.of_bind
  exact ⟨r, hr⟩

/-- The prepared key generation gives the part of `SourceAt` without the view, at each result
and with the empty log. -/
theorem warmKeys_replays (x : Input)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) :
    SourceReplays x.1.1 x.1.2 x.1.2 x.2 [] := by
  simp only [WarmKeys, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at hx
  obtain ⟨keys, hkeys, trees, htrees, rfl⟩ := hx
  obtain ⟨key, hgen⟩ := keyGenE_run_resolves ∅ keys hkeys
  obtain ⟨hkey, hparam, hbound, -⟩ := keyGenFromIdeal_resolves _ _ _ hgen
  obtain ⟨hle, htree⟩ := warmTrees_run_resolves keys.1.2 keys.2 trees htrees
  refine ⟨rfl, hparam.trans (congrArg IdealKey.publicParam hkey.symm), ?_, .nil _, ?_, htree⟩
  · rw [hkey]
    exact hgen.mono hle
  · intro e m hb
    rw [hbound] at hb
    cases hb

end LeanXmssStaged.CappedChain

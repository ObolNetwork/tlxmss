module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Handlers
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Deterministic.MemoErasure
public import EthLib.Cryptography.Proofs.HashSig.ProgrammedTable

/-!
# Proofs: the search runs at the binding with the same law

The search of a bound message reads only the random oracle.
So it can run once before the rest of the game, and each later run reads its answers from the cache.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec
open EthLib.Cryptography.Xmss.Constants
open XmssSecurity (HashSpec OracleWorld romImpl_query_cache_le)
open XmssSecurity.Seeded DeterministicSigning

/-! ## Runs in the random oracle model -/

/-- Two runs with one first computation agree if their rests agree on each result of it. -/
theorem run'_bind_congr {γ β : Type} (first : OracleComp OracleWorld γ)
    (left right : γ → OracleComp OracleWorld β) (cache : QueryCache HashSpec)
    (h : ∀ result ∈ support ((simulateQ HashSpec.romImpl first).run cache),
      (simulateQ HashSpec.romImpl (left result.1)).run' result.2 =ᵈ
        (simulateQ HashSpec.romImpl (right result.1)).run' result.2) :
    (simulateQ HashSpec.romImpl (first >>= left)).run' cache =ᵈ
      (simulateQ HashSpec.romImpl (first >>= right)).run' cache := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  exact OracleComp.EvalDistEq.bind_congr_of_support _ fun result hresult =>
    (by simpa only [StateT.run'_eq] using h result hresult)

/-- A run of a hash computation extends the cache, fixes its result there, and has its result
in the support of the computation. -/
theorem run_liftM_hash {δ : Type} (computation : OracleComp HashSpec δ)
    (cache : QueryCache HashSpec)
    (result : δ × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ HashSpec.romImpl
      (liftM computation : OracleComp OracleWorld δ)).run cache)) :
    cache ≤ result.2 ∧ Resolves result.2 computation result.1 ∧ result.1 ∈ support computation := by
  rw [QueryImpl.simulateQ_add_liftM_right] at h
  refine ⟨cache_le_of_run computation cache result h,
    resolves_of_run computation cache result h, ?_⟩
  have hmem : result.1 ∈ support ((simulateQ (randomOracle (spec := HashSpec)) computation).run'
      cache) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨result, h, rfl⟩
  exact support_simulateQ_run'_subset _ computation cache hmem

/-- A hash computation whose result the cache fixes runs as its result. -/
theorem run'_erase {δ β : Type} {computation : OracleComp HashSpec δ} {value : δ}
    {cache : QueryCache HashSpec} (h : Resolves cache computation value)
    (next : δ → OracleComp OracleWorld β) :
    (simulateQ HashSpec.romImpl ((liftM computation : OracleComp OracleWorld δ) >>= next)).run'
        cache =ᵈ
      (simulateQ HashSpec.romImpl (next value)).run' cache := by
  have herase := (erases_pure_of_resolves h).lift_hash.bind_known next (next value)
    (Erases.refl _ _)
  rw [StateT.run'_eq, StateT.run'_eq]
  exact (herase.evalDist_run cache le_rfl).map _

/-- A hash computation can run first, before a computation that ignores its result. -/
theorem run'_presample {δ β : Type} (computation : OracleComp HashSpec δ)
    (rest : OracleComp OracleWorld β) (next : δ → OracleComp OracleWorld β)
    (cache : QueryCache HashSpec)
    (h : ∀ result ∈ support ((simulateQ HashSpec.romImpl
      (liftM computation : OracleComp OracleWorld δ)).run cache),
      (simulateQ HashSpec.romImpl rest).run' result.2 =ᵈ
        (simulateQ HashSpec.romImpl (next result.1)).run' result.2) :
    (simulateQ HashSpec.romImpl rest).run' cache =ᵈ
      (simulateQ HashSpec.romImpl ((liftM computation : OracleComp OracleWorld δ) >>= next)).run'
        cache := by
  refine (HashSig.evalDist_presample_computation rest (liftM computation) cache).trans ?_
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  exact OracleComp.EvalDistEq.bind_congr_of_support _ fun result hresult =>
    (by simpa only [StateT.run'_eq] using h result hresult)

/-! ## The signer in the oracle monad -/

/-- With one `P`, the search of `find` is the search of `sign`. -/
theorem search_eq_signSearch_oracle (st : StateA)
    (h : st.secretKey.publicParam = st.key.publicParam) (leafIndex : LeafIndex)
    (message : Message) :
    search Unforgeability.H st leafIndex message =
      signSearch Unforgeability.H st leafIndex message := by
  simp only [search, signSearch, h, UInt32.ofNat_toNat]

/-- A fetch of a tree keeps `P` of the secret key. -/
theorem fetchTreeWith_publicParam_of_mem (prf : SeedPrf (OracleComp HashSpec)) (sk : SecretKey)
    (b : Nat) (trials : TrialSource (OracleComp HashSpec)) (result : CachedTree × SecretKey)
    (h : result ∈ support (Internal.fetchTreeWith Unforgeability.H prf sk b trials)) :
    result.2.publicParam = sk.publicParam := by
  unfold Internal.fetchTreeWith at h
  split at h
  · rw [mem_support_pure_iff] at h
    subst h
    rfl
  · simp only [mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨t, -, rfl⟩ := h
    rfl

/-- The signer after its search keeps `P` of the secret key. -/
theorem signFrom_publicParam_of_mem (st : StateA) (leafIndex : LeafIndex) (found : Option Found)
    (result : Except XmssError Signature × SecretKey)
    (h : result ∈ support (signFrom Unforgeability.H st leafIndex found)) :
    result.2.publicParam = st.secretKey.publicParam := by
  rcases found with _ | ⟨randomizer, x⟩
  · simp only [signFrom, mem_support_pure_iff] at h
    subst h
    rfl
  · simp only [signFrom, mem_support_bind_iff] at h
    obtain ⟨starts, -, chainValues, -, fetched, hfetched, h⟩ := h
    have hpublic := fetchTreeWith_publicParam_of_mem _ _ _ _ fetched hfetched
    rcases fetched with ⟨t, secretKey⟩
    split at h <;>
    · rw [mem_support_pure_iff] at h
      subst h
      exact hpublic

/-- `tree` keeps the ideal key, the bindings and `P` of the secret key. -/
theorem answerA_tree_of_mem (st : StateA) (b : Fin (2 ^ LAYER_HEIGHT))
    (result : Option AnswerA × StateA)
    (h : result ∈ support (answerA Unforgeability.H st (.tree b))) :
    result.2.key = st.key ∧ result.2.bound = st.bound ∧
      result.2.secretKey.publicParam = st.secretKey.publicParam := by
  simp only [answerA, mem_support_bind_iff] at h
  obtain ⟨fetched, hfetched, h⟩ := h
  have hpublic := fetchTreeWith_publicParam_of_mem _ _ _ _ fetched hfetched
  rcases fetched with ⟨t, secretKey⟩
  split at h
  · rw [mem_support_pure_iff] at h
    subst h
    exact ⟨rfl, rfl, hpublic⟩
  · rw [mem_support_bind_iff] at h
    obtain ⟨ends, -, h⟩ := h
    rw [mem_support_pure_iff] at h
    subst h
    exact ⟨rfl, rfl, hpublic⟩

/-! ## The relation of the lazy and the eager states -/

/-- The relation of a lazy state and the kept results of an eager state, at a cache.

They have one `P`, and the cache fixes the search of each binding to its kept result. -/
def Related (cache : QueryCache HashSpec) (st : StateA) (found : LeafIndex → Option Found) : Prop :=
  st.secretKey.publicParam = st.key.publicParam ∧
    ∀ leafIndex message, st.bound leafIndex = some message →
      Resolves cache (search Unforgeability.H st leafIndex message) (found leafIndex)

/-- The relation holds for a larger cache and a state with the same key, bindings and `P`. -/
theorem Related.mono {cache cache' : QueryCache HashSpec} {st st' : StateA}
    {found : LeafIndex → Option Found} (h : Related cache st found) (hle : cache ≤ cache')
    (hkey : st'.key = st.key) (hbound : st'.bound = st.bound)
    (hpublic : st'.secretKey.publicParam = st.secretKey.publicParam) :
    Related cache' st' found := by
  refine ⟨hpublic.trans (h.1.trans (congrArg IdealKey.publicParam hkey.symm)), fun e m hb => ?_⟩
  have hsearch : search Unforgeability.H st' e m = search Unforgeability.H st e m := by
    simp only [search, hkey]
  rw [hsearch]
  exact (h.2 e m (hbound ▸ hb)).mono hle

/-- A new binding with a fixed result of its search keeps the relation. -/
theorem Related.bind {cache cache' : QueryCache HashSpec} {st : StateA}
    {found : LeafIndex → Option Found} (h : Related cache st found) (hle : cache ≤ cache')
    {leafIndex : LeafIndex} {message : Message} {value : Option Found}
    (hvalue : Resolves cache' (search Unforgeability.H st leafIndex message) value) :
    Related cache' (st.bind leafIndex message) (Function.update found leafIndex value) := by
  refine ⟨h.1, fun e m hb => ?_⟩
  change Resolves cache' (search Unforgeability.H st e m) _
  by_cases he : e = leafIndex
  · subst he
    simp only [StateA.bind, Function.update_self, Option.some.injEq] at hb
    subst hb
    rw [Function.update_self]
    exact hvalue
  · rw [Function.update_of_ne he]
    simp only [StateA.bind, Function.update_of_ne he] at hb
    exact (h.2 e m hb).mono hle

/-- A bound message binds again with no change. -/
theorem StateA.bind_of_bound {st : StateA} {leafIndex : LeafIndex} {message : Message}
    (hb : st.bound leafIndex = some message) : st.bind leafIndex message = st := by
  unfold StateA.bind
  rw [Function.update_eq_self_iff.mpr hb.symm]

/-! ## One request -/

/-- One request of the lazy and the eager handler has one law, before related rests. -/
theorem request_step {β : Type} (request : RequestA) (st : StateA)
    (found : LeafIndex → Option Found) (cache : QueryCache HashSpec) (h : Related cache st found)
    (lazyRest : Option AnswerA × StateA → OracleComp OracleWorld β)
    (eagerRest : Option AnswerA × StateE → OracleComp OracleWorld β)
    (hrest : ∀ answer cache' st' found', Related cache' st' found' →
      (simulateQ HashSpec.romImpl (lazyRest (answer, st'))).run' cache' =ᵈ
        (simulateQ HashSpec.romImpl (eagerRest (answer, ⟨st', found'⟩))).run' cache') :
    (simulateQ HashSpec.romImpl ((liftM (answerLazy Unforgeability.H st request) :
        OracleComp OracleWorld _) >>= lazyRest)).run' cache =ᵈ
      (simulateQ HashSpec.romImpl ((liftM (answerEager Unforgeability.H ⟨st, found⟩ request) :
        OracleComp OracleWorld _) >>= eagerRest)).run' cache := by
  cases request with
  | tree b =>
      rw [answerLazy_eq_answerA]
      have heager : (liftM (answerEager Unforgeability.H ⟨st, found⟩ (.tree b)) :
          OracleComp OracleWorld _) >>= eagerRest =
          (liftM (answerA Unforgeability.H st (.tree b)) : OracleComp OracleWorld _) >>=
            fun x => eagerRest (x.1, ⟨x.2, found⟩) := by
        simp only [answerEager, answerEagerWith, liftM_bind, bind_assoc]
        refine bind_congr fun x => ?_
        rcases x with ⟨answer, next⟩
        simp only [liftM_pure, pure_bind]
      rw [heager]
      refine run'_bind_congr _ _ _ cache fun result hresult => ?_
      obtain ⟨hle, -, hmem⟩ := run_liftM_hash _ cache result hresult
      obtain ⟨hkey, hbound, hpublic⟩ := answerA_tree_of_mem st b result.1 hmem
      exact hrest _ _ _ _ (h.mono hle hkey hbound hpublic)
  | opening leafIndex message =>
      rw [answerLazy_eq_answerA]
      by_cases hr : st.refuses leafIndex message = true
      · simp only [answerA, answerEager, answerEagerWith, hr, ite_true, liftM_pure, pure_bind]
        exact hrest _ _ _ _ h
      by_cases hb : st.bound leafIndex = some message
      · simp only [answerA, answerEager, answerEagerWith, hr, Bool.false_eq_true, ite_false,
          StateE.bindWith, hb, ite_true, liftM_pure, pure_bind, StateA.bind_of_bound hb]
        exact hrest _ _ _ _ h
      · simp only [answerA, answerEager, answerEagerWith, hr, Bool.false_eq_true, ite_false,
          StateE.bindWith, hb, liftM_pure, pure_bind, liftM_bind, bind_assoc]
        refine run'_presample _ _ _ cache fun result hresult => ?_
        obtain ⟨hle, hresolves, -⟩ := run_liftM_hash _ cache result hresult
        exact hrest _ _ _ _ (h.bind hle hresolves)
  | find leafIndex message =>
      rw [answerLazy_eq_answerA, answerEager_find]
      by_cases hb : st.bound leafIndex = some message
      · simp only [answerA, hb, ne_eq, not_true_eq_false, ite_false, liftM_bind, liftM_pure,
          bind_assoc, pure_bind]
        exact (run'_erase (h.2 leafIndex message hb) _).trans (hrest _ _ _ _ h)
      · simp only [answerA, hb, ne_eq, not_false_eq_true, ite_true, liftM_pure, pure_bind]
        exact hrest _ _ _ _ h
  | sign leafIndex message =>
      by_cases hr : st.refuses leafIndex message = true
      · simp only [answerLazy, answerEager, answerEagerWith, hr, ite_true, liftM_pure, pure_bind]
        exact hrest _ _ _ _ h
      have hsearch := search_eq_signSearch_oracle st h.1 leafIndex message
      by_cases hb : st.bound leafIndex = some message
      · simp only [answerLazy, answerEager, answerEagerWith, hr, Bool.false_eq_true, ite_false,
          StateE.bindWith, hb, ite_true, ← hsearch, liftM_bind, liftM_pure, bind_assoc, pure_bind,
          StateA.bind_of_bound hb]
        refine (run'_erase (h.2 leafIndex message hb) _).trans ?_
        refine run'_bind_congr _ _ _ cache fun result hresult => ?_
        obtain ⟨hle, -, hmem⟩ := run_liftM_hash _ cache result hresult
        exact hrest _ _ _ _ (h.mono hle rfl rfl (signFrom_publicParam_of_mem _ _ _ _ hmem))
      · simp only [answerLazy, answerEager, answerEagerWith, hr, Bool.false_eq_true, ite_false,
          StateE.bindWith, hb, ← hsearch, liftM_bind, liftM_pure, bind_assoc, pure_bind,
          Function.update_self]
        refine run'_bind_congr _ _ _ cache fun result hresult => ?_
        obtain ⟨hle, hresolves, -⟩ := run_liftM_hash _ cache result hresult
        refine run'_bind_congr _ _ _ result.2 fun result' hresult' => ?_
        obtain ⟨hle', -, hmem'⟩ := run_liftM_hash _ _ result' hresult'
        exact hrest _ _ _ _ ((h.bind hle hresolves).mono hle' rfl rfl
          (signFrom_publicParam_of_mem _ _ _ _ hmem'))

/-! ## The games -/

/-- The run of an adversary with the signer of a scheme. It returns the last state and the log. -/
def runSigner {σ α : Type}
    (scheme : SufCma.Scheme HashSpec RequestA Message PublicKeyA σ AnswerA)
    (main : OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α) (st : σ) :
    OracleComp OracleWorld ((α × σ) × QueryLog (SufCma.SigningSpec RequestA AnswerA)) :=
  ((simulateQ (QueryImpl.ofLift OracleWorld
      (StateT σ (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA))
        (OracleComp OracleWorld))) + SufCma.signingOracle scheme) main).run st).run

section RunSigner

variable {σ α : Type} (scheme : SufCma.Scheme HashSpec RequestA Message PublicKeyA σ AnswerA)

theorem runSigner_pure (a : α) (st : σ) : runSigner scheme (pure a) st = pure ((a, st), []) := by
  simp [runSigner]

/-- A coin or a hash call passes through, and the state stays. -/
theorem runSigner_inl (t : OracleWorld.Domain)
    (next : OracleWorld.Range t → OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (st : σ) :
    runSigner scheme
        (liftM ((OracleWorld + SufCma.SigningSpec RequestA AnswerA).query (.inl t)) >>= next) st =
      (liftM (OracleWorld.query t) : OracleComp OracleWorld _) >>= fun x =>
        runSigner scheme (next x) st := by
  simp only [runSigner]
  simp
  change ((fun a => (a, ([] : QueryLog (SufCma.SigningSpec RequestA AnswerA)))) <$>
    (liftM (OracleWorld.query t) : OracleComp OracleWorld _)) >>= _ = _
  simp

/-- A request runs the signer, and the log keeps it with its answer. -/
theorem runSigner_inr (request : RequestA)
    (next : Option AnswerA → OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (st : σ) :
    runSigner scheme
        (liftM ((OracleWorld + SufCma.SigningSpec RequestA AnswerA).query (.inr request)) >>= next)
        st =
      scheme.sign st request >>= fun x =>
        (fun q => (q.1, ⟨request, x.1⟩ :: q.2)) <$> runSigner scheme (next x.1) x.2 := by
  simp [runSigner, SufCma.signingOracle]

end RunSigner

/-- The lazy and the eager signer have one law with each adversary, from related states.

The check `k` after the adversary reads its output and the log, on the same random oracle. -/
theorem runSigner_lazy_eager {α β : Type}
    (main : OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (k : α × QueryLog (SufCma.SigningSpec RequestA AnswerA) → OracleComp OracleWorld β)
    (cache : QueryCache HashSpec) (st : StateA) (found : LeafIndex → Option Found)
    (h : Related cache st found) :
    (simulateQ HashSpec.romImpl
        (runSigner schemeLazy main st >>= fun x => k (x.1.1, x.2))).run' cache =ᵈ
      (simulateQ HashSpec.romImpl
        (runSigner schemeEager main ⟨st, found⟩ >>= fun x => k (x.1.1, x.2))).run' cache := by
  induction main using OracleComp.inductionOn generalizing k cache st found with
  | pure a =>
      simp only [runSigner_pure, pure_bind]
      rfl
  | query_bind input next ih =>
      rcases input with t | request
      · rw [runSigner_inl, runSigner_inl, bind_assoc, bind_assoc]
        refine run'_bind_congr _ _ _ cache fun result hresult => ?_
        have hle : cache ≤ result.2 := by
          rw [simulateQ_spec_query] at hresult
          exact romImpl_query_cache_le t cache result hresult
        exact ih result.1 k result.2 st found (h.mono hle rfl rfl rfl)
      · rw [runSigner_inr, runSigner_inr, bind_assoc, bind_assoc]
        simp only [bind_map_left]
        exact request_step request st found cache h _ _ fun answer cache' st' found' h' =>
          ih answer (fun z => k (z.1, ⟨request, answer⟩ :: z.2)) cache' st' found' h'

/-- The state of key generation with `P` of the ideal key and no binding. -/
def keyState (st : StateA) : StateA :=
  { st with
    secretKey := { st.secretKey with publicParam := st.key.publicParam }
    bound := fun _ => none }

/-- Key generation from an ideal key gives a state with `P` of the ideal key and no binding. -/
theorem keyGenFromIdeal_eq_map (key : IdealKey) :
    keyGenFromIdeal Unforgeability.H key =
      (fun keys => (keys.1, keyState keys.2)) <$> keyGenFromIdeal Unforgeability.H key := by
  unfold keyGenFromIdeal Internal.keyGenFrom publicParamOf
  simp only [IdealKey.prf, pure_bind, map_bind, bind_assoc, map_pure]
  rfl

/-- Key generation gives a state with `P` of the ideal key and no binding. -/
theorem schemeA_keyGen_eq_map :
    schemeA.keyGen = (fun keys => (keys.1, keyState keys.2)) <$> schemeA.keyGen := by
  simp only [schemeA, map_bind]
  refine bind_congr fun key => ?_
  conv_lhs => rw [keyGenFromIdeal_eq_map]
  rw [liftM_map]

/-- `LazyEagerGamesAgree` holds. -/
theorem lazyEagerGamesAgree : LazyEagerGamesAgree := by
  intro α β main post
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun cache _ => ?_
  change (simulateQ HashSpec.romImpl (schemeA.keyGen >>= fun keys =>
      runWithSigner schemeLazy (main keys.1) keys.2 >>= post keys.1)).run' cache =ᵈ
    (simulateQ HashSpec.romImpl (keyGenE >>= fun keys =>
      runWithSigner schemeEager (main keys.1) keys.2 >>= post keys.1)).run' cache
  rw [keyGenE, bind_map_left, schemeA_keyGen_eq_map, bind_map_left, bind_map_left]
  refine run'_bind_congr _ _ _ cache fun result _ => ?_
  simp only [runWithSigner, bind_map_left]
  exact runSigner_lazy_eager (main result.1.1) (post result.1.1) result.2 (keyState result.1.2)
    (fun _ => none) ⟨rfl, fun _ _ hbound => by simp [keyState] at hbound⟩

end LeanXmssStaged

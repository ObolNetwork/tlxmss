module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStructural
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerFacts
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepTrials
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationBaseOrigin
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationSelectionLaw
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Scan.PerKey

/-!
# Proofs: the ghost run of the guarded selection count

The ghost run runs the adversary with the instrumented signer, its trace and the count of its own
hash calls in one state. The guarded ledger removes the signature of each entry whose binding
follows a guess of a seed. The potentials of `Scan/Phase.lean` read the cache and the guarded
ledger.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Ghost.State Ghost.Unsigned Ghost.first_eq_none_iff HashSpec LeafIndex
    OracleWorld PublicParameter SecretKey SigningCacheEntry SigningCacheTrace
    SigningCacheTrace.leafIndices SigningCacheTrace.leafIndices_append romImpl
    romImpl_query_cache_le xmssRom_cache_le)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The guarded ledger -/

/-- The trace before the binding of the entry has no guess of a seed. -/
def guardOK (key : IdealKey) (pk : PublicKeyA) (trace : List Event) (t : SigningCacheEntry) :
    Prop :=
  ¬ SeedGuess key pk (beforeBinding trace (ofLeafIndex t.request.leafIndex))

open Classical in
/-- The ledger with the signature removed from each entry that fails its guard. -/
noncomputable def guarded (key : IdealKey) (pk : PublicKeyA) (trace : List Event)
    (bs : SigningCacheTrace) : SigningCacheTrace :=
  bs.map fun t => if guardOK key pk trace t then t else { t with signature := none }

/-- The guarded ledger has the leaf indices of the ledger. -/
theorem guarded_leafIndices (key : IdealKey) (pk : PublicKeyA) (trace : List Event)
    (bs : SigningCacheTrace) :
    (guarded key pk trace bs).leafIndices = bs.leafIndices := by
  unfold guarded SigningCacheTrace.leafIndices
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- The guarded ledger does not change when the trace grows after each binding. -/
theorem guarded_append (key : IdealKey) (pk : PublicKeyA) (trace later : List Event)
    (bs : SigningCacheTrace)
    (h : ∀ t ∈ bs, ∃ event ∈ trace, bindsLeaf (ofLeafIndex t.request.leafIndex) event = true) :
    guarded key pk (trace ++ later) bs = guarded key pk trace bs := by
  unfold guarded guardOK
  refine List.map_congr_left fun t ht => ?_
  rw [beforeBinding_append trace later _ (h t ht)]

/-- An entry with no signature has no cached selection collision. -/
theorem not_cachedSelectionCollision_none (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (t : SigningCacheEntry) :
    ¬ ({ t with signature := none } : SigningCacheEntry).CachedSelectionCollision secretKey
      cache := by
  rintro ⟨_, _, _, _, h, -⟩
  cases h

/-! ## The ghost run -/

/-- The state of the ghost run: the count state, the trace of the adversary and the count of its
own hash calls. -/
abbrev GhostState := CountState × List Event × ℕ

/-- The count of own hash calls after a call. -/
def gtick : AdversarySpec.Domain → ℕ → ℕ
  | .inl (.inr _), k => k + 1
  | _, k => k

/-- The oracles of the ghost run make a call of `countImpl`, with its event and its count. -/
noncomputable def ghostImpl (v : View) : QueryImpl AdversarySpec (StateT GhostState ProbComp) :=
  fun t => StateT.mk fun s =>
    (fun x => (x.1, (x.2, s.2.1 ++ eventOf t x.1, gtick t s.2.2))) <$> (countImpl v t).run s.1

/-- The first state of the ghost run at a start. -/
def ghostStart (z : Input × View) : GhostState := (countStart z, [], 0)

/-- The model state of a ghost state: the cache, the guarded ledger and the count. -/
noncomputable def proj (z : Input × View) (s : GhostState) : Ghost.State :=
  ((s.1.2, guarded z.1.1.2.key z.1.1.1 s.2.1 s.1.1.2.2), s.2.2)

/-- An own call of the ghost run. -/
theorem ghostImpl_world (v : View) (t : OracleWorld.Domain) (s : GhostState) :
    (ghostImpl v (.inl t)).run s =
      (fun x => (x.1, ((s.1.1, x.2), s.2.1 ++ eventOf (.inl t) x.1, gtick (.inl t) s.2.2))) <$>
        (romImpl t).run s.1.2 := by
  simp only [ghostImpl, countImpl, ledgerImpl, StateT.run_mk, StateT.run_lift, Functor.map_map]
  simp [map_eq_bind_pure_comp]
  rfl

/-- A request of the ghost run. -/
theorem ghostImpl_request (v : View) (q : RequestA) (s : GhostState) :
    (ghostImpl v (.inr q)).run s =
      (fun x => (x.1.1.1, (((x.1.1.2, s.1.1.2.1 ++ [⟨q, x.1.1.1⟩], s.1.1.2.2 ++ x.1.2), x.2),
        s.2.1 ++ [Event.request q x.1.1.1], s.2.2))) <$> (ledgerRequest v s.1.1.1 q).run s.1.2 := by
  simp [ghostImpl, countImpl, ledgerImpl, StateT.run_map, Functor.map_map, eventOf, gtick]

/-- The ghost run is the instrumented run of the adversary with a trace. -/
theorem ghostRun_eq (v : View) {α : Type} (oa : OracleComp AdversarySpec α) (s : LedgerState)
    (c : QueryCache HashSpec) (trace : List Event) (k : ℕ) :
    (fun y => (((y.1.1.1, trace ++ y.1.1.2), y.1.2), y.2)) <$>
        ((simulateQ (ledgerImpl v) (simulateQ traceImpl oa).run).run s).run c =
      (fun w => (((w.1, w.2.2.1), w.2.1.1), w.2.1.2)) <$>
        (simulateQ (ghostImpl v) oa).run ((s, c), trace, k) := by
  induction oa using OracleComp.inductionOn generalizing s c trace k with
  | pure x => simp
  | query_bind t f ih =>
      simp [simulateQ_bind, traceImpl, map_bind, bind_map_left, Functor.map_map]
      simp only [ghostImpl, countImpl, StateT.run_mk, bind_map_left]
      refine bind_congr fun a => ?_
      have h := ih a.1.1 a.1.2 a.2 (trace ++ eventOf t a.1.1) (gtick t k)
      simp only [traceImpl, List.append_assoc] at h ⊢
      exact h

/-! ## The requests of the signer -/

open DeterministicSigning (Resolves)

/-- A hash computation that a smaller cache replays keeps the cache. -/
theorem cache_eq_of_resolves {δ : Type} {oa : OracleComp HashSpec δ} {warm c : QueryCache HashSpec}
    {w : δ} (h : Resolves warm oa w) (hle : warm ≤ c) (x : δ × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (liftM oa : OracleComp OracleWorld δ)).run c)) :
    x.2 = c := by
  rw [run_eq_of_resolves (h.mono hle) x hx]

/-- A request with no new binding keeps the cache, at a source state above the warm cache. -/
theorem request_cache_eq {v : View} {pk : PublicKeyA} {initial st : StateE}
    {warm c : QueryCache HashSpec} {l : SLog} (hstart : SourceAt v pk initial initial warm [])
    (hs : SourceAt v pk initial st c l) (hwarm : warm ≤ c)
    (hview : v ∈ support trajectoryProgrammedGlobalChainKeygen) {q : RequestA}
    (hnew : newBinding st q = none) (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st q)).run c)) :
    x.2 = c := by
  have hres : ∃ w, Resolves warm (answerEager Xmss.Unforgeability.H st q) w := by
    cases q with
    | tree b =>
        obtain ⟨tree, a, sk', hfetch, hreply⟩ := hstart.warmFetch hs hwarm b
        simp only [answerEager, answerEagerWith]
        rw [answerA_tree_eq]
        exact ⟨_, (hfetch.bind (by exact hreply.bind (.pure _))).bind (by exact .pure _)⟩
    | find e m => exact ⟨_, by rw [answerEager_find]; exact .pure _⟩
    | opening e m =>
        cases hr : st.refuses e m
        · have hb : st.bound e = some m := by
            simp only [newBinding] at hnew
            split at hnew
            · cases hnew
            · rename_i hsome
              obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 (by simpa using hsome)
              simp [StateA.refuses, hm'] at hr
              rw [hm', hr]
          simp [answerEager, answerEagerWith, hr, StateE.bindWith, hb]
          exact ⟨_, _, .pure _⟩
        · simp [answerEager, answerEagerWith, hr]
          exact ⟨_, _, .pure _⟩
    | sign e m =>
        cases hr : st.refuses e m
        · have hb : st.bound e = some m := by
            simp only [newBinding] at hnew
            split at hnew
            · cases hnew
            · rename_i hsome
              obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 (by simpa using hsome)
              simp [StateA.refuses, hm'] at hr
              rw [hm', hr]
          obtain ⟨w, hw⟩ := hstart.warmSignFrom hs hwarm hview st.toStateA rfl rfl e (st.found e)
          simp [answerEager, answerEagerWith, hr, StateE.bindWith, hb]
          exact ⟨_, _, hw.map _⟩
        · simp [answerEager, answerEagerWith, hr]
          exact ⟨_, _, .pure _⟩
  obtain ⟨w, hw⟩ := hres
  exact cache_eq_of_resolves hw hwarm x hx

/-- In the support of a new binding, the cache after the request is the cache after its search.
The entry has the result of the search. -/
theorem request_new_support {v : View} {pk : PublicKeyA} {initial st : StateE}
    {warm c : QueryCache HashSpec} {l : SLog} (hstart : SourceAt v pk initial initial warm [])
    (hs : SourceAt v pk initial st c l) (hwarm : warm ≤ c)
    (hview : v ∈ support trajectoryProgrammedGlobalChainKeygen) {q : RequestA}
    {e : Xmss.LeafIndex} {m : Xmss.Message} (hnew : newBinding st q = some (e, m))
    (x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec)
    (hx : x ∈ support ((ledgerRequest v st q).run c)) :
    ∃ next : StateE, (next, x.2) ∈ support ((simulateQ HashSpec.romImpl
        (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) :
          OracleComp OracleWorld StateE)).run c) ∧
      x.1.2 = [searchedEntry v e m (next.found e) c x.2] := by
  unfold ledgerRequest at hx
  rw [hnew] at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind, mem_support_bind_iff,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨⟨next, post⟩, hnext, ⟨reply, c₂⟩, hreply, rfl⟩ := hx
  obtain ⟨hle, hresolves⟩ := run_hash_resolves _ c _ hnext
  have hc₂ : c₂ = post := by
    rcases (newBinding_eq_some hnew).2 with rfl | rfl
    · simp only [afterBinding, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hreply
      exact hreply.2
    · obtain ⟨hkey, hsk⟩ := bindWith_keys hresolves
      obtain ⟨w, hw⟩ := hstart.warmSignFrom hs hwarm hview next.toStateA hkey hsk e (next.found e)
      simp only [afterBinding, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hreply
      obtain ⟨y, hy, hyeq⟩ := hreply
      have hy2 : y.2 = post := cache_eq_of_resolves hw (hwarm.trans hle) y hy
      rw [← hy2]
      exact (congrArg Prod.snd hyeq).symm
  subst hc₂
  exact ⟨next, hnext, rfl⟩

/-! ## The potentials at a new entry

These are `counts_sign`, `openΦ_sign`, `preBad_sign` and `postPot_sign` of `Scan/Ledger.lean`.
They hold for an entry with any signature whose request keeps the encoding inputs of each other
leaf index. -/

section NewEntry

open XmssSecurity.Ghost XmssSecurity.Partner

variable {P : PublicParameter} {cache cache' : QueryCache HashSpec} {trace : SigningCacheTrace}
  {E : SigningCacheEntry}

/-- After a new entry, each leaf index reads the same frozen cache. -/
theorem frozen_entry_agree (hinit : E.initialCache = cache)
    (hother : ∀ ℓ, E.request.leafIndex ≠ ℓ → ∀ y, cache' (input P ℓ y) = cache (input P ℓ y))
    (ℓ : LeafIndex) (y : Position) :
    frozen cache' (trace ++ [E]) ℓ (input P ℓ y) = frozen cache trace ℓ (input P ℓ y) := by
  cases hf : first trace ℓ with
  | some entry => rw [frozen_of_some hf, frozen_of_some (first_append_of_some hf _)]
  | none =>
      rw [frozen_of_none hf]
      by_cases hleaf : E.request.leafIndex = ℓ
      · subst hleaf
        have hnew : first (trace ++ [E]) E.request.leafIndex = some E := by
          unfold first at hf ⊢
          rw [List.find?_append, hf]
          simp
        rw [frozen_of_some hnew, hinit]
      · rw [frozen_of_none ((first_append_of_ne _ hleaf).trans hf)]
        exact hother ℓ hleaf y

theorem counts_entry (hinit : E.initialCache = cache)
    (hother : ∀ ℓ, E.request.leafIndex ≠ ℓ → ∀ y, cache' (input P ℓ y) = cache (input P ℓ y)) :
    nCount P cache' (trace ++ [E]) = nCount P cache trace ∧
      vCount P cache' (trace ++ [E]) = vCount P cache trace ∧
      hvSum P cache' (trace ++ [E]) = hvSum P cache trace := by
  have h := fun ℓ => frozen_entry_agree (trace := trace) hinit hother ℓ
  exact ⟨Finset.sum_congr rfl fun ℓ _ => C_congr (h ℓ),
    Finset.sum_congr rfl fun ℓ _ => V_congr (h ℓ),
    Finset.sum_congr rfl fun ℓ _ => by rw [V_congr (h ℓ), H_congr (h ℓ)]⟩

theorem openΦ_entry
    (hother : ∀ ℓ, E.request.leafIndex ≠ ℓ → ∀ y, cache' (input P ℓ y) = cache (input P ℓ y)) :
    openΦ P cache' (trace ++ [E]) +
        (if Unsigned trace E.request.leafIndex then Φ cache P E.request.leafIndex else 0) =
      openΦ P cache trace := by
  unfold openΦ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ E.request.leafIndex),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ E.request.leafIndex),
    ite_eq_right (show ¬Unsigned (trace ++ [E]) E.request.leafIndex from
      first_append_self (trace := trace) E), zero_add, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  have hne := Finset.ne_of_mem_erase hℓ
  have hu : Unsigned (trace ++ [E]) ℓ ↔ Unsigned trace ℓ := by
    unfold Unsigned; rw [first_append_of_ne _ (Ne.symm hne)]
  rw [if_congr hu (Φ_congr fun y => hother ℓ (Ne.symm hne) y) rfl]

theorem preBad_entry (secretKey : SecretKey) (h : PreBad secretKey (trace ++ [E])) :
    PreBad secretKey trace ∨
      (Unsigned trace E.request.leafIndex ∧
        E.CachedSelectionCollision secretKey E.initialCache) := by
  obtain ⟨e, entry, hf, hcsc⟩ := h
  rcases first_append_eq_of_some _ hf with hold | ⟨hu, rfl⟩
  · exact Or.inl ⟨e, entry, hold, hcsc⟩
  · by_cases hl : entry.request.leafIndex = e
    · subst hl
      exact Or.inr ⟨hu, hcsc⟩
    · rw [first_append_of_ne _ hl] at hf
      unfold Unsigned at hu
      rw [hu] at hf
      cases hf

theorem postPot_entry (hfinal : E.finalCache = cache')
    (hother : ∀ ℓ, E.request.leafIndex ≠ ℓ → ∀ y, cache' (input P ℓ y) = cache (input P ℓ y)) :
    postPot P (trace ++ [E]) cache' ≤ postPot P trace cache := by
  unfold postPot
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    obtain ⟨hnodup, e, entry, hf, signature, o, z, o', hs, ho, hfin, hc, ht⟩ := h1
    rw [SigningCacheTrace.leafIndices_append, List.nodup_append] at hnodup
    have hfresh : Unsigned trace E.request.leafIndex :=
      first_eq_none_iff.mpr fun hmem =>
        hnodup.2.2 _ hmem _ (by simp [SigningCacheTrace.leafIndices]) rfl
    rcases first_append_eq_of_some _ hf with hold | ⟨hu, rfl⟩
    · have hne : E.request.leafIndex ≠ e := fun hl => by
        subst hl; unfold Unsigned at hfresh; rw [hfresh] at hold; cases hold
      rw [hother e hne] at hc
      exact h2 ⟨hnodup.1, e, entry, hold, signature, o, z, o', hs, ho, hfin, hc, ht⟩
    · by_cases hl : entry.request.leafIndex = e
      · subst hl
        rw [hfinal] at hfin
        rw [hfin] at hc
        cases hc
      · rw [first_append_of_ne _ hl] at hf
        unfold Unsigned at hu
        rw [hu] at hf
        cases hf
  · exact zero_le
  · exact le_rfl

end NewEntry

/-- The parameter of the view is the parameter of the key of a source state. -/
theorem SourceAt.param {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} (hs : SourceAt v pk initial st c l) :
    toDigest st.key.publicParam = v.secretKey.parameter := by
  rw [hs.2.2.1]
  exact hs.2.2.2.2.1

/-! ## The invariant of the ghost run -/

/-- A leaf index is bound if and only if the trace has a binding event at it. -/
def BindsMatch (st : StateE) (trace : List Event) : Prop :=
  ∀ e, (st.bound e).isSome ↔ ∃ event ∈ trace, bindsLeaf e event = true

/-- The invariant of the ghost run. The ledger invariant, the warm cache below the cache, the
origin of the bases, the opened leaf indices, and the binding events of the trace. -/
def GhostInv (z : Input × View) (s : GhostState) : Prop :=
  LedgerInvariant z.2 z.1.1.1 z.1.1.2 s.1.1.1 s.1.2 s.1.1.2.1 s.1.1.2.2 ∧ z.1.2 ≤ s.1.2 ∧
    BaseOrigin s.1.1.1.key s.1.1.1.bound s.1.2 s.2.1 ∧ OpenedBound s.1.1.1.bound s.2.1 ∧
    BindsMatch s.1.1.1 s.2.1

/-- A binding event is an `opening` or a `sign` at its leaf index. -/
theorem bindsLeaf_request {e : Xmss.LeafIndex} {q : RequestA} {a : Option AnswerA}
    (h : bindsLeaf e (.request q a) = true) : ∃ m, q = .opening e m ∨ q = .sign e m := by
  cases q with
  | opening e' m => simp only [bindsLeaf, beq_iff_eq] at h; exact ⟨m, Or.inl (h ▸ rfl)⟩
  | sign e' m => simp only [bindsLeaf, beq_iff_eq] at h; exact ⟨m, Or.inr (h ▸ rfl)⟩
  | tree b => simp [bindsLeaf] at h
  | find e' m => simp [bindsLeaf] at h

/-- An own call has no binding event. -/
theorem bindsLeaf_eventOf (e : Xmss.LeafIndex) (t : OracleWorld.Domain) (u : OracleWorld.Range t) :
    ∀ event ∈ eventOf (.inl t) u, bindsLeaf e event = false := by
  rcases t with n | input <;> simp [eventOf, bindsLeaf]

/-- The events before a new binding are the trace. -/
theorem beforeBinding_new {e : Xmss.LeafIndex} {trace : List Event} {event : Event}
    (htrace : ∀ x ∈ trace, bindsLeaf e x = false) (hevent : bindsLeaf e event = true) :
    beforeBinding (trace ++ [event]) e = trace := by
  induction trace with
  | nil => simp [beforeBinding, hevent]
  | cons x rest ih =>
      have hx := htrace x (by simp)
      have := ih fun y hy => htrace y (by simp [hy])
      simp only [beforeBinding] at this ⊢
      simp [hx, this]

/-- Each entry of the ledger has a binding event in the trace. -/
theorem GhostInv.entries {z : Input × View} {s : GhostState} (h : GhostInv z s) :
    ∀ t ∈ s.1.1.2.2, ∃ event ∈ s.2.1,
      bindsLeaf (ofLeafIndex t.request.leafIndex) event = true := by
  intro t ht
  obtain ⟨e, hleaf, hsome⟩ := h.1.2.2.1 t ht
  rw [hleaf, ofLeafIndex_toLeafIndex]
  exact (h.2.2.2.2 e).1 hsome

/-- An unbound leaf index has no entry in the guarded ledger. -/
theorem GhostInv.unsigned {z : Input × View} {s : GhostState} (h : GhostInv z s)
    {e : Xmss.LeafIndex} (hnone : s.1.1.1.bound e = none) :
    Ghost.Unsigned (guarded z.1.1.2.key z.1.1.1 s.2.1 s.1.1.2.2) (toLeafIndex e) := by
  refine Ghost.first_eq_none_iff.mpr ?_
  rw [guarded_leafIndices]
  intro hmem
  obtain ⟨t, ht, hleaf⟩ := List.mem_map.1 hmem
  obtain ⟨e', hleaf', hsome⟩ := h.1.2.2.1 t ht
  have he : e' = e := by
    have := congrArg ofLeafIndex (hleaf'.symm.trans hleaf)
    simpa [ofLeafIndex_toLeafIndex] using this
  subst he
  simp [hnone] at hsome


/-- The view of a start of `Starts j` is a view of the model key generation. -/
theorem Starts.view {j : StartLaw} (hj : Starts j) {z : Input × View} (hz : z ∈ support j) :
    z.2 ∈ support trajectoryProgrammedGlobalChainKeygen := by
  rw [← OracleComp.support_eq_of_evalDistEq hj.2.1, support_map]
  exact ⟨z, hz, rfl⟩

/-- The first state of the ghost run has the invariant. -/
theorem ghostInv_start {j : StartLaw} (hj : Starts j) {z : Input × View} (hz : z ∈ support j) :
    GhostInv z (ghostStart z) := by
  have hs := (hj.2.2 _ hz).1
  have hnone := (keyGenFromIdeal_resolves _ _ _ hs.2.2.2.2.2.1).2.2.1
  have hbound : ∀ e, z.1.1.2.bound e = none := fun e => by
    have h' := congrFun hnone e
    simpa using h'
  obtain ⟨horigin, hopened⟩ := prefixInvariants_start j hj.1 z hz
  show LedgerInvariant z.2 z.1.1.1 z.1.1.2 z.1.1.2 z.1.2 [] [] ∧ z.1.2 ≤ z.1.2 ∧
    BaseOrigin z.1.1.2.key z.1.1.2.bound z.1.2 [] ∧ OpenedBound z.1.1.2.bound [] ∧
    BindsMatch z.1.1.2 []
  refine ⟨⟨hs, ⟨List.nodup_nil, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩,
    fun _ h => by simp at h, fun e m hb => ?_⟩, le_rfl, horigin, hopened, fun e => ?_⟩
  · change z.1.1.2.toStateA.bound e = some m at hb
    simp [hbound e] at hb
  · simp [hbound e]

/-- Each step of the ghost run keeps the invariant. -/
theorem ghostInv_step {j : StartLaw} (hj : Starts j) {z : Input × View} (hz : z ∈ support j)
    (t : AdversarySpec.Domain) (s : GhostState) (hs : GhostInv z s)
    (r : AdversarySpec.Range t × GhostState) (hr : r ∈ support ((ghostImpl z.2 t).run s)) :
    GhostInv z r.2 := by
  obtain ⟨hinv, hwarm, horigin, hopened, hbinds⟩ := hs
  rcases t with t | q
  · rw [ghostImpl_world, support_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    have hle := romImpl_query_cache_le _ s.1.2 x hx
    refine ⟨hinv.mono hle, hwarm.trans hle, baseOrigin_ownCall horigin t x hx,
      hopened.ownCall t x.1, fun e => (hbinds e).trans ?_⟩
    constructor
    · rintro ⟨event, hmem, hb⟩
      exact ⟨event, List.mem_append_left _ hmem, hb⟩
    · rintro ⟨event, hmem, hb⟩
      rcases List.mem_append.1 hmem with hmem | hmem
      · exact ⟨event, hmem, hb⟩
      · rw [bindsLeaf_eventOf e t x.1 event hmem] at hb
        cases hb
  · rw [ghostImpl_request, support_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨hrun, hcases⟩ := mem_support_ledgerRequest hx
    have hle : s.1.2 ≤ x.2 := xmssRom_cache_le _ s.1.2 (x.1.1, x.2) hrun
    refine ⟨hinv.request (hj.view hz) q x hx, hwarm.trans hle,
      baseOrigin_request s.1.1.1 s.1.2 s.2.1 q horigin (x.1.1, x.2) hrun,
      openedBound_request s.1.1.1 q x.1.1 (answerEager_of_mem_romImpl hrun) s.2.1 hopened,
      fun e => ?_⟩
    have hold := hbinds e
    rcases hcases with ⟨hnew, -, hbound, -⟩ | ⟨e', m', found, post, hnew, -, -, -, hbound, -⟩
    · change (x.1.1.2.bound e).isSome ↔ _
      rw [hbound, hold]
      constructor
      · rintro ⟨event, hmem, hb⟩
        exact ⟨event, List.mem_append_left _ hmem, hb⟩
      · rintro ⟨event, hmem, hb⟩
        rcases List.mem_append.1 hmem with hmem | hmem
        · exact ⟨event, hmem, hb⟩
        · simp only [List.mem_singleton] at hmem
          subst hmem
          obtain ⟨m, hq | hq⟩ := bindsLeaf_request hb <;>
          · subst hq
            rw [← hold]
            simp only [newBinding] at hnew
            split at hnew
            · cases hnew
            · rename_i hsome
              exact Option.isSome_iff_ne_none.2 (by simpa using hsome)
    · obtain ⟨hnone, hq⟩ := newBinding_eq_some hnew
      change (x.1.1.2.bound e).isSome ↔ _
      rw [hbound]
      by_cases he : e = e'
      · subst he
        simp only [Function.update_self, Option.isSome_some, true_iff]
        refine ⟨Event.request q x.1.1.1, by simp, ?_⟩
        rcases hq with rfl | rfl <;> simp [bindsLeaf]
      · rw [Function.update_of_ne he, hold]
        constructor
        · rintro ⟨event, hmem, hb⟩
          exact ⟨event, List.mem_append_left _ hmem, hb⟩
        · rintro ⟨event, hmem, hb⟩
          rcases List.mem_append.1 hmem with hmem | hmem
          · exact ⟨event, hmem, hb⟩
          · simp only [List.mem_singleton] at hmem
            subst hmem
            obtain ⟨m, hq' | hq'⟩ := bindsLeaf_request hb <;>
              rcases hq with rfl | rfl <;> cases hq' <;> exact absurd rfl he

end LeanXmssStaged.CappedChain

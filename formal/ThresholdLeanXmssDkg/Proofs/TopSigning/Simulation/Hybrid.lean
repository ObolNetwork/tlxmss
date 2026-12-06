module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitNamed

/-!
# Real and ideal hash calls under hidden keys

The ideal world uses a separate table for hidden calls. A logged byte query at a hidden input
bounds the difference between the worlds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

attribute [local instance] Classical.propDecidable

variable {X : Type} [DecidableEq X]

/-- **The hidden-call oracle** supports coins, byte queries and queries by hidden name. -/
abbrev DeriveSpec (X : Type) := unifSpec + HashSpec + (X →ₒ HashOutput)

/-- **The real handler** sends a hidden call to its encoded byte input. -/
def deriveRealImpl (enc : X → HashInput) :
    QueryImpl (DeriveSpec X) (StateT HashSpec.QueryCache ProbComp) := fun t =>
  match t with
  | .inl t => HashSpec.romImpl t
  | .inr x => HashSpec.randomOracle (enc x)

/-- **The ideal state** holds the byte cache, hidden answer table and log of selected byte
inputs. -/
structure DeriveState (X : Type) where
  cache : HashSpec.QueryCache
  table : (X →ₒ HashOutput).QueryCache
  log : List HashInput

/-- **The ideal handler** answers hidden calls from a separate lazy table and logs selected byte
inputs. -/
def deriveIdealImpl (Dset : Set HashInput) :
    QueryImpl (DeriveSpec X) (StateT (DeriveState X) ProbComp) := fun t =>
  match t with
  | .inl (.inl n) => StateT.mk fun s => (fun u => (u, s)) <$> (unifSpec.query n : ProbComp _)
  | .inl (.inr t) => StateT.mk fun s =>
      (fun r => (r.1, { s with cache := r.2, log := if t ∈ Dset then s.log ++ [t] else s.log })) <$>
        (HashSpec.randomOracle t).run s.cache
  | .inr x => StateT.mk fun s =>
      (fun r => (r.1, { s with table := r.2 })) <$> ((X →ₒ HashOutput).randomOracle x).run s.table

/-- **The merged cache** uses the hidden table at encoded hidden inputs and the byte cache
elsewhere. -/
def deriveMerge (enc : X → HashInput) (s : DeriveState X) : HashSpec.QueryCache :=
  QueryCache.ofFn fun t => if h : ∃ x, enc x = t then (s.table h.choose : Option HashOutput)
    else s.cache t

/-- A logged byte call is a hidden input. -/
def DeriveBad (enc : X → HashInput) (s : DeriveState X) : Prop :=
  ∃ t ∈ s.log, ∃ x, enc x = t

section Merge

variable {enc : X → HashInput}

omit [DecidableEq X] in
/-- An injective encoding reads each hidden answer from its own table cell in the merged cache.
-/
theorem deriveMerge_enc (hinj : Function.Injective enc) (s : DeriveState X) (x : X) :
    deriveMerge enc s (enc x) = s.table x := by
  have hex : ∃ y, enc y = enc x := ⟨x, rfl⟩
  simp only [deriveMerge, QueryCache.ofFn_apply, hex, ↓reduceDIte]
  rw [hinj hex.choose_spec]

omit [DecidableEq X] in
private theorem deriveMerge_of_ex {t : HashInput} (ht : ∃ x, enc x = t) (s : DeriveState X) :
    deriveMerge enc s t = s.table ht.choose := by
  simp only [deriveMerge, QueryCache.ofFn_apply, ht, ↓reduceDIte]

omit [DecidableEq X] in
/-- The merged cache reads an input outside the hidden encodings from the byte cache. -/
theorem deriveMerge_of_not {t : HashInput} (ht : ¬ ∃ x, enc x = t) (s : DeriveState X) :
    deriveMerge enc s t = s.cache t := by
  simp only [deriveMerge, QueryCache.ofFn_apply, ht, ↓reduceDIte]

/-- Updating a hidden cell updates its encoded input in the merged cache for an injective
encoding. -/
theorem deriveMerge_table (hinj : Function.Injective enc) (s : DeriveState X) (x : X)
    (u : HashOutput) :
    deriveMerge enc { s with table := s.table.cacheQuery x u } =
      (deriveMerge enc s).cacheQuery (enc x) u := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : ∃ y, enc y = t
  · obtain ⟨y, rfl⟩ := ht
    rw [deriveMerge_enc hinj]
    dsimp only
    by_cases hy : y = x
    · subst hy
      simp only [QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ hy, QueryCache.cacheQuery_of_ne _ _ (hinj.ne hy),
        deriveMerge_enc hinj]
  · rw [deriveMerge_of_not ht, QueryCache.cacheQuery_of_ne _ _ (fun e => ht ⟨x, e.symm⟩),
      deriveMerge_of_not ht]

omit [DecidableEq X] in
/-- Updating a byte outside the hidden encodings updates only that input in the merged cache. -/
theorem deriveMerge_cache {t : HashInput} (ht : ¬ ∃ x, enc x = t) (s : DeriveState X)
    (u : HashOutput) (log : List HashInput) :
    deriveMerge enc { s with cache := s.cache.cacheQuery t u, log := log } =
      (deriveMerge enc s).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases ht' : ∃ y, enc y = t'
  · obtain ⟨y, rfl⟩ := ht'
    have hne : enc y ≠ t := fun e => ht ⟨y, e⟩
    rw [QueryCache.cacheQuery_of_ne _ _ hne, deriveMerge_of_ex ⟨y, rfl⟩, deriveMerge_of_ex ⟨y, rfl⟩]
  · by_cases he : t' = t
    · subst he
      rw [deriveMerge_of_not ht, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
    · rw [deriveMerge_of_not ht', QueryCache.cacheQuery_of_ne _ _ he,
        QueryCache.cacheQuery_of_ne _ _ he, deriveMerge_of_not ht']

omit [DecidableEq X] in
/-- An empty hidden table leaves the initial cache intact if it contains no hidden inputs. -/
theorem deriveMerge_start (c₀ : HashSpec.QueryCache) (hc₀ : ∀ x, c₀ (enc x) = none) :
    deriveMerge enc ⟨c₀, ∅, []⟩ = c₀ := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : ∃ x, enc x = t
  · obtain ⟨x, rfl⟩ := ht
    rw [deriveMerge_of_ex ⟨x, rfl⟩, hc₀]
    rfl
  · exact deriveMerge_of_not ht _

end Merge

/-- A lazy call changes no other cell. -/
theorem randomOracle_run_other {ι : Type} [DecidableEq ι] (t : ι)
    (c : (ι →ₒ HashOutput).QueryCache) {z : HashOutput × (ι →ₒ HashOutput).QueryCache}
    (hz : z ∈ support (((ι →ₒ HashOutput).randomOracle t).run c)) (t' : ι) (ht : t' ≠ t) :
    z.2 t' = c t' := by
  rw [randomOracle.run_eq] at hz
  cases h : (c t : Option HashOutput) with
  | some u =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | none =>
    simp only [h, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact QueryCache.cacheQuery_of_ne _ _ ht

section Dominated

variable {enc : X → HashInput} {Dset : Set HashInput}

/-- The ideal invariant requires a logged hidden input or an empty byte cache at every hidden
input. -/
def DeriveInv (enc : X → HashInput) (s : DeriveState X) : Prop :=
  DeriveBad enc s ∨ ∀ x, s.cache (enc x) = none

/-- Every ideal query preserves a hidden input already in the log. -/
theorem deriveIdeal_preservesBad :
    QueryImpl.PreservesInv (deriveIdealImpl (X := X) Dset) (DeriveBad enc) := by
  intro t s hs z hz
  obtain ⟨t', ht', hx⟩ := hs
  rcases t with (n | t) | x
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨t', ht', hx⟩
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    refine ⟨t', ?_, hx⟩
    split_ifs
    · exact List.mem_append_left _ ht'
    · exact ht'
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact ⟨t', ht', hx⟩

/-- Logging every encoded hidden input preserves the ideal cache invariant. -/
theorem deriveIdeal_preservesInv (hD : ∀ x, enc x ∈ Dset) :
    QueryImpl.PreservesInv (deriveIdealImpl (X := X) Dset) (DeriveInv enc) := by
  intro t s hs z hz
  rcases hs with hb | hs
  · exact Or.inl (deriveIdeal_preservesBad t s hb z hz)
  rcases t with (n | t) | x
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact Or.inr hs
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    by_cases ht : ∃ x, enc x = t
    · obtain ⟨x, rfl⟩ := ht
      refine Or.inl ⟨enc x, ?_, x, rfl⟩
      simp only [hD x, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
    · refine Or.inr fun x => ?_
      show r.2 (enc x) = none
      rw [randomOracle_run_other t s.cache hr (enc x) (fun e => ht ⟨x, e⟩)]
      exact hs x
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact Or.inr hs

/-- Each step of the ideal world, read through the merge and off the bad event, is the step of
the real world. -/
private theorem deriveIdeal_dominated (hinj : Function.Injective enc) (hD : ∀ x, enc x ∈ Dset) :
    QueryImpl.DominatedUntilBad (deriveIdealImpl (X := X) Dset) (deriveRealImpl enc)
      (deriveMerge enc) (DeriveInv enc) (DeriveBad enc) := by
  intro t s _ _ Q
  rcases t with (n | t) | x
  · have h : (fun z => (z.1, deriveMerge enc z.2)) <$> (deriveIdealImpl Dset (.inl (.inl n))).run s =
        (deriveRealImpl enc (.inl (.inl n))).run (deriveMerge enc s) := by
      simp [deriveIdealImpl, deriveRealImpl, unifFwdImpl, bind_pure_comp]
    rw [← h, prEvent_map]
    exact prEvent_mono _ _ _ fun z hz => hz.1
  · by_cases ht : ∃ x, enc x = t
    · obtain ⟨x, rfl⟩ := ht
      refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2 ?_)
        zero_le
      simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      exact ⟨enc x, by simp only [hD x, ↓reduceIte, List.mem_append, List.mem_singleton, or_true],
        x, rfl⟩
    · have h : (fun z => (z.1, deriveMerge enc z.2)) <$> (deriveIdealImpl Dset (.inl (.inr t))).run s =
          (deriveRealImpl enc (.inl (.inr t))).run (deriveMerge enc s) := by
        have hr : (deriveRealImpl enc (.inl (.inr t))).run (deriveMerge enc s) =
            id <$> (HashSpec.randomOracle t).run (deriveMerge enc s) := by
          simp only [id_map]
          rfl
        simp only [deriveIdealImpl, StateT.run_mk, Functor.map_map]
        rw [hr]
        refine map_randomOracle_run_eq t t s.cache (deriveMerge enc s)
          (deriveMerge_of_not ht s).symm _ _ (fun u _ => rfl) fun _ u => ?_
        exact congrArg (u, ·) (deriveMerge_cache ht s u _)
      rw [← h, prEvent_map]
      exact prEvent_mono _ _ _ fun z hz => hz.1
  · have h : (fun z => (z.1, deriveMerge enc z.2)) <$> (deriveIdealImpl Dset (.inr x)).run s =
        (deriveRealImpl enc (.inr x)).run (deriveMerge enc s) := by
      have hr : (deriveRealImpl enc (.inr x)).run (deriveMerge enc s) =
          id <$> (HashSpec.randomOracle (enc x)).run (deriveMerge enc s) := by
        simp only [id_map]
        rfl
      simp only [deriveIdealImpl, StateT.run_mk, Functor.map_map]
      rw [hr]
      refine map_randomOracle_run_eq x (enc x) s.table (deriveMerge enc s)
        (deriveMerge_enc hinj s x).symm _ _ (fun u _ => rfl) fun _ u => ?_
      exact congrArg (u, ·) (deriveMerge_table hinj s x u)
    rw [← h, prEvent_map]
    exact prEvent_mono _ _ _ fun z hz => hz.1

/-- With an initially empty cache at hidden inputs, a real event is bounded by the ideal event
on the merged cache or a logged hidden input. -/
theorem prEvent_deriveReal_le (hinj : Function.Injective enc) (hD : ∀ x, enc x ∈ Dset)
    (c₀ : HashSpec.QueryCache) (hc₀ : ∀ x, c₀ (enc x) = none) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (P : α × HashSpec.QueryCache → Prop) :
    Pr{let z ← (simulateQ (deriveRealImpl enc) oa).run c₀}[P z] ≤
      Pr{let z ← (simulateQ (deriveIdealImpl Dset) oa).run ⟨c₀, ∅, []⟩}[
        P (z.1, deriveMerge enc z.2) ∨ DeriveBad enc z.2] := by
  have h := (deriveIdeal_dominated hinj hD).prEvent_simulateQ_run_le_map_or_bad
    (deriveIdeal_preservesInv hD) deriveIdeal_preservesBad oa ⟨c₀, ∅, []⟩ (Or.inr hc₀) P
  rwa [deriveMerge_start c₀ hc₀] at h

end Dominated

section Count

variable {Dset : Set HashInput}

/-- Each counted query adds at most one entry, so the query budget bounds the increase in log
length. -/
private theorem deriveIdeal_log_length (p : (DeriveSpec X).Domain → Prop)
    (hp : ∀ t ∈ Dset, p (.inl (.inr t))) {α : Type} (oa : OracleComp (DeriveSpec X) α) :
    ∀ q : ℕ, IsQueryBoundP oa p q → ∀ (s : DeriveState X),
      ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s), z.2.log.length ≤ s.log.length + q := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro q _ s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Nat.le_add_right _ _
  | query_bind t cont ih =>
    intro q hq s z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨z1, hz1, hz⟩ := hz
    have hlen : z1.2.log.length ≤ s.log.length + (if p t then 1 else 0) := by
      rcases t with (n | t) | x
      · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz1
        obtain ⟨u, -, rfl⟩ := hz1
        exact Nat.le_add_right _ _
      · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz1
        obtain ⟨r, -, rfl⟩ := hz1
        by_cases ht : t ∈ Dset
        · simp only [ht, ↓reduceIte, List.length_append, List.length_singleton, hp t ht,
            le_refl]
        · simp only [ht, ↓reduceIte]
          exact Nat.le_add_right _ _
      · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz1
        obtain ⟨r, -, rfl⟩ := hz1
        exact Nat.le_add_right _ _
    by_cases hpt : p t
    · have hq1 : 0 < q := hq.1.resolve_left (not_not.2 hpt)
      have h := ih z1.1 (q - 1) (by simpa [hpt] using hq.2 z1.1) z1.2 z hz
      simp only [hpt, ↓reduceIte] at hlen
      omega
    · have h := ih z1.1 q (by simpa [hpt] using hq.2 z1.1) z1.2 z hz
      simp only [hpt, ↓reduceIte, add_zero] at hlen
      omega

end Count

section Bound

variable {S : Type} {Dset : Set HashInput}

/-- A secret from `ms` and the run of the real world with its hidden inputs. -/
def deriveRealPairs (ms : ProbComp S) (enc : S → X → HashInput) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (c₀ : HashSpec.QueryCache) :
    ProbComp (S × α × HashSpec.QueryCache) :=
  ms >>= fun s => (simulateQ (deriveRealImpl (enc s)) oa).run c₀ >>= fun z => pure (s, z)

/-- A secret from `ms` and the run of the ideal world, which does not read it. -/
private def deriveIdealPairs (ms : ProbComp S) (Dset : Set HashInput) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (c₀ : HashSpec.QueryCache) :
    ProbComp (S × α × DeriveState X) :=
  ms >>= fun s => (simulateQ (deriveIdealImpl Dset) oa).run ⟨c₀, ∅, []⟩ >>= fun z => pure (s, z)

/-- For a good secret, the ideal event on the merged cache or a logged hidden input bounds the
real event. -/
private theorem prEvent_deriveReal_bind_le_or (ms : ProbComp S) (enc : S → X → HashInput) (good : S → Prop)
    (hinj : ∀ s, good s → Function.Injective (enc s)) (hD : ∀ s, good s → ∀ x, enc s x ∈ Dset)
    (c₀ : HashSpec.QueryCache) (hc₀ : ∀ s, good s → ∀ x, c₀ (enc s x) = none) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (P : S → α × HashSpec.QueryCache → Prop) :
    Pr{let w ← deriveRealPairs ms enc oa c₀}[good w.1 ∧ P w.1 w.2] ≤
      Pr{let w ← deriveIdealPairs ms Dset oa c₀}[
        (good w.1 ∧ P w.1 (w.2.1, deriveMerge (enc w.1) w.2.2)) ∨
          (good w.1 ∧ DeriveBad (enc w.1) w.2.2)] := by
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun s => ?_
  rw [bind_pure_comp, bind_pure_comp, prEvent_map, prEvent_map]
  by_cases hs : good s
  · calc _ ≤ Pr{let z ← (simulateQ (deriveRealImpl (enc s)) oa).run c₀}[P s z] :=
          prEvent_mono _ _ _ fun z h => h.2
      _ ≤ _ := prEvent_deriveReal_le (hinj s hs) (hD s hs) c₀ (hc₀ s hs) oa (P s)
      _ ≤ _ := prEvent_mono _ _ _ fun z h => by
          rcases h with h | h
          · exact Or.inl ⟨hs, h⟩
          · exact Or.inr ⟨hs, h⟩
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h => hs h.1]
    exact zero_le

/-- The ideal world never reads the secret, so the query budget times the per-input hit
probability bounds the probability of logging a hidden input for a good secret. -/
private theorem prEvent_deriveIdeal_bad_le (ms : ProbComp S) (enc : S → X → HashInput) (good : S → Prop)
    (c₀ : HashSpec.QueryCache) (ε : ℝ≥0∞) (hε : ∀ t, Pr{let s ← ms}[good s ∧ ∃ x, enc s x = t] ≤ ε)
    (p : (DeriveSpec X).Domain → Prop) (hp : ∀ t ∈ Dset, p (.inl (.inr t))) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (q : ℕ) (hq : IsQueryBoundP oa p q) :
    Pr{let w ← deriveIdealPairs ms Dset oa c₀}[good w.1 ∧ DeriveBad (enc w.1) w.2.2] ≤ q * ε := by
  set I := (simulateQ (deriveIdealImpl (X := X) Dset) oa).run ⟨c₀, ∅, []⟩
  rw [deriveIdealPairs, (EvalDistEq.bind_bind_swap ms I fun s z => pure (s, z)).prEvent_eq _]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  rw [bind_pure_comp, prEvent_map]
  have hlen : z.2.log.length ≤ q := by
    simpa using deriveIdeal_log_length p hp oa q hq ⟨c₀, ∅, []⟩ z hz
  set T : Set HashInput := {t | t ∈ z.2.log}
  have hcard : T.encard ≤ q := by
    have h1 : T = (z.2.log.toFinset : Set HashInput) := by
      ext t
      simp [T]
    rw [h1, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (List.toFinset_card_le _).trans hlen
  calc Pr{let s ← ms}[good s ∧ DeriveBad (enc s) z.2]
      ≤ Pr{let s ← ms}[∃ t ∈ T, good s ∧ ∃ x, enc s x = t] :=
        prEvent_mono _ _ _ fun s ⟨hs, t, ht, x, hx⟩ => ⟨t, ht, hs, x, hx⟩
    _ ≤ ε * (T.encard : ℝ≥0∞) :=
        prEvent_exists_mem_le_encard_mul ms _ (fun t s => good s ∧ ∃ x, enc s x = t)
          fun t _ => hε t
    _ ≤ ε * q := by
        gcongr
        exact_mod_cast hcard
    _ = q * ε := mul_comm _ _

/-- If the ideal event implies a logged hidden input, multiplying the query budget by the
per-input hit probability bounds the real event for a good secret. -/
theorem prEvent_deriveReal_bind_le_of_bad (ms : ProbComp S) (enc : S → X → HashInput)
    (good : S → Prop) (hinj : ∀ s, good s → Function.Injective (enc s))
    (hD : ∀ s, good s → ∀ x, enc s x ∈ Dset) (c₀ : HashSpec.QueryCache)
    (hc₀ : ∀ s, good s → ∀ x, c₀ (enc s x) = none) (ε : ℝ≥0∞)
    (hε : ∀ t, Pr{let s ← ms}[good s ∧ ∃ x, enc s x = t] ≤ ε)
    (p : (DeriveSpec X).Domain → Prop) (hp : ∀ t ∈ Dset, p (.inl (.inr t))) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (q : ℕ) (hq : IsQueryBoundP oa p q)
    (P : S → α × HashSpec.QueryCache → Prop)
    (hbad : ∀ s, good s → ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run ⟨c₀, ∅, []⟩),
      P s (z.1, deriveMerge (enc s) z.2) → DeriveBad (enc s) z.2) :
    Pr{let w ← deriveRealPairs ms enc oa c₀}[good w.1 ∧ P w.1 w.2] ≤ q * ε := by
  refine (prEvent_deriveReal_bind_le_or ms enc good hinj hD c₀ hc₀ oa P).trans
    (le_trans ?_ (prEvent_deriveIdeal_bad_le ms enc good c₀ ε hε p hp oa q hq))
  refine prEvent_mono_of_support _ _ _ fun w hw h => ?_
  simp only [deriveIdealPairs, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hw
  obtain ⟨s, -, z, hz, rfl⟩ := hw
  rcases h with h | h
  · exact ⟨h.1, hbad s h.1 z hz h.2⟩
  · exact h

end Bound

end ThresholdLeanXmss.Mpc

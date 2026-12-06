module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Rerand

/-!
# Cached computations

A computation that reads only cached values stays so when the caches grow, and each part of it reads
only cached values.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- One oracle call with one result. The caches grow. If they stay, the call has the same result
with larger caches. -/
theorem worldImpl_run_pure {t : (unifSpec + StreamWorld hs C).Domain} {w : World hs C}
    {p : (unifSpec + StreamWorld hs C).Range t × World hs C}
    (h : (worldImpl t).run w = pure p) :
    w ≤ p.2 ∧ ∀ w' : World hs C, p.2 = w → w ≤ w' → (worldImpl t).run w' = pure (p.1, w') := by
  rcases t with n | x | x
  · have h' : (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>=
        (fun r => pure (r, w)) = pure p := by simpa [worldImpl] using h
    obtain ⟨r, hr, hp⟩ := (bind_eq_pure_iff _ _ _).1 h'
    obtain rfl : (r, w) = p := (pure_inj _ _).1 hp
    refine ⟨le_rfl, fun w' _ _ => ?_⟩
    show (StateT.lift (liftM (OracleSpec.query (spec := unifSpec) n)) :
      StateT (World hs C) ProbComp _).run w' = _
    rw [StateT.run_lift, hr, pure_bind]
  · have e : ∀ w₀ : World hs C, (worldImpl (C := C) (.inr (.inl x))).run w₀ =
        (fun r => (r.1, (r.2, w₀.2))) <$> (hs.randomOracle x).run w₀.1 := fun _ => rfl
    cases hc : w.1 x with
    | none =>
      rw [e, QueryImpl.withCaching_run_none _ hc, map_eq_bind_pure_comp,
        map_eq_bind_pure_comp] at h
      obtain ⟨r, hr, hp⟩ := (bind_eq_pure_iff _ _ _).1 h
      obtain ⟨u, _, hu⟩ := (bind_eq_pure_iff _ _ _).1 hr
      obtain rfl : (u, w.1.cacheQuery x u) = r := (pure_inj _ _).1 hu
      obtain rfl : (u, (w.1.cacheQuery x u, w.2)) = p := (pure_inj _ _).1 hp
      refine ⟨⟨QueryCache.le_cacheQuery _ hc, le_rfl⟩, fun w' hw _ => ?_⟩
      have same : w.1.cacheQuery x u = w.1 := congrArg Prod.fst hw
      rw [← same, QueryCache.cacheQuery_self] at hc
      cases hc
    | some v =>
      rw [e, QueryImpl.withCaching_run_some _ hc, map_pure] at h
      obtain rfl : (v, (w.1, w.2)) = p := (pure_inj _ _).1 h
      refine ⟨le_rfl, fun w' _ hw => ?_⟩
      have hc' : w'.1 x = some v := hw.1 hc
      rw [e, QueryImpl.withCaching_run_some _ hc', map_pure]
  · have e : ∀ w₀ : World hs C, (worldImpl (hs := hs) (.inr (.inr x))).run w₀ =
        (fun r => (r.1, (w₀.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run w₀.2 :=
      fun _ => rfl
    cases hc : w.2 x with
    | none =>
      rw [e, QueryImpl.withCaching_run_none _ hc, map_eq_bind_pure_comp,
        map_eq_bind_pure_comp] at h
      obtain ⟨r, hr, hp⟩ := (bind_eq_pure_iff _ _ _).1 h
      obtain ⟨u, _, hu⟩ := (bind_eq_pure_iff _ _ _).1 hr
      obtain rfl : (u, w.2.cacheQuery x u) = r := (pure_inj _ _).1 hu
      obtain rfl : (u, (w.1, w.2.cacheQuery x u)) = p := (pure_inj _ _).1 hp
      refine ⟨⟨le_rfl, QueryCache.le_cacheQuery _ hc⟩, fun w' hw _ => ?_⟩
      have same : w.2.cacheQuery x u = w.2 := congrArg Prod.snd hw
      rw [← same, QueryCache.cacheQuery_self] at hc
      cases hc
    | some v =>
      rw [e, QueryImpl.withCaching_run_some _ hc, map_pure] at h
      obtain rfl : (v, (w.1, w.2)) = p := (pure_inj _ _).1 h
      refine ⟨le_rfl, fun w' _ hw => ?_⟩
      have hc' : w'.2 x = some v := hw.2 hc
      rw [e, QueryImpl.withCaching_run_some _ hc', map_pure]

/-- If a query followed by a continuation is settled, the query has a unique result and the
continuation is settled in the resulting world. -/
theorem run_query_bind_pure {α : Type} {t : (unifSpec + StreamWorld hs C).Domain}
    {k : (unifSpec + StreamWorld hs C).Range t → OracleComp (unifSpec + StreamWorld hs C) α}
    {w : World hs C} {z : α × World hs C}
    (h : (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w = pure z) :
    ∃ p, (worldImpl t).run w = pure p ∧ (simulateQ worldImpl (k p.1)).run p.2 = pure z := by
  have h' : (worldImpl t).run w >>= (fun p => (simulateQ worldImpl (k p.1)).run p.2) =
      pure z := by
    rw [← h]
    simp
  exact (bind_eq_pure_iff _ _ _).1 h'

/-- A computation with one result does not remove a cached value. -/
theorem run_pure_le {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α) :
    ∀ (w : World hs C) (z : α × World hs C), (simulateQ worldImpl oa).run w = pure z → w ≤ z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro w z h
    rw [simulateQ_pure, StateT.run_pure] at h
    obtain rfl : (b, w) = z := (pure_inj _ _).1 h
    exact le_rfl
  | query_bind t k ih =>
    intro w z h
    obtain ⟨p, hp, hk⟩ := run_query_bind_pure h
    exact (worldImpl_run_pure hp).1.trans (ih p.1 p.2 z hk)

/-- A computation that reads only cached values reads only cached values of larger caches. -/
theorem Settled.mono {α : Type} {oa : OracleComp (unifSpec + StreamWorld hs C) α} :
    ∀ {w w' : World hs C} {a : α}, Settled w oa a → w ≤ w' → Settled w' oa a := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro w w' a h _
    obtain rfl : b = a := by
      unfold Settled at h
      rw [simulateQ_pure, StateT.run_pure] at h
      exact congrArg Prod.fst ((pure_inj _ _).1 h)
    exact Settled.of_pure w' b
  | query_bind t k ih =>
    intro w w' a h hw
    obtain ⟨p, hp, hk⟩ := run_query_bind_pure h
    have back : p.2 = w := le_antisymm (run_pure_le _ _ _ hk) (worldImpl_run_pure hp).1
    have step := (worldImpl_run_pure hp).2 w' back hw
    have here : Settled w (k p.1) a := by
      have hk' := hk
      rw [back] at hk'
      exact hk'
    have rest : Settled w' (k p.1) a := ih p.1 here hw
    show (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w' = pure (a, w')
    have split : (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w' =
        (worldImpl t).run w' >>= fun p => (simulateQ worldImpl (k p.1)).run p.2 := by
      simp
    rw [split, step, pure_bind]
    exact rest

/-- Each part of a computation that reads only cached values reads only cached values. -/
theorem Settled.bind_inv {α β : Type} {w : World hs C}
    {x : OracleComp (unifSpec + StreamWorld hs C) α}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) β} {b : β} (h : Settled w (x >>= f) b) :
    ∃ a, Settled w x a ∧ Settled w (f a) b := by
  unfold Settled at h
  rw [simulateQ_bind, StateT.run_bind] at h
  obtain ⟨p, hp, hf⟩ := (bind_eq_pure_iff _ _ _).1 h
  have back : p.2 = w := le_antisymm (run_pure_le _ _ _ hf) (run_pure_le _ _ _ hp)
  refine ⟨p.1, ?_, ?_⟩
  · show (simulateQ worldImpl x).run w = pure (p.1, w)
    rw [hp, ← back]
  · show (simulateQ worldImpl (f p.1)).run w = pure (b, w)
    have hf' := hf
    rw [back] at hf'
    exact hf'

/-! ## The caches grow on each path -/

/-- One oracle call does not remove a cached value, on each path. -/
theorem worldImpl_support_le {t : (unifSpec + StreamWorld hs C).Domain} {w : World hs C}
    {p : (unifSpec + StreamWorld hs C).Range t × World hs C}
    (h : p ∈ support ((worldImpl t).run w)) : w ≤ p.2 := by
  rcases t with n | x | x
  · have e : (worldImpl (hs := hs) (C := C) (.inl n)).run w =
        (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun r => pure (r, w) :=
      rfl
    rw [e] at h
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h
    obtain ⟨r, _, rfl⟩ := h
    exact le_rfl
  · have e : (worldImpl (C := C) (.inr (.inl x))).run w =
        (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := rfl
    rw [e] at h
    cases hc : w.1 x with
    | none =>
      rw [QueryImpl.withCaching_run_none _ hc] at h
      simp only [support_map, Set.mem_image] at h
      obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
      exact ⟨QueryCache.le_cacheQuery _ hc, le_rfl⟩
    | some v =>
      rw [QueryImpl.withCaching_run_some _ hc] at h
      simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
      subst h
      exact le_rfl
  · have e : (worldImpl (hs := hs) (.inr (.inr x))).run w =
        (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run w.2 := rfl
    rw [e] at h
    cases hc : w.2 x with
    | none =>
      rw [QueryImpl.withCaching_run_none _ hc] at h
      simp only [support_map, Set.mem_image] at h
      obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
      exact ⟨le_rfl, QueryCache.le_cacheQuery _ hc⟩
    | some v =>
      rw [QueryImpl.withCaching_run_some _ hc] at h
      simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
      subst h
      exact le_rfl

/-- A computation does not remove a cached value, on each path. -/
theorem run_support_le {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α) :
    ∀ (w : World hs C) (z : α × World hs C),
      z ∈ support ((simulateQ worldImpl oa).run w) → w ≤ z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro w z h
    rw [simulateQ_pure, StateT.run_pure] at h
    simp only [support_pure, Set.mem_singleton_iff] at h
    subst h
    exact le_rfl
  | query_bind t k ih =>
    intro w z h
    have split : (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w =
        (worldImpl t).run w >>= fun p => (simulateQ worldImpl (k p.1)).run p.2 := by
      simp
    rw [split] at h
    simp only [support_bind, Set.mem_iUnion] at h
    obtain ⟨p, hp, hz⟩ := h
    exact (worldImpl_support_le hp).trans (ih p.1 p.2 z hz)

end ThresholdLeanXmss.Mpc

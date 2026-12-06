module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ProgramRules

/-!
# A read with no use

A computation that reads the lazy oracles of the proof world and drops its result does not change
the law of the computation after it.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- The law of a computation in the proof world from the world `w`. -/
def law {β : Type} (ob : OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C) :
    ProbComp β :=
  (simulateQ worldImpl ob).run' w

/-- The law of a pure computation concentrates on its result in every world. -/
theorem law_pure {β : Type} (b : β) (w : World hs C) : law (pure b) w = pure b := by
  simp [law]

/-- The law after a query uses its answer and the resulting world for the continuation. -/
theorem law_query_bind {β : Type} (t : (unifSpec + StreamWorld hs C).Domain)
    (k : (unifSpec + StreamWorld hs C).Range t → OracleComp (unifSpec + StreamWorld hs C) β)
    (w : World hs C) :
    law (liftM (OracleSpec.query t) >>= k) w =
      (worldImpl t).run w >>= fun p => law (k p.1) p.2 := by
  have h : (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w =
      (worldImpl t).run w >>= fun p => (simulateQ worldImpl (k p.1)).run p.2 := by simp
  simp only [law, StateT.run'_eq, h, map_bind]

/-! ## One read of each kind -/

private theorem prEvent_coin {β : Type} (n : ℕ) (w : World hs C)
    (G : unifSpec.Range n × World hs C → ProbComp β) (q : β → Prop) :
    Pr{let z ← (worldImpl (hs := hs) (C := C) (.inl n)).run w >>= G}[q z] =
      ∑' c, Pr{let z ← (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _)}[z = c] *
        Pr{let z ← G (c, w)}[q z] := by
  have e : (worldImpl (hs := hs) (C := C) (.inl n)).run w =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun r => pure (r, w) :=
    rfl
  rw [e, bind_assoc]
  simp only [pure_bind]
  rw [prEvent_bind_eq_tsum]

/-- A cached hash query returns its cached value and preserves the world. -/
theorem hash_run_cached {x : ι} {w : World hs C} {v : hs.Range x} (h : w.1 x = some v) :
    (worldImpl (C := C) (.inr (.inl x))).run w = pure (v, w) := by
  have e : (worldImpl (C := C) (.inr (.inl x))).run w =
      (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := rfl
  rw [e, QueryImpl.withCaching_run_some _ h, map_pure]

/-- A fresh hash query samples an answer and stores it in the hash cache. -/
theorem hash_run_fresh {x : ι} {w : World hs C} (h : w.1 x = none) :
    (worldImpl (C := C) (.inr (.inl x))).run w =
      (uniformSampleImpl (spec := hs) x : ProbComp _) >>= fun u =>
        pure (u, (w.1.cacheQuery x u, w.2)) := by
  have e : (worldImpl (C := C) (.inr (.inl x))).run w =
      (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := rfl
  rw [e, QueryImpl.withCaching_run_none _ h, Functor.map_map, map_eq_bind_pure_comp]
  rfl

private theorem prEvent_hash_fresh {β : Type} {x : ι} {w : World hs C} (h : w.1 x = none)
    (G : hs.Range x × World hs C → ProbComp β) (q : β → Prop) :
    Pr{let z ← (worldImpl (C := C) (.inr (.inl x))).run w >>= G}[q z] =
      ∑' u, Pr{let z ← (uniformSampleImpl (spec := hs) x : ProbComp _)}[z = u] *
        Pr{let z ← G (u, (w.1.cacheQuery x u, w.2))}[q z] := by
  rw [hash_run_fresh h, bind_assoc]
  simp only [pure_bind]
  rw [prEvent_bind_eq_tsum]

/-- A cached stream query returns its cached bit and preserves the world. -/
theorem stream_run_cached {y : StreamInput C} {w : World hs C} {v : Bit} (h : w.2 y = some v) :
    (worldImpl (hs := hs) (.inr (.inr y))).run w = pure (v, w) := by
  have e : (worldImpl (hs := hs) (.inr (.inr y))).run w =
      (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle y).run w.2 := rfl
  rw [e, QueryImpl.withCaching_run_some _ h, map_pure]

/-- A fresh stream query samples a bit and stores it in the stream cache. -/
theorem stream_run_fresh {y : StreamInput C} {w : World hs C} (h : w.2 y = none) :
    (worldImpl (hs := hs) (.inr (.inr y))).run w =
      (uniformSampleImpl (spec := StreamInput C →ₒ Bit) y : ProbComp _) >>= fun v =>
        pure (v, (w.1, w.2.cacheQuery y v)) := by
  have e : (worldImpl (hs := hs) (.inr (.inr y))).run w =
      (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle y).run w.2 := rfl
  rw [e, QueryImpl.withCaching_run_none _ h, Functor.map_map, map_eq_bind_pure_comp]
  rfl

private theorem prEvent_stream_fresh {β : Type} {y : StreamInput C} {w : World hs C} (h : w.2 y = none)
    (G : Bit × World hs C → ProbComp β) (q : β → Prop) :
    Pr{let z ← (worldImpl (hs := hs) (.inr (.inr y))).run w >>= G}[q z] =
      ∑' v, Pr{let z ← (uniformSampleImpl (spec := StreamInput C →ₒ Bit) y : ProbComp _)}[z = v] *
        Pr{let z ← G (v, (w.1, w.2.cacheQuery y v))}[q z] := by
  rw [stream_run_fresh h, bind_assoc]
  simp only [pure_bind]
  rw [prEvent_bind_eq_tsum]

/-- Two sums with weights swap. -/
private theorem tsum_mul_tsum_comm {α γ : Type} (f : α → ℝ≥0∞) (g : γ → ℝ≥0∞) (h : α → γ → ℝ≥0∞) :
    ∑' a, f a * ∑' c, g c * h a c = ∑' c, g c * ∑' a, f a * h a c := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun c => tsum_congr fun a => mul_left_comm _ _ _

/-! ## A fresh hash cell -/

/-- A fresh hash cell drawn before a computation does not change its law. -/
private theorem tsum_law_fresh {β : Type} (x : ι) (q : β → Prop) :
    ∀ (ob : OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C), w.1 x = none →
      ∑' u, Pr{let z ← (uniformSampleImpl (spec := hs) x : ProbComp _)}[z = u] *
          Pr{let z ← law ob (w.1.cacheQuery x u, w.2)}[q z] =
        Pr{let z ← law ob w}[q z] := by
  intro ob
  induction ob using OracleComp.inductionOn with
  | pure b =>
    intro w _
    simp only [law_pure]
    rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  | query_bind t k ih =>
    intro w hx
    simp only [law_query_bind]
    rcases t with n | y | y
    · simp only [prEvent_coin]
      rw [tsum_mul_tsum_comm]
      exact tsum_congr fun c => by rw [ih c w hx]
    · by_cases hyx : y = x
      · subst hyx
        rw [prEvent_hash_fresh hx]
        refine tsum_congr fun u => ?_
        rw [hash_run_cached (w := (w.1.cacheQuery y u, w.2)) (QueryCache.cacheQuery_self _ _ _),
          pure_bind]
      · cases hy : w.1 y with
        | some v =>
          simp only [hash_run_cached hy, pure_bind]
          rw [← ih v w hx]
          refine tsum_congr fun u => ?_
          rw [hash_run_cached (w := (w.1.cacheQuery x u, w.2)) (by
            simp only; rw [QueryCache.cacheQuery_of_ne _ _ hyx, hy]), pure_bind]
        | none =>
          rw [prEvent_hash_fresh hy]
          have hfresh : ∀ u, (w.1.cacheQuery x u, w.2).1 y = none := fun u => by
            simp only; rw [QueryCache.cacheQuery_of_ne _ _ hyx, hy]
          simp only [prEvent_hash_fresh (hfresh _)]
          rw [tsum_mul_tsum_comm]
          refine tsum_congr fun v => ?_
          congr 1
          rw [← ih v (w.1.cacheQuery y v, w.2) (by
            simp only; rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hyx), hx])]
          refine tsum_congr fun u => ?_
          simp only
          rw [QueryCache.cacheQuery_comm _ hyx]
    · cases hy : w.2 y with
      | some v =>
        simp only [stream_run_cached hy, pure_bind]
        rw [← ih v w hx]
        refine tsum_congr fun u => ?_
        rw [stream_run_cached (w := (w.1.cacheQuery x u, w.2)) hy, pure_bind]
      | none =>
        rw [prEvent_stream_fresh hy]
        simp only [prEvent_stream_fresh (w := (w.1.cacheQuery x _, w.2)) hy]
        rw [tsum_mul_tsum_comm]
        refine tsum_congr fun v => ?_
        congr 1
        exact ih v (w.1, w.2.cacheQuery y v) hx

/-! ## A fresh stream cell -/

/-- A fresh stream cell drawn before a computation does not change its law. -/
private theorem tsum_law_fresh_stream {β : Type} (y : StreamInput C) (q : β → Prop) :
    ∀ (ob : OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C), w.2 y = none →
      ∑' v, Pr{let z ← (uniformSampleImpl (spec := StreamInput C →ₒ Bit) y : ProbComp _)}[z = v] *
          Pr{let z ← law ob (w.1, w.2.cacheQuery y v)}[q z] =
        Pr{let z ← law ob w}[q z] := by
  intro ob
  induction ob using OracleComp.inductionOn with
  | pure b =>
    intro w _
    simp only [law_pure]
    rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  | query_bind t k ih =>
    intro w hy
    simp only [law_query_bind]
    rcases t with n | x | x
    · simp only [prEvent_coin]
      rw [tsum_mul_tsum_comm]
      exact tsum_congr fun c => by rw [ih c w hy]
    · cases hx : w.1 x with
      | some u =>
        simp only [hash_run_cached hx, pure_bind]
        rw [← ih u w hy]
        refine tsum_congr fun v => ?_
        rw [hash_run_cached (w := (w.1, w.2.cacheQuery y v)) hx, pure_bind]
      | none =>
        rw [prEvent_hash_fresh hx]
        simp only [prEvent_hash_fresh (w := (w.1, w.2.cacheQuery y _)) hx]
        rw [tsum_mul_tsum_comm]
        refine tsum_congr fun u => ?_
        congr 1
        exact ih u (w.1.cacheQuery x u, w.2) hy
    · by_cases hxy : x = y
      · subst hxy
        rw [prEvent_stream_fresh hy]
        refine tsum_congr fun v => ?_
        rw [stream_run_cached (w := (w.1, w.2.cacheQuery x v)) (QueryCache.cacheQuery_self _ _ _),
          pure_bind]
      · cases hx : w.2 x with
        | some v =>
          simp only [stream_run_cached hx, pure_bind]
          rw [← ih v w hy]
          refine tsum_congr fun u => ?_
          rw [stream_run_cached (w := (w.1, w.2.cacheQuery y u)) (by
            simp only; rw [QueryCache.cacheQuery_of_ne _ _ hxy, hx]), pure_bind]
        | none =>
          rw [prEvent_stream_fresh hx]
          have hfresh : ∀ u, (w.1, w.2.cacheQuery y u).2 x = none := fun u => by
            simp only; rw [QueryCache.cacheQuery_of_ne _ _ hxy, hx]
          simp only [prEvent_stream_fresh (hfresh _)]
          rw [tsum_mul_tsum_comm]
          refine tsum_congr fun v => ?_
          congr 1
          rw [← ih v (w.1, w.2.cacheQuery x v) (by
            simp only; rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxy), hy])]
          refine tsum_congr fun u => ?_
          simp only
          rw [QueryCache.cacheQuery_comm _ hxy]

/-- A computation whose result is dropped does not change the law of the computation after it. -/
theorem prEvent_law_drop_all {α β : Type} (q : β → Prop) :
    ∀ (oa : OracleComp (unifSpec + StreamWorld hs C) α)
      (ob : OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C),
        Pr{let z ← law (oa >>= fun _ => ob) w}[q z] = Pr{let z ← law ob w}[q z] := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro ob w; rw [pure_bind]
  | query_bind t k ih =>
    intro ob w
    rw [bind_assoc, law_query_bind]
    rcases t with n | x | x
    · rw [prEvent_coin]
      simp only [ih _ ob w]
      rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    · cases hx : w.1 x with
      | some v =>
        rw [hash_run_cached hx, pure_bind]
        exact ih v ob w
      | none =>
        rw [prEvent_hash_fresh hx, ← tsum_law_fresh x q ob w hx]
        exact tsum_congr fun u => by rw [ih u ob _]
    · cases hx : w.2 x with
      | some v =>
        rw [stream_run_cached hx, pure_bind]
        exact ih v ob w
      | none =>
        rw [prEvent_stream_fresh hx, ← tsum_law_fresh_stream x q ob w hx]
        exact tsum_congr fun u => by rw [ih u ob _]

end ThresholdLeanXmss.Mpc

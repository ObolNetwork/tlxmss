module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.SeedSwap

/-!
# Presampling and removing hash cells

Presampling empty cells preserves the result and stream cache. Removing cells can change
acceptance only if the computation reads the affected region.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable Set.monad

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

section World

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-! ## One cell of the hash cache sampled first -/

/-- The step of `worldImpl_presample_cell` at a call that keeps the hash cache. -/
private theorem presample_cell_keeps {α : Type} (x : ι) (t : (unifSpec + StreamWorld hs C).Domain)
    (k : (unifSpec + StreamWorld hs C).Range t → OracleComp (unifSpec + StreamWorld hs C) α)
    (m : (StreamInput C →ₒ Bit).QueryCache →
      ProbComp ((unifSpec + StreamWorld hs C).Range t × (StreamInput C →ₒ Bit).QueryCache))
    (hm : ∀ s c, (worldImpl t).run (s, c) = (fun r => (r.1, (s, r.2))) <$> m c)
    (ih : ∀ u (s : hs.QueryCache) (c : (StreamInput C →ₒ Bit).QueryCache), s x = none →
      (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl (k u)).run (s, c) =ᵈ
        (($ᵗ hs.Range x) >>= fun v => (fun r => (r.1, r.2.2)) <$>
          (simulateQ worldImpl (k u)).run (s.cacheQuery x v, c)))
    (s : hs.QueryCache) (c : (StreamInput C →ₒ Bit).QueryCache) (hx : s x = none) :
    (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl
        ((liftM ((unifSpec + StreamWorld hs C).query t) :
          OracleComp (unifSpec + StreamWorld hs C) _) >>= k)).run (s, c) =ᵈ
      (($ᵗ hs.Range x) >>= fun v => (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl
        ((liftM ((unifSpec + StreamWorld hs C).query t) :
          OracleComp (unifSpec + StreamWorld hs C) _) >>= k)).run (s.cacheQuery x v, c)) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
    id_map, StateT.run_bind, hm, bind_map_left, map_bind]
  exact (EvalDistEq.bind_right _ fun (r : (unifSpec + StreamWorld hs C).Range t ×
      (StreamInput C →ₒ Bit).QueryCache) => ih r.1 s r.2 hx).trans
    (OracleComp.EvalDistEq.bind_bind_swap _ _ _)

/-- Presampling a uniform answer for an empty hash cell preserves the joint law of the result
and the stream cache. -/
theorem worldImpl_presample_cell {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (x : ι) :
    ∀ (s : hs.QueryCache) (c : (StreamInput C →ₒ Bit).QueryCache), s x = none →
      (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run (s, c) =ᵈ
        (($ᵗ hs.Range x) >>= fun v => (fun r => (r.1, r.2.2)) <$>
          (simulateQ worldImpl oa).run (s.cacheQuery x v, c)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s c _
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    intro s c hx
    rcases t with n | y | y
    · exact presample_cell_keeps x _ k (fun c => (fun a => (a, c)) <$> query (spec := unifSpec) n)
        (fun s c => by simp [worldImpl]) ih s c hx
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map, StateT.run_bind, worldImpl, StateT.run_mk, bind_map_left, map_bind]
      by_cases hy : y = x
      · subst hy
        rw [QueryImpl.withCaching_run_none _ hx]
        simp only [bind_map_left]
        refine EvalDistEq.bind_right _ fun v => ?_
        rw [QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self s y v), pure_bind]
      · rcases hc : s y with _ | v
        · have hr : ∀ u : hs.Range x, (hs.randomOracle y).run (s.cacheQuery x u) =
              (fun v => (v, (s.cacheQuery x u).cacheQuery y v)) <$> uniformSampleImpl y :=
            fun u => QueryImpl.withCaching_run_none _
              ((QueryCache.cacheQuery_of_ne s _ hy).trans hc)
          rw [QueryImpl.withCaching_run_none _ hc]
          simp only [hr, bind_map_left]
          refine (EvalDistEq.bind_right _ fun v => ih v _ c
            ((QueryCache.cacheQuery_of_ne s _ (Ne.symm hy)).trans hx)).trans ?_
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
          simp only [QueryCache.cacheQuery_comm s hy]
          exact .rfl
        · have hr : ∀ u : hs.Range x, (hs.randomOracle y).run (s.cacheQuery x u) =
              pure (v, s.cacheQuery x u) :=
            fun u => QueryImpl.withCaching_run_some _
              ((QueryCache.cacheQuery_of_ne s _ hy).trans hc)
          rw [QueryImpl.withCaching_run_some _ hc]
          simp only [hr, pure_bind]
          exact ih v s c hx
    · exact presample_cell_keeps x _ k (fun c => ((StreamInput C →ₒ Bit).randomOracle y).run c)
        (fun s c => by simp [worldImpl]) ih s c hx

/-- The cache `s` with a uniform answer at each cell of the list `xs`. -/
def presampleCells : List ι → hs.QueryCache → ProbComp hs.QueryCache
  | [], s => pure s
  | x :: xs, s => ($ᵗ hs.Range x) >>= fun v => presampleCells xs (s.cacheQuery x v)

/-- Presampling distinct empty hash cells preserves the joint law of the result and the stream
cache. -/
theorem worldImpl_presample_cells {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α) :
    ∀ (xs : List ι), xs.Nodup → ∀ (s : hs.QueryCache) (c : (StreamInput C →ₒ Bit).QueryCache),
      (∀ x ∈ xs, s x = none) →
      (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run (s, c) =ᵈ
        (presampleCells xs s >>= fun s' => (fun r => (r.1, r.2.2)) <$>
          (simulateQ worldImpl oa).run (s', c))
  | [], _, s, c, _ => by
    simp only [presampleCells, pure_bind]
    exact .rfl
  | x :: xs, hnodup, s, c, hempty => by
    have hx : x ∉ xs := (List.nodup_cons.1 hnodup).1
    refine (worldImpl_presample_cell oa x s c (hempty x List.mem_cons_self)).trans ?_
    simp only [presampleCells, bind_assoc]
    refine EvalDistEq.bind_right _ fun v => worldImpl_presample_cells oa xs
      (List.nodup_cons.1 hnodup).2 _ c fun y hy => ?_
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    exact (QueryCache.cacheQuery_of_ne s v hne).trans (hempty y (List.mem_cons_of_mem x hy))

/-- The cache `s0` at the cells of `B` and the cache `s` at the other cells. -/
private def overlayCells (B : ι → Prop) (s0 s : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun y => if B y then s0 y else s y

omit [∀ t, SampleableType (hs.Range t)] in
private theorem overlayCells_cacheQuery (B : ι → Prop) (s0 s : hs.QueryCache) {x : ι}
    (hx : ¬ B x) (v : hs.Range x) :
    overlayCells B s0 (s.cacheQuery x v) = (overlayCells B s0 s).cacheQuery x v := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp [overlayCells, hx]
  · by_cases hB : B y <;> simp [overlayCells, hy, hB]

/-- A filled cell of `B` stays filled in each step of `worldImpl`. -/
private theorem worldImpl_preserves_hit (B : ι → Prop) :
    QueryImpl.PreservesInv (worldImpl (hs := hs) (C := C)) fun w => ∃ y, B y ∧ w.1 y ≠ none := by
  intro t w ⟨y, hy, hw⟩ p hp
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hw
  exact ⟨y, hy, by rw [(worldImpl_support_le hp).1 hu]; exact Option.some_ne_none u⟩

/-- Each step of `worldImpl` from a world with no answer at `B` is a step from the world with the
answers of `s0` at `B`, until the step fills a cell of `B`. -/
private theorem worldImpl_dominated (B : ι → Prop) (s0 : hs.QueryCache) :
    QueryImpl.DominatedUntilBad (worldImpl (hs := hs) (C := C)) worldImpl
      (fun w => (overlayCells B s0 w.1, w.2)) (fun _ => True)
      (fun w => ∃ y, B y ∧ w.1 y ≠ none) := by
  intro t w _ hw Q
  simp only [not_exists, not_and, not_not] at hw
  rcases t with n | x | x
  · have e : ∀ w' : World hs C, (worldImpl (hs := hs) (C := C) (.inl n)).run w' =
        (fun r => (r, w')) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) :=
      fun w' => by simp [worldImpl]
    rw [e, e, prEvent_map, prEvent_map]
    exact prEvent_mono _ _ _ fun r h => h.1
  · simp only [worldImpl, StateT.run_mk]
    by_cases hB : B x
    · rw [QueryImpl.withCaching_run_none _ (hw x hB), Functor.map_map, prEvent_map]
      refine (prEvent_mono _ _ (fun _ => False) fun u h => h.2 ⟨x, hB, by simp⟩).trans ?_
      simp
    · have hover : overlayCells B s0 w.1 x = w.1 x := by simp [overlayCells, hB]
      rcases hc : w.1 x with _ | v
      · rw [QueryImpl.withCaching_run_none _ hc,
          QueryImpl.withCaching_run_none _ (hover.trans hc), Functor.map_map, Functor.map_map,
          prEvent_map, prEvent_map]
        refine prEvent_mono _ _ _ fun u h => ?_
        simpa only [overlayCells_cacheQuery B s0 w.1 hB u] using h.1
      · have e1 : (fun r => (r.1, (r.2, w.2))) <$> (pure (v, w.1) : ProbComp _) =
            (fun r => (r, (w.1, w.2))) <$> (pure v : ProbComp (hs.Range x)) := by simp
        have e2 : (fun r => (r.1, (r.2, w.2))) <$> (pure (v, overlayCells B s0 w.1) : ProbComp _) =
            (fun r => (r, (overlayCells B s0 w.1, w.2))) <$> (pure v : ProbComp (hs.Range x)) := by
          simp
        rw [QueryImpl.withCaching_run_some _ hc, QueryImpl.withCaching_run_some _ (hover.trans hc),
          e1, e2, prEvent_map, prEvent_map]
        exact prEvent_mono _ _ _ fun r h => h.1
  · simp only [worldImpl, StateT.run_mk]
    rw [prEvent_map, prEvent_map]
    exact prEvent_mono _ _ _ fun r h => h.1

/-- Deleting a region of the hash cache can change the event only if a query fills a cell in
that region. -/
private theorem worldImpl_le_forget_or_hit {α : Type} (B : ι → Prop) (s0 : hs.QueryCache)
    (c : (StreamInput C →ₒ Bit).QueryCache) (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (P : α → Prop) :
    Pr{let z ← (simulateQ worldImpl oa).run (s0, c)}[P z.1] ≤
      Pr{let z ← (simulateQ worldImpl oa).run (regionCache (fun y => ¬ B y) s0, c)}[
        P z.1 ∨ ∃ y, B y ∧ z.2.1 y ≠ none] := by
  have e : overlayCells B s0 (regionCache (fun y => ¬ B y) s0) = s0 := by
    ext y
    by_cases h : B y <;> simp [overlayCells, regionCache, h]
  have h := (worldImpl_dominated (C := C) B s0).prEvent_simulateQ_run_le_map_or_bad
    (QueryImpl.PreservesInv.trivial _) (worldImpl_preserves_hit B) oa
    (regionCache (fun y => ¬ B y) s0, c) trivial (fun z => P z.1)
  simp only [e] at h
  exact h

/-- The chance of filling a deleted cell bounds the absolute change in acceptance after clearing
the region. -/
theorem worldImpl_abs_sub_le_hit (B : ι → Prop) (s0 : hs.QueryCache)
    (c : (StreamInput C →ₒ Bit).QueryCache) (oa : OracleComp (unifSpec + StreamWorld hs C) Bool) :
    |(Pr{let z ← (simulateQ worldImpl oa).run (s0, c)}[z.1 = true]).toReal -
      (Pr{let z ← (simulateQ worldImpl oa).run (regionCache (fun y => ¬ B y) s0, c)}[
        z.1 = true]).toReal| ≤
      (Pr{let z ← (simulateQ worldImpl oa).run (regionCache (fun y => ¬ B y) s0, c)}[
        ∃ y, B y ∧ z.2.1 y ≠ none]).toReal := by
  set m0 := (simulateQ worldImpl oa).run (s0, c)
  set m1 := (simulateQ worldImpl oa).run (regionCache (fun y => ¬ B y) s0, c)
  have up : ∀ P : Bool → Prop, Pr{let z ← m0}[P z.1] ≤
      Pr{let z ← m1}[P z.1] + Pr{let z ← m1}[∃ y, B y ∧ z.2.1 y ≠ none] :=
    fun P => (worldImpl_le_forget_or_hit B s0 c oa P).trans (prEvent_or_le _ _ _)
  have real : ∀ P : Bool → Prop, (Pr{let z ← m0}[P z.1]).toReal ≤
      (Pr{let z ← m1}[P z.1]).toReal + (Pr{let z ← m1}[∃ y, B y ∧ z.2.1 y ≠ none]).toReal := by
    intro P
    rw [← ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩) (up P)
  have compl : ∀ m : ProbComp (Bool × World hs C),
      (Pr{let z ← m}[¬ z.1 = true]).toReal = 1 - (Pr{let z ← m}[z.1 = true]).toReal := by
    intro m
    rw [prEvent_not_eq_one_sub, ENNReal.toReal_sub_of_le (prEvent_le_one _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have ht := real (· = true)
  have hf := real fun b => ¬ b = true
  rw [compl m0, compl m1] at hf
  rw [abs_le]
  constructor <;> linarith

/-! ## Derivation cells of seed generation -/

variable (C) in
/-- The derivation cells encode the public parameter, each term seed and each pair key. -/
def seedHideCells : ℕ := 1 + termCount C + C.n.choose 2

end World

end ThresholdLeanXmss.Mpc

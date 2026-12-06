module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Matching.Matching
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling

/-!
# Cache extension and replay in the ideal world

A run that reads only cached answers can replay from a larger cache.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

attribute [local instance] Classical.propDecidable

open OracleSpec
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- Two states of the ideal world that differ only at the cell `x` of the table. -/
def AgreeOff (x : X) (s₁ s₂ : DeriveState X) : Prop :=
  s₁.cache = s₂.cache ∧ s₁.log = s₂.log ∧ ∀ y, y ≠ x → s₁.table y = s₂.table y

/-- The state `s` with the cell `x` of the table set to `o`. -/
def setCell (x : X) (o : Option HashOutput) (s : DeriveState X) : DeriveState X :=
  { s with table := QueryCache.ofFn fun y => if y = x then o else s.table y }

/-- Replacing one table cell preserves agreement at all other cells. -/
theorem agreeOff_setCell (x : X) (o : Option HashOutput) (s : DeriveState X) :
    AgreeOff x s (setCell x o s) :=
  ⟨rfl, rfl, fun y hy => by simp [setCell, hy]⟩

private theorem setCell_of_agreeOff {x : X} {s₁ s₂ : DeriveState X} (h : AgreeOff x s₁ s₂) :
    setCell x (s₂.table x) s₁ = s₂ := by
  obtain ⟨c₁, t₁, l₁⟩ := s₁
  obtain ⟨c₂, t₂, l₂⟩ := s₂
  obtain ⟨hc, hl, ht⟩ := h
  simp only at hc hl ht
  subst hc hl
  simp only [setCell, DeriveState.mk.injEq, true_and, and_true]
  refine QueryCache.ext fun y => ?_
  by_cases hy : y = x
  · subst hy
    simp
  · simp [hy, ht y hy]

/-- One step of the ideal world at another call than the cell `x`, from a state that differs only
at `x`, is the step from the first state with the cell `x` moved over. -/
private theorem deriveIdeal_step_agreeOff {x : X} {s₁ s₂ : DeriveState X} (h : AgreeOff x s₁ s₂)
    (t : (DeriveSpec X).Domain) (ht : t ≠ .inr x) :
    (deriveIdealImpl Dset t).run s₂ =
      (fun z => (z.1, setCell x (s₂.table x) z.2)) <$> (deriveIdealImpl Dset t).run s₁ := by
  have e := setCell_of_agreeOff h
  rcases t with (n | b) | y
  · simp only [deriveIdealImpl, StateT.run_mk, Functor.map_map, e]
  · obtain ⟨hc, hl, -⟩ := h
    simp only [deriveIdealImpl, StateT.run_mk, Functor.map_map]
    rw [hc, hl]
    congr 1
    funext r
    rw [← e]
    simp [setCell, hl]
  · have hy : y ≠ x := fun e => ht (by rw [e])
    simp only [deriveIdealImpl, StateT.run_mk, Functor.map_map]
    refine (map_randomOracle_run_eq y y s₁.table s₂.table (h.2.2 y hy) _ _ (fun u _ => ?_)
      (fun _ u => ?_)).symm
    · change (u, setCell x (s₂.table x) s₁) = (u, s₂)
      rw [e]
    · simp only [setCell, Prod.mk.injEq, true_and]
      rw [← e]
      simp only [setCell, DeriveState.mk.injEq, true_and, and_true]
      refine QueryCache.ext fun z => ?_
      by_cases hz : z = x
      · subst hz
        simp [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hy)]
      · by_cases hzy : z = y
        · subst hzy
          simp [hz]
        · simp [hz, QueryCache.cacheQuery_of_ne _ _ hzy]

/-- **The frame of an unread cell.** A computation that never calls the cell `x` gives one law of
its output, its byte cache and its log from two states that differ only at `x`. -/
theorem deriveIdeal_run_frame (x : X) {α : Type} (oa : OracleComp (DeriveSpec X) α)
    (h : IsQueryBoundP oa (fun t => t = .inr x) 0) (s₁ s₂ : DeriveState X) (hs : AgreeOff x s₁ s₂) :
    (fun z => (z.1, z.2.cache, z.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s₁ =
      (fun z => (z.1, z.2.cache, z.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s₂ := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure, hs.1, hs.2.1]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : t ≠ .inr x := h.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) (fun t => t = .inr x) 0 := fun u => by
      simpa [ht] using h.2 u
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind]
    rw [deriveIdeal_step_agreeOff hs t ht, bind_map_left]
    refine bind_congr fun z => ?_
    exact ih z.1 (hk z.1) z.2 _ (agreeOff_setCell x _ z.2)

/-- **A fresh cell is a uniform draw.** A call at a cell `x` with no value in the table is a
uniform draw that the table keeps at `x`. -/
theorem deriveIdeal_run_fresh (x : X) (s : DeriveState X) (hx : s.table x = none) {α : Type}
    (k : HashOutput → OracleComp (DeriveSpec X) α) :
    (simulateQ (deriveIdealImpl Dset)
        ((liftM ((DeriveSpec X).query (.inr x)) : OracleComp (DeriveSpec X) HashOutput) >>= k)).run s =
      ($ᵗ HashOutput : ProbComp HashOutput) >>= fun u =>
        (simulateQ (deriveIdealImpl Dset) (k u)).run (setCell x (some u) s) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
    id_map, StateT.run_bind]
  simp only [deriveIdealImpl, StateT.run_mk, randomOracle.run_eq, hx, bind_map_left, bind_assoc,
    pure_bind]
  refine bind_congr fun u => ?_
  congr 2
  refine QueryCache.ext fun y => ?_
  by_cases hy : y = x
  · subst hy
    simp
  · simp [hy]

/-- The state `s'` has each answer of the byte cache and of the table of `s`. -/
def DeriveExtends (s s' : DeriveState X) : Prop :=
  (∀ t v, s.cache t = some v → s'.cache t = some v) ∧ (∀ x v, s.table x = some v → s'.table x = some v)

omit [DecidableEq X] in
/-- Every cache extends itself. -/
theorem deriveExtends_refl (s : DeriveState X) : DeriveExtends s s :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

omit [DecidableEq X] in
/-- Successive cache extensions preserve the initial answers. -/
theorem deriveExtends_trans {s₁ s₂ s₃ : DeriveState X} (h₁ : DeriveExtends s₁ s₂)
    (h₂ : DeriveExtends s₂ s₃) : DeriveExtends s₁ s₃ :=
  ⟨fun t v h => h₂.1 t v (h₁.1 t v h), fun x v h => h₂.2 x v (h₁.2 x v h)⟩

/-- A lazy call keeps each answer of the cache. -/
private theorem randomOracle_run_extends {ι : Type} [DecidableEq ι] (t : ι)
    (c : (ι →ₒ HashOutput).QueryCache) {z : HashOutput × (ι →ₒ HashOutput).QueryCache}
    (hz : z ∈ support (((ι →ₒ HashOutput).randomOracle t).run c)) :
    ∀ t' v, c t' = some v → z.2 t' = some v := by
  intro t' v hv
  by_cases ht : t' = t
  · subst ht
    rw [randomOracle.run_eq, hv] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hv
  · rw [randomOracle_run_other t c hz t' ht]
    exact hv

/-- A run of the ideal world keeps each answer of the byte cache and of the table. -/
theorem deriveIdeal_run_extends {α : Type} (oa : OracleComp (DeriveSpec X) α) (s : DeriveState X)
    {z : α × DeriveState X} (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s)) :
    DeriveExtends s z.2 := by
  refine simulateQ_run_preservesInv _ (DeriveExtends s) (fun t s₁ hs₁ z hz => ?_) oa s
    (deriveExtends_refl s) z hz
  refine deriveExtends_trans hs₁ ?_
  rcases t with (n | b) | y
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact deriveExtends_refl _
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact ⟨randomOracle_run_extends b _ hr, fun _ _ h => h⟩
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact ⟨fun _ _ h => h, randomOracle_run_extends y _ hr⟩

/-- Two caches where the second has each answer of the first and the first each answer of the
second are equal. -/
theorem queryCache_eq_of_extends {ι : Type} {c c' : (ι →ₒ HashOutput).QueryCache}
    (h : ∀ t v, c t = some v → c' t = some v) (h' : ∀ t v, c' t = some v → c t = some v) :
    c = c' := by
  refine QueryCache.ext fun t => ?_
  cases hc : (c t : Option HashOutput) with
  | some v => exact (h t v hc).symm
  | none =>
    cases hc' : (c' t : Option HashOutput) with
    | some v => rw [h' t v hc'] at hc; cases hc
    | none => rfl

/-- A coin call of the world with hidden calls. -/
def IsDeriveCoin : (DeriveSpec X).Domain → Prop
  | .inl (.inl _) => True
  | _ => False

/-- **The replay of a run that reads only answers.** A run with no coin call that adds no answer
to the byte cache or to the table gives, from each state with these answers, the same output, adds
no answer there either, and adds the same entries to the log. -/
theorem deriveIdeal_run_replay {α : Type} (oa : OracleComp (DeriveSpec X) α)
    (hcoin : IsQueryBoundP oa IsDeriveCoin 0) (s : DeriveState X) {z : α × DeriveState X}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s))
    (hsame : z.2.cache = s.cache ∧ z.2.table = s.table) (s' : DeriveState X)
    (hs' : DeriveExtends s s') {z' : α × DeriveState X}
    (hz' : z' ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s')) :
    z'.1 = z.1 ∧ z'.2.cache = s'.cache ∧ z'.2.table = s'.table ∧
      ∃ l, z.2.log = s.log ++ l ∧ z'.2.log = s'.log ++ l := by
  induction oa using OracleComp.inductionOn generalizing s s' z z' with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz hz'
    subst hz hz'
    exact ⟨rfl, rfl, rfl, [], by simp, by simp⟩
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hcoin
    have hnc : ¬ IsDeriveCoin t := hcoin.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) IsDeriveCoin 0 := fun u => by simpa [hnc] using hcoin.2 u
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz hz'
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨y', hy', hz'⟩ := hz'
    -- The first step adds no answer, since the run adds none.
    have hyz := deriveIdeal_run_extends (Dset := Dset) _ y.2 hz
    have hsy := deriveIdeal_run_extends (Dset := Dset)
      ((liftM ((DeriveSpec X).query t) : OracleComp (DeriveSpec X) _)) s
      (z := y) (by simpa using hy)
    have hyc : y.2.cache = s.cache := queryCache_eq_of_extends
      (fun t v h => by rw [← hsame.1]; exact hyz.1 t v h) hsy.1
    have hyt : y.2.table = s.table := queryCache_eq_of_extends
      (fun x v h => by rw [← hsame.2]; exact hyz.2 x v h) hsy.2
    -- So the first step reads an answer of `s`, and the step from `s'` reads the same answer.
    have hstep : y'.1 = y.1 ∧ y'.2.cache = s'.cache ∧ y'.2.table = s'.table ∧
        ∃ l, y.2.log = s.log ++ l ∧ y'.2.log = s'.log ++ l := by
      rcases t with (n | b) | x
      · exact (hnc trivial).elim
      · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hy hy'
        obtain ⟨r, hr, rfl⟩ := hy
        obtain ⟨r', hr', rfl⟩ := hy'
        rw [randomOracle.run_eq] at hr hr'
        cases hb : (s.cache b : Option HashOutput) with
        | none =>
          rw [hb] at hr
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
            exists_prop] at hr
          obtain ⟨u, -, rfl⟩ := hr
          have := congrArg (fun c : HashSpec.QueryCache => c b) hyc
          simp [hb] at this
        | some v =>
          rw [hb] at hr
          rw [hs'.1 b v hb] at hr'
          simp only [support_pure, Set.mem_singleton_iff] at hr hr'
          subst hr hr'
          refine ⟨rfl, rfl, rfl, if b ∈ Dset then [b] else [], ?_, ?_⟩ <;>
            by_cases hD : b ∈ Dset <;> simp [hD]
      · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hy hy'
        obtain ⟨r, hr, rfl⟩ := hy
        obtain ⟨r', hr', rfl⟩ := hy'
        rw [randomOracle.run_eq] at hr hr'
        cases hx : (s.table x : Option HashOutput) with
        | none =>
          rw [hx] at hr
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
            exists_prop] at hr
          obtain ⟨u, -, rfl⟩ := hr
          have := congrArg (fun c : (X →ₒ HashOutput).QueryCache => c x) hyt
          simp [hx] at this
        | some v =>
          rw [hx] at hr
          rw [hs'.2 x v hx] at hr'
          simp only [support_pure, Set.mem_singleton_iff] at hr hr'
          subst hr hr'
          exact ⟨rfl, rfl, rfl, [], by simp, by simp⟩
    have hy's : DeriveExtends y.2 y'.2 := by
      refine ⟨fun t v h => ?_, fun x v h => ?_⟩
      · rw [hstep.2.1]; rw [hyc] at h; exact hs'.1 t v h
      · rw [hstep.2.2.1]; rw [hyt] at h; exact hs'.2 x v h
    rw [hstep.1] at hz'
    obtain ⟨e1, e2, e3, l', hl, hl'⟩ := ih y.1 (hk y.1) y.2 hz
      ⟨hsame.1.trans hyc.symm, hsame.2.trans hyt.symm⟩ y'.2 hy's hz'
    obtain ⟨-, hc', ht', l, hy, hy'⟩ := hstep
    exact ⟨e1, e2.trans hc', e3.trans ht', l ++ l', by rw [hl, hy, List.append_assoc],
      by rw [hl', hy', List.append_assoc]⟩

/-- A lazy call leaves its answer in the cache. -/
theorem randomOracle_run_mem {ι : Type} [DecidableEq ι] (t : ι)
    (c : (ι →ₒ HashOutput).QueryCache) {z : HashOutput × (ι →ₒ HashOutput).QueryCache}
    (hz : z ∈ support (((ι →ₒ HashOutput).randomOracle t).run c)) : z.2 t = some z.1 := by
  rw [randomOracle.run_eq] at hz
  cases hc : (c t : Option HashOutput) with
  | some v =>
    rw [hc] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hc
  | none =>
    rw [hc] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hz
    obtain ⟨u, -, rfl⟩ := hz
    simp

/-- A run of the ideal world only appends to the log. -/
theorem deriveIdeal_run_log {α : Type} (oa : OracleComp (DeriveSpec X) α) (s : DeriveState X)
    {z : α × DeriveState X} (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s)) :
    ∃ l, z.2.log = s.log ++ l := by
  refine simulateQ_run_preservesInv _ (fun s' : DeriveState X => ∃ l, s'.log = s.log ++ l)
    (fun t s₁ hs₁ z hz => ?_) oa s ⟨[], by simp⟩ z hz
  obtain ⟨l, hl⟩ := hs₁
  rcases t with (n | b) | y
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨l, hl⟩
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    by_cases hD : b ∈ Dset
    · exact ⟨l ++ [b], by simp [hD, hl]⟩
    · exact ⟨l, by simp [hD, hl]⟩
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact ⟨l, hl⟩

/-- **The rerun from the end state.** A run with no coin call, run again from its end state, has
a run with the same output that adds no answer and logs only logged inputs. -/
theorem deriveIdeal_run_rerun {α : Type} (oa : OracleComp (DeriveSpec X) α)
    (hcoin : IsQueryBoundP oa IsDeriveCoin 0) (s : DeriveState X) {z : α × DeriveState X}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s)) :
    ∃ z' ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run z.2),
      z'.1 = z.1 ∧ z'.2.cache = z.2.cache ∧ z'.2.table = z.2.table ∧
        ∀ e ∈ z'.2.log, e ∈ z.2.log := by
  induction oa using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨(a, s), by simp, rfl, rfl, rfl, fun _ h => h⟩
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hcoin
    have hnc : ¬ IsDeriveCoin t := hcoin.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) IsDeriveCoin 0 := fun u => by simpa [hnc] using hcoin.2 u
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz ⊢
    obtain ⟨y, hy, hz⟩ := hz
    have hyz := deriveIdeal_run_extends (Dset := Dset) _ y.2 hz
    have hpre := deriveIdeal_run_log (Dset := Dset) _ y.2 hz
    obtain ⟨z'', hz'', h1, h2, h3, h4⟩ := ih y.1 (hk y.1) y.2 hz
    -- From the end state the call reads its answer `y.1`, adds no answer and logs a logged input.
    have hstep : ∀ w ∈ support ((deriveIdealImpl Dset t).run z.2),
        w.1 = y.1 ∧ w.2.cache = z.2.cache ∧ w.2.table = z.2.table ∧
          ∀ e ∈ w.2.log, e ∈ z.2.log := by
      intro w hw
      rcases t with (n | b) | x
      · exact (hnc trivial).elim
      · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hy hw hyz
        obtain ⟨r, hr, rfl⟩ := hy
        obtain ⟨r', hr', rfl⟩ := hw
        have hz2 : z.2.cache b = some r.1 := hyz.1 b r.1 (randomOracle_run_mem b _ hr)
        rw [randomOracle.run_eq, hz2] at hr'
        simp only [support_pure, Set.mem_singleton_iff] at hr'
        subst hr'
        refine ⟨rfl, rfl, rfl, fun e he => ?_⟩
        obtain ⟨l, hl⟩ := hpre
        by_cases hD : b ∈ Dset
        · simp only [hD, ite_true, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact he
          · rw [hl]
            simp [hD]
        · simpa [hD] using he
      · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hy hw hyz
        obtain ⟨r, hr, rfl⟩ := hy
        obtain ⟨r', hr', rfl⟩ := hw
        have hz2 : z.2.table x = some r.1 := hyz.2 x r.1 (randomOracle_run_mem x _ hr)
        rw [randomOracle.run_eq, hz2] at hr'
        simp only [support_pure, Set.mem_singleton_iff] at hr'
        subst hr'
        exact ⟨rfl, rfl, rfl, fun _ h => h⟩
    obtain ⟨w, hw⟩ := support_nonempty ((deriveIdealImpl Dset t).run z.2)
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hstep w hw
    obtain ⟨z', hz'⟩ := support_nonempty ((simulateQ (deriveIdealImpl Dset) (k y.1)).run w.2)
    have hext : DeriveExtends z.2 w.2 :=
      ⟨fun t v h => by rw [hw2]; exact h, fun x v h => by rw [hw3]; exact h⟩
    obtain ⟨e1, e2, e3, l, hl, hl'⟩ :=
      deriveIdeal_run_replay (k y.1) (hk y.1) z.2 hz'' ⟨h2, h3⟩ w.2 hext hz'
    refine ⟨z', ⟨w, hw, by rw [hw1]; exact hz'⟩, e1.trans h1, e2.trans hw2, e3.trans hw3,
      fun e he => ?_⟩
    rw [hl', List.mem_append] at he
    rcases he with he | he
    · exact hw4 e he
    · exact h4 e (by rw [hl]; exact List.mem_append_right _ he)

/-- Two states of the ideal world with one byte cache, one table and one set of logged inputs. -/
def LogEquiv (s₁ s₂ : DeriveState X) : Prop :=
  s₁.cache = s₂.cache ∧ s₁.table = s₂.table ∧ ∀ e, e ∈ s₁.log ↔ e ∈ s₂.log

/-- A bind with no `p` call has no `p` call in its first part and in each reachable
continuation. -/
theorem isQueryBoundP_zero_of_bind {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} {α β : Type}
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) (h : IsQueryBoundP (oa >>= ob) p 0) :
    IsQueryBoundP oa p 0 ∧ ∀ x ∈ support oa, IsQueryBoundP (ob x) p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind] at h
    refine ⟨isQueryBoundP_pure _ _ _, fun x hx => ?_⟩
    rw [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact h
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    have hnp : ¬ p t := h.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u >>= ob) p 0 := fun u => by simpa [hnp] using h.2 u
    refine ⟨(isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl hnp, fun u => by
      simpa [hnp] using (ih u (hk u)).1⟩, fun x hx => ?_⟩
    rw [mem_support_bind_iff] at hx
    obtain ⟨u, -, hx⟩ := hx
    exact (ih u (hk u)).2 x hx

/-- **The computations with no call in `P`**, a monad. A hash in it gives each of its derived
computations with no call in `P`, by the map lemmas of `NoCallComp.val`. -/
structure NoCallComp {ι : Type} (spec : OracleSpec ι) (P : ι → Prop) (β : Type) where
  val : OracleComp spec β
  noCall : IsQueryBoundP val P 0

private theorem NoCallComp.ext {ι : Type} {spec : OracleSpec ι} {P : ι → Prop} {β : Type}
    {x y : NoCallComp spec P β} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Sequencing computations that avoid a class of queries preserves that restriction. -/
instance {ι : Type} (spec : OracleSpec ι) (P : ι → Prop) : Monad (NoCallComp spec P) where
  pure b := ⟨pure b, isQueryBoundP_pure _ _ _⟩
  bind x f := ⟨x.val >>= fun b => (f b).val, isQueryBoundP_bind_zero _ _ x.noCall fun b => (f b).noCall⟩

/-- Computations that avoid a query class inherit the oracle monad laws. -/
instance {ι : Type} (spec : OracleSpec ι) (P : ι → Prop) : LawfulMonad (NoCallComp spec P) :=
  LawfulMonad.mk'
    (id_map := fun x => NoCallComp.ext (bind_pure x.val))
    (pure_bind := fun _ _ => NoCallComp.ext (pure_bind _ _))
    (bind_assoc := fun _ _ _ => NoCallComp.ext (bind_assoc _ _ _))

open OracleComp.ProgramLogic.Relational in
/-- **The coupling of one run from two states with one byte cache, one table and one set of logged
inputs.** The two runs have one output and end in two such states. -/
theorem deriveIdeal_relTriple_logEquiv {α : Type} (oa : OracleComp (DeriveSpec X) α)
    (s₁ s₂ : DeriveState X) (hs : LogEquiv s₁ s₂) :
    RelTriple ((simulateQ (deriveIdealImpl Dset) oa).run s₁)
      ((simulateQ (deriveIdealImpl Dset) oa).run s₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) := by
  refine relTriple_simulateQ_run _ _ LogEquiv oa (fun t s₁ s₂ hs => ?_) s₁ s₂ hs
  obtain ⟨hc, ht, hl⟩ := hs
  rcases t with (n | b) | y
  · simp only [deriveIdealImpl, StateT.run_mk]
    exact relTriple_map (relTriple_refl_of_mem_support _ fun _ _ => ⟨rfl, hc, ht, hl⟩)
  · simp only [deriveIdealImpl, StateT.run_mk]
    rw [hc]
    refine relTriple_map (relTriple_refl_of_mem_support _ fun r _ => ⟨rfl, rfl, ht, fun e => ?_⟩)
    by_cases hD : b ∈ Dset <;> simp [hD, hl e]
  · simp only [deriveIdealImpl, StateT.run_mk]
    rw [ht]
    exact relTriple_map (relTriple_refl_of_mem_support _ fun _ _ => ⟨rfl, hc, rfl, hl⟩)

open OracleComp.ProgramLogic.Relational in
/-- A coupling also relates only possible outputs. -/
theorem relTriple_and_support {α β : Type} {oa : ProbComp α} {ob : ProbComp β} {R : α → β → Prop}
    (h : RelTriple oa ob R) :
    RelTriple oa ob (fun a b => R a b ∧ a ∈ support oa ∧ b ∈ support ob) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  obtain ⟨c, hc⟩ := relTriple_iff_relWP.1 h
  exact relTriple_iff_relWP.2 ⟨c, (hc.and (ae_mem_support_prod c)).mono fun z hz =>
    ⟨hz.1, hz.2.1, hz.2.2⟩⟩

omit [DecidableEq X] in
open OracleComp.ProgramLogic.Relational in
/-- The coupling of two binds run in one world from a coupling of their first parts. -/
theorem relTriple_simulateQ_run_bind {ι : Type} {spec : OracleSpec.{0, 0} ι} {τ α₁ α₂ β₁ β₂ : Type}
    (outer : QueryImpl spec (StateT τ ProbComp)) {m₁ : OracleComp spec α₁} {m₂ : OracleComp spec α₂}
    {k₁ : α₁ → OracleComp spec β₁} {k₂ : α₂ → OracleComp spec β₂} {q₁ q₂ : τ}
    {S : α₁ × τ → α₂ × τ → Prop} {R : β₁ × τ → β₂ × τ → Prop}
    (h : RelTriple ((simulateQ outer m₁).run q₁) ((simulateQ outer m₂).run q₂) S)
    (hk : ∀ y₁ y₂, S y₁ y₂ →
      RelTriple ((simulateQ outer (k₁ y₁.1)).run y₁.2) ((simulateQ outer (k₂ y₂.1)).run y₂.2) R) :
    RelTriple ((simulateQ outer (m₁ >>= k₁)).run q₁) ((simulateQ outer (m₂ >>= k₂)).run q₂) R := by
  simp only [simulateQ_bind, StateT.run_bind]
  exact relTriple_bind h hk

omit [DecidableEq X] in
open OracleComp.ProgramLogic.Relational in
/-- **The coupling of two runs with two states over a log and an outer world.** Two inner handlers
on one computation give one output and keep a relation of the inner states and of the two outer
states when each step of the two handlers does. -/
theorem simulateQ_run_layers_rel₃ {ι κ : Type} {spec : OracleSpec.{0, 0} ι}
    {spec₁ : OracleSpec.{0, 0} κ} {F S W τ : Type} [EmptyCollection W] [Append W] [LawfulAppend W]
    (outer : QueryImpl spec₁ (StateT τ ProbComp))
    (inner₁ inner₂ : QueryImpl spec (StateT F (StateT S (WriterT W (OracleComp spec₁)))))
    (R : F → S → τ → τ → Prop)
    (hstep : ∀ t f s q₁ q₂, R f s q₁ q₂ →
      RelTriple ((simulateQ outer (((inner₁ t).run f).run s).run).run q₁)
        ((simulateQ outer (((inner₂ t).run f).run s).run).run q₂)
        (fun z₁ z₂ => z₁.1 = z₂.1 ∧ R z₁.1.1.1.2 z₁.1.1.2 z₁.2 z₂.2))
    {α : Type} (oa : OracleComp spec α) (f : F) (s : S) (q₁ q₂ : τ) (h : R f s q₁ q₂) :
    RelTriple ((simulateQ outer (((simulateQ inner₁ oa).run f).run s).run).run q₁)
      ((simulateQ outer (((simulateQ inner₂ oa).run f).run s).run).run q₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ R z₁.1.1.1.2 z₁.1.1.2 z₁.2 z₂.2) := by
  induction oa using OracleComp.inductionOn generalizing f s q₁ q₂ with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure']
    exact relTriple_pure_pure ⟨rfl, h⟩
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    simp only [StateT.run_bind, WriterT.run_bind', simulateQ_bind, simulateQ_map, StateT.run_map]
    refine relTriple_bind (hstep t f s q₁ q₂ h) fun y₁ y₂ hy => ?_
    rw [← hy.1]
    exact relTriple_map (relTriple_post_mono (ih _ _ _ _ _ hy.2) fun a b hab => ⟨by rw [hab.1], hab.2⟩)

open OracleComp.ProgramLogic.Relational in
/-- **The coupling of two vectors of computations.** If the entries are coupled with one output and
the log as a set from each pair of such states with an invariant `Inv` of the first state that each
run keeps, so are the vectors. -/
theorem ofFnInOrder_relTriple_logEquiv {α : Type} (Inv : DeriveState X → Prop)
    (hInv : ∀ {β : Type} (oa : OracleComp (DeriveSpec X) β) (s : DeriveState X) (z : β × DeriveState X),
      Inv s → z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s) → Inv z.2) :
    ∀ {n : ℕ} (f₁ f₂ : Fin n → OracleComp (DeriveSpec X) α),
      (∀ l s₁ s₂, Inv s₁ → LogEquiv s₁ s₂ →
        RelTriple ((simulateQ (deriveIdealImpl Dset) (f₁ l)).run s₁)
          ((simulateQ (deriveIdealImpl Dset) (f₂ l)).run s₂)
          (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2)) →
      ∀ s₁ s₂, Inv s₁ → LogEquiv s₁ s₂ →
        RelTriple ((simulateQ (deriveIdealImpl Dset) (EthLib.Cryptography.HashSig.ofFnInOrder n f₁)).run s₁)
          ((simulateQ (deriveIdealImpl Dset) (EthLib.Cryptography.HashSig.ofFnInOrder n f₂)).run s₂)
          (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2)
  | 0, _, _, _, s₁, s₂, _, hs => by
    simp only [EthLib.Cryptography.HashSig.ofFnInOrder_zero, simulateQ_pure, StateT.run_pure]
    exact relTriple_pure_pure ⟨rfl, hs⟩
  | n + 1, f₁, f₂, hf, s₁, s₂, h, hs => by
    rw [EthLib.Cryptography.HashSig.ofFnInOrder_succ, EthLib.Cryptography.HashSig.ofFnInOrder_succ]
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
    refine relTriple_bind (relTriple_and_support (hf 0 s₁ s₂ h hs)) fun z₁ z₂ hz => ?_
    obtain ⟨⟨e₁, e₂⟩, hz₁, -⟩ := hz
    rw [e₁]
    refine relTriple_bind (relTriple_and_support (ofFnInOrder_relTriple_logEquiv Inv hInv
      (fun i => f₁ i.succ) (fun i => f₂ i.succ) (fun l => hf l.succ) z₁.2 z₂.2
      (hInv _ s₁ z₁ h hz₁) e₂)) fun w₁ w₂ hw => ?_
    obtain ⟨⟨e₁', e₂'⟩, -, -⟩ := hw
    rw [e₁']
    exact relTriple_pure_pure ⟨rfl, e₂'⟩

/-- The answers of a fixed byte hash `fc` and a fixed table `ft`, with the value `0` for a coin. -/
def deriveReadImpl (fc : HashInput → HashOutput) (ft : X → HashOutput) :
    QueryImpl (DeriveSpec X) Id := fun t =>
  match t with
  | .inl (.inl n) => pure (0 : Fin (n + 1))
  | .inl (.inr b) => pure (fc b)
  | .inr x => pure (ft x)

/-- **A run that reads only answers is a run on a fixed hash.** A run with no coin call that adds
no answer to the byte cache or to the table gives the output of the run on each fixed byte hash and
fixed table with the answers of its start state. -/
theorem deriveIdeal_run_read {α : Type} (oa : OracleComp (DeriveSpec X) α)
    (hcoin : IsQueryBoundP oa IsDeriveCoin 0) (s : DeriveState X) {z : α × DeriveState X}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s))
    (hsame : z.2.cache = s.cache ∧ z.2.table = s.table) (fc : HashInput → HashOutput)
    (ft : X → HashOutput) (hfc : ∀ t v, s.cache t = some v → fc t = v)
    (hft : ∀ x v, s.table x = some v → ft x = v) :
    z.1 = (simulateQ (deriveReadImpl fc ft) oa).run := by
  induction oa using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hcoin
    have hnc : ¬ IsDeriveCoin t := hcoin.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) IsDeriveCoin 0 := fun u => by simpa [hnc] using hcoin.2 u
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hyz := deriveIdeal_run_extends (Dset := Dset) _ y.2 hz
    have hsy := deriveIdeal_run_extends (Dset := Dset)
      ((liftM ((DeriveSpec X).query t) : OracleComp (DeriveSpec X) _)) s
      (z := y) (by simpa using hy)
    have hyc : y.2.cache = s.cache := queryCache_eq_of_extends
      (fun t v h => by rw [← hsame.1]; exact hyz.1 t v h) hsy.1
    have hyt : y.2.table = s.table := queryCache_eq_of_extends
      (fun x v h => by rw [← hsame.2]; exact hyz.2 x v h) hsy.2
    -- The first step reads an answer of `s`, which is the fixed answer.
    have hstep : y.1 = (deriveReadImpl fc ft t).run := by
      rcases t with (n | b) | x
      · exact (hnc trivial).elim
      · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hy
        obtain ⟨r, hr, rfl⟩ := hy
        rw [randomOracle.run_eq] at hr
        cases hb : (s.cache b : Option HashOutput) with
        | none =>
          rw [hb] at hr
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
            exists_prop] at hr
          obtain ⟨u, -, rfl⟩ := hr
          have := congrArg (fun c : HashSpec.QueryCache => c b) hyc
          simp [hb] at this
        | some v =>
          rw [hb] at hr
          simp only [support_pure, Set.mem_singleton_iff] at hr
          subst hr
          exact (hfc b v hb).symm
      · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hy
        obtain ⟨r, hr, rfl⟩ := hy
        rw [randomOracle.run_eq] at hr
        cases hx : (s.table x : Option HashOutput) with
        | none =>
          rw [hx] at hr
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
            exists_prop] at hr
          obtain ⟨u, -, rfl⟩ := hr
          have := congrArg (fun c : (X →ₒ HashOutput).QueryCache => c x) hyt
          simp [hx] at this
        | some v =>
          rw [hx] at hr
          simp only [support_pure, Set.mem_singleton_iff] at hr
          subst hr
          exact (hft x v hx).symm
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, Id.run_bind]
    rw [← hstep]
    exact ih y.1 (hk y.1) y.2 hz ⟨hsame.1.trans hyc.symm, hsame.2.trans hyt.symm⟩
      (by rw [hyc]; exact hfc) (by rw [hyt]; exact hft)

end ThresholdLeanXmss.Dkg.TreeGeneration

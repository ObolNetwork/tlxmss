module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyCompletionHop
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Fiber

/-!
# Hop 4, the law of a read

`slotReadLaw` proves `SlotReadLaw C` in three cases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open Tsig (Point)

variable {C : Committee}

/-! ## The runs of a read -/

theorem lazySlot_run_some {st : LazyState C} {k : C.Term × Point} {w : HashOutput} (h : st.cache k = some w) :
    (lazySlot k).run st = Pure.pure (w, st) := by
  simp [lazySlot, sampleAt, h]

theorem lazySlot_run_none {st : LazyState C} {k : C.Term × Point} (h : st.cache k = none) :
    (lazySlot k).run st = (fun v => (v, { st with cache := Function.update st.cache k (some v) })) <$>
      (liftM ($ᵗ HashOutput : ProbComp _) : RomComp _) := by
  simp [lazySlot, sampleAt, h]

/-! ## One and two uniform cells -/

/-- A program that draws one word `v` fills, if the word is the cell `k` of the uniform table. -/
theorem fillsAt_cell {β : Type} (k : C.Term × Point) (s : LazyState C) (s' : HashOutput → LazyState C)
    (o : Slots C → β) (out : HashOutput → β) (ho : ∀ u v, o (Function.update u k v) = out v)
    (hs : ∀ u v, eagerOf u (s' v) = eagerOf (Function.update u k v) s) :
    FillsAt (fun u (z : β × LazyState C) => (z.1, eagerOf u z.2))
      ((fun v => (out v, s' v)) <$> (liftM ($ᵗ HashOutput : ProbComp _) : RomComp _))
      (fun u => Pure.pure (o u, eagerOf u s)) := fun c => by
  simp only [romRun, simulateQ_map, StateT.run_map, romRun_liftM, simulateQ_pure, StateT.run_pure]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  have h := evalDistEq_update k fun u => (Pure.pure ((o u, eagerOf u s), c) : ProbComp _)
  simp only [ho, ← hs] at h
  exact h.symm

/-- A program that draws one word `v` fills, if a bijection `e u` of two cells `a` and `b` of the
uniform table gives `v` and the new cell `b`. -/
theorem fillsAt_two {a b : C.Term × Point} (s : LazyState C) (s' : HashOutput → LazyState C)
    (o : Slots C → HashOutput) (e : Slots C → HashOutput → HashOutput → HashOutput × HashOutput)
    (he : ∀ u, Function.Bijective (Function.uncurry (e u)))
    (hs : ∀ u A B, o (Function.update (Function.update u a A) b B) = (e u B A).1 ∧
      eagerOf (Function.update (Function.update u a A) b B) s =
        eagerOf (Function.update u b (e u B A).2) (s' (e u B A).1)) :
    FillsAt (fun u (z : HashOutput × LazyState C) => (z.1, eagerOf u z.2))
      ((fun v => (v, s' v)) <$> (liftM ($ᵗ HashOutput : ProbComp _) : RomComp _))
      (fun u => Pure.pure (o u, eagerOf u s)) := fun c => by
  simp only [romRun, simulateQ_map, StateT.run_map, romRun_liftM, simulateQ_pure, StateT.run_pure]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  let G : HashOutput × HashOutput → Slots C → ProbComp ((HashOutput × EagerState C) × Cache) :=
    fun p u => Pure.pure ((p.1, eagerOf (Function.update u b p.2) (s' p.1)), c)
  let F : Slots C → ProbComp ((HashOutput × EagerState C) × Cache) := fun u => Pure.pure ((o u, eagerOf u s), c)
  have hL : ($ᵗ (Slots C) >>= F) =ᵈ ($ᵗ (Slots C) >>= fun u => $ᵗ (HashOutput × HashOutput) >>= fun p => G p u) :=
    calc ($ᵗ (Slots C) >>= F)
        =ᵈ ($ᵗ HashOutput >>= fun B => $ᵗ (Slots C) >>= fun u => F (Function.update u b B)) :=
          (evalDistEq_update b F).symm
      _ =ᵈ ($ᵗ HashOutput >>= fun B => $ᵗ HashOutput >>= fun A => $ᵗ (Slots C) >>= fun u =>
            F (Function.update (Function.update u a A) b B)) :=
          EvalDistEq.bind_right _ fun B => (evalDistEq_update a fun u => F (Function.update u b B)).symm
      _ =ᵈ ($ᵗ HashOutput >>= fun B => $ᵗ (Slots C) >>= fun u => $ᵗ HashOutput >>= fun A =>
            F (Function.update (Function.update u a A) b B)) :=
          EvalDistEq.bind_right _ fun B => evalDistEq_swap _ _ _
      _ =ᵈ ($ᵗ (Slots C) >>= fun u => $ᵗ HashOutput >>= fun B => $ᵗ HashOutput >>= fun A =>
            F (Function.update (Function.update u a A) b B)) := evalDistEq_swap _ _ _
      _ = ($ᵗ (Slots C) >>= fun u =>
            (do let B ← $ᵗ HashOutput; let A ← $ᵗ HashOutput; pure (e u B A)) >>= fun p => G p u) := by
          simp only [bind_assoc, pure_bind, F, G, hs]
      _ =ᵈ _ := EvalDistEq.bind_right _ fun u =>
          (SampleableType.evalDistEq_uniformSample_pair_of_bijective (he u)).bind_left _
  have hR : ($ᵗ HashOutput >>= fun v => $ᵗ (Slots C) >>= fun u =>
      (Pure.pure ((v, eagerOf u (s' v)), c) : ProbComp _)) =ᵈ
      ($ᵗ (Slots C) >>= fun u => $ᵗ (HashOutput × HashOutput) >>= fun p => G p u) :=
    calc _ =ᵈ ($ᵗ HashOutput >>= fun v => $ᵗ HashOutput >>= fun B => $ᵗ (Slots C) >>= fun u => G (v, B) u) :=
          EvalDistEq.bind_right _ fun v =>
            (evalDistEq_update b fun u => (Pure.pure ((v, eagerOf u (s' v)), c) : ProbComp _)).symm
      _ =ᵈ ($ᵗ HashOutput >>= fun v => $ᵗ (Slots C) >>= fun u => $ᵗ HashOutput >>= fun B => G (v, B) u) :=
          EvalDistEq.bind_right _ fun v => evalDistEq_swap _ _ _
      _ =ᵈ ($ᵗ (Slots C) >>= fun u => $ᵗ HashOutput >>= fun v => $ᵗ HashOutput >>= fun B => G (v, B) u) :=
          evalDistEq_swap _ _ _
      _ = ($ᵗ (Slots C) >>= fun u =>
            (do let v ← $ᵗ HashOutput; let B ← $ᵗ HashOutput; pure (v, B)) >>= fun p => G p u) := by
          simp only [bind_assoc, pure_bind]
      _ =ᵈ _ := EvalDistEq.bind_right _ fun u =>
          (SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := Prod.mk) Function.bijective_id).bind_left _
  exact hL.trans hR.symm

/-! ## The slack and the rows of the eager table -/

/-- The low half of the row of `x` at the term `T`, from the cache, else from `u`. -/
def rowLow (s : LazyState C) (u : Slots C) (x : Point) (T : C.Term) : Digest :=
  lowHalf ((s.cache (T, x)).getD (u (T, x)))

/-- The sum of `g` over the terms other than `a` and `b`. -/
def pairRestSum (a b : C.Term) (g : C.Term → Digest) : Digest :=
  (((C.terms.filter (· ≠ a)).filter (· ≠ b)).map g).foldl Tsig.xor ⟨0, 0⟩

theorem pairRestSum_comm (a b : C.Term) (g : C.Term → Digest) : pairRestSum a b g = pairRestSum b a g := by
  unfold pairRestSum
  simp only [List.filter_filter, Bool.and_comm]

theorem pairRestSum_congr (a b : C.Term) {g g' : C.Term → Digest} (h : ∀ T, T ≠ a → T ≠ b → g T = g' T) :
    pairRestSum a b g = pairRestSum a b g' := by
  unfold pairRestSum
  congr 1
  refine List.map_congr_left fun T hT => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at hT
  exact h T hT.1.2 hT.2

/-- The sum over the terms other than `a` is the sum over the terms other than `a` and `b`, and
`b`. -/
theorem fold_split_pair {a b : C.Term} (hba : b ≠ a) (g : C.Term → Digest) (z : Digest) :
    ((C.terms.filter (· ≠ a)).map g).foldl Tsig.xor z = Tsig.xor (Tsig.xor z (pairRestSum a b g)) (g b) := by
  have hnodup : (C.terms.filter (· ≠ a)).Nodup := (Finset.nodup_toList _).filter _
  have hmem : b ∈ C.terms.filter (· ≠ a) :=
    List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ b), by simpa using hba⟩
  rw [foldl_xor, foldl_xor_split g b _ hnodup hmem, pairRestSum, digest_xor_assoc, digest_xor_comm (g b)]

theorem slotTable_cached {s : LazyState C} {k : C.Term × Point} {w : HashOutput} (h : s.cache k = some w)
    (u : Slots C) : slotTable s u k = w := by
  simp [slotTable, h]

theorem slotTable_slack {s : LazyState C} {T : C.Term} {x : Point} (hc : s.cache (T, x) = none)
    (hx : x ∉ s.completed) (hT : slackOf s x = some T) (u : Slots C) :
    slotTable s u (T, x) = programmed (((C.terms.filter (· ≠ T)).map (rowLow s u x)).foldl Tsig.xor
      ((s.f x).getD ⟨0, 0⟩)) (u (T, x)) := by
  simp only [slotTable, hc]
  exact ite_eq_left_iff.mpr fun h => absurd ⟨hx, hT⟩ h

theorem slotTable_free {s : LazyState C} {T : C.Term} {x : Point} (hc : s.cache (T, x) = none)
    (h : ¬(x ∉ s.completed ∧ slackOf s x = some T)) (u : Slots C) : slotTable s u (T, x) = u (T, x) := by
  simp only [slotTable, hc]
  exact ite_eq_right_iff.mpr fun h' => absurd h' h

/-- Two states and two tables that agree on the row of `y` give one row of `y`. -/
theorem slotTable_row {s₁ s₂ : LazyState C} {u₁ u₂ : Slots C} {y : Point}
    (hc : ∀ T, s₁.cache (T, y) = s₂.cache (T, y)) (hcomp : y ∈ s₁.completed ↔ y ∈ s₂.completed)
    (hf : s₁.f y = s₂.f y) (hu : ∀ T, u₁ (T, y) = u₂ (T, y)) (T : C.Term) :
    slotTable s₁ u₁ (T, y) = slotTable s₂ u₂ (T, y) := by
  have hs : slackOf s₁ y = slackOf s₂ y := by
    unfold slackOf
    simp only [hc]
  simp only [slotTable, hc, hcomp, hf, hu, hs]

/-- A smaller predicate with the same first element has the same first element. -/
theorem find?_of_le {l : List C.Term} {p q : C.Term → Bool} {b : C.Term} (h : l.find? p = some b)
    (hqp : ∀ T, q T = true → p T = true) (hqb : q b = true) : l.find? q = some b := by
  obtain ⟨-, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.mp h
  refine List.find?_eq_some_iff_append.mpr ⟨hqb, as, bs, rfl, fun c hc => ?_⟩
  have h1 := has c hc
  cases hqc : q c
  · rfl
  · simp [hqp c hqc] at h1

/-- The cache with the value `v` at the slot `(a, x)`. -/
abbrev putSlot (st : LazyState C) (a : C.Term) (x : Point) (v : HashOutput) : LazyState C :=
  { st with cache := Function.update st.cache (a, x) (some v) }

theorem putSlot_cache_ne (st : LazyState C) {a : C.Term} {x : Point} (v : HashOutput) {k : C.Term × Point}
    (h : k ≠ (a, x)) : (putSlot st a x v).cache k = st.cache k :=
  Function.update_of_ne h _ _

theorem putSlot_cache_self (st : LazyState C) (a : C.Term) (x : Point) (v : HashOutput) :
    (putSlot st a x v).cache (a, x) = some v :=
  Function.update_self _ _ _

theorem slackOf_putSlot (st : LazyState C) (a : C.Term) (x : Point) (v : HashOutput) :
    slackOf (putSlot st a x v) x = C.terms.find? fun T => (st.cache (T, x)).isNone && decide (T ≠ a) := by
  unfold slackOf
  congr 1
  funext T
  by_cases hT : T = a
  · subst hT
    simp
  · rw [putSlot_cache_ne st v fun h => hT (congrArg Prod.fst h)]
    simp [hT]

theorem rowLow_putSlot {st : LazyState C} {a : C.Term} {x : Point} (hc : st.cache (a, x) = none) (u : Slots C)
    (v : HashOutput) (T : C.Term) : rowLow (putSlot st a x v) u x T = rowLow st (Function.update u (a, x) v) x T := by
  by_cases hT : T = a
  · subst hT
    simp [rowLow, hc]
  · have hne : (T, x) ≠ (a, x) := fun h => hT (congrArg Prod.fst h)
    simp [rowLow, Function.update_of_ne hne]

/-! ## A free slot that is not the slack -/

/-- The table after a read of a free slot that is not the slack is the table with the read word. -/
theorem slotTable_putSlot_free {st : LazyState C} {a : C.Term} {x : Point} (hc : st.cache (a, x) = none)
    (hslack : ¬(x ∉ st.completed ∧ slackOf st x = some a)) (u : Slots C) (v : HashOutput) :
    slotTable (putSlot st a x v) u = slotTable st (Function.update u (a, x) v) := by
  funext ⟨T, y⟩
  by_cases hy : y = x
  · subst hy
    by_cases hT : T = a
    · subst hT
      rw [slotTable_cached (putSlot_cache_self st T y v) u, slotTable_free hc hslack, Function.update_self]
    have hne : (T, y) ≠ (a, y) := fun h => hT (congrArg Prod.fst h)
    have hcT : (putSlot st a y v).cache (T, y) = st.cache (T, y) := putSlot_cache_ne st v hne
    rcases hcT' : st.cache (T, y) with _ | w
    · by_cases hcomp : y ∈ st.completed
      · rw [slotTable_free (hcT.trans hcT') (by simp [hcomp]), slotTable_free hcT' (by simp [hcomp]),
          Function.update_of_ne hne]
      obtain ⟨b, hb⟩ : ∃ b, slackOf st y = some b := Option.isSome_iff_exists.mp
        (List.find?_isSome.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), by simp [hc]⟩)
      have hba : b ≠ a := fun h => hslack ⟨hcomp, h ▸ hb⟩
      have hb' : slackOf (putSlot st a y v) y = some b := by
        rw [slackOf_putSlot]
        refine find?_of_le hb (fun T' h => by simp_all) ?_
        simp [List.find?_some hb, hba]
      by_cases hTb : T = b
      · subst hTb
        rw [slotTable_slack (hcT.trans hcT') hcomp hb', slotTable_slack hcT' hcomp hb, Function.update_of_ne hne]
        rw [funext (rowLow_putSlot hc u v)]
      · rw [slotTable_free (hcT.trans hcT') (by simp [hb', Ne.symm hTb]),
          slotTable_free hcT' (by simp [hb, Ne.symm hTb]), Function.update_of_ne hne]
    · rw [slotTable_cached (hcT.trans hcT'), slotTable_cached hcT']
  · have hne : ∀ T' : C.Term, ((T', y) : C.Term × Point) ≠ (a, x) := fun T' h => hy (congrArg Prod.snd h)
    exact slotTable_row (fun T' => putSlot_cache_ne st v (hne T')) Iff.rfl rfl
      (fun T' => (Function.update_of_ne (hne T') _ _).symm) T

/-! ## The slack -/

/-- When the slack moves, the slack `a` gets the word `v` and the next free term `b` gets `B'`.
The table of the old state with the cells `A` and `B` is the table of the new state. -/
theorem slack_table {st : LazyState C} {a b : C.Term} {x : Point} (hc : st.cache (a, x) = none)
    (hx : x ∉ st.completed) (ha : slackOf st x = some a) (hba : b ≠ a)
    (hb : ∀ v, slackOf (putSlot st a x v) x = some b) (hcb : st.cache (b, x) = none) (u : Slots C)
    (A B : HashOutput) :
    let R := Tsig.xor ((st.f x).getD ⟨0, 0⟩) (pairRestSum a b (rowLow st u x))
    let v := programmed (Tsig.xor R (lowHalf B)) A
    slotTable st (Function.update (Function.update u (a, x) A) (b, x) B) (a, x) = v ∧
      slotTable st (Function.update (Function.update u (a, x) A) (b, x) B) =
        slotTable (putSlot st a x v) (Function.update u (b, x) (programmed (lowHalf A) B)) := by
  intro R v
  have hab : (b, x) ≠ (a, x) := fun h => hba (congrArg Prod.fst h)
  have hrest : ∀ u', (∀ T, T ≠ a → T ≠ b → u' (T, x) = u (T, x)) →
      ∀ s : LazyState C, (∀ T, T ≠ a → s.cache (T, x) = st.cache (T, x)) →
        pairRestSum a b (rowLow s u' x) = pairRestSum a b (rowLow st u x) := fun u' hu' s hs =>
    pairRestSum_congr a b fun T hTa hTb => by simp only [rowLow, hs T hTa, hu' T hTa hTb]
  have hfar : ∀ T, T ≠ a → T ≠ b →
      Function.update (Function.update u (a, x) A) (b, x) B (T, x) = u (T, x) := fun T hTa hTb => by
    rw [Function.update_of_ne (fun h => hTb (congrArg Prod.fst h)),
      Function.update_of_ne (fun h => hTa (congrArg Prod.fst h))]
  have hread : slotTable st (Function.update (Function.update u (a, x) A) (b, x) B) (a, x) = v := by
    rw [slotTable_slack hc hx ha, fold_split_pair hba, hrest _ hfar st fun _ _ => rfl,
      Function.update_of_ne (Ne.symm hab), Function.update_self]
    simp [rowLow, hcb, R, v]
  refine ⟨hread, funext fun ⟨T, y⟩ => ?_⟩
  by_cases hy : y = x
  · subst hy
    by_cases hTa : T = a
    · subst hTa
      rw [hread, slotTable_cached (putSlot_cache_self st T y v)]
    have hneA : (T, y) ≠ (a, y) := fun h => hTa (congrArg Prod.fst h)
    have hcT : (putSlot st a y v).cache (T, y) = st.cache (T, y) := putSlot_cache_ne st v hneA
    by_cases hTb : T = b
    · subst hTb
      rw [slotTable_free hcb (by simp [ha, Ne.symm hba]), Function.update_self,
        slotTable_slack (hcT.trans hcb) hx (hb v), fold_split_pair (Ne.symm hba), pairRestSum_comm,
        hrest _ (fun T' hTa' hTb' => Function.update_of_ne (fun h => hTb' (congrArg Prod.fst h)) _ _) _
          fun T' hT' => putSlot_cache_ne st v fun h => hT' (congrArg Prod.fst h),
        Function.update_self]
      simp only [rowLow, Function.update_self, Option.getD_some, v, R]
      rw [lowHalf_programmed _ _, xor_xor_cancel_left, programmed_programmed, programmed_lowHalf]
    rcases hcT' : st.cache (T, y) with _ | w
    · rw [slotTable_free hcT' (by simp [ha, Ne.symm hTa]), slotTable_free (hcT.trans hcT') (by simp [hb v, Ne.symm hTb]),
        hfar T hTa hTb, Function.update_of_ne (fun h => hTb (congrArg Prod.fst h))]
    · rw [slotTable_cached hcT', slotTable_cached (hcT.trans hcT')]
  · have hne : ∀ T', ((T', y) : C.Term × Point) ≠ (a, x) ∧ ((T', y) : C.Term × Point) ≠ (b, x) :=
      fun T' => ⟨fun h => hy (congrArg Prod.snd h), fun h => hy (congrArg Prod.snd h)⟩
    exact slotTable_row (s₁ := st) (s₂ := putSlot st a x v) (fun T' => (putSlot_cache_ne st v (hne T').1).symm)
      Iff.rfl rfl (fun T' => by rw [Function.update_of_ne (hne T').2, Function.update_of_ne (hne T').1,
        Function.update_of_ne (hne T').2]) T

/-- The two cells of the moving slack, as a bijection. -/
theorem slack_bijective (R : Digest) : Function.Bijective (Function.uncurry fun B A : HashOutput =>
    (programmed (Tsig.xor R (lowHalf B)) A, programmed (lowHalf A) B)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun p => (programmed (Tsig.xor R (lowHalf p.1)) p.2, programmed (lowHalf p.2) p.1), ?_, ?_⟩
  · rintro ⟨B, A⟩
    simp only [Function.uncurry_apply_pair, lowHalf_programmed _ _, xor_xor_cancel_left, programmed_programmed,
      programmed_lowHalf]
  · rintro ⟨v, B'⟩
    simp only [Function.uncurry_apply_pair, lowHalf_programmed _ _, xor_xor_cancel_left, programmed_programmed,
      programmed_lowHalf]

/-! ## The law of a read -/

/-- The law of a read holds for a read with `ReadOk`, in three cases.

- A cached slot gives its value, and the state does not change.
- A free slot of a completed point is one cell of the uniform table. So is a free slot that is not
  the slack of an open point (`fillsAt_cell`, with `evalDistEq_update`).
- At the slack `a` of an open point, `ReadOk` gives another free term, and the slack moves to the
  next free term `b`. The change of variables `((A, p), (B, q)) ↦ ((A, R ⊕ q), (B, p))` of the
  two cells is a bijection. It gives the returned word and the whole eager table together
  (`fillsAt_two`, `slack_table`). -/
theorem slotReadLaw (C : Committee) : SlotReadLaw C := by
  rintro st ⟨a, x⟩ hok
  rcases hc : st.cache (a, x) with _ | w
  · rw [lazySlot_run_none hc]
    by_cases hslack : x ∉ st.completed ∧ slackOf st x = some a
    · obtain ⟨T₁, hT₁, hcT₁⟩ : ∃ T, T ≠ a ∧ st.cache (T, x) = none := by
        rcases hok with h | h | h
        · exact absurd hc h
        · exact absurd h hslack.1
        · exact h
      obtain ⟨b, hb⟩ : ∃ b, slackOf (putSlot st a x 0) x = some b := by
        rw [slackOf_putSlot]
        exact Option.isSome_iff_exists.mp
          (List.find?_isSome.mpr ⟨T₁, Finset.mem_toList.mpr (Finset.mem_univ T₁), by simp [hcT₁, hT₁]⟩)
      have hb' : ∀ v, slackOf (putSlot st a x v) x = some b := fun v => by
        rw [slackOf_putSlot, ← slackOf_putSlot st a x 0, hb]
      have hpb := List.find?_some ((slackOf_putSlot st a x 0).symm.trans hb)
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hpb
      exact fillsAt_two (a := (a, x)) (b := (b, x)) st (putSlot st a x) (fun u => slotTable st u (a, x))
        (fun u B A => (programmed (Tsig.xor (Tsig.xor ((st.f x).getD ⟨0, 0⟩) (pairRestSum a b (rowLow st u x)))
          (lowHalf B)) A, programmed (lowHalf A) B)) (fun u => slack_bijective _) fun u A B =>
        ⟨(slack_table hc hslack.1 hslack.2 hpb.2 hb' hpb.1 u A B).1,
          by simp only [eagerOf, (slack_table hc hslack.1 hslack.2 hpb.2 hb' hpb.1 u A B).2]⟩
    · exact fillsAt_cell (a, x) st (putSlot st a x) (fun u => slotTable st u (a, x)) id
        (fun u v => by rw [slotTable_free hc hslack, Function.update_self]; rfl)
        fun u v => by simp only [eagerOf, slotTable_putSlot_free hc hslack]
  · rw [lazySlot_run_some hc]
    simp only [slotTable_cached hc]
    exact FillsAt.pure (fun u (z : HashOutput × LazyState C) => (z.1, eagerOf u z.2)) (w, st)

end ThresholdLeanXmss.Tprf

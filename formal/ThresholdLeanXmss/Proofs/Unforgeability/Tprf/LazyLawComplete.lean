module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyLawRead
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyCompletionRun

/-!
# Hop 4, the law of a completion, and the two hops

`completeLaw` proves `CompleteLaw C`. Then `lazyHop` proves `LazyHop C` with no hypothesis.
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

/-- The read of a term slot in the eager state. -/
def eagerSlot (k : C.Term × Point) : StateT (EagerState C) RomComp HashOutput :=
  StateT.mk fun e => Pure.pure (e.slots k, e)

/-- A read of a term other than the free term `b` keeps `b` free, and it is a fill. -/
theorem fillsOn_lazySlot (b : C.Term) (x : Point) {T : C.Term} (hTb : T ≠ b) :
    FillsOn (fun s : LazyState C => s.cache (b, x) = none) (fun _ s => s.cache (b, x) = none) eagerOf
      (lazySlot (T, x)) (eagerSlot (T, x)) := fun s hs =>
  ⟨slotReadLaw C s (T, x) (Or.inr (Or.inr ⟨b, Ne.symm hTb, hs⟩)), fun z hz => by
    rw [(lazySlot_spec _ s z hz).1]
    exact (Function.update_of_ne (fun h => hTb (congrArg Prod.fst h).symm) _ _).trans hs⟩

theorem eagerSlots_run (x : Point) : ∀ (l : List C.Term) (e : EagerState C),
    (l.mapM fun T => lowHalf <$> eagerSlot (T, x)).run e = Pure.pure (l.map fun T => lowHalf (e.slots (T, x)), e)
  | [], e => by simp
  | T :: l, e => by
    have ih := eagerSlots_run x l e
    simp only [eagerSlot] at ih ⊢
    simp [List.mapM_cons, ih]

/-- The reads of the terms other than the free term `b` are a fill. -/
theorem fillsAt_others (st : LazyState C) {b : C.Term} {x : Point} (hb : st.cache (b, x) = none) :
    FillsAt (fun u (z : List Digest × LazyState C) => (z.1, eagerOf u z.2))
      (((C.terms.filter (· ≠ b)).mapM fun T => lowHalf <$> lazySlot (T, x)).run st)
      (fun u => Pure.pure ((C.terms.filter (· ≠ b)).map fun T => lowHalf (slotTable st u (T, x)), eagerOf u st)) := by
  have h := (FillsOn.mapM (P := fun s : LazyState C => s.cache (b, x) = none) (ψ := eagerOf)
    (f₁ := fun T => lowHalf <$> lazySlot (T, x)) (f₂ := fun T => lowHalf <$> eagerSlot (T, x)) (C.terms.filter (· ≠ b))
    fun T hT => (fillsOn_lazySlot b x (by simpa using (List.mem_filter.mp hT).2)).map lowHalf) st hb |>.1
  simp only [eagerSlots_run] at h
  exact h

/-- The law of a completion holds from a state with `FFull`, in three cases.

- At a completed point the read of `f x` is a hit by `FFull`, and the state does not change.
- At an open point with no free term the completion only marks the point, and each slot of the point
  is cached.
- At an open point with a free term, the first free term `b` is the slack. Each read of another term
  keeps `b` free, so it is a fill by `slotReadLaw`. The last word `rest` is the cell `b` of the
  uniform table. The low half at `b` makes the sum of the row equal to `f x`. -/
theorem completeLaw (C : Committee) : CompleteLaw C := by
  intro st x hf
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp (hf x)
  simp only [lazyComplete, StateT.run_bind, lazyValue_run, hval, pure_bind, StateT.run_get]
  by_cases hx : x ∈ st.completed
  · simp only [hx, ↓reduceIte, StateT.run_pure]
    exact FillsAt.pure (fun u (z : Unit × LazyState C) => (z.1, eagerOf u z.2)) ((), st)
  simp only [hx, ↓reduceIte]
  split
  · next hfind =>
    rw [StateT.run_modify]
    have hsame : ∀ u, eagerOf u { st with completed := x :: st.completed } = eagerOf u st := fun u => by
      simp only [eagerOf, EagerState.mk.injEq, true_and, and_true]
      funext ⟨T, y⟩
      by_cases hy : y = x
      · subst hy
        have hT := List.find?_eq_none.mp hfind T (Finset.mem_toList.mpr (Finset.mem_univ T))
        obtain ⟨w, hw⟩ : ∃ w, st.cache (T, y) = some w := Option.ne_none_iff_exists'.mp (by simpa using hT)
        exact (slotTable_cached (s := { st with completed := y :: st.completed }) hw u).trans
          (slotTable_cached hw u).symm
      · exact slotTable_row (s₁ := { st with completed := x :: st.completed }) (s₂ := st) (u₁ := u) (u₂ := u)
          (fun _ => rfl) (by simp [hy]) rfl (fun _ => rfl) T
    have h := FillsAt.pure (fun u (z : Unit × LazyState C) => (z.1, eagerOf u z.2))
      ((), { st with completed := x :: st.completed })
    simp only [hsame] at h
    exact h
  · next b hfind =>
    have hb : st.cache (b, x) = none := by simpa using List.find?_some hfind
    rw [StateT.run_bind, show (fun u => (Pure.pure ((), eagerOf u st) : RomComp _)) = fun u =>
      Pure.pure ((C.terms.filter (· ≠ b)).map (fun T => lowHalf (slotTable st u (T, x))), eagerOf u st) >>=
        fun z : List Digest × EagerState C => (Pure.pure ((), z.2) : RomComp _) from funext fun u => by simp]
    refine (fillsAt_others st hb).bind_of_support fun z hz => ?_
    obtain ⟨hz1, hz2, hz3, hz4, hz5⟩ := mapM_slots_spec x _ st z hz
    obtain ⟨outs, s⟩ := z
    simp only at hz1 hz2 hz3 hz4 hz5 ⊢
    simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_modify, bind_assoc, pure_bind, monadLift_self]
    have hbs : s.cache (b, x) = none := (hz3 (b, x) (Or.inr (by simp))).trans hb
    have hcached : ∀ T, T ≠ b → ∃ w, s.cache (T, x) = some w := fun T hT => Option.isSome_iff_exists.mp
      (hz4 T (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ T), by simpa using hT⟩))
    have hslack : slackOf s x = some b := find?_of_le hfind (fun T h => by
      cases hT : st.cache (T, x) with
      | none => rfl
      | some w => simp [hz2 _ _ hT] at h) (by simp [hbs])
    have hsx : x ∉ s.completed := by rw [hz1]; exact hx
    have hfs : s.f = st.f := by rw [hz1]
    let sFin : HashOutput → LazyState C := fun v => { s with
      cache := Function.update s.cache (b, x) (some (programmed (outs.foldl Tsig.xor val) v)),
      completed := x :: s.completed }
    have hs : ∀ u v, eagerOf u (sFin v) = eagerOf (Function.update u (b, x) v) s := fun u v => by
      simp only [eagerOf, sFin, EagerState.mk.injEq, true_and, and_true]
      funext ⟨T, y⟩
      by_cases hy : y = x
      · rw [hy]
        by_cases hT : T = b
        · rw [hT]
          have hmap : outs = (C.terms.filter (· ≠ b)).map (rowLow s (Function.update u (b, x) v) x) := by
            rw [hz5]
            refine List.map_congr_left fun T' hT' => ?_
            obtain ⟨w, hw⟩ := hcached T' (by simpa using (List.mem_filter.mp hT').2)
            simp [rowLow, hw]
          rw [slotTable_cached (s := sFin v) (Function.update_self _ _ _) u, slotTable_slack hbs hsx hslack,
            Function.update_self, hfs, hval, Option.getD_some, hmap]
        · obtain ⟨w, hw⟩ := hcached T hT
          rw [slotTable_cached (s := sFin v) ((Function.update_of_ne (fun h => hT (congrArg Prod.fst h)) _ _).trans hw),
            slotTable_cached hw]
      · have hne : ∀ T' : C.Term, ((T', y) : C.Term × Point) ≠ (b, x) := fun T' h => hy (congrArg Prod.snd h)
        exact slotTable_row (s₁ := sFin v) (s₂ := s) (u₁ := u) (u₂ := Function.update u (b, x) v)
          (fun T' => Function.update_of_ne (hne T') _ _) (by simp [sFin, hy]) rfl
          (fun T' => (Function.update_of_ne (hne T') _ _).symm) T
    have key := fillsAt_cell (b, x) s sFin (fun _ => ()) (fun _ => ()) (fun _ _ => rfl) hs
    simp only [map_eq_bind_pure_comp, Function.comp_def] at key
    exact key

/-- Hop 4 holds. -/
theorem lazyHop (C : Committee) : LazyHop C := lazyHop_of_laws (slotReadLaw C) (completeLaw C)

end ThresholdLeanXmss.Tprf

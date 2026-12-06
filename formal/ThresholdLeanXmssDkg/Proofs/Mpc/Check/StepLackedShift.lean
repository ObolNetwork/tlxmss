module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepShift

/-!
# The shift of the reshare draws for each lacked term

`lackedShift` moves the draws of the lacked terms and the pair streams of two honest operators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P)

/-- **Shift of the terms that the coalition lacks.** Shift each unfilled draw by `ε T` and use the
same displacement on the pair stream between its carrier and the hub carrier. -/
def lackedShift (T₀ : C.Term) (ε : C.Term → ℕ → E) : KeyName C → ℕ → E
  | .parameter => fun _ => 0
  | .term T => fun g =>
      if ¬ KnownTo R.D.1 T ∧ T ∉ filledTerms K then ε T g else 0
  | .pair p => fun g =>
      ∑ T ∈ Finset.univ.filter fun T : C.Term => ¬ KnownTo R.D.1 T ∧ T ≠ T₀ ∧
        carrier K T ≠ carrier K T₀ ∧
        ((p.1.1 = carrier K T ∧ p.1.2 = carrier K T₀) ∨ (p.1.1 = carrier K T₀ ∧ p.1.2 = carrier K T)),
        ε T g

/-- `lackedShift` moves no draw of a key that the coalition knows. -/
theorem lackedShift_known (T₀ : C.Term) (hT₀ : ¬ KnownTo R.D.1 T₀) (ε : C.Term → ℕ → E)
    (n : KeyName C) (hn : ¬ Hidden R.D n) : lackedShift K R T₀ ε n = fun _ => 0 := by
  have honest : ∀ T, ¬ KnownTo R.D.1 T → carrier K T ∉ R.D.1 := fun T hT m =>
    hT ⟨_, m, carrier_held K T⟩
  cases n with
  | parameter => rfl
  | term T =>
    funext g
    have hk : KnownTo R.D.1 T := by simpa [Hidden] using hn
    simp [lackedShift, hk]
  | pair p =>
    funext g
    refine Finset.sum_eq_zero fun T hT => ?_
    obtain ⟨hl, _, _, hp⟩ := (Finset.mem_filter.1 hT).2
    exfalso
    apply hn
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ honest T hl, h2 ▸ honest T₀ hT₀⟩
    · exact ⟨h1 ▸ honest T₀ hT₀, h2 ▸ honest T hl⟩

private theorem pairOf_carriers (i j : C.Party) (h : i ≠ j) (a b : C.Party) :
    (((C.pairOf i j h).1.1 = a ∧ (C.pairOf i j h).1.2 = b) ∨
        ((C.pairOf i j h).1.1 = b ∧ (C.pairOf i j h).1.2 = a)) ↔
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  unfold Committee.pairOf
  split_ifs <;> simp only ; tauto

/-- With draws that differ by `lackedShift` and moves `ε` of the lacked terms with sum 0, the value
`u_i` moves by `ε` of the term that `i` fills when that term is lacked, and else it does not move. -/
private theorem reshareU_lackedShift [CharP E 2] (T₀ : C.Term) (ε : C.Term → ℕ → E) (ctx : Context C)
    (v : ℕ → E) (rL rR : PrssOutput C E) (g : ℕ)
    (sum0 : ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), ε T g = 0)
    (hT : ∀ T, rL.1 T g = rR.1 T g +
      if ctx.self ∈ C.holders T then lackedShift K R T₀ ε (.term T) g else 0)
    (hP : ∀ j (h : ctx.self ≠ j), rL.2 j g = rR.2 j g +
      lackedShift K R T₀ ε (.pair (C.pairOf ctx.self j h)) g) :
    reshareU K ctx v rL g = reshareU K ctx v rR g +
      if KnownTo R.D.1 (K.filled ctx.self) then 0 else ε (K.filled ctx.self) g := by
  set i := ctx.self with hi
  set h := carrier K T₀ with hh
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  -- The moves of the pair streams and of the unfilled terms of `i`.
  set S1 := ∑ T, if ¬ KnownTo R.D.1 T ∧ T ≠ T₀ ∧ carrier K T ≠ h ∧ (i = carrier K T ∨ i = h)
    then ε T g else 0 with hS1
  set S2 := ∑ T, if T ∉ filledTerms K ∧ K.owner T = i ∧ ¬ KnownTo R.D.1 T then ε T g else 0
    with hS2
  have e1 : ∑ j ∈ Finset.univ.erase i, rL.2 j g = ∑ j ∈ Finset.univ.erase i, rR.2 j g + S1 := by
    have pair : ∀ j (hij : i ≠ j), lackedShift K R T₀ ε (.pair (C.pairOf i j hij)) g =
        ∑ T, if ¬ KnownTo R.D.1 T ∧ T ≠ T₀ ∧ carrier K T ≠ h ∧
          ((i = carrier K T ∧ j = h) ∨ (i = h ∧ j = carrier K T)) then ε T g else 0 :=
      fun j hij => by
        simp only [lackedShift, Finset.sum_filter, pairOf_carriers, hh]
    have inner : ∀ T, (∑ j ∈ Finset.univ.erase i, if ¬ KnownTo R.D.1 T ∧ T ≠ T₀ ∧
        carrier K T ≠ h ∧ ((i = carrier K T ∧ j = h) ∨ (i = h ∧ j = carrier K T))
        then ε T g else 0) =
        if ¬ KnownTo R.D.1 T ∧ T ≠ T₀ ∧ carrier K T ≠ h ∧ (i = carrier K T ∨ i = h)
        then ε T g else 0 := fun T => by
      by_cases hc : ¬ KnownTo R.D.1 T ∧ T ≠ T₀ ∧ carrier K T ≠ h
      · obtain ⟨hl, hne, hch⟩ := hc
        have pick : ∀ q, q ≠ i → (∑ j ∈ Finset.univ.erase i, if j = q then ε T g else 0) = ε T g :=
          fun q hq => by rw [Finset.sum_ite_eq']; simp [Finset.mem_erase, hq]
        by_cases hiT : i = carrier K T
        · have hih : i ≠ h := hiT ▸ hch
          rw [ite_eq_left ⟨hl, hne, hch, Or.inl hiT⟩]
          refine (Finset.sum_congr rfl fun j _ => ?_).trans (pick h (Ne.symm hih))
          by_cases hj : j = h
          · rw [ite_eq_left ⟨hl, hne, hch, Or.inl ⟨hiT, hj⟩⟩, ite_eq_left hj]
          · rw [ite_eq_right fun c => ?_, ite_eq_right hj]
            rcases c.2.2.2 with ⟨_, e⟩ | ⟨e, _⟩
            · exact hj e
            · exact hih e
        · by_cases hih : i = h
          · rw [ite_eq_left ⟨hl, hne, hch, Or.inr hih⟩]
            refine (Finset.sum_congr rfl fun j _ => ?_).trans (pick (carrier K T) (Ne.symm hiT))
            by_cases hj : j = carrier K T
            · rw [ite_eq_left ⟨hl, hne, hch, Or.inr ⟨hih, hj⟩⟩, ite_eq_left hj]
            · rw [ite_eq_right fun c => ?_, ite_eq_right hj]
              rcases c.2.2.2 with ⟨e, _⟩ | ⟨_, e⟩
              · exact hiT e
              · exact hj e
          · rw [ite_eq_right fun c => c.2.2.2.elim hiT hih]
            exact Finset.sum_eq_zero fun j _ =>
              ite_eq_right fun c => c.2.2.2.elim (fun e => hiT e.1) fun e => hih e.1
      · rw [ite_eq_right fun c => hc ⟨c.1, c.2.1, c.2.2.1⟩]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun c => hc ⟨c.1, c.2.1, c.2.2.1⟩
    rw [hS1, ← Finset.sum_congr rfl fun T _ => inner T, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [hP j hij, pair j hij]
  have e2 : ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i), rL.1 T g =
      ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i), rR.1 T g + S2 := by
    rw [hS2, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T => T ∉ filledTerms K ∧ K.owner T = i) (fun T => if T ∉ filledTerms K ∧ K.owner T = i ∧
        ¬ KnownTo R.D.1 T then ε T g else 0)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun T => ¬ (T ∉ filledTerms K ∧ K.owner T = i))
      fun T hmem => ite_eq_right fun h => (Finset.mem_filter.1 hmem).2 ⟨h.1, h.2.1⟩, add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hmem => ?_
    obtain ⟨hf, ho⟩ := (Finset.mem_filter.1 hmem).2
    rw [hT T, ite_eq_left (ho ▸ K.owner_held T)]
    by_cases hl : KnownTo R.D.1 T <;> simp [lackedShift, hl, hf, ho]
  -- The moves of the pair streams are the moves of the lacked terms that `i` carries.
  have lacked0 : ∑ T, (if ¬ KnownTo R.D.1 T then ε T g else 0) = 0 := by
    rw [← Finset.sum_filter]; exact sum0
  have hC : S1 = ∑ T, if ¬ KnownTo R.D.1 T ∧ carrier K T = i then ε T g else 0 := by
    by_cases hih : i = h
    · have s1 : S1 = ∑ T, if ¬ KnownTo R.D.1 T ∧ carrier K T ≠ h then ε T g else 0 :=
        Finset.sum_congr rfl fun T _ => by
          by_cases hT0 : T = T₀
          · subst hT0; simp [hh]
          · simp [hT0, hih]
      have split : (∑ T, if ¬ KnownTo R.D.1 T ∧ carrier K T ≠ h then ε T g else 0) +
          (∑ T, if ¬ KnownTo R.D.1 T ∧ carrier K T = h then ε T g else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl fun T _ => ?_).trans lacked0
        by_cases hl : KnownTo R.D.1 T <;> by_cases hc : carrier K T = h <;> simp [hl, hc]
      rw [s1, ← hih] at *
      linear_combination split - (∑ T, if ¬ KnownTo R.D.1 T ∧ carrier K T = i then ε T g else 0) *
        two
    · refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hiT : carrier K T = i
      · have hT0 : T ≠ T₀ := fun e => hih (hiT ▸ e ▸ hh)
        simp [hiT, hT0, hih]
      · simp [hiT, Ne.symm hiT, hih]
  -- The carrier accounts for its filled term and the unfilled terms that it owns.
  have hD : (∑ T, if ¬ KnownTo R.D.1 T ∧ carrier K T = i then ε T g else 0) =
      (if KnownTo R.D.1 (K.filled i) then 0 else ε (K.filled i) g) + S2 := by
    have point : ∀ T, (if ¬ KnownTo R.D.1 T ∧ carrier K T = i then ε T g else 0) =
        (if T = K.filled i then (if KnownTo R.D.1 T then 0 else ε T g) else 0) +
          if T ∉ filledTerms K ∧ K.owner T = i ∧ ¬ KnownTo R.D.1 T then ε T g else 0 := fun T => by
      by_cases hT : T ∈ filledTerms K
      · obtain ⟨f, _, rfl⟩ := Finset.mem_map.1 hT
        rw [carrier_filled]
        by_cases hf : f = i
        · rw [hf] at hT ⊢
          by_cases hl : KnownTo R.D.1 (K.filled i) <;> simp [hl, hT]
        · have hne : K.filled f ≠ K.filled i := fun e => hf (K.filled.injective e)
          simp [hf, hne, hT]
      · rw [carrier_unfilled K T hT]
        have hne : T ≠ K.filled i := fun e => hT (e ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i))
        by_cases hl : KnownTo R.D.1 T <;> simp [hl, hT, hne, and_comm]
    rw [Finset.sum_congr rfl fun T _ => point T, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [hS2]
  unfold reshareU
  rw [e1, e2, hC, hD]
  linear_combination S2 * two

/-- **Two shifts of the reshare draws.** When the draws differ by `δ` plus `lackedShift ε` with
moves of sum 0, and the coalition holds the filled term of the operator, the value `u_i` is the
value with the draws shifted by `δ` alone. -/
theorem reshareU_add_lackedShift [CharP E 2] (T₀ : C.Term) (ε : C.Term → ℕ → E)
    (δ : KeyName C → ℕ → E) (ctx : Context C) (v : ℕ → E) (rL rR : PrssOutput C E) (g : ℕ)
    (sum0 : ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), ε T g = 0)
    (hK : KnownTo R.D.1 (K.filled ctx.self))
    (hT : ∀ T, rL.1 T g = rR.1 T g +
      if ctx.self ∈ C.holders T then δ (.term T) g + lackedShift K R T₀ ε (.term T) g else 0)
    (hP : ∀ j (h : ctx.self ≠ j), rL.2 j g = rR.2 j g +
      (δ (.pair (C.pairOf ctx.self j h)) g + lackedShift K R T₀ ε (.pair (C.pairOf ctx.self j h)) g)) :
    reshareU K ctx v rL g =
      reshareU K ctx v ((fun T g' => rR.1 T g' + if ctx.self ∈ C.holders T then δ (.term T) g' else 0),
        fun j g' => rR.2 j g' + if h : ctx.self = j then 0 else δ (.pair (C.pairOf ctx.self j h)) g') g := by
  rw [reshareU_lackedShift K R T₀ ε ctx v rL _ g sum0 (fun T => ?_) (fun j h => ?_), ite_eq_left hK,
    add_zero]
  · rw [hT T]
    dsimp only
    split_ifs <;> ring
  · rw [hP j h]
    dsimp only
    rw [dite_eq_right h]
    ring

/-- The draws of operator `i` that are the shift `δ` of each held term and of each pair of `i`. -/
def drawsOfShift (i : C.Party) (δ : KeyName C → ℕ → E) : PrssOutput C E :=
  (fun T g => if i ∈ C.holders T then δ (.term T) g else 0,
    fun j g => if h : i = j then 0 else δ (.pair (C.pairOf i j h)) g)

/-- **The move of `u_i` under two shifts.** When the draws differ by `δ` plus `lackedShift ε` with
moves of sum 0, the value `u_i` moves by `u_i` of the difference of the values with the draws
`drawsOfShift δ`, plus the move of the filled term of `i` when that term is lacked. -/
theorem reshareU_sub_shift [CharP E 2] (T₀ : C.Term) (ε : C.Term → ℕ → E)
    (δ : KeyName C → ℕ → E) (ctx : Context C) (vL vR : ℕ → E) (rL rR : PrssOutput C E) (g : ℕ)
    (sum0 : ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), ε T g = 0)
    (hT : ∀ T, rL.1 T g = rR.1 T g +
      if ctx.self ∈ C.holders T then δ (.term T) g + lackedShift K R T₀ ε (.term T) g else 0)
    (hP : ∀ j (h : ctx.self ≠ j), rL.2 j g = rR.2 j g +
      (δ (.pair (C.pairOf ctx.self j h)) g + lackedShift K R T₀ ε (.pair (C.pairOf ctx.self j h)) g)) :
    reshareU K ctx vL rL g - reshareU K ctx vR rR g =
      reshareU K ctx (fun g => vL g - vR g) (drawsOfShift ctx.self δ) g +
        if KnownTo R.D.1 (K.filled ctx.self) then 0 else ε (K.filled ctx.self) g := by
  rw [reshareU_lackedShift K R T₀ ε ctx vL rL
    ((fun T g' => rR.1 T g' + if ctx.self ∈ C.holders T then δ (.term T) g' else 0),
      fun j g' => rR.2 j g' + if h : ctx.self = j then 0 else δ (.pair (C.pairOf ctx.self j h)) g')
    g sum0 (fun T => ?_) (fun j h => ?_)]
  · simp only [reshareU, drawsOfShift, Finset.sum_add_distrib]
    ring
  · rw [hT T]
    dsimp only
    split_ifs <;> ring
  · rw [hP j h]
    dsimp only
    rw [dite_eq_right h]
    ring

/-- `u_i` reads only the operator of its context. -/
theorem reshareU_eq_of_self (ctx ctx' : Context C) (h : ctx.self = ctx'.self) (v : ℕ → E)
    (r : PrssOutput C E) : reshareU K ctx v r = reshareU K ctx' v r := by
  unfold reshareU
  rw [h]

end ThresholdLeanXmss.Mpc

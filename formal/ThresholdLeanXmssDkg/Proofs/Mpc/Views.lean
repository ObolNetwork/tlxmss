module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Instr
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Collision probability for distinct views

The difference of the encoded views is a nonzero multilinear polynomial. The Schwartz-Zippel
bound limits collisions under uniform field weights.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open Finset

variable {E : Type} [Field E]

/-- The bits of position `k` below `d` give the exponents of its monomial. -/
private def bitMonomial (d k : ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun b => if k.testBit b then 1 else 0

private theorem bitMonomial_injOn {d k k' : ℕ} (hk : k < 2 ^ d) (hk' : k' < 2 ^ d)
    (h : bitMonomial d k = bitMonomial d k') : k = k' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · have := congrArg (fun f => f ⟨i, hi⟩) h
    simp only [bitMonomial, Finsupp.equivFunOnFinite_symm_apply_apply] at this
    cases hki : k.testBit i <;> cases hki' : k'.testBit i <;> simp_all
  · have hd : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- The polynomial with the coefficient `c k` at the monomial of each position `k < L`. -/
private def viewPoly (d L : ℕ) (c : ℕ → E) : MvPolynomial (Fin d) E :=
  ∑ k ∈ range L, MvPolynomial.monomial (bitMonomial d k) (c k)

private theorem eval_viewPoly (d L : ℕ) (c : ℕ → E) (r : Fin d → E) :
    MvPolynomial.eval r (viewPoly d L c) =
      ∑ k ∈ range L, c k * ∏ b : Fin d, if k.testBit b then r b else 1 := by
  simp only [viewPoly, map_sum, MvPolynomial.eval_monomial]
  refine sum_congr rfl fun k _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  refine prod_congr rfl fun b _ => ?_
  simp only [bitMonomial, Finsupp.equivFunOnFinite_symm_apply_apply]
  by_cases hb : k.testBit b <;> simp [hb]

private theorem coeff_viewPoly {d L k : ℕ} (c : ℕ → E) (hL : L ≤ 2 ^ d) (hk : k < L) :
    (viewPoly d L c).coeff (bitMonomial d k) = c k := by
  simp only [viewPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [sum_eq_single k]
  · simp
  · intro k' hk' ne
    split_ifs with h
    · exact absurd (bitMonomial_injOn (by simp at hk'; omega) (by omega) h) ne
    · rfl
  · intro h
    exact absurd (mem_range.2 hk) h

private theorem totalDegree_viewPoly (d L : ℕ) (c : ℕ → E) : (viewPoly d L c).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ b : Fin d, bitMonomial d k b ≤ ∑ _b : Fin d, 1 :=
        sum_le_sum fun b _ => by
          simp only [bitMonomial, Finsupp.equivFunOnFinite_symm_apply_apply]
          split_ifs <;> simp
    _ = d := by simp

/-- Two different views of one length `L ≤ 2 ^ d` have the same value for at most the fraction
`d / |E|` of the weights (the Schwartz-Zippel lemma for a multilinear polynomial). -/
private theorem viewValue_collision [Fintype E] [DecidableEq E] [Algebra Bit E] {d : ℕ}
    (h h' : List Bit) (length : h.length = h'.length)
    (short : h.length ≤ 2 ^ d) (ne : h ≠ h') :
    (#{r ∈ (univ : Finset (Fin d → E)) | viewValue r h = viewValue r h'} : ℚ≥0) /
        (Fintype.card E ^ d : ℚ≥0) ≤ d / Fintype.card E := by
  set c : ℕ → E := fun k => algebraMap Bit E (h.getD k 0) - algebraMap Bit E (h'.getD k 0)
  have value : ∀ r : Fin d → E, viewValue r h - viewValue r h' =
      MvPolynomial.eval r (viewPoly d h.length c) := by
    intro r
    rw [eval_viewPoly, viewValue, viewValue, ← length, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [sub_mul]
  obtain ⟨k, hk, hne⟩ : ∃ k < h.length, h.getD k 0 ≠ h'.getD k 0 := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact ne (List.ext_getElem length fun k h1 h2 => by
      have := hall k h1
      rwa [← List.getElem_eq_getD 0, ← List.getElem_eq_getD 0] at this)
  have nonzero : viewPoly d h.length c ≠ 0 := by
    intro hz
    have := coeff_viewPoly (d := d) c short hk
    rw [hz] at this
    have zero : c k = 0 := by simpa using this.symm
    exact hne ((algebraMap Bit E).injective (sub_eq_zero.1 zero))
  have sz := MvPolynomial.schwartz_zippel_totalDegree nonzero (univ : Finset E)
  rw [Fintype.piFinset_univ, card_univ] at sz
  have filter : (univ.filter fun r : Fin d → E => viewValue r h = viewValue r h') =
      univ.filter fun r => MvPolynomial.eval r (viewPoly d h.length c) = 0 := by
    ext r
    simp only [mem_filter, mem_univ, true_and, ← value, sub_eq_zero]
  rw [filter]
  refine sz.trans ?_
  gcongr
  exact_mod_cast totalDegree_viewPoly d h.length c

open ENNReal in
/-- With `d` weights there are `2 ^ d` multilinear monomials. For distinct equal-length views
that fit this encoding, Schwartz-Zippel bounds the collision probability by `d / |E|`. -/
theorem prEvent_viewValue_eq_le [Fintype E] [DecidableEq E] [Algebra Bit E] {d : ℕ}
    [SampleableType (Fin d → E)] (h h' : List Bit) (length : h.length = h'.length)
    (short : h.length ≤ 2 ^ d) (ne : h ≠ h') :
    Pr{let r ← $ᵗ (Fin d → E)}[viewValue r h = viewValue r h'] ≤
      (d : ℝ≥0∞) / Fintype.card E := by
  have bound := viewValue_collision (E := E) h h' length short ne
  have pos : 0 < Fintype.card E := Fintype.card_pos
  set k := #{r ∈ (univ : Finset (Fin d → E)) | viewValue r h = viewValue r h'}
  have count : k * Fintype.card E ≤ d * Fintype.card E ^ d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at bound
    exact_mod_cast bound
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fun, Fintype.card_fin]
  have q0 : (Fintype.card E : ℝ≥0∞) ≠ 0 := by exact_mod_cast pos.ne'
  have qd0 : (Fintype.card E : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ q0
  calc ((univ.filter fun r : Fin d → E => viewValue r h = viewValue r h').card : ℝ≥0∞) /
        ((Fintype.card E ^ d : ℕ) : ℝ≥0∞)
      = (k * Fintype.card E : ℝ≥0∞) / ((Fintype.card E : ℝ≥0∞) ^ d * Fintype.card E) := by
        rw [ENNReal.mul_div_mul_right _ _ q0 (ENNReal.natCast_ne_top _)]
        push_cast
        rfl
    _ ≤ (d * Fintype.card E ^ d : ℝ≥0∞) / ((Fintype.card E : ℝ≥0∞) ^ d * Fintype.card E) :=
        ENNReal.div_le_div_right (by exact_mod_cast count) _
    _ = (d : ℝ≥0∞) / Fintype.card E := by
        rw [mul_comm (d : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ qd0 (by simp)]

end ThresholdLeanXmss.Mpc

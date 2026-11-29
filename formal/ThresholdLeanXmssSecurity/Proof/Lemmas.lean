module

public import ThresholdLeanXmssSecurity.Base.Functionalities
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.LinearAlgebra.Lagrange
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.Sum

@[expose] public section

/-!
# The steps of the proofs

The intermediate results of the cited papers, each named after its source. The proofs of
`ThresholdLeanXmss/Statement.lean` combine them as follows.

* The key generation follows GS20, Theorem 2.
* Its building-block steps are `F_rand` from PRSS (CDI05), the reshare (GS20, Lemma 4) and the coin (GS20,
  Lemma 3).
* Its check steps are the digests (CGH+18, Protocol 3.3), the check (GS20, Lemmas 8 to 11), the word
  weights of `src/dkg/check.rs`, and the slice steps (Gruen 2024). The challenges come from
  `E \ {0, 1}`, so a step with at most two bad challenges fails with probability at most
  `2 / (|E| - 2)`.
* The outputs open as in MPClan, App. B. The seed generation adds the extraction and programming of CDG+18.
* The signing follows the proof of leanVM, with the hidden keys in place of its seed (the signing
  plan in the module docstring of `ThresholdLeanXmssSecurity.lean`).
-/

open OracleComp OracleSpec HashSig LeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

open ThresholdLeanXmss

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

/-- Uniform sampling of the check field. -/
@[reducible] def sampleableField : SampleableType E := SampleableType.ofFintype E

attribute [local instance] sampleableField

/-! ## Terms and quorums -/

theorem quorum_sdiff_term_nonempty (J : C.Quorum) (T : C.Term) : (J.1 \ T.1).Nonempty := by
  rw [← Finset.card_pos]
  have h := Finset.le_card_sdiff T.1 J.1
  have := C.one_le_t
  rw [J.2, T.2] at h
  omega

/-- A coalition lacks a term (PRAWNS, Section 5, second key fact, and CDI05, Section 3). -/
theorem prawns_coalition_lacks_term (D : C.Coalition) : ∃ T : C.Term, ∀ j ∈ D.1, j ∉ C.holders T := by
  obtain ⟨T, hDT, hT⟩ := Finset.exists_superset_card_eq D.2
    (by simp [Committee.n]; omega)
  exact ⟨⟨T, hT⟩, fun j hj => by simpa [Committee.holders] using hDT hj⟩

theorem mem_terms (T : C.Term) : T ∈ C.terms := Finset.mem_toList.2 (Finset.mem_univ T)

/-- A fixed term, the first `t - 1` operators. -/
def someTerm (C : Committee) : C.Term :=
  ⟨Finset.univ.filter fun l : C.Party => l.val < C.t - 1, by
    rw [Fin.card_filter_val_lt]; simp only [Committee.n]; omega⟩

theorem lackedTerm_empty : ∃ T, lackedTerm (C := C) ∅ = some T := by
  have ht := C.one_le_t
  let T : C.Term := ⟨Finset.univ.filter fun l : C.Party => l.val < C.t - 1, by
    rw [Fin.card_filter_val_lt]; simp only [Committee.n]; omega⟩
  have hsome : (lackedTerm (C := C) ∅).isSome := by
    unfold lackedTerm
    rw [List.find?_isSome]
    exact ⟨T, by simp [Committee.terms], by simp [KnownTo]⟩
  exact Option.isSome_iff_exists.mp hsome

theorem card_term (C : Committee) : Fintype.card C.Term = C.n.choose (C.t - 1) := by
  convert Fintype.card_finset_len (α := C.Party) (C.t - 1)
  simp

theorem card_pair_le (C : Committee) : Fintype.card C.Pair ≤ C.n.choose 2 := by
  have hc := Sym2.card_subtype_not_diag (α := C.Party)
  rw [Fintype.card_fin] at hc
  rw [← hc]
  let f (p : C.Pair) : {a : Sym2 C.Party // ¬ a.IsDiag} :=
    ⟨Sym2.mk p.1.1 p.1.2, fun hd => p.2.ne (Sym2.mk_isDiag_iff.mp hd)⟩
  apply Fintype.card_le_of_injective f
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  rcases Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h) with he | he
  · exact Subtype.ext he
  · change p = q.swap at he
    subst p
    exact (lt_asymm hp hq).elim

/-! ## Sharings -/

omit [Fintype E] [DecidableEq E] in
theorem charTwo : CharP E 2 := charP_of_injective_algebraMap (algebraMap Bit E).injective 2

omit [Fintype E] [DecidableEq E] in
open Polynomial in
/-- `Conv` of a replicated sharing is a Shamir sharing of degree `t - 1` of the same value (CDI05,
Section 4). -/
theorem cdi05_conv_correct [CharP E 2] (K : Constants C E) (x : C.Term → E) :
    ∃ V : Polynomial E, V.natDegree ≤ C.t - 1 ∧ V.eval 0 = ∑ T, x T ∧
      ∀ i, conv K (localContext i) (fun T _ => x T) 0 = V.eval (K.point i) := by
  classical
  refine ⟨∑ T, Polynomial.C (x T) * ∏ j ∈ T.1, (X + Polynomial.C (K.point j)) * Polynomial.C (K.point j)⁻¹,
    ?_, ?_, fun i => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun T _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    calc ∑ j ∈ T.1, ((X + Polynomial.C (K.point j)) * Polynomial.C (K.point j)⁻¹).natDegree
        ≤ ∑ _j ∈ T.1, 1 := Finset.sum_le_sum (f := fun j =>
          ((X + Polynomial.C (K.point j)) * Polynomial.C (K.point j)⁻¹).natDegree) fun j _ =>
          (natDegree_mul_C_le _ _).trans (natDegree_X_add_C _).le
      _ = C.t - 1 := by simp [T.2]
  · simp [eval_finsetSum, eval_prod, K.point_ne_zero]
  · simp only [conv, psi, localContext, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add,
      eval_X, ← div_eq_mul_inv]
    refine (Finset.sum_filter (fun T : C.Term => i ∈ C.holders T) _).trans ?_
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with hi
    · ring
    · have hiT : i ∈ T.1 := by simpa [Committee.holders] using hi
      rw [Finset.prod_eq_zero hiT (by rw [CharTwo.add_self_eq_zero, zero_div]), mul_zero]

omit [Fintype E] [DecidableEq E] in
theorem sum_sum_pairs {R : Type} [AddCommMonoid R] (K : Constants C E)
    (f : C.Term × C.Term → R) : ∑ i, ∑ AB ∈ K.pairs i, f AB = ∑ AB, f AB := by
  classical
  have h : ∀ i, ∑ AB ∈ K.pairs i, f AB = ∑ AB, if AB ∈ K.pairs i then f AB else 0 := fun i => by
    rw [← Finset.sum_filter]; congr 1; ext; simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun AB _ => ?_
  obtain ⟨i, hi, hunique⟩ := K.pairs_unique AB
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun hj' => hj (hunique j hj')) (by simp)]
  exact ite_eq_left hi

omit [Fintype E] [DecidableEq E] [Algebra Bit E] in
open Polynomial in
theorem Lagrange.eval_basis_eq_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (v : ι → E) (i : ι)
    (x : E) : (Lagrange.basis s v i).eval x = ∏ j ∈ s.erase i, (x - v j) / (v i - v j) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  exact Finset.prod_congr rfl fun _ _ => by rw [div_eq_inv_mul]

omit [Fintype E] [DecidableEq E] in
open Polynomial in
theorem sum_lagrangeAll_mul_eval [CharP E 2] (K : Constants C E) (P : Polynomial E)
    (hP : P.natDegree ≤ C.n - 1) : ∑ i, lagrangeAll K i * P.eval (K.point i) = P.eval 0 := by
  have hn : 1 ≤ C.n := by have := C.one_le_t; simp only [Committee.n]; omega
  have hdeg : P.degree < (univ : Finset C.Party).card := by
    rw [card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le hP).trans_lt (by exact_mod_cast (by omega : C.n - 1 < C.n))
  conv_rhs => rw [Lagrange.eq_interpolate K.point.injective.injOn hdeg]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    Lagrange.eval_basis_eq_prod, lagrangeAll]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zero_sub, CharTwo.neg_eq, CharTwo.sub_eq_add, add_comm]

/-! ## The check -/

omit [Fintype E] [DecidableEq E] in
/-- A nonzero word of bit differences keeps a nonzero weight, because the weights `x^q` are linearly
independent over `F_2` (`src/dkg/check.rs`). -/
theorem check_word_weight_ne_zero (K : Constants C E) (b : Fin (2 ^ wordBits) → Bit) (hb : b ≠ 0) :
    ∑ q, b q • K.weight q ≠ 0 := by
  intro h
  exact hb (funext fun q => Fintype.linearIndependent_iff.mp K.weight_independent b h q)

omit [Algebra Bit E] in
theorem card_filter_quadratic_eq_zero_le_two (c₀ c₁ c₂ : E) (h : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    (univ.filter fun ρ : E => c₀ + c₁ * ρ + c₂ * ρ ^ 2 = 0).card ≤ 2 := by
  let p : Polynomial E := .C c₀ + .C c₁ * .X + .C c₂ * .X ^ 2
  have hp : p ≠ 0 := by
    intro h0
    have h0' := fun n => congrArg (fun q : Polynomial E => q.coeff n) h0
    have e0 := h0' 0
    have e1 := h0' 1
    have e2 := h0' 2
    simp [p, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at e0 e1 e2
    rcases h with h | h | h <;> simp_all
  have hdeg : p.natDegree ≤ 2 := by
    simp only [p]
    compute_degree!
  calc (univ.filter fun ρ : E => c₀ + c₁ * ρ + c₂ * ρ ^ 2 = 0).card
      = (univ.filter fun ρ : E => p.eval ρ = 0).card := by
        congr 1; apply filter_congr; intro ρ _; simp [p]
    _ ≤ p.roots.toFinset.card := by
        apply card_le_card
        intro ρ hρ
        simp only [mem_filter] at hρ
        simpa [Multiset.mem_toFinset, Polynomial.mem_roots hp] using hρ.2
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ 2 := hdeg

omit [Algebra Bit E] in
theorem card_filter_le_two_of_quadratic {P : E → Prop} [DecidablePred P] (c₀ c₁ c₂ : E)
    (h : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) (hP : ∀ ρ, P ρ → c₀ + c₁ * ρ + c₂ * ρ ^ 2 = 0) :
    (univ.filter P).card ≤ 2 :=
  (card_le_card fun ρ hρ => by simp only [mem_filter] at hρ ⊢; exact ⟨hρ.1, hP ρ hρ.2⟩).trans
    (card_filter_quadratic_eq_zero_le_two c₀ c₁ c₂ h)

omit [Algebra Bit E] in
/-- A slice step keeps a wrong claim wrong for all but two challenges. It keeps the slice coin `c`
out of `x`, so the claim is `D = t(0) + c t(1)` for the quadratic `t(X) = t₀ + t₁ X + t₂ X²` of the
folded inner product. The step reshares `t(0)` and the leading coefficient with additive errors and
interpolates `t(r)` at `0`, `1` and `∞` (Gruen 2024, and `doc/dkg.md` 3.3). -/
theorem gruen_slice_step [CharP E 2] (c D t₀ t₁ t₂ e₀ eInf : E) (hc : c ≠ 0)
    (hwrong : D ≠ t₀ + c * (t₀ + t₁ + t₂)) :
    (univ.filter fun r : E =>
      (1 + r) * (t₀ + e₀) + r * ((D + (t₀ + e₀)) / c) + r * (1 + r) * (t₂ + eInf) =
        t₀ + t₁ * r + t₂ * r ^ 2).card ≤ 2 := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  apply card_filter_le_two_of_quadratic e₀ (t₀ + e₀ + (D + (t₀ + e₀)) / c + t₂ + eInf - t₁) eInf
  · by_contra! h
    obtain ⟨h0, h1, h2⟩ := h
    subst h0 h2
    apply hwrong
    field_simp at h1
    linear_combination h1 - t₀ * two - c * t₀ * two - c * t₂ * two
  · intro r h
    linear_combination h

section Weights

open MvPolynomial

/-- `X_j` for `j < d`, else `0`, so `eval τ` gives `τ.getD j 0`. -/
def coinVariable (d j : ℕ) : MvPolynomial (Fin d) E := if h : j < d then X ⟨j, h⟩ else 0

omit [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem eval_coinVariable (d j : ℕ) (τ : Fin d → E) :
    eval τ (coinVariable d j) = (List.ofFn τ).getD j 0 := by
  unfold coinVariable
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

/-- `coinProduct` with variables in place of the coins. -/
def coinProductPoly (d offset width a : ℕ) : MvPolynomial (Fin d) E :=
  ∏ b ∈ range width, if a.testBit b then coinVariable d (offset + b) else 1

omit [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem eval_coinProductPoly (d offset width a : ℕ) (τ : Fin d → E) :
    eval τ (coinProductPoly d offset width a) = coinProduct (List.ofFn τ) offset width a := by
  simp [coinProductPoly, coinProduct, map_prod, apply_ite, eval_coinVariable]

/-- The exponent of `X_j` for `j < d`. -/
def coinExponent (d j : ℕ) : Fin d →₀ ℕ := if h : j < d then Finsupp.single ⟨j, h⟩ 1 else 0

/-- The exponent of `coinProductPoly`. -/
def coinProductExponent (d offset width a : ℕ) : Fin d →₀ ℕ :=
  ∑ b ∈ range width, if a.testBit b then coinExponent d (offset + b) else 0

omit [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem coinProductPoly_eq_monomial (d offset width a : ℕ) (hd : offset + width ≤ d) :
    coinProductPoly (E := E) d offset width a = monomial (coinProductExponent d offset width a) 1 := by
  rw [coinProductExponent, monomial_sum_one]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hb : offset + b < d := by simp at hb; omega
  split_ifs
  · simp [coinVariable, coinExponent, hb, X]
  · simp

theorem coinProductExponent_apply (d offset width a : ℕ) (i : Fin d) :
    coinProductExponent d offset width a i =
      if offset ≤ i.val ∧ i.val < offset + width ∧ a.testBit (i.val - offset) then 1 else 0 := by
  simp only [coinProductExponent, Finsupp.finsetSum_apply]
  have hterm : ∀ b, (if a.testBit b then coinExponent d (offset + b) else 0) i =
      if a.testBit b ∧ offset + b = i.val then 1 else 0 := by
    intro b
    by_cases hab : a.testBit b
    · by_cases hbi : offset + b = i.val
      · simp [coinExponent, hab, hbi, i.2]
      · simp only [coinExponent, hab, ite_true, hbi, and_false, ite_false]
        split_ifs with h
        · rw [Finsupp.single_apply, ite_eq_right]; intro hc; exact hbi (by rw [← hc])
        · rfl
    · simp [hab]
  simp_rw [hterm]
  by_cases hmem : offset ≤ i.val ∧ i.val < offset + width
  · rw [Finset.sum_eq_single_of_mem (i.val - offset) (by simp; omega)]
    · by_cases hbit : a.testBit (i.val - offset) <;> simp [hbit, hmem]
    · intro b _ hb; rw [ite_eq_right]; omega
  · rw [Finset.sum_eq_zero, ite_eq_right (by tauto)]
    intro b hb; simp at hb; rw [ite_eq_right]; omega

theorem coinProductExponent_injective (d : ℕ) {a a' : ℕ} (ha : a < 2 ^ d) (ha' : a' < 2 ^ d)
    (h : coinProductExponent d 0 d a = coinProductExponent d 0 d a') : a = a' := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < d
  · have := congrArg (· ⟨j, hj⟩) h
    simp only [coinProductExponent_apply, Nat.sub_zero, zero_le, zero_add, hj, true_and] at this
    cases hb : a.testBit j <;> cases hb' : a'.testBit j <;> simp_all
  · have hle : 2 ^ d ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hle), Nat.testBit_lt_two_pow (ha'.trans_le hle)]

omit [Algebra Bit E] in
/-- The de-linearization keeps a wrong tuple, except with probability `s / (|E| - 1) + (d - s) / |E|`
over its coins. The weight `τ^a` of word `a < 2^d` is multilinear in the `d` coins. The first `s`
coins are the slice coins, which are nonzero because the check aborts on a zero slice coin, and the
expansion draws the other coins from all of `E` (GS20, Lemma 8, with the multilinear weights of the
prototype and Schwartz and Zippel). -/
theorem gs20_lemma8_delinearization (s d : ℕ) (hs : s ≤ d) (δ : ℕ → E) (hδ : ∃ a < 2 ^ d, δ a ≠ 0) :
    ((univ.filter fun τ : (Fin s → {c : E // c ≠ 0}) × (Fin (d - s) → E) =>
        ∑ a ∈ range (2 ^ d), coinProduct (List.ofFn (fun b => (τ.1 b).1) ++ List.ofFn τ.2) 0 d a * δ a = 0).card : ℝ) /
      ((Fintype.card E - 1 : ℝ) ^ s * (Fintype.card E : ℝ) ^ (d - s)) ≤
      s / (Fintype.card E - 1 : ℝ) + (d - s : ℕ) / (Fintype.card E : ℝ) := by
  classical
  set N := Fintype.card E
  have hN : 1 < N := Fintype.one_lt_card
  let e := fun a => coinProductExponent d 0 d a
  let P : MvPolynomial (Fin d) E := ∑ a ∈ range (2 ^ d), monomial (e a) (δ a)
  have heval : ∀ x : Fin d → E,
      eval x P = ∑ a ∈ range (2 ^ d), coinProduct (List.ofFn x) 0 d a * δ a := by
    intro x
    simp only [P, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← eval_coinProductPoly, coinProductPoly_eq_monomial _ _ _ _ (by omega)]
    simp [e, eval_monomial, mul_comm]
  have hnonzero : P ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := hδ
    intro hP
    have h := congrArg (fun q => q.coeff (e a₀)) hP
    simp only [P, coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [Finset.sum_eq_single_of_mem a₀ (by simpa using ha₀), ite_eq_left rfl] at h
    · exact hne h
    · intro a ha hne'
      rw [ite_eq_right fun heq => hne' (coinProductExponent_injective d (by simpa using ha) ha₀ heq)]
  have hdegree : ∀ i, P.degreeOf i ≤ 1 := by
    intro i
    rw [degreeOf_le_iff]
    intro m hm
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp (support_sum hm)
    rw [Finset.mem_singleton.mp (support_monomial_subset ha), coinProductExponent_apply]
    split_ifs <;> omega
  let S : Fin d → Finset E := fun i => if i.val < s then univ.erase 0 else univ
  let Φ : (Fin s → {c : E // c ≠ 0}) × (Fin (d - s) → E) → Fin d → E := fun τ i =>
    if h : i.val < s then (τ.1 ⟨i, h⟩).1 else τ.2 ⟨i.val - s, by omega⟩
  have hlist : ∀ τ, List.ofFn (Φ τ) = List.ofFn (fun b => (τ.1 b).1) ++ List.ofFn τ.2 := by
    intro τ
    refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, Φ]
  have hcard : (univ.filter fun τ : (Fin s → {c : E // c ≠ 0}) × (Fin (d - s) → E) =>
      ∑ a ∈ range (2 ^ d), coinProduct (List.ofFn (fun b => (τ.1 b).1) ++ List.ofFn τ.2) 0 d a * δ a = 0).card =
      #{x ∈ Fintype.piFinset S | eval x P = 0} := by
    refine Finset.card_bij (fun τ _ => Φ τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ
      simp only [mem_filter, Fintype.mem_piFinset, heval, hlist, hτ, and_true]
      intro i
      simp only [S, Φ]
      split_ifs with h
      · simpa using (τ.1 ⟨i, h⟩).2
      · simp
    · intro τ _ τ' _ h
      ext b
      · simpa [Φ] using congrFun h ⟨b, by omega⟩
      · have := congrFun h ⟨s + b, by omega⟩
        simpa [Φ] using this
    · intro x hx
      simp only [mem_filter, Fintype.mem_piFinset] at hx
      refine ⟨(fun b => ⟨x ⟨b, by omega⟩, ?_⟩, fun b => x ⟨s + b, by omega⟩), ?_, ?_⟩
      · have := hx.1 ⟨b, by omega⟩
        simpa [S, b.2] using this
      · simp only [mem_filter, mem_univ, true_and, ← hlist, ← heval]
        convert hx.2
        funext i
        simp only [Φ]
        split_ifs with h
        · rfl
        · congr 1; ext; simp; omega
      · funext i
        simp only [Φ]
        split_ifs with h
        · rfl
        · congr 1; ext; simp; omega
  have hS : ∀ i, (#(S i) : ℚ≥0) = if i.val < s then ((N - 1 : ℕ) : ℚ≥0) else (N : ℚ≥0) := by
    intro i
    simp only [S]
    split_ifs
    · rw [card_erase_of_mem (mem_univ _), card_univ]
    · rw [card_univ]
  have hsz := schwartz_zippel_sum_degreeOf hnonzero S
  have hprod : ∏ i, (#(S i) : ℚ≥0) = ((N - 1 : ℕ) : ℚ≥0) ^ s * (N : ℚ≥0) ^ (d - s) := by
    simp_rw [hS]
    rw [Fin.prod_univ_eq_prod_range (fun i => if i < s then ((N - 1 : ℕ) : ℚ≥0) else (N : ℚ≥0)) d,
      show d = s + (d - s) by omega, Finset.prod_range_add]
    rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi)),
      Finset.prod_congr rfl (fun i _ => ite_eq_right (by omega))]
    simp
  have hsum : ∑ i, (P.degreeOf i / #(S i) : ℚ≥0) ≤
      (s : ℚ≥0) / ((N - 1 : ℕ) : ℚ≥0) + ((d - s : ℕ) : ℚ≥0) / (N : ℚ≥0) := by
    calc ∑ i, (P.degreeOf i / #(S i) : ℚ≥0) ≤ ∑ i, (1 / #(S i) : ℚ≥0) := by
          gcongr with i; exact_mod_cast hdegree i
      _ = _ := by
          simp_rw [hS]
          rw [Fin.sum_univ_eq_sum_range (fun i => 1 / if i < s then ((N - 1 : ℕ) : ℚ≥0) else (N : ℚ≥0)) d,
            show d = s + (d - s) by omega, Finset.sum_range_add]
          have h1 : ∑ i ∈ range s, (1 / if i < s then ((N - 1 : ℕ) : ℚ≥0) else (N : ℚ≥0)) =
              ∑ _i ∈ range s, 1 / ((N - 1 : ℕ) : ℚ≥0) :=
            Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]
          have h2 : ∑ i ∈ range (d - s), (1 / if s + i < s then ((N - 1 : ℕ) : ℚ≥0) else (N : ℚ≥0)) =
              ∑ _i ∈ range (d - s), 1 / (N : ℚ≥0) :=
            Finset.sum_congr rfl fun i _ => by rw [ite_eq_right (by omega)]
          rw [h1, h2]
          simp [div_eq_mul_inv]
  rw [hprod] at hsz
  have hfinal := NNRat.cast_le (K := ℝ) |>.mpr (hsz.trans hsum)
  rw [hcard]
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN.le, Nat.cast_one]
  simp only [NNRat.cast_div, NNRat.cast_add, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_natCast] at hfinal
  rw [hN1] at hfinal
  exact hfinal

end Weights

/-! ## Signing -/

/-! ## Lists -/

/-- `sequenceFin` and the protocol's list traversal use the same draw order. -/
theorem treeSim_sequenceFin_mapM {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    {n : ℕ} (f : Fin n → m α) :
    List.ofFn <$> OverPermutation.sequenceFin f = (List.finRange n).mapM f := by
  induction n with
  | zero => simp [OverPermutation.sequenceFin, List.finRange]
  | succ n ih =>
    simp only [OverPermutation.sequenceFin, List.finRange_succ, List.mapM_cons, List.mapM_map,
      map_bind, map_pure, List.ofFn_succ]
    rw [← ih]
    simp only [bind_map_left]
    rfl

end ThresholdLeanXmssSecurity

/-- info: 'ThresholdLeanXmssSecurity.prawns_coalition_lacks_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.prawns_coalition_lacks_term

/-- info: 'ThresholdLeanXmssSecurity.cdi05_conv_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.cdi05_conv_correct

/-- info: 'ThresholdLeanXmssSecurity.check_word_weight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.check_word_weight_ne_zero

/-- info: 'ThresholdLeanXmssSecurity.gruen_slice_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.gruen_slice_step

/-- info: 'ThresholdLeanXmssSecurity.gs20_lemma8_delinearization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.gs20_lemma8_delinearization

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.BuildingBlocks

/-!
# Shares and inner products in the check

The folds implement the slice identity of Gruen and the halving identity of Goyal and Song. CDI05
conversion gives Shamir shares of each replicated value.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

/-! ## The coins of the check -/

namespace ThresholdLeanXmss.Dkg

open OracleComp OracleSpec ThresholdLeanXmss ENNReal

noncomputable section

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E]

/-- The bit encoding gives a bijection between field elements and bit vectors of length
`elementBits`. -/
theorem card_field (K : Constants C E) : Fintype.card E = 2 ^ elementBits := by
  rw [Fintype.card_congr K.encode]; simp [ZMod.card]

end

end ThresholdLeanXmss.Dkg

/-! ## Inner products of folded vectors -/

namespace ThresholdLeanXmss.Dkg

open OracleComp OracleSpec ThresholdLeanXmss Finset

noncomputable section

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

omit [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A halving step of `check` with no errors keeps the claim `D = ∑ A k B k + ∑ A' k B' k` for the
low halves `A`, `B` and the high halves `A'`, `B'` (Goyal and Song, Protocol 14). -/
theorem sum_range_halving_fold [CharP E 2] (A B A' B' : ℕ → E) (n : ℕ) (ρ : E) :
    ∑ k ∈ range n, (A k + ρ * (A k + A' k)) * (B k + ρ * (B k + B' k)) =
      ∑ k ∈ range n, A k * B k +
        (∑ k ∈ range n, A k * B k + ∑ k ∈ range n, A' k * B' k +
          ∑ k ∈ range n, (A k + A' k) * (B k + B' k)) * ρ +
        (∑ k ∈ range n, (A k + A' k) * (B k + B' k)) * ρ ^ 2 := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (-(A' k * B' k * ρ)) * two

omit [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A slice step of `check` with no errors keeps the claim `D = t(0) + c t(1)` (Gruen, Section
3). -/
theorem sum_range_slice_fold [CharP E 2] (rest xs ys : ℕ → E) (n : ℕ) (ρ c D : E) (hc : c ≠ 0)
    (hD : D = ∑ k ∈ range n, rest k * xs k * ys k + c * ∑ k ∈ range n, rest k * xs (k + n) * ys
        (k + n)) :
    (1 + ρ) * ∑ k ∈ range n, rest k * xs k * ys k +
        ρ * ((D + ∑ k ∈ range n, rest k * xs k * ys k) / c) +
        ρ * (1 + ρ) * ∑ k ∈ range n, rest k * (xs k + xs (k + n)) * (ys k + ys (k + n)) =
      ∑ k ∈ range n, rest k * (xs k + ρ * (xs k + xs (k + n))) * (ys k + ρ * (ys k + ys
          (k + n))) := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have ht1 : (D + ∑ k ∈ range n, rest k * xs k * ys k) / c = ∑ k ∈ range n, rest k * xs
      (k + n) * ys (k + n) := by
    rw [div_eq_iff hc, hD]
    linear_combination (∑ k ∈ range n, rest k * xs k * ys k) * two
  rw [ht1]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (ρ * rest k * xs (k + n) * ys (k + n)) * two

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A halving step keeps the low half and pads the high half, so the length shrinks at most by
half. -/
private theorem halvedLength_le (length : ℕ) : halvedLength length ≤ length ∧ length ≤ 2 * halvedLength
    length := by
  unfold halvedLength; split_ifs <;> omega

omit [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The inner product of a vector of `length` elements is the inner product of its low halves plus
that of its high halves, which read the padding as zeros. -/
theorem sum_range_padded (A B : ℕ → E) (length : ℕ) :
    let half := halvedLength length
    let hi := fun (v : ℕ → E) k => if k + half < length then v (k + half) else 0
    ∑ k ∈ range length, A k * B k = ∑ k ∈ range half, A k * B k + ∑ k ∈ range half, hi A k * hi B
        k := by
  intro half hi
  obtain ⟨h1, h2⟩ := halvedLength_le length
  have hsplit := Finset.sum_range_add (fun k => A k * B k) half (length - half)
  rw [show half + (length - half) = length by omega] at hsplit
  rw [hsplit]
  congr 1
  have hfilter : (range half).filter (fun k => k + half < length) = range (length - half) := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [← hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hi]
  split_ifs <;> simp [add_comm half k]

end

end ThresholdLeanXmss.Dkg

/-! ## The program of one operator in the check -/

namespace ThresholdLeanXmss.Dkg

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

attribute [local instance] Classical.propDecidable

section CheckProgram

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)

/-- The weight `τ^w x^q` of tuple `k` that `x` keeps. -/
def wordWeightOf (τ : List E) (count k : ℕ) : E :=
  coinProduct τ sliceBits (coins count - sliceBits) (wordOf count k) * K.weight (bitOf k)

/-- The claim of the check, as a sharing with the same value at every position. -/
def claimOf (τ : List E) (count : ℕ) (Z : Shares C E) : Shares C E := fun T _ =>
  ∑ k ∈ Finset.range (2 ^ sliceBits * sliceWidth count),
    coinProduct τ 0 sliceBits (sliceOf count k) * wordWeightOf K τ count k * Z T k

end CheckProgram

end

end ThresholdLeanXmss.Dkg

/-! ## Shamir sharings of the check -/

namespace ThresholdLeanXmss.Dkg

open OracleComp OracleSpec ThresholdLeanXmss Finset Polynomial

noncomputable section

section Sharings

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)

/-- **Shamir sharing.** A polynomial of degree below the threshold encodes the secret at zero and
the shares at the operator points. -/
def IsShamir (f : C.Party → E) (v : E) : Prop :=
  ∃ P : Polynomial E, P.natDegree ≤ C.t - 1 ∧ P.eval 0 = v ∧ ∀ i, f i = P.eval (K.point i)

variable {K}

/-- The conversion at an operator depends only on the entries of the terms it holds. -/
theorem conv_congr (i : C.Party) (xv X : Shares C E) (k : ℕ)
    (h : ∀ T, i ∈ C.holders T → xv T k = X T k) :
    conv K (localContext i) xv k = conv K (localContext i) X k := by
  unfold conv
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [h T (Finset.mem_filter.mp hT).2]

/-- Conversion gives Shamir shares of the sum of the terms at each position. -/
theorem isShamir_conv [CharP E 2] (X : Shares C E) (k : ℕ) :
    IsShamir K (fun i => conv K (localContext i) X k) (∑ T, X T k) := by
  obtain ⟨V, hV, hV0, hVi⟩ := cdi05_conv_correct K (fun T => X T k)
  exact ⟨V, hV, hV0, fun i => (hVi i) ▸ rfl⟩

end Sharings

end

end ThresholdLeanXmss.Dkg

/-! ## The slice phase of an honest check -/

namespace ThresholdLeanXmss.Dkg

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

attribute [local instance] Classical.propDecidable

section SliceAlgebra

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

omit [Algebra Bit E] in
private theorem coinProduct_succ_low (τ : List E) (w a : ℕ) (ha : a < 2 ^ w) :
    coinProduct τ 0 (w + 1) a = coinProduct τ 0 w a := by
  unfold coinProduct
  rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow ha]
  simp

omit [Algebra Bit E] in
private theorem coinProduct_succ_high (τ : List E) (w a : ℕ) (ha : a < 2 ^ w) :
    coinProduct τ 0 (w + 1) (2 ^ w + a) = coinProduct τ 0 w a * τ.getD w 0 := by
  unfold coinProduct
  rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]
  simp only [Bool.not_false, ite_true, zero_add]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.1 hb)]

omit [Algebra Bit E] in
/-- The claim of a slice step splits at the top bit of the slice. -/
theorem slice_sum_split (τ : List E) (width w : ℕ) (hw : 0 < width) (X Y : ℕ → E) :
    ∑ k ∈ range (width * 2 ^ (w + 1)), coinProduct τ 0 (w + 1) (k / width) * X k * Y k =
      ∑ k ∈ range (width * 2 ^ w), coinProduct τ 0 w (k / width) * X k * Y k +
        τ.getD w 0 * ∑ k ∈ range (width * 2 ^ w),
          coinProduct τ 0 w (k / width) * X (k + width * 2 ^ w) * Y (k + width * 2 ^ w) := by
  rw [show width * 2 ^ (w + 1) = width * 2 ^ w + width * 2 ^ w by ring, Finset.sum_range_add]
  have hlt : ∀ k ∈ range (width * 2 ^ w), k / width < 2 ^ w := fun k hk =>
    (Nat.div_lt_iff_lt_mul hw).2 (by rw [mul_comm]; exact Finset.mem_range.1 hk)
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by rw [coinProduct_succ_low τ w _ (hlt k hk)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.mul_add_div hw, coinProduct_succ_high τ w _ (hlt k hk), add_comm k]
    ring

end SliceAlgebra

end

end ThresholdLeanXmss.Dkg

/-! ## The start of an honest check -/

namespace ThresholdLeanXmss.Dkg

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

attribute [local instance] Classical.propDecidable

section StartPhase

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]
  (K : Constants C E) (i : C.Party)

omit [Field E] [Algebra Bit E] in
private theorem sliceWidth_pos {count : ℕ} (h : count ≠ 0) : 0 < sliceWidth count := by
  simp only [sliceWidth, sliceLength, wordBits, sliceBits]
  have : 0 < count := Nat.pos_of_ne_zero h
  omega

omit [Field E] [Algebra Bit E] in
/-- A nonempty batch has enough coins for the slice challenges. -/
theorem sliceBits_le_coins {count : ℕ} (h : count ≠ 0) : sliceBits ≤ coins count := by
  have hw := sliceWidth_pos h
  simp only [sliceWidth, wordBits] at hw
  unfold coins
  have h7 : sliceBits = 6 + 1 := rfl
  rw [h7, Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by norm_num)]
  norm_num at hw ⊢
  omega

end StartPhase

end

end ThresholdLeanXmss.Dkg

namespace ThresholdLeanXmss.Dkg

open OracleComp OracleSpec ThresholdLeanXmss Finset

noncomputable section

attribute [local instance] Classical.propDecidable

section TupleFacts

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)

/-- The tuple and the position in it of entry `k` of the concatenated vectors of the counts `cs`. -/
def flatPos : List ℕ → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | c :: cs, k => if k < c then some (0, k) else (flatPos cs (k - c)).map fun p => (p.1 + 1, p.2)

end TupleFacts

end

end ThresholdLeanXmss.Dkg

end

open OracleComp OracleSpec ThresholdLeanXmss Finset

open OracleComp OracleSpec ThresholdLeanXmss Finset

open OracleComp OracleSpec ThresholdLeanXmss Finset

open OracleComp OracleSpec ThresholdLeanXmss Finset

/-! ## Delinearization -/

open OracleComp OracleSpec ThresholdLeanXmss Finset ENNReal
noncomputable section
namespace ThresholdLeanXmss.Dkg
attribute [local instance] Classical.propDecidable
variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

/-- The delinearization term of `checkErrorOf` covers the first-coin error in Goyal and Song,
Lemma 8. -/
theorem delinearization_card_bound (K : Constants C E) (s d : ℕ) (hs : s ≤ d)
    (δ : ℕ → E) (hδ : ∃ a < 2 ^ d, δ a ≠ 0) :
    ((univ.filter fun τ : (Fin s → {c : E // c ≠ 0}) × (Fin (d - s) → E) =>
        ∑ a ∈ range (2 ^ d), coinProduct (List.ofFn (fun b =>
            (τ.1 b).1) ++ List.ofFn τ.2) 0 d a * δ a = 0).card : ℝ) /
      ((Fintype.card E - 1 : ℝ) ^ s * (Fintype.card E : ℝ) ^ (d - s)) ≤
      d / (Fintype.card E - 2 : ℝ) := by
  have h := gs20_lemma8_delinearization s d hs δ hδ
  have hc : (2 : ℝ) < Fintype.card E := by rw [card_field K]; norm_num [elementBits]
  refine h.trans ?_
  have h1 : (s : ℝ) / (Fintype.card E - 1 : ℝ) ≤ s / (Fintype.card E - 2 : ℝ) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg s) <;> linarith
  have h2 : ((d-s : ℕ) : ℝ) / (Fintype.card E : ℝ) ≤ (d-s : ℕ) / (Fintype.card E - 2 : ℝ) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg (d-s)) <;> linarith
  calc
    _ ≤ (s : ℝ) / (Fintype.card E - 2 : ℝ) + (d-s : ℕ) / (Fintype.card E - 2 : ℝ) := add_le_add h1
        h2
    _ = _ := by rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hs]

end ThresholdLeanXmss.Dkg
end

open OracleComp OracleSpec ThresholdLeanXmss Finset ENNReal

/-! ## Relations -/

open OracleComp OracleSpec ThresholdLeanXmss Finset Polynomial
noncomputable section
namespace ThresholdLeanXmss.Dkg
attribute [local instance] Classical.propDecidable
variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

/-- **Honest interpolation set.** Take the first `C.t` honest operators in committee order. -/
private def firstHonest (D : Coalition C) : Finset C.Party :=
  ((C.parties.filter (· ∉ D.1)).take C.t).toFinset

private lemma firstHonest_not_corrupt (D : Coalition C) {i : C.Party}
    (hi : i ∈ firstHonest D) : i ∉ D.1 := by
  have hi' := List.mem_of_mem_take (List.mem_toFinset.mp hi)
  simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hi').2

private lemma firstHonest_card (D : Coalition C) : (firstHonest D).card = C.t := by
  have hnd : C.parties.Nodup := List.nodup_finRange C.n
  have hn : (C.parties.filter (· ∉ D.1)).Nodup := hnd.filter _
  have he : (C.parties.filter (· ∉ D.1)).toFinset = D.1ᶜ := by
    ext i
    simp [Committee.parties]
  have hl : (C.parties.filter (· ∉ D.1)).length = C.n - D.1.card := by
    rw [← List.toFinset_card_of_nodup hn, he, Finset.card_compl, Fintype.card_fin]
  rw [firstHonest, List.toFinset_card_of_nodup hn.take, List.length_take, hl]
  have := D.2
  have := C.one_le_t
  simp only [Committee.n]
  omega

omit [Fintype E] [DecidableEq E] in
/-- Interpolation through the honest set reproduces a polynomial of degree at most `t-1`. -/
theorem interpolate_honest_polynomial (K : Constants C E) (D : Coalition C) (P : Polynomial E)
    (hP : P.natDegree ≤ C.t - 1) (a : C.Party → E)
    (ha : ∀ i, i ∉ D.1 → a i = P.eval (K.point i)) (x : E) :
    interpolate K D.1 a x = P.eval x := by
  have ht := C.one_le_t
  have hd : P.degree < (firstHonest D).card := by
    rw [firstHonest_card]
    exact (degree_le_of_natDegree_le hP).trans_lt (by exact_mod_cast (by omega : C.t - 1 < C.t))
  have hpoly := Lagrange.eq_interpolate K.point.injective.injOn hd
  conv_rhs => rw [hpoly]
  simp only [interpolate, firstHonest, Lagrange.interpolate_apply, eval_finsetSum,
    eval_mul, eval_C, Lagrange.eval_basis_eq_prod, lagrangeAt]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ha i (firstHonest_not_corrupt D hi), mul_comm]

end ThresholdLeanXmss.Dkg
end

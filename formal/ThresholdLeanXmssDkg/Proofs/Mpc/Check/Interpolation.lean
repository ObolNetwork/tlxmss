module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.Folds

/-!
# Soundness after honest interpolation

Interpolation preserves the slice and halving identities. The root bounds apply to inconsistent
claims, and the weighted tuple errors give the first-coin bound of Goyal and Song.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal Finset

noncomputable section

namespace ThresholdLeanXmss.Dkg

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] [SampleableType E]

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- Slice updates commute with the fixed honest interpolation, including inconsistent claims. -/
theorem interpolate_sliceClaim (K : Constants C E) (D : Finset C.Party)
    (τ : List E) (j : ℕ) (r : E) (V q0 qInf : C.Party → E) :
    interpolate K D (fun i => sliceClaim τ j r (V i) (q0 i) (qInf i)) 0 =
      sliceClaim τ j r (interpolate K D V 0) (interpolate K D q0 0) (interpolate K D qInf 0) := by
  simp only [sliceClaim, interpolate, div_eq_mul_inv, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- Interpolation of the honest shares commutes with the halving claim update. -/
theorem interpolate_halvingClaim (K : Constants C E) (D : Finset C.Party)
    (r : E) (V q0 q2 : C.Party → E) :
    interpolate K D (fun i => q0 i + (V i + q2 i) * r + q2 i * r ^ 2) 0 =
      interpolate K D q0 0 + (interpolate K D V 0 + interpolate K D q2 0) * r +
        interpolate K D q2 0 * r ^ 2 := by
  simp only [interpolate, mul_add, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- Folding the honest shares before interpolation gives the same vector as folding their
interpolated values. -/
theorem interpolate_halvFold (K : Constants C E) (D : Finset C.Party)
    (len : ℕ) (r : E) (A : C.Party → ℕ → E) (k : ℕ) :
    interpolate K D (fun i => halvFold len r (A i) k) 0 =
      halvFold len r (fun k => interpolate K D (fun i => A i k) 0) k := by
  by_cases hk : k + halvedLength len < len <;>
    simp only [halvFold, hk, ite_true, ite_false, interpolate, mul_add, add_mul,
      add_zero, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_assoc]

omit [SampleableType E] in
/-- For arbitrary offsets at the holders, a wrong slice claim passes only at a root of the nonzero
quadratic in Gruen's slice step. -/
private theorem slice_effective_card_le_two (K : Constants C E) (D : Coalition C)
    (τ : List E) (j : ℕ) (V q0 qInf : C.Party → E) (t0 t1 t2 : E)
    (hc : τ.getD (sliceBits - 1 - j) 0 ≠ 0)
    (hwrong : interpolate K D.1 V 0 ≠ t0 + τ.getD (sliceBits - 1 - j) 0 * (t0 + t1 + t2)) :
    (univ.filter fun r : E =>
      interpolate K D.1 (fun i => sliceClaim τ j r (V i) (q0 i) (qInf i)) 0 =
        t0 + t1 * r + t2 * r ^ 2).card ≤ 2 := by
  let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
  simp_rw [interpolate_sliceClaim]
  have h := gruen_slice_step (τ.getD (sliceBits - 1 - j) 0) (interpolate K D.1 V 0)
    t0 t1 t2 (interpolate K D.1 q0 0 - t0) (interpolate K D.1 qInf 0 - t2) hc hwrong
  simp only [sliceClaim, add_sub_cancel] at h ⊢
  exact h

omit [SampleableType E] in
/-- If the interpolated halving claim is wrong, the padded fold can pass only at a root of its
nonzero quadratic discrepancy. -/
theorem sound_halvFold_card (K : Constants C E) (D : Coalition C) (len : ℕ)
    (A B : C.Party → ℕ → E) (V q0 q2 : C.Party → E)
    (hwrong : interpolate K D.1 V 0 ≠ ∑ k ∈ range len,
      interpolate K D.1 (fun i => A i k) 0 * interpolate K D.1 (fun i => B i k) 0) :
    (univ.filter fun r : E =>
      interpolate K D.1 (fun i => q0 i + (V i + q2 i) * r + q2 i * r ^ 2) 0 =
        ∑ k ∈ range (halvedLength len),
          interpolate K D.1 (fun i => halvFold len r (A i) k) 0 *
          interpolate K D.1 (fun i => halvFold len r (B i) k) 0).card ≤ 2 := by
  let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
  let a := fun k => interpolate K D.1 (fun i => A i k) 0
  let b := fun k => interpolate K D.1 (fun i => B i k) 0
  let hi := fun (v : ℕ → E) k => if k + halvedLength len < len then v (k + halvedLength len) else 0
  let t0 := ∑ k ∈ range (halvedLength len), a k * b k
  let t2 := ∑ k ∈ range (halvedLength len), (a k + hi a k) * (b k + hi b k)
  have hid (r : E) : (∑ k ∈ range (halvedLength len), halvFold len r a k * halvFold len r b k) =
      t0 + ((∑ k ∈ range len, a k * b k) + t2) * r + t2 * r ^ 2 := by
    simpa only [halvFold, t0, t2, hi, sum_range_padded a b len] using
      sum_range_halving_fold a b (hi a) (hi b) (halvedLength len) r
  simp_rw [interpolate_halvingClaim, interpolate_halvFold]
  apply card_filter_le_two_of_quadratic (interpolate K D.1 q0 0 - t0)
    (interpolate K D.1 V 0 + interpolate K D.1 q2 0 - ((∑ k ∈ range len, a k * b k) + t2))
    (interpolate K D.1 q2 0 - t2)
  · by_contra! h
    apply hwrong
    change interpolate K D.1 V 0 = ∑ k ∈ range len, a k * b k
    linear_combination h.2.1 - h.2.2
  · intro r hr
    change interpolate K D.1 q0 0 + (interpolate K D.1 V 0 + interpolate K D.1 q2 0) * r +
      interpolate K D.1 q2 0 * r ^ 2 = ∑ k ∈ range (halvedLength len),
        halvFold len r a k * halvFold len r b k at hr
    rw [hid] at hr
    linear_combination hr

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- Effective replicated values commute with the public slice fold. -/
private lemma interpolate_conv_sliceFold (K : Constants C E) (D : Finset C.Party)
    (count j : ℕ) (r : E) (xs : C.Party → Shares C E) (k : ℕ) :
    interpolate K D (fun i => conv K (localContext i) (sliceFold count j r (xs i)) k) 0 =
      interpolate K D (fun i => conv K (localContext i) (xs i) k) 0 +
        r * (interpolate K D (fun i => conv K (localContext i) (xs i) k) 0 +
          interpolate K D (fun i => conv K (localContext i) (xs i) (k + sliceHalf count j)) 0) := by
  simp only [sliceFold, conv, interpolate, localContext, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

omit [SampleableType E] in
/-- Gruen's bound on exceptional slice challenges holds for the folded vectors of the operators
after honest interpolation. -/
theorem sound_sliceFold_card (K : Constants C E) (D : Coalition C) (τ : List E)
    (count j : ℕ) (hw : 0 < sliceWidth count) (hj : j < sliceBits)
    (xs ys : C.Party → Shares C E) (V q0 qInf : C.Party → E)
    (hc : τ.getD (sliceBits - 1 - j) 0 ≠ 0)
    (hwrong : interpolate K D.1 V 0 ≠ ∑ k ∈ range (sliceLen count j),
      sliceWeight τ count j k * interpolate K D.1 (fun i => conv K (localContext i) (xs i) k) 0 *
        interpolate K D.1 (fun i => conv K (localContext i) (ys i) k) 0) :
    (univ.filter fun r : E => interpolate K D.1 (fun i => sliceClaim τ j r (V i) (q0 i)
        (qInf i)) 0 =
      ∑ k ∈ range (sliceLen count (j + 1)), sliceWeight τ count (j + 1) k *
        interpolate K D.1 (fun i => conv K (localContext i) (sliceFold count j r (xs i)) k) 0 *
        interpolate K D.1 (fun i => conv K (localContext i) (sliceFold count j r
            (ys i)) k) 0).card ≤ 2 := by
  let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
  let w := sliceBits - 1 - j
  let N := sliceWidth count * 2 ^ w
  let a := fun k => interpolate K D.1 (fun i => conv K (localContext i) (xs i) k) 0
  let b := fun k => interpolate K D.1 (fun i => conv K (localContext i) (ys i) k) 0
  let rest := fun k => coinProduct τ 0 w (k / sliceWidth count)
  let t0 := ∑ k ∈ range N, rest k * a k * b k
  let thi := ∑ k ∈ range N, rest k * a (k + N) * b (k + N)
  let tInf := ∑ k ∈ range N, rest k * (a k + a (k + N)) * (b k + b (k + N))
  have hw0 : sliceBits - j = w + 1 := by omega
  have hw1 : sliceBits - (j + 1) = w := by omega
  have hs := slice_sum_split τ (sliceWidth count) w hw a b
  have hfull : (∑ k ∈ range (sliceLen count j), sliceWeight τ count j k * a k * b k) =
      t0 + τ.getD w 0 * thi := by
    simpa only [sliceLen, sliceWeight, hw0, t0, thi, N, rest] using hs
  have hf (r : E) : (∑ k ∈ range N, rest k * (a k + r * (a k + a (k + N))) *
      (b k + r * (b k + b (k + N)))) = t0 + (t0 + thi + tInf) * r + tInf * r ^ 2 := by
    have h := sum_range_halving_fold (fun k => rest k * a k) b
      (fun k => rest k * a (k + N)) (fun k => b (k + N)) N r
    simpa only [t0, thi, tInf, mul_add, mul_assoc, mul_left_comm, mul_comm] using h
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have he : t0 + τ.getD w 0 * (t0 + (t0 + thi + tInf) + tInf) = t0 + τ.getD w 0 * thi := by
    linear_combination (τ.getD w 0 * (t0 + tInf)) * two
  have hh : interpolate K D.1 V 0 ≠ t0 + τ.getD w 0 * (t0 + (t0 + thi + tInf) + tInf) := by
    rw [he, ← hfull]
    exact hwrong
  have hcard := slice_effective_card_le_two K D τ j V q0 qInf t0 (t0 + thi + tInf) tInf hc hh
  convert hcard using 1
  congr 1
  ext r
  simp only [mem_filter, mem_univ, true_and, interpolate_conv_sliceFold,
    sliceLen, sliceWeight, hw1]
  exact (congrArg (fun z => interpolate K D.1 (fun i => sliceClaim τ j r (V i) (q0 i)
      (qInf i)) 0 = z) (hf r)).to_iff

omit [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
private lemma sound_sum_blocks (f : ℕ → E) (n B : ℕ) :
    (∑ k ∈ range (n * B), f k) = ∑ a ∈ range n, ∑ b ∈ range B, f (a * B + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

omit [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
private lemma sound_coinProduct_split (τ : List E) (s t h w : ℕ) (hh : h < 2 ^ s) :
    coinProduct τ 0 (s + t) (w * 2 ^ s + h) =
      coinProduct τ 0 s h * coinProduct τ s t w := by
  unfold coinProduct
  rw [Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.mul_comm w, Nat.testBit_two_pow_mul_add w hh i,
      ite_eq_left (Finset.mem_range.mp hi)]
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [Nat.mul_comm w, Nat.testBit_two_pow_mul_add w hh (s + i),
      show ¬ s + i < s by omega, ite_false, Nat.add_sub_cancel_left, Nat.zero_add]

private lemma sound_layout (count h w b : ℕ) (hw : w < sliceLength count) (hb : b < 2 ^ wordBits) :
    let k := h * sliceWidth count + w * 2 ^ wordBits + b
    sliceOf count k = h ∧ wordOf count k = w ∧ (bitOf k).val = b := by
  have hW : 0 < sliceLength count := by omega
  have hB : 0 < 2 ^ wordBits := by positivity
  have htail : w * 2 ^ wordBits + b < sliceWidth count := by
    unfold sliceWidth
    nlinarith
  dsimp only
  constructor
  · unfold sliceOf
    rw [Nat.add_assoc, Nat.mul_comm h, Nat.mul_add_div (by exact Nat.mul_pos hB hW),
      Nat.div_eq_of_lt htail, Nat.add_zero]
  · constructor
    · unfold wordOf sliceWidth
      rw [show h * (2 ^ wordBits * sliceLength count) + w * 2 ^ wordBits + b =
        2 ^ wordBits * (h * sliceLength count + w) + b by ring,
        Nat.mul_add_div hB, Nat.div_eq_of_lt hb, Nat.add_zero]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hw]
    · unfold bitOf sliceWidth
      simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hb]

/-- The coefficient belonging to one word of tuple errors. -/
def soundWordError (K : Constants C E) (count : ℕ) (e : ℕ → Bit) (h w : ℕ) : E :=
  ∑ b : Fin (2 ^ wordBits), e (h * sliceWidth count + w * 2 ^ wordBits + b) • K.weight b

/-- **Weighted error coefficient.** The coefficient selects the word error at a slice position and
vanishes outside the slice. -/
def soundWeightError (K : Constants C E) (count : ℕ) (e : ℕ → Bit) (a : ℕ) : E :=
  if a / 2 ^ sliceBits < sliceLength count then
    soundWordError K count e (a % 2 ^ sliceBits) (a / 2 ^ sliceBits) else 0

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- A nonzero error bit in the padded batch gives a nonzero coefficient of the challenge
polynomial. -/
lemma soundWeightError_nonzero (K : Constants C E) (count : ℕ) (e : ℕ → Bit)
    (herror : ∃ k < 2 ^ sliceBits * sliceWidth count, e k ≠ 0) :
    ∃ a < 2 ^ coins count, soundWeightError K count e a ≠ 0 := by
  obtain ⟨k, hk, he⟩ := herror
  have hB : 0 < 2 ^ wordBits := by positivity
  have hS : 0 < 2 ^ sliceBits := by positivity
  have hW : 0 < sliceWidth count := by nlinarith
  let h := k / sliceWidth count
  let w := k / 2 ^ wordBits % sliceLength count
  let b := k % 2 ^ wordBits
  have hh : h < 2 ^ sliceBits := (Nat.div_lt_iff_lt_mul hW).mpr hk
  have hw : w < sliceLength count := Nat.mod_lt _ (by unfold sliceWidth at hW; nlinarith)
  have hb : b < 2 ^ wordBits := Nat.mod_lt _ hB
  have hidx : h * sliceWidth count + w * 2 ^ wordBits + b = k := by
    dsimp only [h, w, b]
    unfold sliceWidth
    rw [← Nat.div_div_eq_div_mul]
    have hd := Nat.mod_add_div (k / 2 ^ wordBits) (sliceLength count)
    have hb' := Nat.mod_add_div k (2 ^ wordBits)
    nlinarith
  refine ⟨w * 2 ^ sliceBits + h, ?_, ?_⟩
  · apply lt_of_lt_of_le _ (Nat.le_pow_clog (by norm_num) (2 ^ sliceBits * sliceLength count))
    nlinarith
  · have hd : (w * 2 ^ sliceBits + h) / 2 ^ sliceBits = w := by
      rw [Nat.mul_comm w, Nat.mul_add_div hS, Nat.div_eq_of_lt hh, Nat.add_zero]
    have hm : (w * 2 ^ sliceBits + h) % 2 ^ sliceBits = h := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt hh]
    simp only [soundWeightError, hd, hm, ite_eq_left hw]
    apply check_word_weight_ne_zero K
    intro hz
    have hz' := congrFun hz (⟨b, hb⟩ : Fin (2 ^ wordBits))
    exact he (by simpa only [Pi.zero_apply, hidx] using hz')

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- The weighted sum of the word errors equals the multilinear polynomial on the slice and word
coins. -/
private theorem soundWeightError_sum (K : Constants C E) (count : ℕ) (hcount : count ≠ 0)
    (e : ℕ → Bit) (τ : List E) :
    (∑ a ∈ range (2 ^ coins count), coinProduct τ 0 (coins count) a * soundWeightError K count e a)
        =
      ∑ k ∈ range (2 ^ sliceBits * sliceWidth count),
        coinProduct τ 0 sliceBits (sliceOf count k) * wordWeightOf K τ count k * algebraMap Bit E
            (e k) := by
  have hS : 0 < 2 ^ sliceBits := by positivity
  have hs : sliceBits ≤ coins count := sliceBits_le_coins hcount
  have hp : 2 ^ sliceBits * sliceLength count ≤ 2 ^ coins count := Nat.le_pow_clog (by norm_num) _
  have hcut : (∑ a ∈ range (2 ^ coins count), coinProduct τ 0
      (coins count) a * soundWeightError K count e a) =
      ∑ a ∈ range (sliceLength count * 2 ^ sliceBits),
        coinProduct τ 0 (coins count) a * soundWeightError K count e a := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by nlinarith))
    intro a ha hnot
    have ha' : sliceLength count * 2 ^ sliceBits ≤ a := by simpa using hnot
    have hn : ¬ a / 2 ^ sliceBits < sliceLength count := by
      rw [Nat.div_lt_iff_lt_mul hS]
      omega
    simp [soundWeightError, hn]
  rw [hcut, sound_sum_blocks]
  have hcoeff : ∀ w < sliceLength count, ∀ h < 2 ^ sliceBits,
      coinProduct τ 0 (coins count) (w * 2 ^ sliceBits + h) *
          soundWeightError K count e (w * 2 ^ sliceBits + h) =
        coinProduct τ 0 sliceBits h * coinProduct τ sliceBits (coins count - sliceBits) w *
          soundWordError K count e h w := by
    intro w hw h hh
    have hd : (w * 2 ^ sliceBits + h) / 2 ^ sliceBits = w := by
      rw [Nat.mul_comm w, Nat.mul_add_div hS, Nat.div_eq_of_lt hh, Nat.add_zero]
    have hm : (w * 2 ^ sliceBits + h) % 2 ^ sliceBits = h := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt hh]
    rw [soundWeightError, hd, hm, ite_eq_left hw,
      show coins count = sliceBits + (coins count - sliceBits) from (Nat.add_sub_of_le hs).symm,
      sound_coinProduct_split τ _ _ _ _ hh]
    simp only [Nat.add_sub_cancel_left]
  simp_rw [Finset.sum_congr rfl (fun w hw => Finset.sum_congr rfl
    (fun h hh => hcoeff w (Finset.mem_range.mp hw) h (Finset.mem_range.mp hh)))]
  rw [Finset.sum_comm, sound_sum_blocks]
  apply Finset.sum_congr rfl
  intro h hh
  rw [show sliceWidth count = sliceLength count * 2 ^ wordBits by unfold sliceWidth; ring,
    sound_sum_blocks]
  apply Finset.sum_congr rfl
  intro w hw
  rw [← Fin.sum_univ_eq_sum_range]
  unfold soundWordError
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hl := sound_layout count h w b (Finset.mem_range.mp hw) b.2
  have hbit : bitOf (h * sliceWidth count + w * 2 ^ wordBits + b) = b := Fin.ext hl.2.2
  rw [show h * (sliceLength count * 2 ^ wordBits) + (w * 2 ^ wordBits + b) =
    h * sliceWidth count + w * 2 ^ wordBits + b by unfold sliceWidth; ring]
  simp only [wordWeightOf, hl.1, hl.2.1, hbit, Algebra.smul_def]
  ring

/-- The first claim can pass on a nonzero tuple error only at a root of its multilinear error
polynomial, as in Goyal and Song, Lemma 8. -/
theorem sound_delinearization (K : Constants C E) (d : ℕ) (δ : ℕ → E)
    (hδ : ∃ a < 2 ^ d, δ a ≠ 0) :
    Pr{let v : Fin d → E ←
      $ᵗ (Fin d → E)}[∑ a ∈ range (2 ^ d), coinProduct (List.ofFn v) 0 d a * δ a = 0] ≤
          (d : ℝ≥0∞) / (Fintype.card E - 2 : ℕ) := by
  let P := fun v : Fin d → E => ∑ a ∈ range (2 ^ d), coinProduct (List.ofFn v) 0 d a * δ a = 0
  let e : {τ : (Fin 0 → {c : E // c ≠ 0}) × (Fin d → E) // P τ.2} ≃ {v : Fin d → E // P v} :=
    ⟨fun τ => ⟨τ.1.2, τ.2⟩, fun v => ⟨(Fin.elim0, v.1), v.2⟩,
      (by intro x; apply Subtype.ext; apply Prod.ext; exact Subsingleton.elim _ _; rfl),
      (by intro x; rfl)⟩
  have hcard : (univ.filter fun τ : (Fin 0 → {c : E // c ≠ 0}) × (Fin d → E) => P τ.2).card =
      (univ.filter P).card := by
    simpa only [Fintype.card_subtype] using Fintype.card_congr e
  have hb := delinearization_card_bound K 0 d (Nat.zero_le d) δ hδ
  simp only [Nat.sub_zero, pow_zero, one_mul, List.ofFn_zero, List.nil_append] at hb
  change ((univ.filter fun τ : (Fin 0 → {c : E // c ≠ 0}) × (Fin d → E) => P τ.2).card : ℝ) /
    (Fintype.card E : ℝ) ^ d ≤ d / (Fintype.card E - 2 : ℝ) at hb
  rw [hcard] at hb
  have hE : 2 < Fintype.card E := by rw [card_field K]; norm_num [elementBits]
  have hden : (Fintype.card E - 2 : ℕ) ≠ 0 := by omega
  apply (ENNReal.toReal_le_toReal (by exact prEvent_ne_top _)
    (ENNReal.div_ne_top (by simp) (by exact_mod_cast hden))).mp
  simpa only [SampleableType.prEvent_uniformSample, ENNReal.toReal_div, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.toReal_pow, Nat.cast_sub
        (by omega : 2 ≤ Fintype.card E),
    Nat.cast_ofNat, P] using hb

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- Interpolation of the honest converted shares recovers the shared value when honest holders
agree. -/
lemma sound_interpolate_conv (K : Constants C E) (D : Coalition C)
    (xs : C.Party → Shares C E) (X : Shares C E)
    (hx : ∀ i, i ∉ D.1 → ∀ T, i ∈ C.holders T → xs i T = X T) (k : ℕ) :
    interpolate K D.1 (fun i => conv K (localContext i) (xs i) k) 0 = shareValue X k := by
  let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
  obtain ⟨P, hP, h0, hPi⟩ := isShamir_conv (K := K) X k
  unfold shareValue
  rw [← h0]
  apply interpolate_honest_polynomial K D P hP
  intro i hi
  rw [← hPi i]
  exact conv_congr i _ _ k (fun T hT => congrFun (hx i hi T hT) k)

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- The scalar error at the first slice is exactly the weighted bit-error polynomial. -/
theorem sound_initial_identity (K : Constants C E) (D : Coalition C) (count : ℕ)
    (hcount : count ≠ 0)
    (X Y Z : Shares C Bit) (xs ys zs : C.Party → Shares C E)
    (hx : ∀ i, i ∉ D.1 → ∀ T, i ∈ C.holders T → xs i T = fun k => algebraMap Bit E (X T k))
    (hy : ∀ i, i ∉ D.1 → ∀ T, i ∈ C.holders T → ys i T = fun k => algebraMap Bit E (Y T k))
    (hz : ∀ i, i ∉ D.1 → ∀ T, i ∈ C.holders T → zs i T = fun k => algebraMap Bit E (Z T k))
    (τ : List E) :
    interpolate K D.1 (fun i => conv K (localContext i) (claimOf K τ count (zs i)) 0) 0 -
      (∑ k ∈ range (sliceLen count 0), sliceWeight τ count 0 k *
        interpolate K D.1 (fun i => conv K (localContext i)
          (fun T k => wordWeightOf K τ count k * xs i T k) k) 0 *
        interpolate K D.1 (fun i => conv K (localContext i) (ys i) k) 0) =
      ∑ a ∈ range (2 ^ coins count), coinProduct τ 0 (coins count) a *
        soundWeightError K count (fun k => shareValue Z k - shareValue X k * shareValue Y k) a := by
  rw [soundWeightError_sum K count hcount]
  have hZ := sound_interpolate_conv K D (fun i => claimOf K τ count (zs i))
    (claimOf K τ count (fun T k => algebraMap Bit E (Z T k)))
    (fun i hi T hT => by funext k; simp only [claimOf]; rw [hz i hi T hT]) 0
  have hX : ∀ k, interpolate K D.1 (fun i => conv K (localContext i)
      (fun T k => wordWeightOf K τ count k * xs i T k) k) 0 =
        wordWeightOf K τ count k * algebraMap Bit E (shareValue X k) := by
    intro k
    rw [sound_interpolate_conv K D _ (fun T k => wordWeightOf K τ count k * algebraMap Bit E
        (X T k))
      (fun i hi T hT => by rw [hx i hi T hT]) k]
    simp only [shareValue, map_sum, Finset.mul_sum]
  have hY : ∀ k, interpolate K D.1 (fun i => conv K (localContext i) (ys i) k) 0 =
      algebraMap Bit E (shareValue Y k) := by
    intro k
    rw [sound_interpolate_conv K D ys (fun T k => algebraMap Bit E (Y T k)) hy k]
    simp only [shareValue, map_sum]
  rw [hZ]
  simp only [shareValue, claimOf, Finset.mul_sum, map_sum, hX, hY, sliceLen, sliceWeight,
    Nat.sub_zero, mul_comm (sliceWidth count) (2 ^ sliceBits)]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [map_sub, map_mul, map_sum, sliceOf, ← Finset.mul_sum]
  ring

/-- Each position inside a tuple has an index in the flattened batch. -/
lemma sound_flatPos_surj : ∀ (counts : List ℕ) (m g : ℕ), m < counts.length → g < counts.getD m 0 →
    ∃ k < counts.sum, flatPos counts k = some (m, g)
  | [], m, g, hm, hg => by simp at hm
  | c :: cs, 0, g, hm, hg => by
    have hg' : g < c := by simpa using hg
    exact ⟨g, by simp; omega, by simp [flatPos, hg']⟩
  | c :: cs, m + 1, g, hm, hg => by
    obtain ⟨k, hk, he⟩ := sound_flatPos_surj cs m g (by simpa using hm) (by simpa using hg)
    refine ⟨c + k, by simp; omega, ?_⟩
    simp [flatPos, he]

/-- The padded slices cover the batch. -/
lemma sound_padding (count : ℕ) : count ≤ 2 ^ sliceBits * sliceWidth count := by
  unfold sliceWidth sliceLength wordBits sliceBits
  norm_num
  omega

/-- **Initial check event.** The interpolated claim agrees with the weighted target at the first
slice. -/
def soundInitialBad (K : Constants C E) (D : Coalition C) (count : ℕ)
    (xs ys zs : C.Party → Shares C E) (τ : List E) : Prop :=
  interpolate K D.1 (fun i => conv K (localContext i) (claimOf K τ count (zs i)) 0) 0 =
    ∑ k ∈ range (sliceLen count 0), sliceWeight τ count 0 k *
      interpolate K D.1 (fun i => conv K (localContext i)
        (fun T k => wordWeightOf K τ count k * xs i T k) k) 0 *
      interpolate K D.1 (fun i => conv K (localContext i) (ys i) k) 0

end ThresholdLeanXmss.Dkg

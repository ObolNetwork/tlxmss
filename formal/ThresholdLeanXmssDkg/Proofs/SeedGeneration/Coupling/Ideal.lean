module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.IdealHit
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.Joint

/-!
# The first hop of the seed coupling, from the ideal seed phase to the real seed phase

The real and the ideal seed phase with a rest differ by at most `coupleHiddenError` at the count of
the counted calls (`seedPhaseIdeal_abs_le_coupleHiddenError`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

section Count

/-- The committee and coalition sizes bound the part of the hidden-cell error independent of
the query count. -/
private theorem coupleConst_le (d e r m h n P T M Ph : ℕ) (hn : n = 2 * (d + e) + 1)
    (hh : h = d + 2 * e + 1) (hP : P = n * (d + e)) (hT : T = P + r) (hM : M = (m + 1) ^ 2)
    (hm : 256 * m ≤ n) (hPh : 2 * Ph = h * (h - 1)) (hs : 1 ≤ d + e) :
    8 * (h * (2 * d + 1)) * M + 8 * (h * d) * Ph + T ^ 2 + 2 * (n * n + (1 + T + P)) ^ 2 ≤
      4 * (1 + T + n ^ 2) ^ 2 := by
  subst hn hh hP hT hM
  have hPh' : 8 * ((d + 2 * e + 1) * d) * Ph =
      4 * ((d + 2 * e + 1) * d) * ((d + 2 * e + 1) * (d + 2 * e)) := by
    rw [show d + 2 * e + 1 - 1 = d + 2 * e by omega] at hPh
    rw [← hPh]
    ring
  rw [hPh']
  set P0 := 8 * r + r ^ 2 + 16 * e + 14 * e * r + 59 * e ^ 2 + 12 * e ^ 2 * r + 44 * e ^ 3 +
    12 * e ^ 4 + 8 * d + 14 * d * r + 78 * d * e + 24 * d * e * r + 100 * d * e ^ 2 +
    16 * d * e ^ 3 + 39 * d ^ 2 + 12 * d ^ 2 * r + 100 * d ^ 2 * e + 24 * d ^ 2 * e ^ 2 +
    36 * d ^ 3 + 24 * d ^ 3 * e + 8 * d ^ 4 with hP0
  have key0 : 4 * (1 + ((2 * (d + e) + 1) * (d + e) + r) + (2 * (d + e) + 1) ^ 2) ^ 2 =
      8 * ((d + 2 * e + 1) * (2 * d + 1)) +
        4 * ((d + 2 * e + 1) * d) * ((d + 2 * e + 1) * (d + 2 * e)) +
        ((2 * (d + e) + 1) * (d + e) + r) ^ 2 +
        2 * ((2 * (d + e) + 1) * (2 * (d + e) + 1) +
          (1 + ((2 * (d + e) + 1) * (d + e) + r) + (2 * (d + e) + 1) * (d + e))) ^ 2 + P0 := by
    rw [hP0]
    ring
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [key0]
    simp only [zero_add, one_pow, mul_one]
    exact Nat.le_add_right _ _
  · set X := (d + 2 * e + 1) * (2 * d + 1) with hX
    have h1 : 8 * X * (m + 1) ^ 2 ≤ 8 * X + 24 * (X * m ^ 2) := by
      have hM3 : (m + 1) ^ 2 ≤ 1 + 3 * m ^ 2 := by nlinarith
      calc 8 * X * (m + 1) ^ 2 ≤ 8 * X * (1 + 3 * m ^ 2) := Nat.mul_le_mul_left _ hM3
        _ = 8 * X + 24 * (X * m ^ 2) := by ring
    have h2 : 65536 * (X * m ^ 2) ≤ X * (2 * (d + e) + 1) ^ 2 := by
      have hsq : (256 * m) ^ 2 ≤ (2 * (d + e) + 1) ^ 2 := Nat.pow_le_pow_left hm 2
      calc 65536 * (X * m ^ 2) = X * (256 * m) ^ 2 := by ring
        _ ≤ X * (2 * (d + e) + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
    have h3 : 24 * (X * (2 * (d + e) + 1) ^ 2) ≤ 65536 * P0 := by
      have hrest : 24 ≤ 524120 * d + 1048432 * e := by omega
      have key3 : 65536 * P0 + 24 = 24 * (X * (2 * (d + e) + 1) ^ 2) + (524120 * d + 1048432 * e +
          (524288 * r + 65536 * r ^ 2 + 917504 * e * r + 3866336 * e ^ 2 + 786432 * e ^ 2 * r +
            2883392 * e ^ 3 + 786432 * e ^ 4 + 917504 * d * r + 5111040 * d * e +
            1572864 * d * e * r + 6552544 * d * e ^ 2 + 1048192 * d * e ^ 3 + 2555472 * d ^ 2 +
            786432 * d ^ 2 * r + 6552256 * d ^ 2 * e + 1571904 * d ^ 2 * e ^ 2 + 2358816 * d ^ 3 +
            1572096 * d ^ 3 * e + 524096 * d ^ 4)) := by
        rw [hP0, hX]
        ring
      omega
    rw [key0]
    refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 65536)
    nlinarith [h1, h2, h3]

/-- A commitment header contains one byte per operator index. Bounding the number of indices
with the same byte bounds the possible commitment targets. -/
private theorem coupleTargets_le (d e m h n Ph : ℕ) (hn : n = 2 * (d + e) + 1) (hh : h = d + 2 * e + 1)
    (hm : 256 * m ≤ n) (hPh : 2 * Ph = h * (h - 1)) : 2 * (m + 1) ^ 2 ≤ 2 + Ph := by
  subst hn hh
  rw [show d + 2 * e + 1 - 1 = d + 2 * e by omega] at hPh
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · omega
  · have hk : 128 * m ≤ d + 2 * e := by omega
    have hsq : (128 * m + 1) * (128 * m) ≤ (d + 2 * e + 1) * (d + 2 * e) :=
      Nat.mul_le_mul (by omega) hk
    nlinarith

private theorem coupleHit_real {Q kc kt kp M hid Ph Qh X2 A2 h u w : ℝ} (hu : 0 ≤ u)
    (hQ : 0 ≤ Q) (F1 : M + hid * w + Ph * u ≤ 1 + hid + Ph)
    (F2 : 4 * (h * kc * M + h * kt * hid * w + h * kp * Ph * u) + X2 ≤ 2 * A2)
    (hPh : 2 * Ph = Qh) :
    X2 * (u * 4⁻¹) + ((Q + h * kc) * (M * u) + (Q + h * kt) * (hid * (w * u)) +
      (Q + h * kp) * (Ph * (u * u))) ≤ (2 * Q * (1 + hid) + Q * Qh + A2) * (u * 2⁻¹) := by
  subst hPh
  have bracket : X2 * 4⁻¹ + ((Q + h * kc) * M + (Q + h * kt) * (hid * w) +
      (Q + h * kp) * (Ph * u)) ≤ (2 * Q * (1 + hid) + Q * (2 * Ph) + A2) * 2⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left F1 hQ]
  have := mul_le_mul_of_nonneg_left bracket hu
  nlinarith [this]

/-- **Hidden-cell guess bound**. For each kind of cell, multiply its query count by the guess
bound for one call. -/
private def coupleHitBound (D : Coalition C) (Q : ℕ) : ℝ≥0∞ :=
  ((Q + (C.n - D.1.card) * kindCount D .commit : ℕ) : ℝ≥0∞) *
      ((commitTargets C : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
    ((Q + (C.n - D.1.card) * kindCount D .term : ℕ) : ℝ≥0∞) *
      ((hiddenTermCount D : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ C.t) +
    ((Q + (C.n - D.1.card) * kindCount D .pair : ℕ) : ℝ≥0∞) *
      (((C.n - D.1.card).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2)

private theorem coupleHitBound_ne_top (D : Coalition C) (Q : ℕ) : coupleHitBound D Q ≠ ⊤ := by
  have inv_ne : (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
  unfold coupleHitBound
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩ <;>
    apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top, ENNReal.pow_ne_top]

/-- The collision of the hidden cells and the guess bound fit in `coupleHiddenError`. -/
private theorem coupleHitBound_toReal_le (D : Coalition C) (Q : ℕ) :
    hiddenCellsError C + (coupleHitBound D Q).toReal ≤ coupleHiddenError D Q := by
  have kc : kindCount D .commit = 2 * D.1.card + 1 := by simp [kindCount, kindWeight]
  have kt : kindCount D .term = termCount C := by simp [kindCount, kindWeight]
  have kp : kindCount D .pair = D.1.card := by simp [kindCount, kindWeight]
  have hT : C.n.choose 2 ≤ termCount C := by
    have h := Nat.choose_le_middle 2 C.n
    have e : C.n / 2 = C.t - 1 := by unfold Committee.n; omega
    rwa [e] at h
  have hdt : D.1.card ≤ C.t - 1 := D.2
  obtain ⟨e, he⟩ : ∃ e, C.t = D.1.card + e + 1 := ⟨C.t - 1 - D.1.card, by have := C.one_le_t; omega⟩
  have hn : C.n = 2 * (D.1.card + e) + 1 := by unfold Committee.n; omega
  have hh : C.n - D.1.card = D.1.card + 2 * e + 1 := by omega
  have hP : C.n.choose 2 = C.n * (D.1.card + e) := by
    rw [Nat.choose_two_right, hn, Nat.add_sub_cancel,
      show (2 * (D.1.card + e) + 1) * (2 * (D.1.card + e)) =
        2 * ((2 * (D.1.card + e) + 1) * (D.1.card + e)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  obtain ⟨r, hr⟩ : ∃ r, termCount C = C.n.choose 2 + r := ⟨_, (Nat.add_sub_cancel' hT).symm⟩
  have hPh : 2 * (C.n - D.1.card).choose 2 = (C.n - D.1.card) * (C.n - D.1.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have hhid : hiddenTermCount D ≤ termCount C := by
    have := knownTermCount_add_hiddenTermCount D
    omega
  have hm : 256 * (C.n / 256) ≤ C.n := Nat.mul_div_le C.n 256
  have hu : (0 : ℝ) ≤ (2 ^ 256 : ℝ)⁻¹ := by positivity
  have hu2 : (2 ^ 256 : ℝ)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  have hw0 : (0 : ℝ) ≤ ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e) := by positivity
  have hw1 : ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e) ≤ 1 :=
    pow_le_one₀ hu (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have hhidR : (0 : ℝ) ≤ hiddenTermCount D := Nat.cast_nonneg _
  have hPhR : (0 : ℝ) ≤ ((C.n - D.1.card).choose 2 : ℕ) := Nat.cast_nonneg _
  have F1 : (commitTargets C : ℝ) + (hiddenTermCount D : ℝ) * ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e) +
      (((C.n - D.1.card).choose 2 : ℕ) : ℝ) * (2 ^ 256 : ℝ)⁻¹ ≤
      1 + hiddenTermCount D + (((C.n - D.1.card).choose 2 : ℕ) : ℝ) := by
    have nQ := coupleTargets_le D.1.card e (C.n / 256) _ _ _ hn hh hm hPh
    have nQR : 2 * (commitTargets C : ℝ) ≤ 2 + (((C.n - D.1.card).choose 2 : ℕ) : ℝ) := by
      unfold commitTargets
      exact_mod_cast nQ
    have a := mul_le_of_le_one_right hhidR hw1
    have b := mul_le_mul_of_nonneg_left hu2 hPhR
    linarith
  have F2 : 4 * (((C.n - D.1.card : ℕ) : ℝ) * (2 * (D.1.card : ℝ) + 1) * (commitTargets C : ℝ) +
      ((C.n - D.1.card : ℕ) : ℝ) * (termCount C : ℝ) * (hiddenTermCount D : ℝ) *
        ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e) +
      ((C.n - D.1.card : ℕ) : ℝ) * (D.1.card : ℝ) * (((C.n - D.1.card).choose 2 : ℕ) : ℝ) *
        (2 ^ 256 : ℝ)⁻¹) + (((C.n * C.n + (1 + termCount C + C.n.choose 2)) ^ 2 : ℕ) : ℝ) ≤
      2 * (((1 + termCount C + C.n ^ 2) ^ 2 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (D.1.card + e) with hs | hs
    · have hd0 : D.1.card = 0 := by omega
      have he0 : e = 0 := by omega
      have hn1 : C.n = 1 := by omega
      have hT1 : termCount C = 1 := by
        unfold termCount
        rw [show C.t - 1 = 0 by omega]
        exact Nat.choose_zero_right _
      have hM1 : commitTargets C = 1 := commitTargets_eq_one (by omega)
      have hhid1 : (hiddenTermCount D : ℝ) ≤ 1 := by exact_mod_cast hT1 ▸ hhid
      rw [hs, pow_zero, hd0, hn1, hT1, hM1]
      norm_num
      linarith
    · have nC := coupleConst_le D.1.card e r (C.n / 256) (C.n - D.1.card) C.n (C.n.choose 2)
        (termCount C) (commitTargets C) ((C.n - D.1.card).choose 2) hn hh hP hr rfl hm hPh hs
      have nCR : 8 * (((C.n - D.1.card : ℕ) : ℝ) * (2 * (D.1.card : ℝ) + 1)) *
            (commitTargets C : ℝ) +
          8 * (((C.n - D.1.card : ℕ) : ℝ) * (D.1.card : ℝ)) *
            (((C.n - D.1.card).choose 2 : ℕ) : ℝ) + (termCount C : ℝ) ^ 2 +
          2 * (((C.n * C.n + (1 + termCount C + C.n.choose 2)) ^ 2 : ℕ) : ℝ) ≤
          4 * (((1 + termCount C + C.n ^ 2) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast nC
      have hw8 : 8 * ((C.n - D.1.card : ℕ) : ℝ) * ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e) ≤ 1 := by
        have nat := eight_mul_le_two_pow (D.1.card + e) hs
        have hhR : ((C.n - D.1.card : ℕ) : ℝ) ≤ 2 * ((D.1.card : ℝ) + e) + 1 := by
          rw [hh]
          push_cast
          linarith [(Nat.cast_nonneg D.1.card : (0 : ℝ) ≤ D.1.card)]
        have hcast : (8 * (2 * ((D.1.card : ℝ) + e) + 1)) ≤ 2 ^ (256 * (D.1.card + e)) := by
          exact_mod_cast nat
        have hpos : (0 : ℝ) < 2 ^ (256 * (D.1.card + e)) := by positivity
        have e1 : ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e) = (2 ^ (256 * (D.1.card + e)) : ℝ)⁻¹ := by
          rw [inv_pow, ← pow_mul]
        rw [e1, mul_assoc, ← div_eq_mul_inv, ← mul_div_assoc, div_le_one hpos]
        linarith
      have hTR : (0 : ℝ) ≤ termCount C := Nat.cast_nonneg _
      have hhidT : (hiddenTermCount D : ℝ) ≤ termCount C := by exact_mod_cast hhid
      have termPart : 8 * (((C.n - D.1.card : ℕ) : ℝ) * (termCount C : ℝ) * (hiddenTermCount D : ℝ) *
          ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e)) ≤ (termCount C : ℝ) ^ 2 := by
        have hTH := mul_nonneg hTR hhidR
        calc 8 * (((C.n - D.1.card : ℕ) : ℝ) * (termCount C : ℝ) * (hiddenTermCount D : ℝ) *
              ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e)) =
              ((termCount C : ℝ) * hiddenTermCount D) *
                (8 * ((C.n - D.1.card : ℕ) : ℝ) * ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e)) := by ring
          _ ≤ (termCount C : ℝ) * hiddenTermCount D * 1 := mul_le_mul_of_nonneg_left hw8 hTH
          _ ≤ (termCount C : ℝ) ^ 2 := by nlinarith
      have hu1 : (2 ^ 256 : ℝ)⁻¹ ≤ 1 := hu2.trans (by norm_num)
      have pairPart : ((C.n - D.1.card : ℕ) : ℝ) * (D.1.card : ℝ) *
          (((C.n - D.1.card).choose 2 : ℕ) : ℝ) * (2 ^ 256 : ℝ)⁻¹ ≤
          ((C.n - D.1.card : ℕ) : ℝ) * (D.1.card : ℝ) * (((C.n - D.1.card).choose 2 : ℕ) : ℝ) :=
        mul_le_of_le_one_right (by positivity) hu1
      linarith
  unfold coupleHitBound hiddenCellsError coupleHiddenError seedHideCells
  have inv_ne : (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2
      ⟨by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top, ENNReal.pow_ne_top],
        by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top, ENNReal.pow_ne_top]⟩)
      (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top, ENNReal.pow_ne_top]),
    ENNReal.toReal_add (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top,
      ENNReal.pow_ne_top]) (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top,
      ENNReal.pow_ne_top])]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  rw [kc, kt, kp]
  have h258 : ((2 : ℝ) ^ 258)⁻¹ = (2 ^ 256 : ℝ)⁻¹ * 4⁻¹ := by
    rw [show (2 : ℝ) ^ 258 = 2 ^ 256 * 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add], mul_inv]
  have h257 : ((2 : ℝ) ^ 257)⁻¹ = (2 ^ 256 : ℝ)⁻¹ * 2⁻¹ := by
    rw [show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ 2 256, mul_inv]
  have ht : ((2 ^ 256 : ℝ)⁻¹) ^ C.t = ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e) * (2 ^ 256 : ℝ)⁻¹ := by
    rw [← pow_succ]
    exact congrArg _ he
  rw [div_eq_mul_inv, div_eq_mul_inv, h258, h257, ht, sq ((2 ^ 256 : ℝ)⁻¹)]
  have key := coupleHit_real (Q := (Q : ℝ)) (kc := 2 * (D.1.card : ℝ) + 1)
    (kt := (termCount C : ℝ)) (kp := (D.1.card : ℝ))
    (Qh := ((C.n - D.1.card : ℕ) : ℝ) * ((C.n - D.1.card - 1 : ℕ) : ℝ)) hu (Nat.cast_nonneg Q) F1
    F2 (by exact_mod_cast hPh)
  push_cast at key ⊢
  linarith

end Count

section Hop

variable (aes : Aes) (Th : HashInput → HashOutput)

/-- For bounded network and continuation queries, `coupleHiddenError` at the combined count
bounds the difference in acceptance between real and ideal seed generation. -/
private theorem seedPhaseIdeal_abs_le_coupleHiddenError (D : Coalition C) (net : NetAdversary HashSpec C E)
    (start step tail : ℕ) (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hrest : ∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail) :
    |streamAccepts (baseCache Th)
          (seedPhase (hiddenHash (romHash C aes) D) D (Mpc.liftNet net) >>= rest) -
        streamAccepts (baseCache Th) (seedPhaseIdeal aes D net >>= rest)| ≤
      coupleHiddenError D (start + (setupRounds + 1) * step + tail) := by
  have hit := prEvent_idealRun_hidden_le_of aes Th D net start step tail hstart hstep rest hrest _ _
    _ (prEvent_mem_hiddenCommits_le_targets D) (prEvent_mem_hiddenTerms_le_hidden D)
    (prEvent_mem_hiddenPairs_le_honest D)
  have hitR : (Pr{let b ← allParts >>= fun own => samplePriv >>= fun priv =>
        (fun z => decide (∃ y, y ∈ idealHiddenCells D own ∧ z.2.1 y ≠ none)) <$>
          idealRun aes Th D net rest priv own}[b = true]).toReal ≤
      (coupleHitBound D (start + (setupRounds + 1) * step + tail)).toReal :=
    ENNReal.toReal_mono (coupleHitBound_ne_top D _) hit
  have swap := seedPhaseIdeal_abs_le_hit aes Th D net rest
  have arith := coupleHitBound_toReal_le D (start + (setupRounds + 1) * step + tail)
  linarith

/-- `coupleHiddenError` grows with the count of the calls. -/
private theorem coupleHiddenError_mono (D : Coalition C) {q q' : ℕ} (h : q ≤ q') :
    coupleHiddenError D q ≤ coupleHiddenError D q' := by
  unfold coupleHiddenError
  gcongr

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- **Continuation query bound**. If the test makes no setup call, only the forger's main
program and the network rounds of its ceremonies can query seed generation cells. -/
def DealtStreamRestCounted : Prop :=
  ∀ (test : ForgeryTest C), TestNoSetupCall test →
    ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (step main : ℕ),
      (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step) →
      IsQueryBoundP A.main (IsForgerHash HashSpec C A.net.State) main →
      ∀ z, IsQueryBoundP (dealtStreamRestTest aes K circuits settings ceremonies test D A z)
        (WorldCounted (hs := HashSpec) (SeedGenCell C))
        (ceremonies * (baseTreeFuel C circuits settings + 1) * step + main)

/-- **The first hop in the stream world** from the count of the rest of the dealt game. -/
theorem coupleIdealIsRealStream_of_counted
    (counted : DealtStreamRestCounted aes K circuits settings ceremonies) :
    CoupleIdealIsRealStream aes Th K circuits settings ceremonies := by
  intro test htest D A q hq
  obtain ⟨start, step, main, hsum, hstart, hstep, hmain⟩ := hq
  have hc := counted test htest D A step main hstep hmain
  have h := seedPhaseIdeal_abs_le_coupleHiddenError aes Th D A.net start step
    (ceremonies * (baseTreeFuel C circuits settings + 1) * step + main) hstart hstep
    (dealtStreamRestTest aes K circuits settings ceremonies test D A) hc
  have hle : coupleHiddenError D (start + (setupRounds + 1) * step +
      (ceremonies * (baseTreeFuel C circuits settings + 1) * step + main)) ≤
      coupleHiddenError D q := by
    refine coupleHiddenError_mono D ?_
    have hsplit : (setupRounds + 1 + ceremonies * (baseTreeFuel C circuits settings + 1)) * step =
        (setupRounds + 1) * step + ceremonies * (baseTreeFuel C circuits settings + 1) * step := by
      ring
    unfold ceremonyRounds at hsum
    rw [hsplit] at hsum
    omega
  have h' := (abs_le.1 h).1
  change streamAccepts (baseCache Th) (seedPhaseIdeal aes D A.net >>=
      dealtStreamRestTest aes K circuits settings ceremonies test D A) ≤
    streamAccepts (baseCache Th) (seedPhase (hiddenHash (romHash C aes) D) D (Mpc.liftNet A.net) >>=
      dealtStreamRestTest aes K circuits settings ceremonies test D A) + coupleHiddenError D q
  linarith

end Hop

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

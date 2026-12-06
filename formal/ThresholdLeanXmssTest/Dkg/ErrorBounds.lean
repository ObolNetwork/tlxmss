module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Statements

/-!
# Error bounds at the ceremony and query limits

The tests bound `ceremonyCopyError` and `seedGenHashError` by `2^-94` at the stated scale.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

variable {C : Committee}

/-- At most `2^17` ceremonies of at most `2^16` batches each, at most 32 operators and at most
`2^80` hash calls: the birthday bound of the copy hashes of the game is at most `2^-94`. -/
theorem ceremonyCopyError_le (circuits : RowCircuits) (settings : Settings) (ceremonies q : ℕ)
    (batches : ∀ x, (genProgram C circuits settings x).batches ≤ 2 ^ 16)
    (count : ceremonies ≤ 2 ^ 17) (operators : C.n ≤ 32) (budget : q ≤ 2 ^ 80) :
    ceremonyCopyError C circuits settings ceremonies q ≤ 1 / 2 ^ 94 := by
  have hb : ceremonyBatches C circuits settings ceremonies ≤ 2 ^ 33 := by
    unfold ceremonyBatches
    have : (Finset.univ.sup fun x => (genProgram C circuits settings x).batches) ≤ 2 ^ 16 :=
      Finset.sup_le fun x _ => batches x
    calc ceremonies * _ ≤ 2 ^ 17 * 2 ^ 16 := Nat.mul_le_mul count this
      _ = 2 ^ 33 := by norm_num
  have ht : termHashes C ≤ 2 ^ 38 := by
    unfold termHashes termCount
    have h₁ : C.n.choose (C.t - 1) ≤ 2 ^ 32 :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) operators)
    calc 2 * C.n * C.n.choose (C.t - 1) ≤ 2 * 32 * 2 ^ 32 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 operators) h₁
      _ ≤ 2 ^ 38 := by norm_num
  have hs : (q + ceremonyBatches C circuits settings ceremonies * termHashes C) ^ 2 ≤ 2 ^ 162 := by
    have : q + ceremonyBatches C circuits settings ceremonies * termHashes C ≤ 2 ^ 81 := by
      have := Nat.mul_le_mul hb ht
      calc _ ≤ 2 ^ 80 + 2 ^ 33 * 2 ^ 38 := Nat.add_le_add budget this
        _ ≤ 2 ^ 81 := by norm_num
    calc _ ≤ (2 ^ 81) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ 162 := by norm_num
  unfold ceremonyCopyError
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (((q + ceremonyBatches C circuits settings ceremonies * termHashes C) ^ 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 162 := by exact_mod_cast hs
  calc (((q + ceremonyBatches C circuits settings ceremonies * termHashes C) ^ 2 : ℕ) : ℝ) *
        2 ^ 94 ≤ 2 ^ 162 * 2 ^ 94 := by gcongr
    _ = 1 * 2 ^ 256 := by norm_num

/-- At most 32 operators and at most `2^80` hash calls: the error of the seed generation is at most
`2^-94`. -/
theorem seedGenHashError_le (q : ℕ) (operators : C.n ≤ 32) (budget : q ≤ 2 ^ 80) :
    seedGenHashError C q ≤ 1 / 2 ^ 94 := by
  have hc : C.n.choose (C.t - 1) ≤ 2 ^ 32 :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) operators)
  have hp : C.n.choose 2 ≤ 2 ^ 32 :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) operators)
  have hsecrets : seedGenSecrets C ≤ 2 ^ 40 := by
    unfold seedGenSecrets termCount
    have h₁ : C.n * (1 + C.n.choose (C.t - 1) + C.n) ≤ 32 * (1 + 2 ^ 32 + 32) :=
      Nat.mul_le_mul operators (by omega)
    have h₂ : C.n ^ 2 ≤ 32 ^ 2 := Nat.pow_le_pow_left operators 2
    omega
  have hs : (q + seedGenSecrets C) ^ 2 ≤ 2 ^ 162 := by
    have : q + seedGenSecrets C ≤ 2 ^ 81 := by omega
    calc _ ≤ (2 ^ 81) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ 162 := by norm_num
  unfold seedGenHashError
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (((q + seedGenSecrets C) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 162 := by exact_mod_cast hs
  calc (((q + seedGenSecrets C) ^ 2 : ℕ) : ℝ) * 2 ^ 94 ≤ 2 ^ 162 * 2 ^ 94 := by gcongr
    _ = 1 * 2 ^ 256 := by norm_num

end ThresholdLeanXmss.Dkg.TreeGeneration

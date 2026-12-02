module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Assembly
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneBound
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerAssembly

/-!
# The arithmetic of the joint target at 127 bits

`2^-127` is twice `2^-128`.

With `2^127` own hash calls or more, the joint target allows every probability.

Two disjoint classes in a third class have at most the own count of the third class.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.HashSig (HashInput HashOutput)

/-! ## The arithmetic of the joint target -/

/-- `2^-127` is twice `2^-128`. -/
theorem inv_two_pow_127 : (2 : ℝ≥0∞)⁻¹ ^ 127 = 2 * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl, pow_succ _ 127, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ 127),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- With `2^127` own hash calls or more, the joint target allows every probability. -/
theorem one_le_joint {q : ℕ} (hq : 2 ^ 127 ≤ q) :
    1 ≤ ((q : ℝ≥0∞) + slackTarget) * (2 : ℝ≥0∞)⁻¹ ^ 127 := by
  have h2 : (2 : ℝ≥0∞) ^ 127 * (2 : ℝ≥0∞)⁻¹ ^ 127 = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc (1 : ℝ≥0∞) = ((2 ^ 127 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 127 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, h2]
    _ ≤ ((q : ℝ≥0∞) + slackTarget) * (2 : ℝ≥0∞)⁻¹ ^ 127 := by
        refine mul_le_mul' ?_ le_rfl
        exact (Nat.cast_le.mpr hq).trans le_self_add

end LeanXmssStaged

/-! ## The own count of two disjoint classes -/

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.HashSig (HashInput)

/-- Two disjoint classes in a third class have at most the own count of the third class. -/
theorem ownCount_add_le_of_sub (z : Input × View) (a : AdvD) {R S U : OracleWorld.Domain → Prop}
    [DecidablePred R] [DecidablePred S] [DecidablePred U] (hdisjoint : ∀ t, ¬ (R t ∧ S t))
    (hR : ∀ t, R t → U t) (hS : ∀ t, S t → U t) :
    ownCount R z a + ownCount S z a ≤ ownCount U z a := by
  unfold ownCount
  rw [← expectedSimulatedCost_add]
  refine expectedSimulatedCost_mono _ (fun input _ => ?_) _ _
  rcases input with t | request
  · by_cases hr : R t
    · have hs : ¬ S t := fun hs => hdisjoint t ⟨hr, hs⟩
      simp [IsOwnQuery, hr, hs, hR t hr]
    · by_cases hs : S t
      · simp [IsOwnQuery, hr, hs, hS t hs]
      · simp [IsOwnQuery, hr, hs]
  · simp [IsOwnQuery]

end LeanXmssStaged.CappedChain

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.OracleCache
public import ThresholdLeanXmssDkg.Proofs.Mpc.BuildingBlocks

/-!
# Event bounds and seed encoding

A bound for every reachable continuation bounds the event after a draw. The lane encoding
distinguishes seeds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Tprf
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (Lanes2 digestEquiv)
open OracleComp OracleSpec ENNReal

attribute [local instance low] Classical.propDecidable

/-! ## Event probability after a draw -/

/-- A bound on the event of each continuation on the support bounds the event after the draw. -/
theorem prEvent_bind_le_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (q : β → Prop) {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, Pr{let z ← f a}[q z] ≤ ε) :
    Pr{let z ← mx >>= f}[q z] ≤ ε := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc ∑' a, Pr{let z ← mx}[z = a] * Pr{let z ← f a}[q z]
      ≤ ∑' a, Pr{let z ← mx}[z = a] * ε := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ support mx
        · gcongr
          exact h a ha
        · rw [prEvent_eq_zero_of_not_mem_support mx ha, zero_mul, zero_mul]
    _ = ε := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-! ## Injectivity of the lane encoding -/

/-- The lane representation determines the seed. -/
theorem lanes4_injective' : Function.Injective Tsig.lanes4 := by
  intro v w h
  simp only [Tsig.lanes4] at h
  injection h with h0 h1 h2 h3
  have k0 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h0)
  have k1 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h1)
  have k2 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h2)
  have k3 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h3)
  simp only [BitVec.getLsbD_extractLsb'] at k0 k1 k2 k3
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i < 64 ∨ (64 ≤ i ∧ i < 128) ∨ (128 ≤ i ∧ i < 192) ∨ 192 ≤ i by omega) with h | h | h | h
  · simpa [h] using k0 i
  · have := k1 (i - 64)
    simp only [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, decide_true,
      Bool.true_and] at this
    exact this
  · have := k2 (i - 128)
    simp only [show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega, decide_true,
      Bool.true_and] at this
    exact this
  · have := k3 (i - 192)
    simp only [show i - 192 < 64 by omega, show 192 + (i - 192) = i by omega, decide_true,
      Bool.true_and] at this
    exact this

end ThresholdLeanXmss.Mpc

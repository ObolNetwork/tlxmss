module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Hops
public import EthLib.Cryptography.Proofs.Xmss.Address

/-!
# The bytes of a point give the point

`layout` proves `Layout`, the premise of hop 2 and of hop 5 on the bytes of a point.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open Tsig (Point tweak)

-- Source: `Address.toNat_encode_lo` of `EthLib/Cryptography/Proofs/Xmss/Address.lean`, at free values of the fields.
/-- The first lane of `enc(tau, mu, hi, lo)` is the integer `lo + 2^32 hi + 2^56 (tau + 32 mu)`. -/
theorem toNat_tweak_lo (tau mu : ℕ) (hi : Fin (2 ^ 24)) (lo : UInt32) (ht : tau + 32 * mu < 2 ^ 8) :
    (tweak tau mu hi lo).lo.toNat = lo.toNat + 2 ^ 32 * hi.val + 2 ^ 56 * (tau + 32 * mu) := by
  have hlo : lo.toNat < 2 ^ 32 := lo.toNat_lt_size
  have hhi := hi.isLt
  simp only [tweak, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt32.toNat_toUInt64]
  generalize lo.toNat = a at *
  generalize hi.val = b at *
  generalize tau + 32 * mu = c at *
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  simp only [show UInt64.toNat 32 = 32 from rfl, show UInt64.toNat 56 = 56 from rfl, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  rw [Nat.or_comm a, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

/-- The integer of the first lane of a point. A chain point has the type code 0, and a randomizer
point has the type code 7. -/
theorem toNat_encode_lo : ∀ x : Point, x.encode.lo.toNat =
    match x with
    | .chain layer e i mu => e.toNat + 2 ^ 32 * (i.val + 2 ^ 23 * layer.toNat) + 2 ^ 56 * (32 * mu.val)
    | .randomizer layer e => e.toNat + 2 ^ 32 * (2 ^ 23 * layer.toNat) + 2 ^ 56 * 7
  | .chain layer e i mu => by
      have := mu.isLt
      simp only [CHAIN_LENGTH] at this
      rw [Point.encode, toNat_tweak_lo _ _ _ _ (by omega)]
      simp [layerHi]
  | .randomizer layer e => by
      rw [Point.encode, toNat_tweak_lo _ _ _ _ (by omega)]
      simp [layerHi]

/-- The bytes of a point give the point. -/
theorem layout : Layout where
  encode_injective := by
    intro x y h
    have h := congrArg (fun z => z.lo.toNat) h
    simp only [toNat_encode_lo] at h
    cases x with
    | chain layer e i mu =>
      cases y with
      | chain layer' e' i' mu' =>
        have := e.toNat_lt_size; have := e'.toNat_lt_size; have := i.isLt; have := i'.isLt
        have := mu.isLt; have := mu'.isLt
        simp only [UInt32.size, V, CHAIN_LENGTH] at *
        obtain rfl : layer = layer' := by cases layer <;> cases layer' <;> simp only [Layer.toNat] at h <;> first | rfl | omega
        obtain rfl : e = e' := UInt32.toNat_inj.mp (by omega)
        obtain rfl : i = i' := Fin.ext (by omega)
        obtain rfl : mu = mu' := Fin.ext (by omega)
        rfl
      | randomizer layer' e' =>
        have := e.toNat_lt_size; have := e'.toNat_lt_size; have := i.isLt; have := mu.isLt
        simp only [UInt32.size, V, CHAIN_LENGTH] at *
        cases layer <;> cases layer' <;> simp only [Layer.toNat] at h <;> omega
    | randomizer layer e =>
      cases y with
      | chain layer' e' i' mu' =>
        have := e.toNat_lt_size; have := e'.toNat_lt_size; have := i'.isLt; have := mu'.isLt
        simp only [UInt32.size, V, CHAIN_LENGTH] at *
        cases layer <;> cases layer' <;> simp only [Layer.toNat] at h <;> omega
      | randomizer layer' e' =>
        have := e.toNat_lt_size; have := e'.toNat_lt_size
        simp only [UInt32.size] at *
        obtain rfl : layer = layer' := by cases layer <;> cases layer' <;> simp only [Layer.toNat] at h <;> first | rfl | omega
        obtain rfl : e = e' := UInt32.toNat_inj.mp (by omega)
        rfl

end ThresholdLeanXmss.Tprf

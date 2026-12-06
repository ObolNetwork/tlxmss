module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CompleteKeys

/-!
# Fixed keys violate the dealer distance bound

This control of `SeedKeysNearDealer` distinguishes fixed keys by the dealer's uniform parameter.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {C : Committee}

/-- A fresh parameter equals a fixed value with probability at most `2^-128`. -/
private theorem prEvent_lanes2_eq_le (y : PublicParam) :
    Pr{let a ← ($ᵗ BitVec 128 : ProbComp (BitVec 128))}[Tsig.lanes2 a = y] ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter fun a : BitVec 128 => Tsig.lanes2 a = y).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => HashSig.ofDigestLanes_injective
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hbv : (Fintype.card (BitVec 128) : ℝ≥0∞) = 2 ^ 128 := by
    simp
    norm_num
  rw [hbv, ENNReal.div_eq_inv_mul]
  calc ((2 : ℝ≥0∞) ^ 128)⁻¹ * ((Finset.univ.filter fun a : BitVec 128 => Tsig.lanes2 a = y).card :
        ℝ≥0∞)
      ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ * 1 := by gcongr; exact_mod_cast hcard
    _ = _ := mul_one _

/-- The keys of the dealer equal fixed keys with probability at most `2^-128`. -/
private theorem prEvent_dealerSeedKeys_eq_le (Th : HashInput → HashOutput)
    (k0 : C.Party → Option (Tsig.Keys C)) :
    Pr{let k ← dealerSeedKeys (C := C) Th}[k = k0] ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  have i0 : C.Party := ⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩
  let y : PublicParam := ((k0 i0).map Tsig.Keys.publicParam).getD ⟨0, 0⟩
  have fst : (Prod.fst <$> (($ᵗ BitVec 128 : ProbComp _) >>= fun a =>
      ($ᵗ (C.Term → BitVec 256) : ProbComp _) >>= fun b =>
        ($ᵗ (C.Pair → BitVec 256) : ProbComp _) >>= fun d => (pure (a, b, d) : ProbComp _))) =ᵈ
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) := by
    simp only [map_bind, map_pure]
    refine (EvalDistEq.bind_right _ fun a =>
      (EvalDistEq.bind_right _ fun b => EvalDistEq.bind_const _ _).trans
        (EvalDistEq.bind_const _ _)).trans ?_
    rw [bind_pure]
  rw [dealerSeedKeys, runIn_dealerDraws, prEvent_map]
  calc _ ≤ Pr{let x ← (($ᵗ BitVec 128 : ProbComp _) >>= fun a =>
        ($ᵗ (C.Term → BitVec 256) : ProbComp _) >>= fun b =>
          ($ᵗ (C.Pair → BitVec 256) : ProbComp _) >>= fun d => (pure (a, b, d) : ProbComp _))}[
          Tsig.lanes2 x.1 = y] := by
        refine prEvent_mono _ _ _ fun x hx => ?_
        simp only [y, ← hx, dealerOf, Tsig.Dealer.keys, Option.map_some, Option.getD_some]
    _ = Pr{let a ← ($ᵗ BitVec 128 : ProbComp (BitVec 128))}[Tsig.lanes2 a = y] := by
        rw [← prEvent_map _ Prod.fst (fun a => Tsig.lanes2 a = y)]
        exact fst.prEvent_eq _
    _ ≤ _ := prEvent_lanes2_eq_le y

section Far

/-- The measurable space of `SeedKeysNearDealer`. -/
local instance : MeasurableSpace (C.Party → Option (Tsig.Keys C)) := ⊤

/-- **Fixed keys are far from the keys of the dealer**: at distance at least `1 - 2^-128`. The
bound `derivedKeyCollision C` of `SeedKeysNearDealer` is below `1 - 2^-128` for each committee with
`n ≤ 32`, so a seed generation with fixed keys breaks the claim. -/
theorem fixedKeys_far (Th : HashInput → HashOutput) (k0 : C.Party → Option (Tsig.Keys C)) :
    1 - ((2 : ℝ) ^ 128)⁻¹ ≤ measureTVDist (pure k0 : ProbComp _) (dealerSeedKeys (C := C) Th) := by
  classical
  have h := abs_prEvent_toReal_sub_le_measureTVDist (pure k0 : ProbComp _) (dealerSeedKeys (C := C) Th)
    (· = k0) measurable_from_top
  have hp := ENNReal.toReal_mono (by simp) (prEvent_dealerSeedKeys_eq_le (C := C) Th k0)
  simp only [prEvent_pure, ↓reduceIte, ENNReal.toReal_one] at h
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hp
  generalize (Pr{let y ← dealerSeedKeys (C := C) Th}[y = k0]).toReal = p at h hp
  generalize measureTVDist (pure k0 : ProbComp _) (dealerSeedKeys (C := C) Th) = d at h ⊢
  have := le_abs_self (1 - p)
  linarith

end Far

end ThresholdLeanXmss.Mpc

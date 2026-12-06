module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadBirthday

/-!
# Guesses of fresh hidden values

The chance that any hidden value hits a fixed seed set is at most the number of name and seed
pairs divided by the size of the seed space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- At a hidden name, a fixed seed has probability at most the reciprocal of the seed space
size. -/
theorem prEvent_privVal_eq_const_le {a : KeyName C} (ha : a ∈ hiddenNames (C := C)) (y : Seed) :
    Pr{let priv ← samplePriv (C := C)}[privVal priv a = y] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rcases a with _ | T | p
  · simp [hiddenNames] at ha
  · exact prEvent_set_eq_le (Ω := SeedPriv C) _
      (fun priv v => ⟨priv.commit, Function.update priv.term T v, priv.pair⟩)
      (samplePriv_setTerm T) (fun priv => priv.term T) (fun _ => y)
      (fun _ _ => Function.update_self _ _ _) fun _ _ => rfl
  · exact prEvent_set_eq_le (Ω := SeedPriv C) _
      (fun priv v => ⟨priv.commit, priv.term, Function.update priv.pair p v⟩)
      (samplePriv_setPair p) (fun priv => priv.pair p) (fun _ => y)
      (fun _ _ => Function.update_self _ _ _) fun _ _ => rfl

/-- A union bound over hidden names and seeds in the target set bounds the chance of any hit. -/
theorem prEvent_privVal_mem_le (S : Finset Seed) :
    Pr{let priv ← samplePriv (C := C)}[∃ a ∈ hiddenNames (C := C), privVal priv a ∈ S] ≤
      ((hiddenNames (C := C)).length * S.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  calc Pr{let priv ← samplePriv (C := C)}[∃ a ∈ hiddenNames (C := C), privVal priv a ∈ S]
      ≤ Pr{let priv ← samplePriv (C := C)}[∃ i ∈ (hiddenNames (C := C)).toFinset ×ˢ S,
          privVal priv i.1 = i.2] := by
        refine prEvent_mono _ _ _ fun priv ⟨a, ha, hS⟩ => ?_
        exact ⟨(a, privVal priv a), Finset.mem_product.2 ⟨List.mem_toFinset.2 ha, hS⟩, rfl⟩
    _ ≤ ((hiddenNames (C := C)).toFinset ×ˢ S).card * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
        prEvent_exists_finset_le_card_mul _ _ _ fun i hi =>
          prEvent_privVal_eq_const_le (List.mem_toFinset.1 (Finset.mem_product.1 hi).1) i.2
    _ ≤ _ := by
        gcongr
        rw [Finset.card_product]
        exact_mod_cast Nat.mul_le_mul_right _ (List.toFinset_card_le _)

end ThresholdLeanXmss.Mpc

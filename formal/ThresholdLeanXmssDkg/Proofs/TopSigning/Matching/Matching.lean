module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Bad

/-!
# The real world as the ideal world with the bad event
-/

@[expose] public section

set_option autoImplicit false

open OracleComp

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

attribute [local instance] Classical.propDecidable

open OracleSpec
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

variable {X : Type} [DecidableEq X] {enc : X → HashInput} {Dset : Set HashInput}

omit [DecidableEq X] in
/-- The real world with a log, with the log dropped, is the real world. -/
private theorem prEvent_deriveLog_eq_real (c₀ : HashSpec.QueryCache) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (A : α → Prop) :
    Pr{let z ← (simulateQ (deriveLogImpl enc Dset) oa).run (c₀, [])}[A z.1] =
      Pr{let z ← (simulateQ (deriveRealImpl enc) oa).run' c₀}[A z] := by
  rw [StateT.run'_eq, prEvent_map, deriveLogImpl,
    ← OracleComp.extendState_run_proj_eq (deriveRealImpl enc)
      (fun t _ _ _ log => deriveLogStep Dset t log) oa c₀ [], prEvent_map]
  rfl

/-- **The real world as the ideal world with the bad event.** From a byte cache with no answer
at a hidden input, an event of the output of the real world has the probability of the event or a
logged hidden input in the ideal world, when the event holds at each logged hidden input of the
real world with a log. -/
theorem prEvent_deriveReal_eq_or_bad (hinj : Function.Injective enc) (hD : ∀ x, enc x ∈ Dset)
    (c₀ : HashSpec.QueryCache) (hc₀ : ∀ x, c₀ (enc x) = none) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (A : α → Prop)
    (hA : ∀ z ∈ support ((simulateQ (deriveLogImpl enc Dset) oa).run (c₀, [])),
      DeriveLogBad enc z.2 → A z.1) :
    Pr{let z ← (simulateQ (deriveRealImpl enc) oa).run' c₀}[A z] =
      Pr{let z ← (simulateQ (deriveIdealImpl Dset) oa).run ⟨c₀, ∅, []⟩}[
        A z.1 ∨ DeriveBad enc z.2] := by
  set L := (simulateQ (deriveLogImpl enc Dset) oa).run (c₀, [])
  set I := (simulateQ (deriveIdealImpl Dset) oa).run ⟨c₀, ∅, []⟩
  have hstart : ((deriveMerge enc ⟨c₀, ∅, []⟩, ([] : List HashInput)) :
      HashSpec.QueryCache × List HashInput) = (c₀, []) := by
    rw [deriveMerge_start c₀ hc₀]
  have hdom : QueryImpl.DominatedUntilBad (deriveIdealImpl Dset) (deriveLogImpl enc Dset)
      (fun s : DeriveState X => (deriveMerge enc s, s.log)) (DeriveInv enc) (DeriveBad enc) :=
    fun t s hs hbs Q => ((deriveIdeal_agree_log hinj hD) t s hs hbs Q).trans_le
      (prEvent_mono _ _ _ fun _ hz => hz.1)
  -- Off the bad event the two runs agree.
  have hgood_le : Pr{let z ← I}[A z.1 ∧ ¬ DeriveBad enc z.2] ≤
      Pr{let z ← L}[A z.1 ∧ ¬ DeriveLogBad enc z.2] := by
    have h := hdom.prEvent_simulateQ_run_map_and_not_bad_le (deriveIdeal_preservesInv hD)
      deriveIdeal_preservesBad oa ⟨c₀, ∅, []⟩ (Or.inr hc₀)
      (fun z => A z.1 ∧ ¬ DeriveLogBad enc z.2)
    rw [hstart] at h
    refine le_trans (le_of_eq (prEvent_congr_of_support _ _ _ fun z _ => ?_)) h
    exact ⟨fun hz => ⟨⟨hz.1, hz.2⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  have hgood_ge : Pr{let z ← L}[A z.1 ∧ ¬ DeriveLogBad enc z.2] ≤
      Pr{let z ← I}[A z.1 ∧ ¬ DeriveBad enc z.2] := by
    have h := prEvent_simulateQ_run_and_not_bad_le_map
      (f := fun s : DeriveState X => (deriveMerge enc s, s.log))
      (fun t s hs hbs Q => ((deriveIdeal_agree_log hinj hD) t s hs hbs Q).ge)
      (deriveIdeal_preservesInv hD) deriveLog_preservesBad (fun _ _ h => h) oa ⟨c₀, ∅, []⟩
      (Or.inr hc₀) (fun z => A z.1)
    rwa [hstart] at h
  have hbad : Pr{let z ← I}[DeriveBad enc z.2] = Pr{let z ← L}[DeriveLogBad enc z.2] :=
    prEvent_deriveIdeal_bad_eq_log hinj hD c₀ hc₀ oa
  have hL : Pr{let z ← L}[A z.1] =
      Pr{let z ← L}[A z.1 ∧ ¬ DeriveLogBad enc z.2] + Pr{let z ← L}[DeriveLogBad enc z.2] := by
    rw [prEvent_eq_prEvent_and_add_prEvent_and_not L (fun z => A z.1) (fun z => ¬ DeriveLogBad enc z.2)]
    congr 1
    refine (prEvent_congr_of_support _ _ _ fun z hz => ?_)
    exact ⟨fun h => not_not.1 h.2, fun h => ⟨hA z hz h, not_not.2 h⟩⟩
  have hI : Pr{let z ← I}[A z.1 ∨ DeriveBad enc z.2] =
      Pr{let z ← I}[A z.1 ∧ ¬ DeriveBad enc z.2] + Pr{let z ← I}[DeriveBad enc z.2] := by
    rw [prEvent_eq_prEvent_and_add_prEvent_and_not I (fun z => A z.1 ∨ DeriveBad enc z.2)
      (fun z => ¬ DeriveBad enc z.2)]
    congr 1
    · refine (prEvent_congr_of_support _ _ _ fun z _ => ?_)
      exact ⟨fun h => ⟨h.1.resolve_right h.2, h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
    · refine (prEvent_congr_of_support _ _ _ fun z _ => ?_)
      exact ⟨fun h => not_not.1 h.2, fun h => ⟨Or.inr h, not_not.2 h⟩⟩
  rw [← prEvent_deriveLog_eq_real (Dset := Dset) c₀ oa A, hL, hI, hbad,
    le_antisymm hgood_ge hgood_le]

end ThresholdLeanXmss.Dkg.TreeGeneration

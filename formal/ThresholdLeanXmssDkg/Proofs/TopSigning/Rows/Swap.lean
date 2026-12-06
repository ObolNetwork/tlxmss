module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Read

/-!
# Exchanging lazy byte calls

A byte call outside the logged set commutes with any run of the ideal world.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C)

/-- A matched top mask cell. -/
def IsMatchedTopMask (x : {x : TopX C D // TopMatched D x}) : Prop :=
  IsTopMaskCell x.1.2

/-- A hidden call at a top mask cell in the world with hidden calls. -/
private def IsDeriveTopMask : (DeriveSpec (TopX C D)).Domain → Prop
  | .inr x => IsTopMaskCell x.2
  | _ => False

/-- A hidden call at a matched top mask cell in the world on the matched cells. -/
def IsRestrictTopMask : (DeriveSpec {x : TopX C D // TopMatched D x}).Domain → Prop
  | .inr x => IsMatchedTopMask D x
  | _ => False

variable {D}

/-- A computation that never reads the top mask cells calls no matched top mask cell in the world
on the matched cells. -/
theorem noTopMaskRead_restrict (enc : TopX C D → HashInput) {α : Type}
    (oa : OracleComp (DeriveOverSpec (TopX C D)) α) (h : NoTopMaskRead D oa) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl oa))
      (IsRestrictTopMask D) 0 := by
  refine isQueryBoundP_simulateQ_of_step _ (IsDeriveTopMask D) (IsRestrictTopMask D) (fun t => ?_) _ 0
    (isQueryBoundP_simulateQ_of_step _ (IsTopMaskCall D) (IsDeriveTopMask D) (fun t => ?_) _ 0 h)
  · rcases t with (n | b) | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · by_cases hm : TopMatched D x
      · simp only [deriveRestrictImpl, hm, dite_true]
        refine (isQueryBoundP_query_iff _ _ _).2 fun hS => ?_
        have : IsDeriveTopMask D (.inr x) := hS
        simp [this]
      · simp only [deriveRestrictImpl, hm, dite_false]
        exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · rcases t with n | b | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · refine (isQueryBoundP_query_iff _ _ _).2 fun hS => ?_
      have : IsTopMaskCall D (.inr (.inr x)) := hS
      simp [this]

end ThresholdLeanXmss.Dkg.TreeGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

open OracleComp OracleSpec MeasureTheory
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

attribute [local instance] Classical.propDecidable

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- A byte call outside `Dset` and one other call of the ideal world commute. -/
private theorem deriveIdeal_step_byte_swap {γ : Type} [MeasurableSpace γ] (t₀ : HashInput) (h₀ : t₀ ∉ Dset)
    (t : (DeriveSpec X).Domain) (s : DeriveState X)
    (f : HashOutput → (DeriveSpec X).Range t → DeriveState X → ProbComp γ) :
    𝒟[(deriveIdealImpl Dset (.inl (.inr t₀))).run s >>= fun z =>
        (deriveIdealImpl Dset t).run z.2 >>= fun y => f z.1 y.1 y.2] =
      𝒟[(deriveIdealImpl Dset t).run s >>= fun y =>
        (deriveIdealImpl Dset (.inl (.inr t₀))).run y.2 >>= fun z => f z.1 y.1 z.2] := by
  rcases t with (n | b) | x
  · simp only [deriveIdealImpl, StateT.run_mk, bind_map_left, h₀, ite_false]
    exact evalDist_bind_bind_swap _ _ _
  · simp only [deriveIdealImpl, StateT.run_mk, bind_map_left, h₀, ite_false]
    exact randomOracle.evalDist_run_bind_run_swap t₀ b s.cache
      fun u u' c => f u u' { s with cache := c, log := if b ∈ Dset then s.log ++ [b] else s.log }
  · simp only [deriveIdealImpl, StateT.run_mk, bind_map_left, h₀, ite_false]
    exact evalDist_bind_bind_swap _ _ _

/-- **A byte call outside `Dset` commutes with a run of the ideal world.** The answer, the output
and the final state have the same joint law in either order. -/
theorem deriveIdeal_byte_swap {α γ : Type} [MeasurableSpace γ] (t₀ : HashInput) (h₀ : t₀ ∉ Dset)
    (oa : OracleComp (DeriveSpec X) α) (s : DeriveState X)
    (f : HashOutput → α → DeriveState X → ProbComp γ) :
    𝒟[(deriveIdealImpl Dset (.inl (.inr t₀))).run s >>= fun z =>
        (simulateQ (deriveIdealImpl Dset) oa).run z.2 >>= fun w => f z.1 w.1 w.2] =
      𝒟[(simulateQ (deriveIdealImpl Dset) oa).run s >>= fun w =>
        (deriveIdealImpl Dset (.inl (.inr t₀))).run w.2 >>= fun z => f z.1 w.1 z.2] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, bind_assoc]
    rw [deriveIdeal_step_byte_swap t₀ h₀ t s fun u u' c =>
      (simulateQ (deriveIdealImpl Dset) (k u')).run c >>= fun w => f u w.1 w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun y _ => ih y.1 y.2

/-- **A byte call outside `Dset` with an unused answer is no call** for the law of the output and
of the log of the run after it. -/
theorem deriveIdeal_byte_drop {α : Type} (t₀ : HashInput) (h₀ : t₀ ∉ Dset)
    (oa : OracleComp (DeriveSpec X) α) (s : DeriveState X) :
    (fun w => (w.1, w.2.log)) <$> ((deriveIdealImpl Dset (.inl (.inr t₀))).run s >>= fun z =>
        (simulateQ (deriveIdealImpl Dset) oa).run z.2) =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s := by
  let _ : MeasurableSpace (α × List HashInput) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine (deriveIdeal_byte_swap t₀ h₀ oa s fun _ a s' => pure (a, s'.log)).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun w _ => ?_
  have e : ∀ z ∈ support ((deriveIdealImpl Dset (.inl (.inr t₀))).run w.2), z.2.log = w.2.log := by
    intro z hz
    simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    simp [h₀]
  rw [evalDist_bind_congr_of_support _ _ (fun _ => pure (w.1, w.2.log)) fun z hz => by rw [e z hz]]
  exact OracleComp.evalDist_bind_const _ _

end ThresholdLeanXmss.Dkg.TreeGeneration

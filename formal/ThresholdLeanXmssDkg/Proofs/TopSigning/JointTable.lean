module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Joint
public import EthLib.Cryptography.Proofs.HashSig.Interchange

/-!
# Comparing games at a fixed byte table

Every branch of a finite oracle program has a finite answer type.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

open ThresholdLeanXmss.Mpc

open EthLib.Cryptography
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

private theorem finite_reads {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) :
    ∃ S : Finset HashInput, ∀ (c : HashSpec.QueryCache) (f : QueryImpl HashSpec Id),
      (∀ x ∈ S, c x = some (f x)) →
      (simulateQ HashSpec.romImpl oa).run' c = simulateQ (unifFwdAnswerImpl f) oa := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨∅, fun _ _ _ => by simp⟩
  | query_bind t k ih =>
    cases t with
    | inl n =>
      choose sets ok using ih
      refine ⟨Finset.univ.biUnion sets, fun c f hc => ?_⟩
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
        roSim.run_apply_inl HashSpec.randomOracle, bind_map_left, map_bind, simulateQ_bind, simulateQ_spec_query]
      exact bind_congr fun u => ok u c f fun x hx => hc x (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hx⟩)
    | inr t =>
      choose sets ok using ih
      let U : Finset HashInput := Finset.univ.biUnion sets
      have hU : U = Finset.univ.biUnion sets := rfl
      clear_value U
      refine ⟨insert t U, fun c f hc => ?_⟩
      have ht : c t = some (f t) := hc t (Finset.mem_insert_self t U)
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind]
      change Prod.fst <$> ((HashSpec.randomOracle t).run c >>= _) = _
      rw [QueryImpl.withCaching_run_some _ ht, pure_bind, simulateQ_bind, simulateQ_spec_query]
      change _ = (pure (f t) >>= _)
      rw [pure_bind]
      apply ok (f t) c f
      intro x hx
      have hxU : x ∈ U := by
        rw [hU, Finset.mem_biUnion]
        exact ⟨f t, Finset.mem_univ _, hx⟩
      exact hc x (Finset.mem_insert_of_mem hxU)

private def readKeys : List HashInput → OracleComp HashSpec Unit
  | [] => pure ()
  | t :: ts => (liftM (HashSpec.query t) : OracleComp HashSpec _) >>= fun _ => readKeys ts

private theorem readKeys_fills (xs : List HashInput) (c : HashSpec.QueryCache)
    (z : Unit × HashSpec.QueryCache) (hz : z ∈ support ((simulateQ HashSpec.randomOracle (readKeys xs)).run c)) :
    ∀ t ∈ xs, ∃ u, z.2 t = some u := by
  induction xs generalizing c z with
  | nil => simp
  | cons x xs ih =>
    have heq : readKeys (x :: xs) = (liftM (HashSpec.query x) : OracleComp HashSpec _) >>= fun _ => readKeys xs := rfl
    rw [heq, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have hle := QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching uniformSampleImpl _ hz
      have hself : w.2 t = some w.1 := by
        cases h : c t with
        | none =>
          rw [QueryImpl.withCaching_run_none _ h, support_map] at hw
          obtain ⟨u, _, rfl⟩ := hw
          simp
        | some u =>
          rw [randomOracle.run_eq, h, support_pure, Set.mem_singleton_iff] at hw
          subst w
          exact h
      exact ⟨_, hle hself⟩
    · exact ih _ _ hz t ht

/-- EthLib's hash interchange lemma lifts equality of the coin laws at each fixed table to
equality of the lazy byte oracle laws from any cache. -/
theorem law_of_fixed {α : Type} (oa ob : OracleComp (unifSpec + HashSpec) α)
    (h : ∀ f : QueryImpl HashSpec Id,
      simulateQ (unifFwdAnswerImpl f) oa =ᵈ simulateQ (unifFwdAnswerImpl f) ob)
    (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl oa).run' c =ᵈ (simulateQ HashSpec.romImpl ob).run' c := by
  classical
  obtain ⟨A, ha⟩ := finite_reads oa
  obtain ⟨B, hb⟩ := finite_reads ob
  let keys := (A ∪ B).toList
  let pre := (simulateQ HashSpec.randomOracle (readKeys keys)).run c
  have drop (o : OracleComp (unifSpec + HashSpec) α) :
      (pre >>= fun w => (simulateQ HashSpec.romImpl o).run' w.2) =ᵈ
        (simulateQ HashSpec.romImpl o).run' c := by
    let _ : MeasurableSpace α := ⊤
    apply EvalDistEq.of_evalDist_eq
    simpa only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, pre] using
      HashSig.evalDist_simulateQ_run_bind_romImpl_discard (readKeys keys) o c (fun a => pure a)
  refine (drop oa).symm.trans ((EvalDistEq.bind_congr_of_support pre fun w hw => ?_).trans (drop ob))
  let f : QueryImpl HashSpec Id := fun t => (w.2 t).getD default
  have hf : ∀ t ∈ A ∪ B, w.2 t = some (f t) := by
    intro t ht
    obtain ⟨u, hu⟩ := readKeys_fills keys c w hw t (Finset.mem_toList.mpr ht)
    simp [f, hu]
  rw [ha w.2 f (fun t ht => hf t (Finset.mem_union_left _ ht)),
    hb w.2 f (fun t ht => hf t (Finset.mem_union_right _ ht))]
  exact h f

end ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

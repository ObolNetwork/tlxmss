module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Law

/-! # Eager sampling of the hidden table and the reachable byte inputs -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Mpc

open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {X α : Type} [DecidableEq X]

omit [DecidableEq X] in
/-- A fixed finite program sees finitely many byte inputs, including all its adaptive branches. -/
theorem exists_covered (oa : OracleComp (DeriveSpec X) α) : ∃ S, Covered S oa := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨∅, by simp [Covered]⟩
  | query_bind t k ih =>
    let B := fun u => (ih u).choose
    have hB := fun u => (ih u).choose_spec
    have fin : Fintype ((DeriveSpec X).Range t) := by
      rcases t with (n | b) | x
      · exact inferInstanceAs (Fintype (Fin (n+1)))
      · exact inferInstanceAs (Fintype HashOutput)
      · exact inferInstanceAs (Fintype HashOutput)
    let U := Finset.univ.biUnion B
    let S := match t with
      | .inl (.inr b) => insert b U
      | _ => U
    have hu : U ⊆ S := by rcases t with (n | b) | x <;> simp [S]
    refine ⟨S, (allQueriesSatisfy_query_bind_iff _ _ _).2 ⟨?_, fun u => ?_⟩⟩
    · rcases t with (n | b) | x <;> simp [S]
    · apply (hB u).mono
      rintro ((n | b) | x) h
      · trivial
      · exact hu (Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _, h⟩)
      · trivial

private theorem interchange {A B Z : Type} (a : ProbComp A) (b : ProbComp B) (k : A → B → ProbComp Z) :
    (a >>= fun u => b >>= k u) =ᵈ (b >>= fun v => a >>= fun u => k u v) := by
  let _ : MeasurableSpace Z := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap a b k)

private theorem absorb {I Z : Type} [Fintype I] [DecidableEq I] (i : I)
    (k : (I → HashOutput) → ProbComp Z) :
    ($ᵗ HashOutput >>= fun r => $ᵗ (I → HashOutput) >>= fun f => k (Function.update f i r)) =ᵈ
      ($ᵗ (I → HashOutput) >>= k) := by
  let _ : MeasurableSpace Z := ⊤
  let _ : MeasurableSpace HashOutput := ⊤
  let _ : DiscreteMeasurableSpace HashOutput := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update _ _ SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample i k)

private theorem fillCells_insert (c : (X →ₒ HashOutput).QueryCache) (x : X) (h : c x = none)
    (r : HashOutput) (f : X → HashOutput) :
    fillCells (c.cacheQuery x r) f = fillCells c (Function.update f x r) := by
  funext y
  by_cases hy : y = x
  · subst y
    simp [fillCells, h]
  · simp [fillCells, QueryCache.cacheQuery_of_ne _ _ hy, Function.update_of_ne hy]

private theorem fillBytes_insert (S : Finset HashInput) (c : HashSpec.QueryCache) (b : S)
    (h : c b.1 = none) (r : HashOutput) (g : S → HashOutput) :
    fillBytes S (c.cacheQuery b.val r) g = fillBytes S c (Function.update g b r) := by
  funext y
  by_cases hy : y = b.val
  · subst y
    simp [fillBytes, h, b.property]
  · simp only [fillBytes, QueryCache.cacheQuery_of_ne _ _ hy]
    split
    · rename_i hm
      rw [Function.update_of_ne (show (⟨y,hm⟩ : S) ≠ b from fun e => hy (congrArg Subtype.val e))]
    · rfl

/-- Eager and lazy reads give the same law for the output and log of every adaptive program. -/
theorem eagerLaw [Fintype X] : EagerLaw X := by
  intro α Dset S oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ s
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact ((EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _).trans
      (EvalDistEq.bind_const _ _)).symm
  | query_bind t k ih =>
    intro cov s
    obtain ⟨ht,hk⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).1 cov
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    rcases t with (n | b) | x
    · simp only [deriveIdealImpl, fixedImpl, StateT.run_mk, bind_map_left]
      refine (EvalDistEq.bind_right _ fun r => ih r (hk r) s).trans ?_
      refine (interchange _ _ _).trans (EvalDistEq.bind_right _ fun g => interchange _ _ _)
    · have hb : b ∈ S := ht
      simp only [deriveIdealImpl, StateT.run_mk, bind_map_left, randomOracle.run_eq, fixedImpl, pure_bind]
      cases h : s.cache b with
      | some r =>
        simp only [pure_bind, fillBytes, h, Option.getD_some]
        exact ih r (hk r) { s with log := if b ∈ Dset then s.log ++ [b] else s.log }
      | none =>
        simp only [bind_pure_comp, bind_map_left]
        refine (EvalDistEq.bind_right _ fun r => ih r (hk r)
          { s with cache := s.cache.cacheQuery b r, log := if b ∈ Dset then s.log ++ [b] else s.log }).trans ?_
        simp only [fillBytes_insert S s.cache (⟨b,hb⟩ : S) h]
        let K := fun g : S → HashOutput => $ᵗ (X → HashOutput) >>= fun f =>
          (simulateQ (fixedImpl Dset (fillBytes S s.cache g) (fillCells s.table f)) (k (g ⟨b,hb⟩))).run
            (if b ∈ Dset then s.log ++ [b] else s.log)
        have eqn := absorb (⟨b,hb⟩ : S) K
        simp only [K, Function.update_self, fillBytes, h, Option.getD_none, hb, dite_true] at eqn ⊢
        exact eqn
    · simp only [deriveIdealImpl, StateT.run_mk, bind_map_left, randomOracle.run_eq, fixedImpl,
        StateT.run_pure, pure_bind]
      cases h : s.table x with
      | some r =>
        simp only [pure_bind, fillCells, h, Option.getD_some]
        exact ih r (hk r) s
      | none =>
        simp only [bind_pure_comp, bind_map_left]
        refine (EvalDistEq.bind_right _ fun r => ih r (hk r)
          { s with table := s.table.cacheQuery x r }).trans ?_
        refine (interchange _ _ _).trans (EvalDistEq.bind_right _ fun g => ?_)
        let K := fun f : X → HashOutput =>
          (simulateQ (fixedImpl Dset (fillBytes S s.cache g) (fillCells s.table f)) (k (f x))).run s.log
        have eqn := absorb x K
        simp only [fillCells_insert _ _ h, K, Function.update_self, fillCells, h, Option.getD_none] at eqn ⊢
        exact eqn

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

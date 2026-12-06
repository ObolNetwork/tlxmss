module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Swap

/-!
# The unread cells of the ideal world

A call at a cell of the table whose answer is unused, before a run that never calls that cell, is no
call for the law of the output, the byte cache and the log (`deriveIdeal_table_drop`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

open OracleComp OracleSpec MeasureTheory
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

attribute [local instance] Classical.propDecidable

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- A call at the cell `y` changes the state only at `y`. -/
private theorem agreeOff_of_mem_table (y : X) (s : DeriveState X) :
    ∀ z ∈ support ((deriveIdealImpl Dset (.inr y)).run s), AgreeOff y s z.2 := by
  intro z hz
  simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨rfl, rfl, fun x hx => (randomOracle_run_other y s.table hr x hx).symm⟩

/-- **A call at an unread cell with an unused answer is no call** for the law of the output, the
byte cache and the log of the run after it. -/
theorem deriveIdeal_table_drop (y : X) {α : Type} (oa : OracleComp (DeriveSpec X) α)
    (h : IsQueryBoundP oa (fun t => t = .inr y) 0) (s : DeriveState X) :
    (fun z => (z.1, z.2.cache, z.2.log)) <$> ((deriveIdealImpl Dset (.inr y)).run s >>= fun z =>
        (simulateQ (deriveIdealImpl Dset) oa).run z.2) =ᵈ
      (fun z => (z.1, z.2.cache, z.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s := by
  let _ : MeasurableSpace (α × HashSpec.QueryCache × List HashInput) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [map_bind]
  rw [evalDist_bind_congr_of_support _ _
    (fun _ => (fun z => (z.1, z.2.cache, z.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s)
    fun z hz => by rw [deriveIdeal_run_frame y oa h s z.2 (agreeOff_of_mem_table y s z hz)]]
  exact OracleComp.evalDist_bind_const _ _

/-- **A call at a fresh cell before a run that never calls it is a uniform draw**, for the law of
the output, the byte cache and the log, also after a bijection `σ` of its answer. -/
theorem deriveIdeal_table_pad (y : X) (s : DeriveState X) (hy : s.table y = none)
    (σ : HashOutput ≃ HashOutput) {α : Type} (k : HashOutput → OracleComp (DeriveSpec X) α)
    (hk : ∀ r, IsQueryBoundP (k r) (fun t => t = .inr y) 0) :
    (fun z => (z.1, z.2.cache, z.2.log)) <$> (simulateQ (deriveIdealImpl Dset)
        ((liftM ((DeriveSpec X).query (.inr y)) : OracleComp (DeriveSpec X) HashOutput) >>= fun r =>
          k (σ r))).run s =ᵈ
      ($ᵗ HashOutput : ProbComp HashOutput) >>= fun r =>
        (fun z => (z.1, z.2.cache, z.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (k r)).run s := by
  let _ : MeasurableSpace (α × HashSpec.QueryCache × List HashInput) := ⊤
  have : DiscreteMeasurableSpace (α × HashSpec.QueryCache × List HashInput) := ⟨fun _ => trivial⟩
  refine EvalDistEq.of_evalDist_eq ?_
  rw [deriveIdeal_run_fresh y s hy, map_bind]
  have e : ∀ r, (fun z => (z.1, z.2.cache, z.2.log)) <$>
      (simulateQ (deriveIdealImpl Dset) (k (σ r))).run (setCell y (some r) s) =
      (fun z => (z.1, z.2.cache, z.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (k (σ r))).run s :=
    fun r => (deriveIdeal_run_frame y _ (hk (σ r)) _ _ (agreeOff_setCell y _ s)).symm
  simp only [e]
  exact evalDist_bind_bijective_of_uniform _ SampleableType.evalDist_uniformSample σ σ.bijective
    fun r => (fun z => (z.1, z.2.cache, z.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (k r)).run s

/-- A call at a cell and one other call of the ideal world commute. -/
private theorem deriveIdeal_step_table_swap {γ : Type} [MeasurableSpace γ] (y : X)
    (t : (DeriveSpec X).Domain) (s : DeriveState X)
    (f : HashOutput → (DeriveSpec X).Range t → DeriveState X → ProbComp γ) :
    𝒟[(deriveIdealImpl Dset (.inr y)).run s >>= fun z =>
        (deriveIdealImpl Dset t).run z.2 >>= fun w => f z.1 w.1 w.2] =
      𝒟[(deriveIdealImpl Dset t).run s >>= fun w =>
        (deriveIdealImpl Dset (.inr y)).run w.2 >>= fun z => f z.1 w.1 z.2] := by
  rcases t with (n | b) | x
  · simp only [deriveIdealImpl, StateT.run_mk, bind_map_left]
    exact evalDist_bind_bind_swap _ _ _
  · simp only [deriveIdealImpl, StateT.run_mk, bind_map_left]
    exact evalDist_bind_bind_swap _ _ _
  · simp only [deriveIdealImpl, StateT.run_mk, bind_map_left]
    exact randomOracle.evalDist_run_bind_run_swap y x s.table fun u u' c => f u u' { s with table := c }

/-- **A call at a cell commutes with a run of the ideal world.** The answer, the output and the
final state have the same joint law in either order. -/
theorem deriveIdeal_table_swap {α γ : Type} [MeasurableSpace γ] (y : X)
    (oa : OracleComp (DeriveSpec X) α) (s : DeriveState X)
    (f : HashOutput → α → DeriveState X → ProbComp γ) :
    𝒟[(deriveIdealImpl Dset (.inr y)).run s >>= fun z =>
        (simulateQ (deriveIdealImpl Dset) oa).run z.2 >>= fun w => f z.1 w.1 w.2] =
      𝒟[(simulateQ (deriveIdealImpl Dset) oa).run s >>= fun w =>
        (deriveIdealImpl Dset (.inr y)).run w.2 >>= fun z => f z.1 w.1 z.2] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, bind_assoc]
    rw [deriveIdeal_step_table_swap y t s fun u u' c =>
      (simulateQ (deriveIdealImpl Dset) (k u')).run c >>= fun w => f u w.1 w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun w _ => ih w.1 w.2

end ThresholdLeanXmss.Dkg.TreeGeneration

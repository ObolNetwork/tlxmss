module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Pad

/-!
# Unused calls at the cells

In the ideal world, a call at a cell with an unused answer is no call, for the law of the output and
of the log, before each run (`deriveIdeal_table_drop_any`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

open OracleComp OracleSpec MeasureTheory
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- **An unused call at a cell is no call**, for the law of the output and of the log, before each
run. -/
private theorem deriveIdeal_table_drop_any {α : Type} (y : X) (oa : OracleComp (DeriveSpec X) α) (s : DeriveState X) :
    (fun w => (w.1, w.2.log)) <$> ((deriveIdealImpl Dset (.inr y)).run s >>= fun z =>
        (simulateQ (deriveIdealImpl Dset) oa).run z.2) =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s := by
  let _ : MeasurableSpace (α × List HashInput) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine (deriveIdeal_table_swap y oa s fun _ a s' => pure (a, s'.log)).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun w _ => ?_
  have e : ∀ z ∈ support ((deriveIdealImpl Dset (.inr y)).run w.2), z.2.log = w.2.log := by
    intro z hz
    simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    rfl
  rw [evalDist_bind_congr_of_support _ _ (fun _ => pure (w.1, w.2.log)) fun z hz => by rw [e z hz]]
  exact OracleComp.evalDist_bind_const _ _

/-- A term call with an unused answer at a cell or at a byte input outside `Dset` is no call, for
the law of the output and of the log, before each run. -/
theorem deriveIdeal_cellCall_drop_any (q : HashInput ⊕ X) (hq : ∀ b, q = .inl b → b ∉ Dset) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (s : DeriveState X) :
    (fun w => (w.1, w.2.log)) <$> ((simulateQ (deriveIdealImpl Dset) (cellCall X q)).run s >>= fun z =>
        (simulateQ (deriveIdealImpl Dset) oa).run z.2) =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s := by
  rcases q with b | y
  · simp only [cellCall, simulateQ_map, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_map, bind_map_left]
    exact deriveIdeal_byte_drop b (hq b rfl) oa s
  · simp only [cellCall, simulateQ_map, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_map, bind_map_left]
    exact deriveIdeal_table_drop_any y oa s

/-- **Term calls with unused answers are no calls** for the law of the output and of the log of
each run after them, if each byte call is outside `Dset`. -/
theorem deriveIdeal_cellCalls_drop_any (L : List (HashInput ⊕ X)) (hb : ∀ b, .inl b ∈ L → b ∉ Dset) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (s : DeriveState X) :
    (fun w => (w.1, w.2.log)) <$> ((simulateQ (deriveIdealImpl Dset) (L.mapM (cellCall X))).run s >>= fun z =>
        (simulateQ (deriveIdealImpl Dset) oa).run z.2) =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s := by
  let _ : MeasurableSpace (α × List HashInput) := ⊤
  induction L generalizing s with
  | nil => simp only [List.mapM_nil, simulateQ_pure, StateT.run_pure, pure_bind]; exact EvalDistEq.rfl
  | cons q L ih =>
    refine EvalDistEq.of_evalDist_eq ?_
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
      pure_bind, map_bind]
    rw [evalDist_bind_congr_of_support _ _ (fun z => (fun w => (w.1, w.2.log)) <$>
      (simulateQ (deriveIdealImpl Dset) oa).run z.2) fun z _ => by
        rw [← map_bind]
        exact (ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) z.2).evalDist_eq]
    rw [← map_bind]
    exact (deriveIdeal_cellCall_drop_any q (fun b e => hb b (e ▸ List.mem_cons_self)) oa s).evalDist_eq

end ThresholdLeanXmss.Dkg.TreeGeneration

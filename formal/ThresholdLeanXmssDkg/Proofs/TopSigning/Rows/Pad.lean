module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Cell
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Fiber
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyStep

/-!
# The one-time pad of a sum of term calls

A call of a term of `F` is a byte call or a call at a cell of the table, read as the low half of its
answer (`cellCall`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

open OracleComp OracleSpec MeasureTheory
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open ThresholdLeanXmss.Tprf (lowHalf programmed programmed_digest programmed_programmed programmed_lowHalf
  xor_xor_cancel_left digest_xor_assoc digest_xor_comm foldl_xor lanes2Equiv)

attribute [local instance] Classical.propDecidable

/-- The shift of the low half of a hash output by `c`, as a bijection. It keeps the high half. -/
def padShift (c : Digest) : HashOutput ≃ HashOutput where
  toFun r := programmed (Tsig.xor c (lowHalf r)) r
  invFun r := programmed (Tsig.xor c (lowHalf r)) r
  left_inv r := by
    simp only
    rw [show lowHalf (programmed (Tsig.xor c (lowHalf r)) r) = Tsig.xor c (lowHalf r) from
      programmed_digest _ _, xor_xor_cancel_left, programmed_programmed, programmed_lowHalf]
  right_inv r := by
    simp only
    rw [show lowHalf (programmed (Tsig.xor c (lowHalf r)) r) = Tsig.xor c (lowHalf r) from
      programmed_digest _ _, xor_xor_cancel_left, programmed_programmed, programmed_lowHalf]

/-- Shifting a pad applies XOR with the given digest to the low half of the answer. -/
theorem lowHalf_padShift (c : Digest) (r : HashOutput) :
    lowHalf (padShift c r) = Tsig.xor c (lowHalf r) :=
  programmed_digest _ _

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- A run of a computation with no hash call keeps the state. -/
theorem deriveIdeal_run_liftM {α : Type} (p : ProbComp α) (s : DeriveState X) :
    (simulateQ (deriveIdealImpl Dset) (liftM p : OracleComp (DeriveSpec X) α)).run s =
      (fun a => (a, s)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [liftM_bind, simulateQ_bind, StateT.run_bind, map_bind]
    have e : (liftM (liftM (OracleSpec.query t) : ProbComp _) : OracleComp (DeriveSpec X) _) =
        liftM ((DeriveSpec X).query (.inl (.inl t))) := rfl
    rw [e]
    simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map, deriveIdealImpl,
      StateT.run_mk, bind_map_left, ih]
    rfl

variable (X) in
/-- **A term call** reads the low half of a byte answer or a matched table cell. -/
def cellCall : HashInput ⊕ X → OracleComp (DeriveSpec X) Digest
  | .inl b => lowHalf <$> (liftM ((DeriveSpec X).query (.inl (.inr b))) : OracleComp (DeriveSpec X) HashOutput)
  | .inr y => lowHalf <$> (liftM ((DeriveSpec X).query (.inr y)) : OracleComp (DeriveSpec X) HashOutput)

/-- A term call at another input than the cell `y` never calls `y`. -/
theorem cellCall_noCall (q : HashInput ⊕ X) (y : X) (h : q ≠ .inr y) :
    IsQueryBoundP (cellCall X q) (fun t => t = .inr y) 0 := by
  rcases q with b | y'
  · exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun e => by cases e)
  · refine (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun e => ?_)
    cases e
    exact absurd rfl h

/-- The term calls of a list without the cell `y` never call `y`. -/
theorem mapM_cellCall_noCall (L : List (HashInput ⊕ X)) (y : X) (h : .inr y ∉ L) :
    IsQueryBoundP (L.mapM (cellCall X)) (fun t => t = .inr y) 0 :=
  isQueryBoundP_mapM_zero_of_mem (cellCall X) L fun q hq => cellCall_noCall q y fun e => h (e ▸ hq)

/-- A term call at another input than the cell `y` keeps the table at `y`. -/
private theorem cellCall_table (q : HashInput ⊕ X) (y : X) (h : q ≠ .inr y) (s : DeriveState X) :
    ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) (cellCall X q)).run s), z.2.table y = s.table y := by
  intro z hz
  rcases q with b | y'
  · simp only [cellCall, simulateQ_map, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_map, deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨_, ⟨r, -, rfl⟩, rfl⟩ := hz
    rfl
  · simp only [cellCall, simulateQ_map, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_map, deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hz
    exact randomOracle_run_other y' s.table hr y fun e => h (e ▸ rfl)

/-- **A term call with an unused answer is no call** for the law of the output and of the log of
a run after it, if it is a byte call outside `Dset` or a call at a cell that the run never calls. -/
private theorem deriveIdeal_cell_drop (q : HashInput ⊕ X) (hq : ∀ b, q = .inl b → b ∉ Dset) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (ho : ∀ y, q = .inr y → IsQueryBoundP oa (fun t => t = .inr y) 0)
    (s : DeriveState X) :
    (fun w => (w.1, w.2.log)) <$> ((simulateQ (deriveIdealImpl Dset) (cellCall X q)).run s >>= fun z =>
        (simulateQ (deriveIdealImpl Dset) oa).run z.2) =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s := by
  rcases q with b | y
  · simp only [cellCall, simulateQ_map, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_map, bind_map_left]
    exact deriveIdeal_byte_drop b (hq b rfl) oa s
  · simp only [cellCall, simulateQ_map, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_map, bind_map_left]
    have h := (deriveIdeal_table_drop (Dset := Dset) y oa (ho y rfl) s).map fun w => (w.1, w.2.2)
    simp only [Functor.map_map] at h
    exact h

/-- **Term calls with unused answers are no calls** for the law of the output and of the log of a
run after them, if each is a byte call outside `Dset` or a call at a cell that the run never
calls. -/
private theorem deriveIdeal_cells_drop (L : List (HashInput ⊕ X)) (hb : ∀ b, .inl b ∈ L → b ∉ Dset) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) (ho : ∀ y, .inr y ∈ L → IsQueryBoundP oa (fun t => t = .inr y) 0)
    (s : DeriveState X) :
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
        exact (ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
          (fun y hy => ho y (List.mem_cons_of_mem _ hy)) z.2).evalDist_eq]
    rw [← map_bind]
    exact (deriveIdeal_cell_drop q (fun b e => hb b (e ▸ List.mem_cons_self))
      oa (fun y e => ho y (e ▸ List.mem_cons_self)) s).evalDist_eq

/-- A computation with no hash call never calls a cell. -/
theorem liftM_noCell {α : Type} (p : ProbComp α) (y : X) :
    IsQueryBoundP (liftM p : OracleComp (DeriveSpec X) α) (fun t => t = .inr y) 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff (spec := DeriveSpec X) _
      (.inl (.inl t)) _).2 fun e => by cases e) fun r => ih r

/-- The sum after one more term is the earlier sum with the term added. -/
private theorem foldl_xor_shift (acc a : Digest) (l : List Digest) :
    l.foldl Tsig.xor (Tsig.xor acc a) = Tsig.xor (l.foldl Tsig.xor acc) a := by
  rw [foldl_xor, foldl_xor l acc, digest_xor_assoc, digest_xor_assoc, digest_xor_comm a]

/-- **The one-time pad of a sum of term calls.** The sum of a list of term calls with the fresh
cell `y₀` one time, before a run that never calls a cell of the list, has the law of a uniform
low half, for the law of the output and of the log. Each byte call of the list is outside
`Dset`. -/
theorem deriveIdeal_terms_pad (y₀ : X) {α : Type} (k : Digest → OracleComp (DeriveSpec X) α)
    (L : List (HashInput ⊕ X)) (hone : L.count (.inr y₀) = 1) (hb : ∀ b, .inl b ∈ L → b ∉ Dset)
    (hk : ∀ y, .inr y ∈ L → ∀ d, IsQueryBoundP (k d) (fun t => t = .inr y) 0)
    (acc : Digest) (s : DeriveState X) (hs : s.table y₀ = none) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset)
        (L.mapM (cellCall X) >>= fun ts => k (ts.foldl Tsig.xor acc))).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset)
        ((liftM ($ᵗ HashOutput : ProbComp HashOutput) : OracleComp (DeriveSpec X) HashOutput) >>= fun r =>
          k (lowHalf r))).run s := by
  let _ : MeasurableSpace (α × List HashInput) := ⊤
  have : DiscreteMeasurableSpace (α × List HashInput) := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace HashOutput := ⊤
  have : DiscreteMeasurableSpace HashOutput := ⟨fun _ => trivial⟩
  set oa : OracleComp (DeriveSpec X) α :=
    (liftM ($ᵗ HashOutput : ProbComp HashOutput) : OracleComp (DeriveSpec X) HashOutput) >>= fun r =>
      k (lowHalf r) with hoa
  have hoaRun : ∀ s', (simulateQ (deriveIdealImpl Dset) oa).run s' =
      ($ᵗ HashOutput : ProbComp HashOutput) >>= fun r => (simulateQ (deriveIdealImpl Dset) (k (lowHalf r))).run s' := by
    intro s'
    rw [hoa, simulateQ_bind, StateT.run_bind, deriveIdeal_run_liftM, bind_map_left]
  have hoaCell : ∀ y, .inr y ∈ L → IsQueryBoundP oa (fun t => t = .inr y) 0 := fun y hy =>
    isQueryBoundP_bind_zero _ _ (liftM_noCell _ y) fun r => hk y hy _
  clear_value oa
  induction L generalizing acc s with
  | nil => simp at hone
  | cons q L ih =>
    refine EvalDistEq.of_evalDist_eq ?_
    simp only [List.mapM_cons, bind_assoc, pure_bind, List.foldl_cons]
    by_cases hq : q = .inr y₀
    · subst hq
      have hL : .inr y₀ ∉ L := by
        rw [List.count_cons_self] at hone
        exact List.count_eq_zero.1 (by omega)
      have hpad := (deriveIdeal_table_pad (Dset := Dset) y₀ s hs (Equiv.refl _)
        (fun r => L.mapM (cellCall X) >>= fun ts => k (ts.foldl Tsig.xor (Tsig.xor acc (lowHalf r))))
        (fun r => isQueryBoundP_bind_zero _ _ (mapM_cellCall_noCall L y₀ hL)
          fun _ => hk y₀ List.mem_cons_self _)).map fun w => (w.1, w.2.2)
      simp only [Equiv.refl_apply, Functor.map_map, map_bind] at hpad
      rw [show cellCall X (.inr y₀) = lowHalf <$>
        (liftM ((DeriveSpec X).query (.inr y₀)) : OracleComp (DeriveSpec X) HashOutput) from rfl,
        bind_map_left, hpad.evalDist_eq]
      simp only [simulateQ_bind, StateT.run_bind, map_bind]
      rw [OracleComp.evalDist_bind_bind_swap]
      rw [evalDist_bind_congr_of_support _ _ (fun w => (fun w => (w.1, w.2.log)) <$>
        (simulateQ (deriveIdealImpl Dset) oa).run w.2) fun w _ => ?_]
      · rw [← map_bind]
        exact (deriveIdeal_cells_drop L (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) oa
          (fun y hy => hoaCell y (List.mem_cons_of_mem _ hy)) s).evalDist_eq
      · rw [hoaRun, map_bind]
        refine Eq.trans ?_ (evalDist_bind_bijective_of_uniform _ SampleableType.evalDist_uniformSample
          (padShift (w.1.foldl Tsig.xor acc)) (padShift _).bijective
          fun r => (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (k (lowHalf r))).run w.2)
        simp only [foldl_xor_shift, lowHalf_padShift]
    · have hy : L.count (.inr y₀) = 1 := by rwa [List.count_cons_of_ne hq] at hone
      rw [simulateQ_bind, StateT.run_bind, map_bind]
      rw [evalDist_bind_congr_of_support _ _ (fun z => (fun w => (w.1, w.2.log)) <$>
        (simulateQ (deriveIdealImpl Dset) oa).run z.2) fun z hz =>
          (ih hy (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
            (fun y hy' => hk y (List.mem_cons_of_mem _ hy')) (Tsig.xor acc z.1) z.2
            (by rw [cellCall_table q y₀ hq s z hz]; exact hs)
            (fun y hy' => hoaCell y (List.mem_cons_of_mem _ hy'))).evalDist_eq]
      rw [← map_bind]
      exact (deriveIdeal_cell_drop q (fun b e => hb b (e ▸ List.mem_cons_self)) oa
        (fun y e => hoaCell y (e ▸ List.mem_cons_self)) s).evalDist_eq

/-- Exchange the low half of the hash output with a digest and keep the high half. -/
private def lowSwap (p : BitVec 128 × HashOutput) : BitVec 128 × HashOutput :=
  (lanes2Equiv.symm (lowHalf p.2), programmed (Tsig.lanes2 p.1) p.2)

private theorem lowSwap_lowSwap (p : BitVec 128 × HashOutput) : lowSwap (lowSwap p) = p := by
  obtain ⟨b, r⟩ := p
  have h₁ : Tsig.lanes2 (lanes2Equiv.symm (lowHalf r)) = lowHalf r := lanes2Equiv.apply_symm_apply _
  have h₂ : lowHalf (programmed (Tsig.lanes2 b) r) = Tsig.lanes2 b := programmed_digest _ _
  simp only [lowSwap, h₁, h₂, programmed_programmed, programmed_lowHalf]
  exact Prod.ext (lanes2Equiv.symm_apply_apply b) rfl

/-- The low half of a uniform hash output is a uniform digest. -/
theorem lanes2_uniform_eq_lowHalf {β : Type} (g : Digest → ProbComp β) :
    (($ᵗ (BitVec 128) : ProbComp (BitVec 128)) >>= fun b => g (Tsig.lanes2 b)) =ᵈ
      (($ᵗ HashOutput : ProbComp HashOutput) >>= fun r => g (lowHalf r)) := by
  have hswap : Function.Bijective (Function.uncurry fun b r => lowSwap (b, r)) :=
    Function.Involutive.bijective fun p => lowSwap_lowSwap p
  have hpair : Function.Bijective (Function.uncurry (Prod.mk : BitVec 128 → HashOutput → _)) :=
    Function.bijective_id
  have hlaw := (SampleableType.evalDistEq_uniformSample_pair_of_bijective hpair).trans
    (SampleableType.evalDistEq_uniformSample_pair_of_bijective hswap).symm
  have h := EvalDistEq.bind_left hlaw fun p => g (Tsig.lanes2 p.1)
  simp only [bind_assoc, pure_bind] at h
  refine ((EvalDistEq.bind_right _ fun b => (EvalDistEq.bind_const _ _).symm).trans h).trans ?_
  simp only [lowSwap, show ∀ r, Tsig.lanes2 (lanes2Equiv.symm (lowHalf r)) = lowHalf r from
    fun r => lanes2Equiv.apply_symm_apply _]
  exact EvalDistEq.bind_const _ _

/-- A shift of the low half of a uniform hash output keeps its law. -/
theorem lowHalf_uniform_shift {β : Type} (c : Digest) (g : Digest → ProbComp β) :
    (($ᵗ HashOutput : ProbComp HashOutput) >>= fun r => g (Tsig.xor c (lowHalf r))) =ᵈ
      (($ᵗ HashOutput : ProbComp HashOutput) >>= fun r => g (lowHalf r)) := by
  let _ : MeasurableSpace β := ⊤
  have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace HashOutput := ⊤
  have : DiscreteMeasurableSpace HashOutput := ⟨fun _ => trivial⟩
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [← lowHalf_padShift]
  exact evalDist_bind_bijective_of_uniform _ SampleableType.evalDist_uniformSample (padShift c)
    (padShift c).bijective fun r => g (lowHalf r)

end ThresholdLeanXmss.Dkg.TreeGeneration

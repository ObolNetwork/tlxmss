module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Fresh

/-!
# The no-call facts of one row of the dealer

The chain steps make no hidden call (`namedOver_chainStep_noHidden`), so they call no cell of the
table in the world on the matched cells (`noHidden_restrict`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Tprf (lowHalf)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section Bind

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- Two runs with one first step have one law of the output and of the log if the two
continuations have one such law after each result of the first step. -/
theorem deriveIdeal_bind_congr {β α : Type} (A : OracleComp (DeriveSpec X) β)
    (f g : β → OracleComp (DeriveSpec X) α) (s : DeriveState X)
    (h : ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) A).run s),
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (f z.1)).run z.2 =ᵈ
        (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (g z.1)).run z.2) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (A >>= f)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (A >>= g)).run s := by
  let _ : MeasurableSpace (α × List HashInput) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  exact evalDist_bind_congr_of_support _ _ _ fun z hz => (h z hz).evalDist_eq

end Bind

variable {C : Committee} (D : Coalition C)

/-- A hidden call of `DeriveOverSpec`. -/
private def IsOverHidden : (DeriveOverSpec (TopX C D)).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

/-- A call at a cell of the table. -/
private def IsCellCall {X : Type} : (DeriveSpec X).Domain → Prop
  | .inr _ => True
  | _ => False

variable {D}

/-- A computation with no hidden call calls no cell in the world on the matched cells. -/
private theorem noHidden_restrict (enc : TopX C D → HashInput) {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α)
    (h : IsQueryBoundP oa (IsOverHidden D) 0) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl oa))
      IsCellCall 0 := by
  refine isQueryBoundP_simulateQ_of_step _ IsCellCall IsCellCall (fun t => ?_) _ 0
    (isQueryBoundP_simulateQ_of_step _ (IsOverHidden D) IsCellCall (fun t => ?_) _ 0 h)
  · rcases t with (n | b) | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · by_cases hm : TopMatched D x
      · simp only [deriveRestrictImpl, hm, dite_true]
        refine (isQueryBoundP_query_iff _ _ _).2 fun _ => ?_
        have : IsCellCall (X := TopX C D) (.inr x) := trivial
        simp [this]
      · simp only [deriveRestrictImpl, hm, dite_false]
        exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · rcases t with n | b | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · refine (isQueryBoundP_query_iff _ _ _).2 fun _ => ?_
      have : IsOverHidden D (.inr (.inr x)) := trivial
      simp [this]

variable (u : {n : KeyName C // Hidden D n} → Seed)

private theorem named_byte_noHidden (b : HashInput) :
    IsQueryBoundP (simulateQ deriveBackImpl (simulateQ (liftDerive (X := TopX C D))
      (liftM (liftM (HashSpec.query b) : OracleComp HashSpec _) : OracleComp (unifSpec + HashSpec) _)))
      (IsOverHidden D) 0 := by
  rw [named_byte_eq]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

private theorem namedOver_lanes_noHidden (x : Array UInt64) :
    IsQueryBoundP ((namedOver D u).lanes x) (IsOverHidden D) 0 := by
  simp only [namedOver, namedTsig, Mpc.mapHash, Reduction.MapMonad.mapHash, Tsig.romHash,
    Tsig.Hash.ofBytes, EthLib.Cryptography.HashSig.queryLanes, EthLib.Cryptography.HashSig.oracleHash,
    simulateQ_map]
  exact named_byte_noHidden _

private theorem namedOver_chainStep_noHidden (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    IsQueryBoundP (chainStep (namedOver D u).lanes publicParam layer e i mu value) (IsOverHidden D) 0 := by
  unfold chainStep th
  exact isQueryBoundP_bind_zero _ _ (namedOver_lanes_noHidden u _) fun _ => isQueryBoundP_pure _ _ _

variable (enc : TopX C D → HashInput)

/-- The PRF cell of a call at one point is no PRF cell of a hidden term at another point. -/
private theorem prfCell_ne_termCell (seed : Seed) {x x' : Tsig.Point} (hx : x' ≠ x) (T : C.Term)
    (hT : Hidden D (.term T)) : prfCell D u enc seed x' ≠ .inr (termCell D T hT x) := by
  unfold prfCell
  split
  · split
    · intro h
      have h' := congrArg (fun z : HashInput ⊕ {x : TopX C D // TopMatched D x} =>
        match z with
        | .inr y => (y.1.2 : KeyCell C)
        | .inl _ => .inl x) h
      simp only [termCell, Sum.inl.injEq] at h'
      exact hx h'
    · exact fun h => by cases h
  · exact fun h => by cases h

/-- **`F` at one point calls no PRF cell of a hidden term at another point** in the world on the
matched cells. -/
theorem namedOver_F_restrict_noCell (seeds : C.Term → Seed) {x x' : Tsig.Point} (hx : x' ≠ x) (T : C.Term)
    (hT : Hidden D (.term T)) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D))
      (simulateQ deriveOverImpl (Tsig.F (namedOver D u) seeds x'))) (fun t => t = .inr (termCell D T hT x)) 0 := by
  rw [namedOver_F_restrict]
  refine isQueryBoundP_bind_zero _ _ (mapM_cellCall_noCall _ _ fun hm => ?_) fun _ => isQueryBoundP_pure _ _ _
  obtain ⟨T', -, hT'⟩ := List.mem_map.1 hm
  exact prfCell_ne_termCell u enc _ hx T hT hT'

variable (D) in
/-- The chain steps of one dealer row start from its first threshold PRF value. -/
def rowSteps (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) (f₀ : Digest) :
    OracleComp (DeriveOverSpec (TopX C D)) (Digest × Digest × Digest) := do
  let y₁ ← chainStep (namedOver D u).lanes publicParam layer e i ⟨0, by decide⟩ f₀
  let y₂ ← chainStep (namedOver D u).lanes publicParam layer e i ⟨1, by decide⟩ y₁
  let y₃ ← chainStep (namedOver D u).lanes publicParam layer e i ⟨2, by decide⟩ y₂
  pure (y₁, y₂, y₃)

/-- The row combines the chain steps with the PRF values at the masked positions. -/
theorem chainRowAt_eq (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer) (e : UInt32)
    (i : Fin V) :
    chainRowAt (namedOver D u) publicParam seeds layer e i = (do
      let f₀ ← Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩)
      let f₁ ← Tsig.F (namedOver D u) seeds (.chain layer e i ⟨1, by decide⟩)
      let f₂ ← Tsig.F (namedOver D u) seeds (.chain layer e i ⟨2, by decide⟩)
      let ys ← rowSteps D u publicParam layer e i f₀
      pure (Tsig.xor ys.1 f₁, Tsig.xor ys.2.1 f₂, ys.2.2)) := by
  simp only [chainRowAt, rowSteps, bind_assoc, pure_bind]

/-- The chain steps in a row read no matched hidden cell. -/
theorem rowSteps_noCell (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) (f₀ : Digest)
    (y : {x : TopX C D // TopMatched D x}) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D))
      (simulateQ deriveOverImpl (rowSteps D u publicParam layer e i f₀))) (fun t => t = .inr y) 0 := by
  have hsteps : IsQueryBoundP (rowSteps D u publicParam layer e i f₀) (IsOverHidden D) 0 := by
    unfold rowSteps
    exact isQueryBoundP_bind_zero _ _ (namedOver_chainStep_noHidden u _ _ _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_chainStep_noHidden u _ _ _ _ _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (namedOver_chainStep_noHidden u _ _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _
  convert OracleComp.IsQueryBoundP.of_imp (fun t (ht : t = .inr y) => by subst ht; exact trivial)
    (noHidden_restrict enc _ hsteps)

/-- **Uniform masked values** arise from fresh cells of one hidden term at the masked positions.
A continuation that avoids the hidden PRF cells at those points preserves the joint output and
log law. -/
private theorem rowCells_pad (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (T₀ : C.Term) (hT₀ : Hidden D (.term T₀)) {α : Type}
    (k : Digest × Digest × Digest → OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (hk₁ : ∀ T hT d, IsQueryBoundP (k d)
      (fun t => t = .inr (termCell D T hT (.chain layer e i ⟨1, by decide⟩))) 0)
    (hk₂ : ∀ T hT d, IsQueryBoundP (k d)
      (fun t => t = .inr (termCell D T hT (.chain layer e i ⟨2, by decide⟩))) 0)
    (f₀ : Digest) (s : DeriveState {x : TopX C D // TopMatched D x})
    (hs₁ : s.table (termCell D T₀ hT₀ (.chain layer e i ⟨1, by decide⟩)) = none)
    (hs₂ : s.table (termCell D T₀ hT₀ (.chain layer e i ⟨2, by decide⟩)) = none) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.F (namedOver D u) (mergePriv D w (placePriv D u)).term (.chain layer e i ⟨1, by decide⟩))) >>=
          fun f₁ => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
            (Tsig.F (namedOver D u) (mergePriv D w (placePriv D u)).term (.chain layer e i ⟨2, by decide⟩))) >>=
          fun f₂ => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
            (rowSteps D u publicParam layer e i f₀)) >>=
          fun ys => k (Tsig.xor ys.1 f₁, Tsig.xor ys.2.1 f₂, ys.2.2))).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
            (rowSteps D u publicParam layer e i f₀)) >>=
          fun ys => (liftM ($ᵗ (BitVec 128) : ProbComp (BitVec 128)) : OracleComp _ (BitVec 128)) >>=
          fun a => (liftM ($ᵗ (BitVec 128) : ProbComp (BitVec 128)) : OracleComp _ (BitVec 128)) >>=
          fun b => k (Tsig.lanes2 a, Tsig.lanes2 b, ys.2.2))).run s := by
  let _ : MeasurableSpace (α × List HashInput) := ⊤
  set seeds := (mergePriv D w (placePriv D u)).term
  set Steps := simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
    (rowSteps D u publicParam layer e i f₀))
  have hx : (Tsig.Point.chain layer e i ⟨2, by decide⟩) ≠ .chain layer e i ⟨1, by decide⟩ := by
    simp
  have hStepsCell : ∀ y, IsQueryBoundP Steps (fun t => t = .inr y) 0 := fun y =>
    rowSteps_noCell u enc publicParam layer e i f₀ y
  refine (namedOver_F_pad (enc := enc) hn hu _ T₀ hT₀
    (fun f₁ => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨2, by decide⟩))) >>= fun f₂ =>
        Steps >>= fun ys => k (Tsig.xor ys.1 f₁, Tsig.xor ys.2.1 f₂, ys.2.2))
    (fun T hT d => isQueryBoundP_bind_zero _ _ (namedOver_F_restrict_noCell u enc seeds hx T hT) fun _ =>
      isQueryBoundP_bind_zero _ _ (hStepsCell _) fun _ => hk₁ T hT _) s hs₁).trans ?_
  refine EvalDistEq.of_evalDist_eq ?_
  rw [simulateQ_bind, StateT.run_bind, deriveIdeal_run_liftM, bind_map_left, map_bind]
  rw [evalDist_bind_congr_of_support _ _ _ fun r₁ _ => (namedOver_F_pad (enc := enc) hn hu _ T₀ hT₀
    (fun f₂ => Steps >>= fun ys => k (Tsig.xor ys.1 (lowHalf r₁), Tsig.xor ys.2.1 f₂, ys.2.2))
    (fun T hT d => isQueryBoundP_bind_zero _ _ (hStepsCell _) fun _ => hk₂ T hT _) s hs₂).evalDist_eq]
  simp only [simulateQ_bind, StateT.run_bind, deriveIdeal_run_liftM, bind_map_left, map_bind]
  rw [evalDist_bind_congr_of_support _ _ _ fun r₁ _ => OracleComp.evalDist_bind_bind_swap _ _ _,
    OracleComp.evalDist_bind_bind_swap]
  refine evalDist_bind_congr_of_support _ _ _ fun ws _ => ?_
  let G := fun d : Digest × Digest × Digest =>
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w)) (k d)).run ws.2
  have inner : ∀ d₁, (($ᵗ HashOutput : ProbComp HashOutput) >>= fun r₂ =>
      G (d₁, Tsig.xor ws.1.2.1 (lowHalf r₂), ws.1.2.2)) =ᵈ
      (($ᵗ (BitVec 128) : ProbComp (BitVec 128)) >>= fun b => G (d₁, Tsig.lanes2 b, ws.1.2.2)) :=
    fun d₁ => (lowHalf_uniform_shift ws.1.2.1 fun d => G (d₁, d, ws.1.2.2)).trans
      (lanes2_uniform_eq_lowHalf fun d => G (d₁, d, ws.1.2.2)).symm
  exact ((EvalDistEq.bind_right _ fun r₁ => inner _).trans
    ((lowHalf_uniform_shift ws.1.1 fun d₁ =>
      ($ᵗ (BitVec 128) : ProbComp (BitVec 128)) >>= fun b => G (d₁, Tsig.lanes2 b, ws.1.2.2)).trans
    (lanes2_uniform_eq_lowHalf fun d₁ =>
      ($ᵗ (BitVec 128) : ProbComp (BitVec 128)) >>= fun b => G (d₁, Tsig.lanes2 b, ws.1.2.2)).symm)).evalDist_eq

/-- **Row masking** replaces the masked values by uniform digests and keeps the chain end. It
requires fresh cells for one hidden term and a continuation that avoids hidden PRF cells at the
masked positions. -/
theorem chainRowAt_pad (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (T₀ : C.Term) (hT₀ : Hidden D (.term T₀)) {α : Type}
    (k : Digest × Digest × Digest → OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (hk₁ : ∀ T hT d, IsQueryBoundP (k d)
      (fun t => t = .inr (termCell D T hT (.chain layer e i ⟨1, by decide⟩))) 0)
    (hk₂ : ∀ T hT d, IsQueryBoundP (k d)
      (fun t => t = .inr (termCell D T hT (.chain layer e i ⟨2, by decide⟩))) 0)
    (s : DeriveState {x : TopX C D // TopMatched D x})
    (hs₁ : s.table (termCell D T₀ hT₀ (.chain layer e i ⟨1, by decide⟩)) = none)
    (hs₂ : s.table (termCell D T₀ hT₀ (.chain layer e i ⟨2, by decide⟩)) = none) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (chainRowAt (namedOver D u) publicParam (mergePriv D w (placePriv D u)).term layer e i)) >>= k)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
            (Tsig.F (namedOver D u) (mergePriv D w (placePriv D u)).term (.chain layer e i ⟨0, by decide⟩) >>=
              rowSteps D u publicParam layer e i)) >>=
          fun ys => (liftM ($ᵗ (BitVec 128) : ProbComp (BitVec 128)) : OracleComp _ (BitVec 128)) >>=
          fun a => (liftM ($ᵗ (BitVec 128) : ProbComp (BitVec 128)) : OracleComp _ (BitVec 128)) >>=
          fun b => k (Tsig.lanes2 a, Tsig.lanes2 b, ys.2.2))).run s := by
  set R := deriveRestrictImpl enc (TopMatched D)
  set seeds := (mergePriv D w (placePriv D u)).term
  have eL : simulateQ R (simulateQ deriveOverImpl (chainRowAt (namedOver D u) publicParam seeds layer e i)) >>= k =
      simulateQ R (simulateQ deriveOverImpl (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩))) >>=
        fun f₀ => (simulateQ R (simulateQ deriveOverImpl
          (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨1, by decide⟩))) >>=
        fun f₁ => simulateQ R (simulateQ deriveOverImpl
          (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨2, by decide⟩))) >>=
        fun f₂ => simulateQ R (simulateQ deriveOverImpl (rowSteps D u publicParam layer e i f₀)) >>=
        fun ys => k (Tsig.xor ys.1 f₁, Tsig.xor ys.2.1 f₂, ys.2.2)) := by
    rw [chainRowAt_eq]
    simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  have eR : ∀ {γ : Type} (K : Digest × Digest × Digest → OracleComp _ γ),
      simulateQ R (simulateQ deriveOverImpl
        (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩) >>= rowSteps D u publicParam layer e i)) >>= K =
      simulateQ R (simulateQ deriveOverImpl (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩))) >>=
        fun f₀ => (simulateQ R (simulateQ deriveOverImpl (rowSteps D u publicParam layer e i f₀)) >>= K) := by
    intro γ K
    simp only [simulateQ_bind, bind_assoc]
  rw [eL, eR]
  refine deriveIdeal_bind_congr _ _ _ s fun z hz => ?_
  have h₁ : (Tsig.Point.chain layer e i ⟨0, by decide⟩) ≠ .chain layer e i ⟨1, by decide⟩ := by simp
  have h₂ : (Tsig.Point.chain layer e i ⟨0, by decide⟩) ≠ .chain layer e i ⟨2, by decide⟩ := by simp
  have hz₁ := deriveIdeal_run_table_noCall _ _
    (by convert namedOver_F_restrict_noCell u enc (mergePriv D w (placePriv D u)).term h₁ T₀ hT₀) s z hz
  have hz₂ := deriveIdeal_run_table_noCall _ _
    (by convert namedOver_F_restrict_noCell u enc (mergePriv D w (placePriv D u)).term h₂ T₀ hT₀) s z hz
  exact rowCells_pad u enc hn hu publicParam layer e i T₀ hT₀ k hk₁ hk₂ z.1 z.2 (hz₁.trans hs₁) (hz₂.trans hs₂)

end ThresholdLeanXmss.Dkg.TreeGeneration

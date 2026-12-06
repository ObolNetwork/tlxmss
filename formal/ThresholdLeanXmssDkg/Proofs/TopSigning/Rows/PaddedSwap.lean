module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Root

/-!
# Exchange of padded top rows

After the signing top tree, the dealer and forger trees give the same output and log law for
continuations that avoid the top mask cells.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section

variable {C : Committee} (D : Coalition C) (Th : HashInput → HashOutput)

/-- **Padded row exchange** compares the dealer and forger top trees after the signing top tree.
On matched cells with valid placeholders and distinct hidden keys, continuations that avoid top
masks have the same output and log laws under the quorum encoding limit. -/
private def TopPaddedRowsSwap : Prop :=
  C.n ≤ 32 → ∀ (publicParam : BitVec 128) (w v : SeedPriv C) (u : {n : KeyName C // Hidden D n} → Seed),
    TopPlaceholders D w u → TopGood D w v →
    ∀ z₁ ∈ support ((simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.topTree (namedOver D u) (Tsig.lanes2 publicParam)
            (mergePriv D w (placePriv D u)).term)))).run ⟨baseCache Th, ∅, []⟩),
    ∀ {β : Type} (rest : GenTree × (CellPadIndex C → Digest) → OracleComp (DeriveOverSpec (TopX C D)) β),
      (∀ tv, NoTopMaskRead D (rest tv)) →
      (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
          (ofFnInOrder (2 ^ LAYER_HEIGHT) (fun j => ofFnInOrder V fun i =>
            paddedRow D u (topEnc D v) (mergePriv D w (placePriv D u)).term (Tsig.lanes2 publicParam) .top
              (UInt32.ofNat j.val) i) >>=
            fun cpk => simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
              (dealerTopRest (namedOver D u) (Tsig.lanes2 publicParam) (mergePriv D w (placePriv D u)).term
                cpk >>= fun top => samplePads >>= fun pads => rest (top, pads))))).run z₁.2 =ᵈ
        (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            ((do
              let top ← dealerForgerTop (namedOver D u) false ⟨Tsig.lanes2 publicParam,
                (mergePriv D w (placePriv D u)).term, (mergePriv D w (placePriv D u)).pair, z₁.1⟩
              let pads ← samplePads
              pure (top, pads)) >>= rest)))).run z₁.2

variable {D Th}

/-- The swap of the masked rows follows from the swap of the padded rows. -/
private theorem topRowsMakeTopSwap_of_padded (h : TopPaddedRowsSwap D Th) : TopRowsMakeTopSwap D Th := by
  intro hn publicParam w v u hu hg z₁ hz₁ β rest hrest
  obtain ⟨T₀, -, hT₀⟩ := ThresholdLeanXmss.Dkg.lackedTerm_spec D
  exact (dealerTop_pad D u Th hn publicParam w v hu T₀ hT₀ z₁ hz₁ rest hrest).trans
    (h hn publicParam w v u hu hg z₁ hz₁ rest hrest)

end

section

variable {C : Committee} (D : Coalition C)

/-- A lifted draw passes through the restriction and the calls of `DeriveOverSpec`. -/
theorem restrictOver_liftM (enc : TopX C D → HashInput) {α : Type} (p : ProbComp α) :
    simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (liftM p : OracleComp (DeriveOverSpec (TopX C D)) α)) = liftM p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [liftM_bind, simulateQ_bind, ih]
    rfl

variable {D}

/-- **The rest of the dealer top tree after the rows of the forger is the top tree of the forger**,
on the opened values `F` at the randomizers, after the signing top tree, for the law of the output
and of the log, before each continuation. -/
private theorem dealerTopRest_forger (Th : HashInput → HashOutput) (publicParam : BitVec 128) {w v : SeedPriv C}
    {u : {n : KeyName C // Hidden D n} → Seed}
    (z₁ : Tsig.TopTree × DeriveState {x : TopX C D // TopMatched D x})
    (hz₁ : z₁ ∈ support ((simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.topTree (namedOver D u) (Tsig.lanes2 publicParam)
            (mergePriv D w (placePriv D u)).term)))).run ⟨baseCache Th, ∅, []⟩))
    (first second : Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128)
    {β : Type} (k : GenTree → OracleComp (DeriveOverSpec (TopX C D)) β) :
    (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (dealerTopRest (namedOver D u) (Tsig.lanes2 publicParam) (mergePriv D w (placePriv D u)).term
            (Vector.ofFn fun j => Vector.ofFn fun i =>
              (Tsig.lanes2 (first (j, i)), Tsig.lanes2 (second (j, i)), z₁.1.chainEnds[j][i])) >>= k)))).run z₁.2 =ᵈ
      (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (ofFnInOrder (2 ^ LAYER_HEIGHT) fun j =>
            Tsig.F (namedOver D u) (mergePriv D w (placePriv D u)).term (.randomizer .top (UInt32.ofNat j.val)))) >>=
          fun opened => simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (forgerTop (namedOver D u) (Tsig.lanes2 publicParam) z₁.1 first second (fun j => opened[j]) >>= k)))).run
        z₁.2 := by
  let _ : MeasurableSpace (β × DeriveState {x : TopX C D // TopMatched D x}) := ⊤
  have hmove := (EvalDistEq.of_evalDist_eq (dealerCommitments_interchange D u w (topEnc D v)
    (Tsig.lanes2 publicParam) (mergePriv D w (placePriv D u)).term (fun commitments =>
      simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
        (Tsig.treeRoot (namedOver D u) (Tsig.lanes2 publicParam) .top
          (GenTree.ends ⟨Vector.ofFn fun j => Vector.ofFn fun i =>
            (Tsig.lanes2 (first (j, i)), Tsig.lanes2 (second (j, i)), z₁.1.chainEnds[j][i]), commitments, ⟨0, 0⟩⟩) 0 >>=
          fun root => k ⟨Vector.ofFn fun j => Vector.ofFn fun i =>
            (Tsig.lanes2 (first (j, i)), Tsig.lanes2 (second (j, i)), z₁.1.chainEnds[j][i]), commitments, root⟩)))
    z₁.2)).map (fun z => (z.1, z.2.log))
  refine (EvalDistEq.of_eq ?_).trans (hmove.trans ?_)
  · simp only [dealerTopRest, bind_assoc, pure_bind, simulateQ_bind]
  have hRb : ∀ {α γ : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α)
      (f : α → OracleComp (DeriveOverSpec (TopX C D)) γ),
      simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl (oa >>= f)) =
        simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl oa) >>= fun a =>
          simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl (f a)) := by
    intro α γ oa f
    simp only [simulateQ_bind]
  simp only [forgerTop, topKey, bind_assoc, pure_bind, hRb]
  refine deriveIdeal_bind_congr (X := {x : TopX C D // TopMatched D x}) (Dset := topDset D w) _ _ _ _ fun y₁ hy₁ =>
    deriveIdeal_bind_congr (X := {x : TopX C D // TopMatched D x}) (Dset := topDset D w) _ _ _ _ fun y₂ hy₂ => ?_
  exact readOnlyAt_drop (((dealerRoot_readOnly (topEnc D v) (topDset D w) _ _ _ z₁ hz₁ first second y₂.1
    ⟨0, 0⟩).of_run hy₁).of_run hy₂) (treeRoot_noLogged w (topEnc D v) _ .top _ 0) _

/-- **The swap of the padded rows** holds. -/
private theorem topPaddedRowsSwap (Th : HashInput → HashOutput) : TopPaddedRowsSwap D Th := by
  intro hn publicParam w v u hu _ z₁ hz₁ β rest _
  refine (dealerRows_uniform Th hn publicParam hu z₁ hz₁ _).trans ?_
  have hforger : (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
      (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
        ((do
          let top ← dealerForgerTop (namedOver D u) false ⟨Tsig.lanes2 publicParam,
            (mergePriv D w (placePriv D u)).term, (mergePriv D w (placePriv D u)).pair, z₁.1⟩
          let pads ← samplePads
          pure (top, pads)) >>= rest)))).run z₁.2 =
      (do
        let first ← $ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128)
        let second ← $ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128)
        let _ ← $ᵗ (Fin (2 ^ LAYER_HEIGHT) → BitVec 128)
        (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (ofFnInOrder (2 ^ LAYER_HEIGHT) fun j =>
              Tsig.F (namedOver D u) (mergePriv D w (placePriv D u)).term (.randomizer .top (UInt32.ofNat j.val)))) >>=
            fun opened => simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
              (forgerTop (namedOver D u) (Tsig.lanes2 publicParam) z₁.1 first second (fun j => opened[j]) >>=
                fun top => samplePads >>= fun pads => rest (top, pads))))).run z₁.2) := by
    simp only [dealerForgerTop, topKey, bind_assoc, Bool.false_eq_true, ↓reduceIte, bind_pure, pure_bind,
      simulateQ_bind, restrictOver_liftM, StateT.run_bind, map_bind, deriveIdeal_run_liftM, bind_map_left]
  rw [hforger]
  refine EvalDistEq.bind_right _ fun first => EvalDistEq.bind_right _ fun second =>
    (dealerTopRest_forger Th publicParam z₁ hz₁ first second _).trans (EvalDistEq.bind_const _ _).symm

/-- The top session emulation within the quorum encoding limit follows from the law of the parts
and the joint identity. -/
theorem topSessionEmulation_of_parts (Th : HashInput → HashOutput) (hn : C.n ≤ 32)
    (parts : ∀ D : Coalition C, TopPartsIdealLaw D Th) (joint : TopJointIdentity (C := C) Th) :
    topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_parts_makeTopSwap Th hn parts
    (fun _ => topRowsMakeTopSwap_of_padded (topPaddedRowsSwap Th)) joint

end

end ThresholdLeanXmss.Dkg.TreeGeneration

end

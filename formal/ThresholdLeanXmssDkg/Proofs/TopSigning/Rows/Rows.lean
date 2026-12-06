module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Swap

/-!
# The row identity from the swap of the masked rows

`TopRowsSwapLaw` follows from `TopRowsMakeTopSwap` (`topRowsSwapLaw_of_makeTopSwap`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec MeasureTheory

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-- A flag run is the top tree and the rest of the run on it. -/
private theorem flagCallRunOver_eq_bind {ι : Type} {hs : OracleSpec ι}
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs))) {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    flagCallRunOver hash D forgerHash makeTop answer B out st =
      makeTop st.dealer >>= fun tv => flagCallRunOver hash D forgerHash (fun _ => pure tv) answer B out st := by
  unfold flagCallRunOver
  simp only [pure_bind]

/-- A flag body is the signing top tree, the top tree of the flag game, and the rest of the run. -/
private theorem flagCallBodyOver_eq_bind {ι : Type} {hs : OracleSpec ι}
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs))) {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) :
    flagCallBodyOver hash D forgerHash makeTop answer B publicParam seeds pairKeys = (do
      let top ← Tsig.topTree hash (Tsig.lanes2 publicParam) seeds
      let r ← (makeTop ⟨Tsig.lanes2 publicParam, seeds, pairKeys, top⟩ >>= fun tv =>
        flagCallRunOver hash D forgerHash (fun _ => pure tv) answer B ⟨⟨top.root, Tsig.lanes2 publicParam⟩, top⟩
          ⟨⟨Tsig.lanes2 publicParam, seeds, pairKeys, top⟩, ∅, fun _ => none, fun _ => none⟩)
      pure (top, r)) := by
  unfold flagCallBodyOver
  refine bind_congr fun top => ?_
  rw [flagCallRunOver_eq_bind]

variable (D : Coalition C) (Th : HashInput → HashOutput)

/-- **Masked row exchange** preserves the output and log law after the signing top tree when the
continuation avoids top mask cells. It uses matched cells, valid placeholders and distinct
hidden keys within the quorum encoding limit. -/
def TopRowsMakeTopSwap : Prop :=
  C.n ≤ 32 → ∀ (publicParam : BitVec 128) (w v : SeedPriv C) (u : {n : KeyName C // Hidden D n} → Seed),
    TopPlaceholders D w u → TopGood D w v →
    ∀ z₁ ∈ support ((simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.topTree (namedOver D u) (Tsig.lanes2 publicParam)
            (mergePriv D w (placePriv D u)).term)))).run ⟨baseCache Th, ∅, []⟩),
    ∀ {β : Type} (rest : GenTree × (CellPadIndex C → Digest) → OracleComp (DeriveOverSpec (TopX C D)) β),
      (∀ tv, NoTopMaskRead D (rest tv)) →
      (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            ((do
              let top ← dealerTree (namedOver D u) (Tsig.lanes2 publicParam)
                (mergePriv D w (placePriv D u)).term .top
              let pads ← samplePads
              pure (top, pads)) >>= rest)))).run z₁.2 =ᵈ
        (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            ((do
              let top ← dealerForgerTop (namedOver D u) false ⟨Tsig.lanes2 publicParam,
                (mergePriv D w (placePriv D u)).term, (mergePriv D w (placePriv D u)).pair, z₁.1⟩
              let pads ← samplePads
              pure (top, pads)) >>= rest)))).run z₁.2

/-- **The row identity from the swap of the masked rows.** -/
private theorem topRowsSwapLaw_of_makeTopSwap (h : TopRowsMakeTopSwap D Th) : TopRowsSwapLaw D Th := by
  intro hn B publicParam w v u hu hg
  set seeds := (mergePriv D w (placePriv D u)).term
  set pairs := (mergePriv D w (placePriv D u)).pair
  set ans := fun (pads : CellPadIndex C → Digest) (top : GenTree) =>
    topFlagAnswerOver (namedOver D u) D (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
      (dealerSearch (namedOver D u)) top
  let g := fun z : (Tsig.TopTree × Bool × List (unifSpec + HashSpec).Domain × Bool) ×
      DeriveState {x // TopMatched D x} => (z.1, z.2.log)
  have key : g <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (searchRowsCallBodyOver (namedOver D u) D forgerOver B publicParam seeds pairs)))).run
        ⟨baseCache Th, ∅, []⟩ =ᵈ
      g <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (rowsCallBodyOver (namedOver D u) D forgerOver B false publicParam seeds pairs)))).run
        ⟨baseCache Th, ∅, []⟩ := by
    let _ : MeasurableSpace ((Tsig.TopTree × Bool × List (unifSpec + HashSpec).Domain × Bool) ×
      List HashInput) := ⊤
    have : DiscreteMeasurableSpace ((Tsig.TopTree × Bool × List (unifSpec + HashSpec).Domain × Bool) ×
      List HashInput) := ⟨fun _ => trivial⟩
    refine EvalDistEq.of_evalDist_eq ?_
    unfold searchRowsCallBodyOver rowsCallBodyOver
    rw [flagCallBodyOver_eq_bind, flagCallBodyOver_eq_bind]
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind]
    refine evalDist_bind_congr_of_support _ _ _ fun z₁ hz₁ => ?_
    have hstep := h hn publicParam w v u hu hg z₁ hz₁ (fun tv => flagCallRunOver (namedOver D u) D
      forgerOver (fun _ => pure tv) ans B ⟨⟨z₁.1.root, Tsig.lanes2 publicParam⟩, z₁.1⟩
      ⟨⟨Tsig.lanes2 publicParam, seeds, pairs, z₁.1⟩, ∅, fun _ => none, fun _ => none⟩)
      (fun tv => namedOver_flagCallRunOver_rest_noTopMask u hn hu tv B _ _ ⟨rfl, rfl⟩)
    have hm := (hstep.map fun y => ((z₁.1, y.1), y.2)).evalDist_eq
    simp only [simulateQ_bind, StateT.run_bind, map_bind, map_pure,
      Functor.map_map, bind_assoc, bind_pure_comp, bind_map_left] at hm ⊢
    exact hm
  have hp := key.prEvent_eq fun y => anyFlag (callFlags D ⟨Tsig.lanes2 publicParam,
    (mergePriv D w v).term, (mergePriv D w v).pair, y.1.1⟩ y.1.2) = true ∨
      ∃ t ∈ y.2, ∃ x : {x // TopMatched D x}, topEnc D v x.1 = t
  rw [Functor.map_map, Functor.map_map] at hp
  exact hp

/-- The parts law, masked row exchange and joint event law imply top session emulation within
the quorum encoding limit. -/
theorem topSessionEmulation_of_parts_makeTopSwap (hn : C.n ≤ 32)
    (parts : ∀ D : Coalition C, TopPartsIdealLaw D Th)
    (swap : ∀ D : Coalition C, TopRowsMakeTopSwap D Th)
    (joint : TopJointIdentity (C := C) Th) : topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_parts_swap Th hn parts (fun D => topRowsSwapLaw_of_makeTopSwap D Th (swap D)) joint

end ThresholdLeanXmss.Dkg.TreeGeneration

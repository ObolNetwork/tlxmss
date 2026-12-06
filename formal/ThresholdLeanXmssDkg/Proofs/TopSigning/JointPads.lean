module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointDealer

/-!
# Restricting pads to the positions opened by the top signature

At a fixed byte table each successful search for a tree returns the same codeword.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (f : Table) (d : Tsig.Dealer C)

/-- The codeword read at the randomizer of the saved top signature. -/
def word (b : Key) (t : Tsig.BottomTree) : Option (Vector (Fin CHAIN_LENGTH) V) :=
  codeword? (messageDigest (Tsig.tableHash C f).lanes d.publicParam .top (topKey b)
    t.root.toArray t.topSignature.randomizer).run

/-- A pad index selects the cell at its opened chain position, or the
randomizer cell. Any position suffices for a chain that is never opened. -/
def cell : PadIndex C → CellPadIndex C
  | (b, J, o, i) => (b, J, o.map (fun l => (l,
      (((tree f d b).bind (word f d b)).map (fun v => v[l])).getD ⟨0, by decide⟩)), i)

private theorem cell_injective : Function.Injective (cell f d) := by
  let forget : CellPadIndex C → PadIndex C := fun (b, J, o, i) => (b, J, o.map Prod.fst, i)
  apply Function.LeftInverse.injective (g := forget)
  rintro ⟨b, J, _ | l, i⟩ <;> rfl

/-- The selected cells have the uniform law of the reduction's pad table. -/
theorem pads_law :
    ((fun p : CellPadIndex C → BitVec 128 => p ∘ cell f d) <$> ($ᵗ (CellPadIndex C → BitVec 128))) =ᵈ
      ($ᵗ (PadIndex C → BitVec 128)) :=
  evalDistEq_uniformSample_map_comp_injective (cell_injective f d)

variable (D : Coalition C)

/-- The reduction's data when its pads are the projection of the cell pads. -/
def dealt (top : GenTree) (pads : CellPadIndex C → Digest) : Dealt C :=
  ⟨coalitionKeys D d, bottom f d, top, pads ∘ cell f d⟩

/-- The two evaluators agree at the randomizer of a present tree. -/
theorem part_randomizer (top : GenTree) (pads : CellPadIndex C → Digest)
    (st : Tsig.SignerState C) (hd : st.dealer = d) (b : Key) (t : Tsig.BottomTree)
    (ht : tree f d b = some t) (J : C.Quorum) (i : C.Party) :
    Fixed f (idealTopPart (Tsig.romHash C) D pads (signatureTarget (Tsig.romHash C) top)
      st i J b t (.randomizer .top (topKey b))) =
    Fixed f (topSimulatedEval (Tsig.romHash C) D (dealt f d D top pads) b J t.root i
      (.randomizer .top (topKey b))) := by
  simp only [Fixed, idealTopPart, signatureTarget, hd, simulateQ_bind, fixed_F f d b, pure_bind,
    topSimulatedEval, dealt, bottom, ht, Option.map_some]
  rfl

/-- At the position from the codeword the two evaluators read the same pad. -/
private theorem part_chain (top : GenTree) (pads : CellPadIndex C → Digest)
    (st : Tsig.SignerState C) (hd : st.dealer = d) (b : Key) (t : Tsig.BottomTree)
    (ht : tree f d b = some t) (J : C.Quorum) (i : C.Party)
    (v : Vector (Fin CHAIN_LENGTH) V) (hv : word f d b t = some v) (l : Fin V) :
    idealTopPart (Tsig.romHash C) D pads (signatureTarget (Tsig.romHash C) top)
      st i J b t (.chain .top (topKey b) l v[l]) =
    topSimulatedEval (Tsig.romHash C) D (dealt f d D top pads) b J t.root i
      (.chain .top (topKey b) l v[l]) := by
  simp [idealTopPart, signatureTarget, topSimulatedEval, dealt, bottom, ht, hd, cell, pointCell, hv]

private theorem fixed_message (b : Key) (t : Tsig.BottomTree) :
    Fixed f (messageDigest (Tsig.romHash C).lanes d.publicParam .top (topKey b)
      t.root.toArray t.topSignature.randomizer) =
    pure (messageDigest (Tsig.tableHash C f).lanes d.publicParam .top (topKey b)
      t.root.toArray t.topSignature.randomizer).run := by
  unfold messageDigest Fixed
  rw [th_map_monad _ (Tsig.tableSim_pure f) (Tsig.tableSim_bind f)]
  have e := congrArg Tsig.Hash.lanes (Tsig.mapHash_romHash (C := C) f)
  change th (Reduction.MapMonad.mapHash (simulateQ (unifFwdAnswerImpl f)) (Tsig.romHash C)).lanes _ _ _ = _
  rw [e]
  change th (fun x => Tsig.idProb ((Tsig.tableHash C f).lanes x)) _ _ _ = _
  rw [← th_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind]

/-- Search in Game 4 and in the reduction has one fixed result. -/
private def searchResult (b : Key) (t : Tsig.BottomTree) (ρ : Digest) :
    Option (Randomizer × Vector (Fin CHAIN_LENGTH) V) :=
  if ρ = opening f d b then (word f d b t).map (t.topSignature.randomizer, ·) else none

private theorem fixed_dealerSearch (st : Tsig.SignerState C) (hd : st.dealer = d) (b : Key)
    (t : Tsig.BottomTree) (ρ : Digest) :
    Fixed f (dealerSearch (Tsig.romHash C) st b t ρ) = pure (searchResult f d b t ρ) := by
  simp only [Fixed, dealerSearch, hd, simulateQ_bind, fixed_F f d b, pure_bind, searchResult]
  split <;> simp only [simulateQ_bind, simulateQ_pure, fixed_message f d b t, pure_bind, word]

private theorem fixed_dealtSearch (top : GenTree) (pads : CellPadIndex C → Digest) (b : Key)
    (t : Tsig.BottomTree) (ht : tree f d b = some t) (ρ : Digest) :
    Fixed f (topDealtSearch (Tsig.romHash C) (dealt f d D top pads) d.publicParam b t.root ρ) =
      pure (searchResult f d b t ρ) := by
  simp only [Fixed, topDealtSearch, dealt, bottom, ht, Option.map_some, searchResult]
  split <;> simp only [simulateQ_bind, simulateQ_pure, fixed_message f d b t, pure_bind, word]

/-- The dealer and simulator agree in the second round for every supplied opening, including a
different opening that passes the commitment check. -/
theorem round2 (top : GenTree) (pads : CellPadIndex C → Digest)
    (st : Tsig.SignerState C) (hd : st.dealer = d) (b : Key) (t : Tsig.BottomTree)
    (ht : tree f d b = some t) (J : C.Quorum) (i : C.Party) (parts : C.Party → Digest) :
    Fixed f (topSignRound2 (Tsig.romHash C) (idealTopPart (Tsig.romHash C) D pads
      (signatureTarget (Tsig.romHash C) top) st i J b t)
      (dealerSearch (Tsig.romHash C) st b t) d.publicParam J i top b parts) =
    Fixed f (topSignRound2 (Tsig.romHash C)
      (topSimulatedEval (Tsig.romHash C) D (dealt f d D top pads) b J t.root i)
      (topDealtSearch (Tsig.romHash C) (dealt f d D top pads) d.publicParam b t.root)
      d.publicParam J i top b parts) := by
  simp only [Fixed, topSignRound2, simulateQ_bind,
    part_randomizer f d D top pads st hd b t ht J i]
  refine bind_congr fun own => bind_congr fun c => ?_
  split
  · rfl
  · simp only [simulateQ_bind, fixed_dealerSearch f d st hd, fixed_dealtSearch f d D top pads b t ht,
      pure_bind]
    cases h : searchResult f d b t (Tsig.combine J (Function.update parts i own)) with
    | none => rfl
    | some found =>
      obtain ⟨r, v⟩ := found
      have hv : word f d b t = some v := by
        unfold searchResult at h
        split at h
        · cases hw : word f d b t <;> simp_all
        · contradiction
      simp only [part_chain f d D top pads st hd b t ht J i v hv]

end ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

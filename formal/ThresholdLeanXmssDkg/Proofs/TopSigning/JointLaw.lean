module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointReduction
public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointTable

/-!
# The joint win and binding law

The rows game and the reduction have identical laws at every fixed table.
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
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

section

variable {C : Committee} (f : Table) (d : Tsig.Dealer C)

variable (D : Coalition C) (B : TopForger HashSpec C)

private abbrev project (z : Bool × Bool × Bool) := (z.1, z.2.2)

private theorem flagTail_eq (top : GenTree) (pads : CellPadIndex C → Digest) :
    Fixed f (project <$> flagTail (Tsig.romHash C) D (fun p t => rowsAnswer D t p) B
      (publicOut d, Tsig.initialState d) (top, pads)) = leftTail f d D B top pads := by
  let l := Signing.corruptLog D d
  let st := start d D
  let oa := B.main ⟨(publicOut d).publicKey, top, coalitionKeys D d⟩
  let call := simulateQ (leftImpl d D top pads) oa
  have corrupt := Signing.run_corruptCoalition_game (Tsig.romHash C) D (Tsig.initialState d) rfl
  change Fixed f (project <$> (do
    let z ← (((((do
      let keys ← StateT.lift (corruptCoalition (Tsig.romHash C) D)
      simulateQ (leftImpl d D top pads) (B.main ⟨(publicOut d).publicKey, top, keys⟩) : FlagM C Tsig.Forgery).run
        (decide (KeyCollision d), false)).run (Tsig.initialState d)).run))
    let win ← Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) (publicOut d) (Tsig.initialState d) (z.1.1.1, z.2)
    pure (win, z.1.1.2))) = _
  simp only [StateT.run_bind, StateT.run_lift, WriterT.run_bind', bind_assoc, pure_bind,
    corrupt, map_pure, bind_map_left,
    map_bind, Fixed, simulateQ_bind, simulateQ_pure]
  change (Fixed f (((call.run (decide (KeyCollision d), false)).run st).run) >>= fun z =>
    Fixed f (Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) (publicOut d) (Tsig.initialState d)
      (z.1.1.1, l ++ z.2)) >>= fun win => pure (win, z.1.1.2.2)) = _
  simp only [leftTail, finalTest, run, map_eq_bind_pure_comp]
  rfl

/-- The projected fixed-table law of Game 4, with its original key generation. -/
private theorem rows_fixed :
    Fixed f (project <$> rowsFlagGame (Tsig.romHash C) D true B) = (do
      let dealer ← Fixed f (Tsig.dealerKeyGen (Tsig.romHash C))
      let a ← $ᵗ RowDraw
      let z ← $ᵗ RowDraw
      let s ← $ᵗ SpareDraw
      let pads ← $ᵗ (CellPadIndex C → BitVec 128)
      leftTail f dealer D B (publicTop f dealer a z s) (fun p => Tsig.lanes2 (pads p))) := by
  rw [rowsFlagGame_true, spareGame, topFlagGameWith_eq]
  have keys : (Tsig.scheme C (Tsig.romHash C)).keyGen = (do
      let dealer ← Tsig.dealerKeyGen (Tsig.romHash C)
      pure (publicOut dealer, Tsig.initialState dealer)) := rfl
  simp only [keys, bind_assoc, pure_bind, map_bind, simulateQ_bind, Fixed, Tsig.initialState,
    fixed_spareTop, samplePads, simulateQ_map, Tsig.simulateQ_table_liftM_prob, bind_map_left]
  refine bind_congr fun dealer => ?_
  refine bind_congr fun a => bind_congr fun z => bind_congr fun s => bind_congr fun pads => ?_
  exact (simulateQ_map _ _ _).symm.trans (flagTail_eq f dealer D B _ _)

end

section

variable {C : Committee}

attribute [local irreducible] leftTail rightTail publicTop

private theorem fixed_joint (f : Table) (D : Coalition C) (B : TopForger HashSpec C) :
    Fixed f (project <$> rowsFlagGame (Tsig.romHash C) D true B) =ᵈ
      Fixed f (Signing.topJointGame (Tsig.romHash C) D B) := by
  rw [rows_fixed, reduction_fixed]
  refine EvalDistEq.bind_right _ fun d => EvalDistEq.bind_right _ fun a =>
    EvalDistEq.bind_right _ fun z => EvalDistEq.bind_right _ fun s => ?_
  let top := publicTop f d a z s
  let k := fun (p : PadIndex C → BitVec 128) => rightTail f d D B top (fun j => Tsig.lanes2 (p j))
  refine (EvalDistEq.bind_right _ fun (p : CellPadIndex C → BitVec 128) => EvalDistEq.of_eq (tail_eq f d D B top
    (fun j => Tsig.lanes2 (p j)))).trans ?_
  have h := (pads_law f d).bind_left k
  rw [bind_map_left] at h
  exact h

/-- Game 4 and the signing reduction give exactly the same joint distribution
of the forgery and binding bits for every static coalition and forger. -/
theorem topJointIdentity (Th : HashInput → HashOutput) : TopJointIdentity (C := C) Th := by
  intro D B
  simp only [EthLib.Cryptography.SufCma.runIn, lazyFrom, pure_bind]
  exact law_of_fixed _ _ (fun f => fixed_joint f D B) (baseCache Th)

end

end ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

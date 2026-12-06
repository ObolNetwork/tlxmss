module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointTail

/-!
# The fixed-table law of the signing reduction

The reduction's initial tree requests supply its saved answers.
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

variable {C : Committee} (f : Table) (d : Tsig.Dealer C)

variable (D : Coalition C) (B : TopForger HashSpec C)

private def reductionAfter (out : Tsig.PublicOutput) (coalition : C.Party → Option (Tsig.Keys C))
    (trees : List (Option (Tsig.BottomTree × Digest))) : Game C (Tsig.Forgery × Bool) := do
  let getTree := fun b : Key => trees.getD b.val none
  let a ← liftM (liftM ($ᵗ RowDraw) : OracleComp (unifSpec + HashSpec) _)
  let z ← liftM (liftM ($ᵗ RowDraw) : OracleComp (unifSpec + HashSpec) _)
  let s ← liftM (liftM ($ᵗ SpareDraw) : OracleComp (unifSpec + HashSpec) _)
  let pads ← liftM (liftM ($ᵗ (PadIndex C → BitVec 128)) : OracleComp (unifSpec + HashSpec) _)
  let top ← liftM (forgerTop (Tsig.romHash C) out.publicKey.publicParam out.top a z fun b =>
    match getTree b with | some v => v.2 | none => Tsig.lanes2 (s b))
  let data : Dealt C := ⟨coalition, getTree, top, fun p => Tsig.lanes2 (pads p)⟩
  (simulateQ (rightImpl D data out.publicKey.publicParam) (B.main ⟨out.publicKey, top, coalition⟩)).run false

private theorem reduction_run (out : Tsig.PublicOutput) :
    simulateQ (outer C) (topReductionRun (Tsig.romHash C) D B out) = (do
      let coalition ← corruptCoalition (Tsig.romHash C) D
      let trees ← treeQueries allKeys
      reductionAfter D B out coalition trees) := by
  rw [← outer_corrupt, ← outer_trees]
  simp only [corruptQueries, topReductionRun, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind,
    reductionAfter, outer_lift, right_run]
  rfl

private def play {α β : Type} (x : Game C α) (s : Tsig.SignerState C) (l : Log C)
    (k : α → Tsig.SignerState C → Log C → ProbComp β) :=
  Fixed f ((x.run s).run) >>= fun z => k z.1.1 z.1.2 (l ++ z.2)

private theorem play_bind {α β γ : Type} (x : Game C α) (y : α → Game C β)
    (s : Tsig.SignerState C) (l : Log C) (k : β → Tsig.SignerState C → Log C → ProbComp γ) :
    play f (x >>= y) s l k = play f x s l (fun a s' l' => play f (y a) s' l' k) := by
  simp only [play, Fixed, StateT.run_bind, WriterT.run_bind', simulateQ_bind, simulateQ_map,
    bind_assoc, bind_map_left, Prod.map, id_eq, List.append_assoc]

private theorem play_lift {α β : Type} (x : OracleComp (unifSpec + HashSpec) α)
    (s : Tsig.SignerState C) (l : Log C) (k : α → Tsig.SignerState C → Log C → ProbComp β) :
    play f (liftM x : Game C α) s l k = Fixed f x >>= fun a => k a s l := by
  simp [play, Fixed, StateT.run_monadLift, bind_map_left]

private theorem play_corrupt {β : Type} (k : (C.Party → Option (Tsig.Keys C)) →
      Tsig.SignerState C → Log C → ProbComp β) :
    play f (corruptCoalition (Tsig.romHash C) D) (Tsig.initialState d) [] k =
      k (coalitionKeys D d) (start d D) (Signing.corruptLog D d) := by
  simp only [play, Signing.run_corruptCoalition_game (Tsig.romHash C) D (Tsig.initialState d) rfl, Fixed, simulateQ_pure, pure_bind, List.nil_append]
  rfl

private theorem play_trees {β : Type} (k : List (Option (Tsig.BottomTree × Digest)) →
      Tsig.SignerState C → Log C → ProbComp β) :
    play f (treeQueries allKeys) (start d D) (Signing.corruptLog D d) k =
      k (allKeys.map (bottom f d)) (afterTrees f d allKeys (start d D))
        (Signing.corruptLog D d ++ treeLog f d allKeys) := by
  have stored : Stored f d (start d D) := ⟨rfl, fun _ _ h => by cases h⟩
  rw [play, fixed_trees f d allKeys _ stored, pure_bind]

private theorem after_fixed :
    play f (reductionAfter D B (publicOut d) (coalitionKeys D d) (allKeys.map (bottom f d)))
      (afterTrees f d allKeys (start d D)) (Signing.corruptLog D d ++ treeLog f d allKeys)
      (fun a _ l => finalTest f d a.1 l a.2) = (do
        let a ← $ᵗ RowDraw
        let z ← $ᵗ RowDraw
        let s ← $ᵗ SpareDraw
        let pads ← $ᵗ (PadIndex C → BitVec 128)
        rightTail f d D B (publicTop f d a z s) (fun p => Tsig.lanes2 (pads p))) := by
  simp only [reductionAfter, play_bind, play_lift, Fixed, Tsig.simulateQ_table_liftM_prob]
  refine bind_congr fun a => bind_congr fun z => bind_congr fun s => bind_congr fun pads => ?_
  have ht := saved_lookup (bottom f d)
  change (Fixed f (forgerTop (Tsig.romHash C) d.publicParam d.top a z
    (fun b => match ((fun k : Key => (allKeys.map (bottom f d)).getD k.val none) b) with
      | some v => v.2 | none => Tsig.lanes2 (s b))) >>= _) = _
  have point (b : Key) : (allKeys.map (bottom f d)).getD b.val none = bottom f d b := congrFun ht b
  simp_rw [ht, point]
  refine (congrArg (fun o => o >>= _) (fixed_forgerTop f d a z s)).trans ?_
  rw [pure_bind]
  simp only [play, rightTail, run, List.append_assoc]
  rfl

/-- The fixed-table law of the actual signing game and reduction, including
its test with the log of the eager tree requests. -/
theorem reduction_fixed :
    Fixed f (Signing.topJointGame (Tsig.romHash C) D B) = (do
      let dealer ← Fixed f (Tsig.dealerKeyGen (Tsig.romHash C))
      let a ← $ᵗ RowDraw
      let z ← $ᵗ RowDraw
      let s ← $ᵗ SpareDraw
      let pads ← $ᵗ (PadIndex C → BitVec 128)
      rightTail f dealer D B (publicTop f dealer a z s) (fun p => Tsig.lanes2 (pads p))) := by
  have keys : (Tsig.scheme C (Tsig.romHash C)).keyGen = (do
      let dealer ← Tsig.dealerKeyGen (Tsig.romHash C)
      pure (publicOut dealer, Tsig.initialState dealer)) := rfl
  simp only [Fixed, Signing.topJointGame, keys, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure]
  refine bind_congr fun dealer => ?_
  trans play f (simulateQ (outer C) (topReductionRun (Tsig.romHash C) D B (publicOut dealer)))
    (Tsig.initialState dealer) [] (fun a _ log => finalTest f dealer a.1 log a.2)
  · simp only [play, finalTest, Fixed, List.nil_append, map_eq_bind_pure_comp]
    rfl
  rw [reduction_run, play_bind, play_corrupt, play_bind, play_trees, after_fixed]

end ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

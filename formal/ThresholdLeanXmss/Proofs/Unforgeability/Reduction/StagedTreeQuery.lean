module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTreeFresh
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon

/-!
# The tree query of the staged hop

On the left side, a `tree b` with no stop is `bottomMonitored b` and then the read of `f` at the top
randomizer point (`leftRun_answerTree`). On the right side it is `treeR pk b`. `bottomContract`
couples the two trees, and `Shared.topSeed` gives the top seed (`tree_body`). The stop test and the
log entry are equal on the two sides (`tree_core`), and `coupled_of_core` closes the query
(`treeQuery`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedTreeProof

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA StateA IdealKey)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.StagedCoupling
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (BottomTree)

variable {C : Committee}

attribute [local irreducible] MonadAttach.support LAYER_HEIGHT

/-- The left side of a `tree b` is `bottomMonitored b`, then the read of the top randomizer
point. -/
theorem leftRun_answerTree (answers : Answers) (publicParam : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT))
    (s : LeftWorld C) :
    leftRun answers (answerPlain publicParam (.tree b)) s =
      (leftRun answers (bottomMonitored b) s >>= fun z => match z.1 with
        | none => pure (none, z.2)
        | some tree => (fun o => (some (tree, o.1), o.2)) <$> leftRun answers
            (liftM (Tsig.F (hashD C) z.2.monitor.signer.dealer.seeds (.randomizer .top (UInt32.ofNat b.val)))) z.2 :
        ProbComp (Tsig.OperatorSpec C (.tree b) × LeftWorld C)) := by
  simp only [answerPlain, answerWith, bottomMonitored, liftM, monadLift_bind, leftRun_bind, leftRun_get, pure_bind,
    bind_assoc]
  refine bind_congr fun p => ?_
  rcases p with ⟨⟨tree, signer⟩, s'⟩
  cases tree with
  | none =>
    simp [leftRun_modify, leftRun_pure]
  | some tree =>
    simp only [monadLift_bind, monadLift_pure, leftRun_bind, leftRun_modify, leftRun_pure, pure_bind, bind_assoc]
    erw [leftRun_liftM, leftRun_liftM]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

/-- In the body of a `tree b` with no stop, the two trees are coupled by `BottomContract`, and the
left read of the top randomizer point is the saved top seed of the right side. -/
theorem tree_body (hbottom : BottomContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA}
    {b : Fin (2 ^ LAYER_HEIGHT)} {s : LeftWorld C} {w : StagedRun.World C}
    (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers (answerMonitored pk.publicKey.publicParam (.tree b)) s)
      (rightRun answers (answerR pk (.tree b)) w)
      fun a y => a.1 = y.1 ∧ SharedAt answers pk a.2 y.2 ∧ Synced a.2 y.2 := by
  rw [show answerMonitored pk.publicKey.publicParam (.tree b) = answerPlain _ (.tree b) from rfl, leftRun_answerTree,
    ← bind_pure (rightRun answers (answerR pk (.tree b)) w)]
  refine relTriple_bind (relTriple_and_support (hbottom answers pk b s w hrel)) fun x y hxy => ?_
  obtain ⟨⟨htree, hrel'⟩, -, hy⟩ := hxy
  obtain ⟨-, -, -, hslot, -⟩ := inner_treeR hrel.inner hrel.pending hy
  rcases hyt : y.1 with _ | ⟨tree, seed⟩
  · rw [hyt, Option.map_none] at htree
    rw [htree]
    exact relTriple_pure_pure ⟨hyt.symm, hrel'.shared, hrel'.synced⟩
  · rw [hyt, Option.map_some] at htree
    rw [htree]
    dsimp only
    have hseeds : x.2.monitor.signer.dealer.seeds = valueSeeds C := by rw [hrel'.shared.1.dealer]; rfl
    rw [hseeds, F_hashD, leftRun_seed, map_pure]
    refine relTriple_pure_pure ⟨?_, hrel'.shared, hrel'.synced⟩
    show some (tree, x.2.table.key.seed .top (UInt32.ofNat b.val)) = y.1
    rw [hyt, hrel'.shared.1.key, ← hrel'.shared.1.topSeed b tree seed (by rw [hslot, hyt])]

/-- The tree query on `SharedAt` and `Synced`, with the stop test and the log of the operators. -/
theorem tree_core (hbottom : BottomContract (hopInduction C)) (answers : Answers) (pk : PublicKeyA)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : LeftWorld C) (w : StagedRun.World C)
    (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers ((ownMonitored (C := C) + operatorMonitored (C := C) pk.publicKey.publicParam)
        (.inr (.tree b))) s)
      (rightRun answers ((ownR (C := C) + operatorR (C := C) pk) (.inr (.tree b))) w)
      fun a y => a.1 = y.1 ∧ SharedAt answers pk a.2 y.2 ∧ Synced a.2 y.2 := by
  simp only [QueryImpl.add_apply_inr, operatorMonitored, operatorR]
  rw [leftRun_bind, leftRun_get, pure_bind, rightRun_bind, rightRun_get, hrel.synced.stop]
  simp only [pure_bind]
  cases halt : w.r.alternative with
  | some stop =>
    simp only [Option.isSome_some, ↓reduceIte]
    erw [leftRun_bind, leftRun_modify, pure_bind, leftRun_pure, rightRun_bind, rightRun_modify, pure_bind,
      rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, append_shared_synced hrel.shared hrel.synced (.tree b) none⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    erw [leftRun_bind, rightRun_bind]
    refine relTriple_bind (tree_body hbottom hrel) fun a y hay => ?_
    erw [leftRun_bind, leftRun_modify, pure_bind, leftRun_pure, rightRun_bind, rightRun_modify, pure_bind,
      rightRun_pure]
    rw [← hay.1]
    exact relTriple_pure_pure ⟨rfl, append_shared_synced hay.2.1 hay.2.2 (.tree b) a.1⟩

/-- The tree query of the staged hop, from the fixed-key calculation and the step of the staged
facts. -/
theorem treeQuery
    (hfixed : ∀ (a : Answers) (k : IdealKey) (pk : PublicKeyA) (i : StateA),
      KeygenUnder a k pk i →
      pk.publicKey.publicParam = k.publicParam ∧
      (∀ e : LeafIndex, pk.commitments[e.toNat]? =
        some (evalWithAnswerFn a
          (LeanXmssStaged.commitment Unforgeability.H k.publicParam e (k.seed .bottom e)))) ∧
      ∀ h : Tsig.Hash C Id,
        (∀ x, h.lanes x = evalWithAnswerFn a (Unforgeability.H x)) →
        Tsig.dealerPrf h (dealerOf pk) = k.prf h.lanes →
        Tsig.RelatedKey h (dealerOf pk) (ReplayFacts.coldKey i.secretKey))
    (hinner : InnerStep (hopInduction C)) :
    ∀ b, QueryContract (hopInduction C) (.inr (.tree b)) :=
  fun b answers pk =>
    coupled_of_core hinner _ fun s w hrel => tree_core (bottomContract hfixed) answers pk b s w hrel

end ThresholdLeanXmss.Reduction.StagedTreeProof

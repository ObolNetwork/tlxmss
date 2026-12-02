module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon

/-!
# The tree of the staged hop, the right side

The right side of a first `tree b` under the answers is the request to the staged signer, which is
fixed by the answers. Then it draws the pads one time if the tree has a top signature
(`rightRun_treeR_fresh`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedTreeProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (RequestA AnswerA PublicKeyA TreeData schemeA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.StagedCoupling
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (BottomTree)

variable {C : Committee}

/-- The answer and the next state of the staged signer under the answers. -/
def requestValue (answers : Answers) (w : StagedRun.World C) (request : RequestA) : Option AnswerA × LeanXmssStaged.StateA :=
  evalWithAnswerFn answers (LeanXmssStaged.answerA Unforgeability.H w.signer request)

/-- A request to the staged signer under the answers is fixed by the answers. -/
theorem rightRun_requestA (answers : Answers) (request : RequestA) (w : StagedRun.World C)
    (hw : w.cache.AgreesWithFn answers) :
    ∃ c', c'.AgreesWithFn answers ∧ rightRun answers (requestA request : RM C _) w =
      pure ((requestValue answers w request).1,
        { w with
          signer := (requestValue answers w request).2
          log := w.log ++ [⟨request, (requestValue answers w request).1⟩]
          cache := c' }) := by
  obtain ⟨c', hrun, hc'⟩ := answersRun_hash answers (LeanXmssStaged.answerA Unforgeability.H w.signer request) w.cache hw
  refine ⟨c', hc', ?_⟩
  simp only [answersRun] at hrun
  simp [rightRun, answersRun, signerImpl, requestA, SufCma.signingOracle]
  rw [show schemeA.sign w.signer request = liftM (LeanXmssStaged.answerA Unforgeability.H w.signer request) from rfl, hrun]
  simp [requestValue]

/-- Coins under the answers keep the world. -/
theorem rightRun_probComp (answers : Answers) {α : Type} (pc : ProbComp α) (w : StagedRun.World C) :
    rightRun answers (liftM (liftM pc : OracleComp StagedSpec α) : RM C α) w = (fun a => (a, w)) <$> pc := by
  induction pc using OracleComp.inductionOn with
  | pure a => simp [rightRun, answersRun]
  | query_bind n k ih =>
    have hc : rightRun answers (liftM (liftM (liftM (OracleSpec.query n) : ProbComp _) : OracleComp StagedSpec _) :
        RM C _) w = (fun u => (u, w)) <$> (liftM (OracleSpec.query n) : ProbComp _) := by
      simp [rightRun, answersRun, signerImpl]
      erw [simulateQ_spec_query]
      simp only [QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
      erw [StateT.run_monadLift]
      simp only [WriterT.run_bind]
      simp
      erw [WriterT.run_monadLift']
      simp only [simulateQ_map, StateT.run_map, Functor.map_map]
      erw [simulateQ_spec_query, answersImpl_coin_run, Functor.map_map]
      simp
      rfl
    simp only [liftM_bind, rightRun_bind, hc, bind_map_left, ih, map_bind]

/-- The answer of `treeR` from the public data of the staged signer and the pads. -/
def treeAnswer (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) (data : TreeData) (pads : PadSlice) :
    BottomTree × Digest :=
  (⟨Vector.ofFn fun k => Vector.ofFn fun i =>
      (Tsig.lanes2 (pads (k, i, false)), Tsig.lanes2 (pads (k, i, true)), data.chainEnds[k][i]),
    Vector.ofFn fun k => pk.commitments[(Tsig.bottomKey b k).toNat]?.getD ⟨0, 0⟩, data.root, data.topSignature⟩,
    data.topSeed)

/-- The draw of `treeR` after the reply of the staged signer. -/
def treeDraw (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) : Option AnswerA → ProbComp (Option (BottomTree × Digest))
  | some (.tree data) => (fun pads => some (treeAnswer pk b data pads)) <$> ($ᵗ PadSlice)
  | _ => pure none

/-- The world after the request `tree b` to the staged signer. -/
def requestWorld (answers : Answers) (w : StagedRun.World C) (request : RequestA) (cache : Cache) :
    StagedRun.World C :=
  { w with
    signer := (requestValue answers w request).2
    log := w.log ++ [⟨request, (requestValue answers w request).1⟩]
    cache := cache }

/-- On the right side of a first `tree b`, the request is fixed by the answers, then the pads are
drawn if the reply has a tree. -/
theorem rightRun_treeR_fresh (answers : Answers) (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT))
    (w : StagedRun.World C) (hw : w.cache.AgreesWithFn answers) (htree : w.r.trees b = none) :
    ∃ c', c'.AgreesWithFn answers ∧ rightRun answers (treeR pk b) w =
      treeDraw pk b (requestValue answers w (.tree b)).1 >>= fun tree =>
        pure (tree, { requestWorld answers w (.tree b) c' with
          r := { w.r with trees := Function.update w.r.trees b (some tree) } }) := by
  obtain ⟨c', hc', hreq⟩ := rightRun_requestA answers (.tree b) w hw
  refine ⟨c', hc', ?_⟩
  unfold treeR
  simp only [rightRun_bind, rightRun_get, pure_bind, htree, hreq, requestWorld]
  generalize (requestValue answers w (.tree b)).1 = reply
  cases reply with
  | none => simp [rightRun_bind, rightRun_modify, rightRun_pure, treeDraw, map_eq_bind_pure_comp]
  | some a =>
    cases a with
    | tree data =>
      simp only [rightRun_bind, rightRun_probComp, rightRun_modify, rightRun_pure, treeDraw, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, Function.comp_apply]
      rfl
    | _ => simp [rightRun_bind, rightRun_modify, rightRun_pure, treeDraw, map_eq_bind_pure_comp]

end ThresholdLeanXmss.Reduction.StagedTreeProof

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTreeFrame
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTreeKey

/-!
# The tree of the staged hop

`bottomContract` proves `BottomContract (hopInduction C)` from the fixed-key calculation `hfixed`. A
first build draws one slice on the left and the pads on the right, and the two are coupled as one
uniform draw. A saved tree is `bottom_saved`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedTreeProof

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (AnswerA PublicKeyA StateA IdealKey)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.StagedCoupling
open Tsig (BottomTree)

variable {C : Committee}

attribute [local irreducible] MonadAttach.support LAYER_HEIGHT

/-- The result of a first build of `D` under the fixed hash of the slice `g`. -/
def leftTree (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) (s : LeftWorld C) (g : PadSlice) : Option BottomTree :=
  (Tsig.bottomTree (keyHash answers g s.table) s.monitor.signer.dealer.publicParam s.monitor.signer.dealer.seeds
    s.monitor.signer.dealer.top b).run

/-- The operators of `D` with a saved tree. -/
def savedMonitor (m : MonitorState C) (b : Fin (2 ^ LAYER_HEIGHT)) (r : Option BottomTree) : MonitorState C :=
  { m with signer := { m.signer with trees := Function.update m.signer.trees b (some r) } }

/-- The left side of a first build. -/
theorem leftRun_bottom_fresh (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) (s : LeftWorld C)
    (htree : s.monitor.signer.trees b = none) (hrows : s.table.rows b = none) (hs : s.cache.AgreesWithFn answers)
    (hseeds : s.monitor.signer.dealer.seeds = valueSeeds C) :
    (fun z => (z.1, z.2.monitor, z.2.ideal)) <$> leftRun answers (bottomMonitored b) s =
      (fun g => (leftTree answers b s g, savedMonitor s.monitor b (leftTree answers b s g), withSlice b g s.ideal)) <$>
        ($ᵗ PadSlice) := by
  have hrun : (bottomMonitored b).run s.monitor = (fun tree => (tree, savedMonitor s.monitor b tree)) <$>
      Tsig.bottomTree (hashD C) s.monitor.signer.dealer.publicParam s.monitor.signer.dealer.seeds
        s.monitor.signer.dealer.top b := by
    simp [bottomMonitored, Tsig.bottomOnce, htree, savedMonitor]
  rw [leftRun_values answers _ s hs, hrun, simulateQ_map, StateT.run_map, hseeds, bottomTree_fresh answers b _ hrows]
  simp only [Functor.map_map]
  refine congrArg (· <$> ($ᵗ PadSlice)) (funext fun g => ?_)
  have h := MapMonad.bottomTree_map_monad (m' := Id)
    (fun {β} (x : OracleComp (DistinguisherSpec C) β) => (simulateQ (keyImpl answers g s.table) x : Id β))
    (fun _ => rfl) (fun x f => simulateQ_bind _ x f) (hashD C) s.monitor.signer.dealer.publicParam
    (valueSeeds C) s.monitor.signer.dealer.top b
  simp only [leftTree, keyHash, hseeds, ← h]
  rfl

end ThresholdLeanXmss.Reduction.StagedTreeProof

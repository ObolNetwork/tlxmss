module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepFind
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointTree

/-!
# Proofs: the adaptive step at a `tree`

A `tree` replays the cache on the left and reveals the coordinates of `treeReleaseIndices` on the
right. Both sides have no draw. `treeStep` gives the monitored state of the right-hand reveals.
The reply of the right-hand program is the reply of the view by `TreeDataAgrees`.
That statement is the agreement of the two views of key generation at the tree.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (ChainIndex Concrete.bottomRoot Concrete.materializePrecomputation
    Concrete.topPart Digest Encoding FirstLaneOracleSimulation.ActionTrace
    FirstLaneOracleSimulation.ActionTrace.chainActions_append
    FirstLaneOracleSimulation.ActionTrace.encodingActions_append
    FirstLaneOracleSimulation.eagerTraceImpl FirstLaneOracleSimulation.hazardCount
    FirstLaneOracleSimulation.hazardCount_append Randomness TopIndex chainEndpointDigit
    relTriple_with_support topLifetime)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The tree data of the view is the tree data of the right-hand program.

The reveals hold the table at the coordinates of `treeReleaseIndices`. -/
def TreeDataAgrees : Prop :=
  ∀ (v : View) (table : GlobalChainValueIndex → Digest) (r : RightStart)
    (revealed : GlobalChainValueIndex → Option Digest) (b : TopIndex)
    (signed : Randomness × Encoding) (d : TreeData),
    ProgrammedGlobalChainKeygenBaseHighStableRelation v ((r.view, table), r.edgeHigh) →
    v ∈ support trajectoryProgrammedGlobalChainKeygen →
    r.view ∈ support trajectoryProgrammedGlobalChainKeygen →
    r.view.secretKey.topSigned b = some signed →
    (∀ index ∈ treeReleaseIndices r.view.secretKey b, revealed index = some (table index)) →
    d.topSeed = r.key.seed .top (ofTopIndex b) →
    toDigest d.root = Concrete.bottomRoot v.cache v.secretKey b →
    toLayerSig d.topSignature =
      Concrete.topPart (Concrete.materializePrecomputation v.cache v.secretKey) b →
    (∀ (k : Fin topLifetime) (i : ChainIndex), toDigest (d.chainEnds[k.val][i.val]) =
      v.table (i, .inl (leafOfTreeKey b k), chainEndpointDigit)) →
    d = rightTreeData r revealed b signed.2

/-- A coupling with a computation of one result holds on the support of the other side. -/
theorem relTriple_pure_right {α β : Type} {oa : ProbComp α} {y : β} {R : α → β → Prop}
    (h : ∀ a ∈ support oa, R a y) : RelTriple oa (pure y : ProbComp β) R := by
  refine relTriple_post_mono (relTriple_with_support (relTriple_true oa (pure y : ProbComp β))) ?_
  rintro a b ⟨-, ha, hb⟩
  rw [support_pure, Set.mem_singleton_iff] at hb
  exact hb ▸ h a ha

/-- A `tree` couples, with the ledger, from the agreement of the two views at the tree. -/
theorem rightStep_tree (htree : TreeDataAgrees) (v : View) (table : GlobalChainValueIndex → Digest)
    (pk : PublicKeyA) (initial : StateE) (r : RightStart) (used : ℕ) (b : TopIndex)
    (left : CountState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hrel : RightRelLedger v table pk initial r left right trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple ((countImpl v (.inr (.tree b))).run left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((rightImpl r (.inr (.tree b))).run right)).run)
      (StepPostLedger v table pk initial r used (.inr (.tree b)) trace) := by
  obtain ⟨⟨hstart, hbound, hfound, hlog, hparam, hseed⟩, hledger, hlinked⟩ := hrel
  have hTop : v.secretKey.topSigned b = r.view.secretKey.topSigned b :=
    congrFun hstart.2.1.1.1.1.2.2.1 b
  have hindices : treeReleaseIndices v.secretKey b = treeReleaseIndices r.view.secretKey b := by
    simp only [treeReleaseIndices, hTop]
  let s : GlobalMonitoredCausalState := ⟨right.causal, trace.chainActions⟩
  let n := treeStepNext table v.secretKey b s
  let T := globalIndicesRevealTrace table ((treeReleaseIndices r.view.secretKey b).filter
    fun index => (right.causal.revealed index).isNone)
  let reply : Option AnswerA := match r.view.secretKey.topSigned b with
    | none => none
    | some signed => some (.tree (rightTreeData r n.causal.revealed b signed.2))
  have hn : n = ⟨globalIndicesRevealResult table ((treeReleaseIndices r.view.secretKey b).filter
      fun index => (right.causal.revealed index).isNone) right.causal,
      trace.chainActions ++ T⟩ := by
    simp only [n, treeStepNext, hindices, s, T]
  have hright : (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((rightImpl r (.inr (.tree b))).run right)).run =
      pure ((reply, { right with causal := n.causal, log := right.log ++ [⟨.tree b, reply⟩] }),
        liftGlobalChainTrace T) := by
    rw [rightImpl_request]
    unfold rightAnswer
    cases htop : r.view.secretKey.topSigned b with
    | none =>
        simp only [reply, htop, simulateQ_pure, WriterT.run_pure', map_pure]
        rw [hn]
        simp [T, globalIndicesRevealResult, globalIndicesRevealTrace, treeReleaseIndices, htop,
          liftGlobalChainTrace]
    | some signed =>
        simp only [reply, htop, simulateQ_bind, simulateQ_pure, WriterT.run_bind',
          simulate_eagerTrace_revealNew, pure_bind, WriterT.run_pure', map_pure, hn]
        simp [T]
  rw [countImpl_request, hright]
  refine relTriple_pure_right fun a ha => ?_
  rw [support_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨hrun, ⟨-, hnil, hb', hf'⟩ | ⟨e', m', -, -, hnew, -⟩⟩ := mem_support_ledgerRequest hx
  swap
  · simp [newBinding] at hnew
  obtain ⟨hcache, hmatch⟩ := SourceAt.tree_run hstart.1 b _ hrun
  obtain ⟨-, hstate, hinstall, -, hcovered, -⟩ :=
    (treeStep v ((r.view, table), r.edgeHigh) pk initial left.1.1 left.2 left.1.2.1 s b hstart _
      hrun).1
  have hinv := hledger.request hstart.2.2.1 (.tree b) x hx
  have hreplyEq : x.1.1.1 = reply := by
    simp only [TreeReplyMatches, hTop] at hmatch
    simp only [reply]
    cases htop : r.view.secretKey.topSigned b with
    | none => simpa [htop] using hmatch
    | some signed =>
        rw [htop] at hmatch
        obtain ⟨d, hd, hseed', hroot, hsig, hends⟩ := hmatch
        rw [hd, htree v table r n.causal.revealed b signed d hstart.2.1 hstart.2.2.1
          hstart.2.2.2.1 htop (fun index hindex => ?_) (by rw [hseed', hseed]) hroot hsig hends]
        refine hinstall index ⟨by rw [hd]; rfl, ?_⟩
        rw [← hindices] at hindex
        have htop' : v.secretKey.topSigned b = some signed := hTop.trans htop
        exact (mem_treeReleaseIndices _ b signed.1 signed.2 htop' index).1 hindex
  have hhazard : FirstLaneOracleSimulation.hazardCount (trace ++ liftGlobalChainTrace T) ≤
      used + stepCost (.inr (.tree b)) := by
    rw [FirstLaneOracleSimulation.hazardCount_append, hazardCount_liftGlobalChainTrace_reveal]
    simpa [stepCost] using hcount
  have hchain : (trace ++ liftGlobalChainTrace T).chainActions = n.trace := by
    rw [hn, FirstLaneOracleSimulation.ActionTrace.chainActions_append,
      liftGlobalChainTrace_chainActions]
  rcases hstate with hbad | hmon
  · refine Or.inr ⟨Or.inr ?_, hhazard⟩
    rw [hchain]
    exact GlobalMonitoredCausalState.bad_implies_runObserved table _ hbad
  have hkey : x.1.1.2.key = left.1.1.key := hinv.1.2.2.1.trans hstart.1.2.2.1.symm
  refine Or.inl ⟨hreplyEq, ⟨⟨⟨hinv.1, hstart.2.1, hstart.2.2.1, hstart.2.2.2.1, ?_, ?_⟩,
    hb'.trans hbound, hf'.trans hfound, ?_, by rw [hkey]; exact hparam,
    by rw [hkey]; exact hseed⟩, hinv, ?_⟩, hhazard⟩
  · rw [hchain]
    exact hmon
  · rw [hchain]
    exact hcovered
  · change left.1.2.1 ++ _ = right.log ++ _
    rw [show left.1.2.1 = right.log from hlog, hreplyEq]
  · show EncodingLinked v.secretKey (left.1.2.2 ++ x.1.2) x.2
      (trace ++ liftGlobalChainTrace T).encodingActions
    rw [hnil, List.append_nil, hcache, FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
      encodingActions_liftGlobalChainTrace, List.append_nil]
    exact hlinked

end LeanXmssStaged.CappedChain

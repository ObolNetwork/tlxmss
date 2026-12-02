module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Disclosure

/-!
# The steps of `sign` and `find`

The first lane answers with the seeded start, and the joint program with its own start.

The answer to `sign` has the same draws, the same reveals of chain values and no seed.

The answer to `find` reads stored results on both sides.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation
open LeanXmssStaged.CappedChain (JointIndex JointWorld jointTable liftSeed liftChain RightStart
  RightState rightSignerImpl rightBindingDraws rightAnswer mergedCausal revealNew rightSignIndices
  rightSignature jointSign jointAnswer)
open XmssSecurity.CappedChain (GlobalChainValueIndex GlobalCausalHashState)

/-- The coordinates of a signature do not depend on the seeds. -/
theorem rightSignIndices_withSeeds (r : RightStart) (seeds : SeedTable) :
    rightSignIndices (r.withSeeds seeds) = rightSignIndices r := rfl

/-- The signature from the reveals does not depend on the seeds. -/
theorem rightSignature_withSeeds (r : RightStart) (seeds : SeedTable) :
    rightSignature (r.withSeeds seeds) = rightSignature r := rfl

/-- The answer to `sign` couples.

Equal draws give a refusal, a failed search or the same codeword on both sides. -/
theorem jointSign_couples (r : RightStart) (seeds : SeedTable) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest) (e : LeafIndex)
    (m : Message) (left : RightState) (right : JointState)
    (haligned : CacheAligned (r.withSeeds seeds).key p w left right)
    (hopened : OpenedTrue seeds right) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain) (rightAnswer (r.withSeeds seeds) left (.sign e m))).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointSign r e m right)).run)
      -- The chain values are reveals of the first lane on both sides, so the replies are equal.
      (fun a b => a.1.1 = b.1.1 ∧ CacheAligned (r.withSeeds seeds).key p w a.1.2 b.1.2 ∧
        OpenedTrue seeds b.1.2 ∧ b.1.2.opened = right.opened ∧ hazardCount a.2 = 0 ∧
        a.1.2.log = left.log ∧ a.1.2.causal.probes = left.causal.probes ∧
        -- The joint trace is the moved trace of the first lane, with no seed action and no hazard.
        b.2 = a.2.map (ObservedAction.reindex Sum.inl)) := by
  -- The states are taken apart, so that no check compares `merged` with a free cache.
  obtain ⟨lb, lf, ll, lc⟩ := left
  obtain ⟨⟨rb, rf, rl, rc⟩, rd, ro⟩ := right
  obtain ⟨hbound, hfound, hlog, hcausal⟩ := haligned
  dsimp only at hbound hfound hlog hcausal hopened
  subst hbound hfound hcausal
  have hdraws : rightBindingDraws r ⟨lb, lf, rl, rc⟩ (.sign e m) =
      rightBindingDraws r ⟨lb, lf, ll, mergedCausal (r.withSeeds seeds).key p w rc rd⟩
        (.sign e m) := by
    simp only [rightBindingDraws]
  rw [CappedChain.rightAnswer.eq_4, rightSignerImpl_withSeeds,
    CappedChain.RightStart.withSeeds_view, rightSignIndices_withSeeds, rightSignature_withSeeds]
  unfold jointSign CappedChain.jointBinding
  dsimp only
  rw [bind_map_left, hdraws, simulateQ_bind, WriterT.run_bind', simulateQ_bind, WriterT.run_bind']
  refine relTriple_bind (CappedChain.relTriple_with_support
    (jointBindingDraws_couples r seeds p w chain (.sign e m)
      ⟨lb, lf, ll, mergedCausal (r.withSeeds seeds).key p w rc rd⟩ rc rd)) ?_
  rintro ⟨⟨dL, cL⟩, tL⟩ ⟨⟨dR, cR, derR⟩, tR⟩ ⟨⟨h1, h2, h3⟩, hsupp, -⟩
  obtain ⟨hattempts, hframe⟩ :=
    CappedChain.rightSigner_eagerTrace_run_support r chain _ _ _ hsupp
  have hzero : hazardCount tL = 0 := hattempts.hazardCount_eq_zero
  have hprobes : cL.probes = (mergedCausal (r.withSeeds seeds).key p w rc rd).probes := by
    simp only at hframe
    rw [hframe, setCache_probes]
  simp only at h1 h2 h3
  subst h1 h2 h3
  rw [mergedCausal_probes, mergedCausal_probes] at hprobes
  dsimp only
  split_ifs with hc
  · simp only [simulateQ_pure, WriterT.run_pure', map_pure]
    refine relTriple_pure_pure ⟨rfl, ⟨rfl, rfl, hlog, rfl⟩, hopened, rfl, ?_, rfl, ?_, ?_⟩
    · simpa using hzero
    · simp only [Prod.map_apply, id_eq]
      rw [mergedCausal_probes, mergedCausal_probes, hprobes]
    · simp only [Prod.map_apply, id_eq, List.empty_eq, List.append_nil]
  · rcases hf : dL.2 e with _ | f
    · simp only [simulateQ_pure, WriterT.run_pure', map_pure]
      refine relTriple_pure_pure ⟨rfl, ⟨rfl, rfl, hlog, rfl⟩, hopened, rfl, ?_, rfl, ?_, ?_⟩
      · simpa using hzero
      · simp only [Prod.map_apply, id_eq]
        rw [mergedCausal_probes, mergedCausal_probes, hprobes]
      · simp only [Prod.map_apply, id_eq, List.empty_eq, List.append_nil]
    · dsimp only
      rw [simulateQ_bind, WriterT.run_bind', simulate_eagerTrace_revealNew_mergedCausal,
        CappedChain.simulate_eagerTrace_revealNew, map_pure, pure_bind, simulateQ_bind,
        WriterT.run_bind', CappedChain.run_liftChain, CappedChain.simulate_eagerTrace_revealNew,
        map_pure, pure_bind]
      simp only [simulateQ_pure, WriterT.run_pure', map_pure]
      refine relTriple_pure_pure ⟨?_, ⟨rfl, rfl, hlog, rfl⟩, hopened, rfl, ?_, rfl, ?_, ?_⟩
      · simp only [Prod.map_apply, id_eq]
        rw [mergedCausal_revealed]
      · simp only [Prod.map_apply, id_eq, List.empty_eq, List.append_nil, hazardCount_append,
          hzero, CappedChain.hazardCount_liftGlobalChainTrace_reveal]
      · simp only [Prod.map_apply, id_eq]
        rw [mergedCausal_probes, mergedCausal_probes,
          (CappedChain.globalIndicesRevealResult_cache _ _ _).2.2, hprobes]
      · simp only [Prod.map_apply, id_eq, List.empty_eq, List.append_nil, List.map_append]

/-- The answer to `find` couples. Both sides read the stored results.

So the replies are equal, the states stay and no side acts. -/
theorem jointFind_couples (r : RightStart) (seeds : SeedTable) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest) (e : LeafIndex)
    (m : Message) (left : RightState) (right : JointState)
    (haligned : CacheAligned (r.withSeeds seeds).key p w left right)
    (hopened : OpenedTrue seeds right) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain) (rightAnswer (r.withSeeds seeds) left (.find e m))).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointAnswer r right (.find e m))).run)
      (fun a b => a.1.1 = b.1.1 ∧ CacheAligned (r.withSeeds seeds).key p w a.1.2 b.1.2 ∧
        OpenedTrue seeds b.1.2 ∧ a.1.2 = left ∧ b.1.2 = right ∧ a.2 = [] ∧ b.2 = []) := by
  have hreply : (if left.bound e = some m then (left.found e).map fun f => AnswerA.found f.1 f.2
      else none) = (if right.right.bound e = some m then
        (right.right.found e).map fun f => AnswerA.found f.1 f.2 else none) := by
    rw [haligned.1, haligned.2.1]
  rw [CappedChain.rightAnswer.eq_3]
  simp only [jointAnswer, simulateQ_pure, WriterT.run_pure']
  exact relTriple_pure_pure ⟨hreply, haligned, hopened, rfl, rfl, rfl, rfl⟩

end LeanXmssStaged

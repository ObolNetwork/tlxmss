module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Opening
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Run

/-!
# The disclosures of `opening` and `tree`

The first lane answers with the seeded start, and the joint program gets each seed by a reveal.

A refused request keeps `opened` and appends no seed reveal.

A granted request gives the true seed, records it at its index and appends its true reveal.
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
  RightState rightSignerImpl rightBindingDraws rightAnswer mergedCausal revealNew rightTreeData
  jointTree globalIndicesRevealResult)
open XmssSecurity.CappedChain (GlobalChainValueIndex GlobalCausalHashState)
open EthLib.Cryptography.Xmss.Unforgeability (ofTopIndex)

/-! ## The state of the first lane under reveals -/

theorem mergedCausal_revealed (k : IdealKey) (p : PublicParam) (w : Option Words)
    (causal : GlobalCausalHashState) (derived : BaseKey → Option HashOutput) :
    (mergedCausal k p w causal derived).revealed = causal.revealed := by
  unfold mergedCausal
  exact XmssSecurity.CappedChain.GlobalCausalHashState.setCache_revealed _ _

theorem setCache_probes (s : GlobalCausalHashState) (c : Cache) :
    (s.setCache c).probes = s.probes := rfl

theorem mergedCausal_probes (k : IdealKey) (p : PublicParam) (w : Option Words)
    (causal : GlobalCausalHashState) (derived : BaseKey → Option HashOutput) :
    (mergedCausal k p w causal derived).probes = causal.probes := by
  unfold mergedCausal
  exact setCache_probes _ _

/-- Reveals commute with `merged`, because they keep the cache. -/
theorem globalIndicesRevealResult_mergedCausal (k : IdealKey) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest)
    (ids : List GlobalChainValueIndex)
    (causal : GlobalCausalHashState) (derived : BaseKey → Option HashOutput) :
    globalIndicesRevealResult chain ids (mergedCausal k p w causal derived) =
      mergedCausal k p w (globalIndicesRevealResult chain ids causal) derived := by
  unfold mergedCausal
  rw [CappedChain.globalIndicesRevealResult_setCache,
    (CappedChain.globalIndicesRevealResult_cache chain ids causal).1]

/-- The reveals of the first lane keep `merged`.

They reveal the same coordinates, with the same trace. -/
theorem simulate_eagerTrace_revealNew_mergedCausal (k : IdealKey) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest)
    (ids : List GlobalChainValueIndex) (causal : GlobalCausalHashState)
    (derived : BaseKey → Option HashOutput) :
    (simulateQ (eagerTraceImpl chain) (revealNew ids (mergedCausal k p w causal derived))).run =
      (fun z => (mergedCausal k p w z.1 derived, z.2)) <$>
        (simulateQ (eagerTraceImpl chain) (revealNew ids causal)).run := by
  rw [CappedChain.simulate_eagerTrace_revealNew, CappedChain.simulate_eagerTrace_revealNew,
    map_pure, mergedCausal_revealed, globalIndicesRevealResult_mergedCausal]

/-! ## The disclosure of `opening` -/

/-- The answer to `opening` couples, with its outcome. The post has a refusal and a grant case.
-/
theorem jointOpening_couples_disclosure (r : RightStart) (seeds : SeedTable) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest) (e : LeafIndex)
    (m : Message) (left : RightState) (right : JointState)
    (haligned : CacheAligned (r.withSeeds seeds).key p w left right)
    (hopened : OpenedTrue seeds right) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain) (rightAnswer (r.withSeeds seeds) left (.opening e m))).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointOpening r e m right)).run)
      (fun a b => a.1.1 = b.1.1 ∧ CacheAligned (r.withSeeds seeds).key p w a.1.2 b.1.2 ∧
        OpenedTrue seeds b.1.2 ∧ hazardCount a.2 = 0 ∧ a.1.2.log = left.log ∧
        a.1.2.causal.probes = left.causal.probes ∧
        -- A refusal keeps `opened`, and the joint trace is the moved trace of the first lane.
        (((left.bound e).any (· != m) = true ∧ a.1.1 = none ∧ b.1.2.opened = right.opened ∧
            b.2 = a.2.map (ObservedAction.reindex Sum.inl)) ∨
          -- A grant gives the true seed, records it at its bottom index and adds its true reveal.
          --
          -- The grant appends exactly this one reveal.
          ((left.bound e).any (· != m) = false ∧
            a.1.1 = some (.opening e (ofDigestLanes (seeds (seedIndex .bottom e)))) ∧
            b.1.2.opened = Function.update right.opened (seedIndex .bottom e)
              (some (seeds (seedIndex .bottom e))) ∧
            b.2 = a.2.map (ObservedAction.reindex Sum.inl) ++
              [.chain (.reveal (Sum.inr (seedIndex .bottom e))
                (seeds (seedIndex .bottom e)))]))) := by
  obtain ⟨hbound, hfound, hlog, hcausal⟩ := haligned
  have hdraws : rightBindingDraws r right.right (.opening e m) =
      rightBindingDraws r left (.opening e m) := by
    simp only [rightBindingDraws, hbound, hfound]
  rw [CappedChain.rightAnswer.eq_2, rightSignerImpl_withSeeds, hcausal]
  unfold jointOpening
  rw [hdraws, simulateQ_bind, WriterT.run_bind', simulateQ_bind, WriterT.run_bind']
  refine relTriple_bind (CappedChain.relTriple_with_support
    (jointBindingDraws_couples r seeds p w chain (.opening e m) left right.right.causal
      right.derived)) ?_
  rintro ⟨⟨dL, cL⟩, tL⟩ ⟨⟨dR, cR, derR⟩, tR⟩ ⟨⟨h1, h2, h3⟩, hsupp, -⟩
  obtain ⟨hattempts, hframe⟩ :=
    CappedChain.rightSigner_eagerTrace_run_support r chain _ _ _ hsupp
  have hzero : hazardCount tL = 0 := hattempts.hazardCount_eq_zero
  have hprobes : cL.probes =
      (mergedCausal (r.withSeeds seeds).key p w right.right.causal right.derived).probes := by
    simp only at hframe
    rw [hframe, setCache_probes]
  simp only at h1 h2 h3
  subst h1 h2 h3
  dsimp only
  by_cases hc : (left.bound e).any (· != m) = true
  · have hc' : (right.right.bound e).any (· != m) = true := hbound ▸ hc
    simp only [hc, hc', ↓reduceIte, simulateQ_pure, WriterT.run_pure', map_pure]
    exact relTriple_pure_pure ⟨rfl, ⟨rfl, rfl, hlog, rfl⟩, hopened, by simpa using hzero, rfl,
      hprobes, Or.inl ⟨by simp, rfl, rfl, by simp⟩⟩
  · have hc' : ¬ (right.right.bound e).any (· != m) = true := hbound ▸ hc
    have hf : (left.bound e).any (· != m) = false := by simpa using hc
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    rw [simulateQ_bind, WriterT.run_bind', jointReveal_run]
    simp only [simulateQ_pure, WriterT.run_pure', map_pure]
    refine relTriple_pure_pure ⟨rfl, ⟨rfl, rfl, hlog, rfl⟩, fun i v hv => ?_,
      by simpa using hzero, rfl, hprobes, Or.inr ⟨by simp, rfl, rfl, by simp⟩⟩
    simp only [Prod.map, id] at hv
    by_cases hi : i = seedIndex .bottom e
    · subst hi
      simp only [Function.update_self, Option.some.injEq] at hv
      exact hv.symm
    · rw [Function.update_of_ne hi] at hv
      exact hopened i v hv

/-! ## The disclosure of `tree` -/

/-- The answer to `tree` couples. The chain values are reveals of the first lane.

The top seed is a reveal of the joint world. -/
theorem jointTree_couples (r : RightStart) (seeds : SeedTable) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest)
    (b : Fin (2 ^ LAYER_HEIGHT)) (left : RightState) (right : JointState)
    (haligned : CacheAligned (r.withSeeds seeds).key p w left right)
    (hopened : OpenedTrue seeds right) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain) (rightAnswer (r.withSeeds seeds) left (.tree b))).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointTree r b right)).run)
      (fun a c => a.1.1 = c.1.1 ∧ CacheAligned (r.withSeeds seeds).key p w a.1.2 c.1.2 ∧
        OpenedTrue seeds c.1.2 ∧ hazardCount a.2 = 0 ∧ hazardCount c.2 = 0 ∧
        a.1.2.log = left.log ∧ a.1.2.causal.probes = left.causal.probes ∧
        -- With no top signature, both sides refuse and keep their states.
        ((r.view.secretKey.topSigned b = none ∧ a.1.1 = none ∧ a.1.2 = left ∧ c.1.2 = right ∧
            a.2 = [] ∧ c.2 = []) ∨
          -- Else the joint program records the true top seed and appends exactly its true reveal.
          --
          -- This holds each time.
          ((r.view.secretKey.topSigned b).isSome ∧
            (∃ data : TreeData, a.1.1 = some (.tree data) ∧
              data.topSeed = ofDigestLanes (seeds (seedIndex .top (ofTopIndex b)))) ∧
            c.1.2.opened = Function.update right.opened (seedIndex .top (ofTopIndex b))
              (some (seeds (seedIndex .top (ofTopIndex b)))) ∧
            c.2 = a.2.map (ObservedAction.reindex Sum.inl) ++
              [.chain (.reveal (Sum.inr (seedIndex .top (ofTopIndex b)))
                (seeds (seedIndex .top (ofTopIndex b))))]))) := by
  obtain ⟨lb, lf, ll, lc⟩ := left
  obtain ⟨⟨rb, rf, rl, rc⟩, rd, ro⟩ := right
  obtain ⟨hbound, hfound, hlog, hcausal⟩ := haligned
  dsimp only at hbound hfound hlog hcausal hopened
  rw [CappedChain.rightAnswer.eq_1, CappedChain.RightStart.withSeeds_view]
  unfold jointTree
  rcases hsig : r.view.secretKey.topSigned b with _ | signed
  · simp only [simulateQ_pure, WriterT.run_pure']
    exact relTriple_pure_pure ⟨rfl, ⟨hbound, hfound, hlog, hcausal⟩, hopened, rfl, rfl, rfl, rfl,
      Or.inl (by simp)⟩
  · dsimp only
    rw [simulateQ_bind, WriterT.run_bind', hcausal, simulate_eagerTrace_revealNew_mergedCausal,
      CappedChain.simulate_eagerTrace_revealNew, map_pure, pure_bind, simulateQ_bind,
      WriterT.run_bind', CappedChain.run_liftChain, CappedChain.simulate_eagerTrace_revealNew,
      map_pure, pure_bind]
    dsimp only
    rw [simulateQ_bind, WriterT.run_bind', jointReveal_run]
    simp only [simulateQ_pure, WriterT.run_pure', map_pure]
    refine relTriple_pure_pure ⟨?_, ⟨hbound, hfound, hlog, rfl⟩, fun i v hv => ?_, ?_, ?_, rfl,
      ?_, Or.inr ⟨rfl, ⟨_, rfl, rfl⟩, rfl, ?_⟩⟩
    · rw [mergedCausal_revealed]
      rfl
    · simp only [Prod.map_apply, id_eq] at hv
      by_cases hi : i = seedIndex .top (ofTopIndex b)
      · subst hi
        rw [Function.update_self, Option.some.injEq] at hv
        exact hv.symm
      · rw [Function.update_of_ne hi] at hv
        exact hopened i v hv
    · simp only [Prod.map_apply, id_eq, List.empty_eq, List.append_nil]
      exact CappedChain.hazardCount_liftGlobalChainTrace_reveal _ _
    · simp only [Prod.map_apply, id_eq, List.empty_eq, List.append_nil, hazardCount_append,
        hazardCount_map_reindex, CappedChain.hazardCount_liftGlobalChainTrace_reveal]
      rfl
    · simp only [Prod.map_apply, id_eq]
      rw [mergedCausal_probes, mergedCausal_probes,
        (CappedChain.globalIndicesRevealResult_cache _ _ _).2.2]
    · simp only [Prod.map_apply, id_eq, List.empty_eq, List.append_nil]

end LeanXmssStaged

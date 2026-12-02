module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Opening

/-!
# The own hash call of the first lane at an input that names no seed

The call reads and writes the cache only at its input, where `merged` is the public cache.

So it couples with the joint program with the same actions on both sides.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec
open XmssSecurity (ChainIndex ChainKey EncodingSampleKind HashInput HashSpec SecretKey)
open EthLib.Cryptography.HashSig (HashOutput)
open XmssSecurity.CappedChain

/-! ## A change of the cache away from the input -/

section Frame

variable (F : QueryCache HashSpec → QueryCache HashSpec) (x : HashInput)

theorem randomOracle_run_frame (hread : ∀ c, F c x = c x)
    (hwrite : ∀ c o, F (c.cacheQuery x o) = (F c).cacheQuery x o) (c : QueryCache HashSpec) :
    (HashSpec.randomOracle x).run (F c) =
      (fun z => (z.1, F z.2)) <$> (HashSpec.randomOracle x).run c := by
  rcases hc : c x with _ | o
  · rw [QueryImpl.withCaching_run_none _ ((hread c).trans hc),
      QueryImpl.withCaching_run_none _ hc]
    simp only [Functor.map_map, hwrite]
  · rw [QueryImpl.withCaching_run_some _ ((hread c).trans hc),
      QueryImpl.withCaching_run_some _ hc]
    simp

theorem recordProbe_setCache (s : GlobalCausalHashState) (c : QueryCache HashSpec)
    (q : Option (GlobalChainValueIndex × XmssSecurity.Digest)) :
    (s.setCache c).recordProbe q = (s.recordProbe q).setCache c := by
  cases s
  cases q <;> rfl

theorem globalCausalRecordedState_setCache (secretKey : SecretKey)
    (s : GlobalCausalHashState) (c : QueryCache HashSpec) :
    globalCausalRecordedState secretKey x (s.setCache c) =
      (globalCausalRecordedState secretKey x s).setCache c := by
  unfold globalCausalRecordedState
  exact recordProbe_setCache s c _

theorem setCache_keygenCache (s : GlobalCausalHashState) (c : QueryCache HashSpec) :
    (s.setCache c).keygenCache = s.keygenCache := rfl

theorem globalHiddenLeafProbe?_setCache (s : GlobalCausalHashState) (c : QueryCache HashSpec)
    (leafIndex : ChainKey) (endpoints : ChainIndex → XmssSecurity.Digest) :
    globalHiddenLeafProbe? (s.setCache c) leafIndex endpoints =
      globalHiddenLeafProbe? s leafIndex endpoints := by
  simp only [globalHiddenLeafProbe?, GlobalCausalHashState.setCache_revealed]
  congr

theorem globalLeafRevealsMatch_setCache (s : GlobalCausalHashState) (c : QueryCache HashSpec)
    (leafIndex : ChainKey) (endpoints : ChainIndex → XmssSecurity.Digest) :
    GlobalLeafRevealsMatch (s.setCache c) leafIndex endpoints =
      GlobalLeafRevealsMatch s leafIndex endpoints := rfl

theorem globalFilteredCausalLeafHashPlan_setCache (secretKey : SecretKey)
    (s : GlobalCausalHashState) (c : QueryCache HashSpec) :
    globalFilteredCausalLeafHashPlan secretKey x (s.setCache c) =
      globalFilteredCausalLeafHashPlan secretKey x s := by
  unfold globalFilteredCausalLeafHashPlan
  split
  · rfl
  · rename_i data _
    rw [globalHiddenLeafProbe?_setCache]
    split
    · rfl
    · by_cases hmatch : GlobalLeafRevealsMatch s data.leafIndex data.endpoints
      · simp only [globalLeafRevealsMatch_setCache, hmatch, ite_true, setCache_keygenCache]
        rcases s.keygenCache.toFn (XmssSecurity.keygenKeyLeafTargetInput secretKey s.keygenCache x)
          with _ | output <;> rfl
      · simp only [globalLeafRevealsMatch_setCache, hmatch, ite_false]

theorem globalFilteredCausalUncachedAttackerHashPlan_setCache (secretKey : SecretKey)
    (s : GlobalCausalHashState) (c : QueryCache HashSpec)
    (q : Option (GlobalChainValueIndex × XmssSecurity.Digest)) :
    globalFilteredCausalUncachedAttackerHashPlan secretKey x (s.setCache c) q =
      globalFilteredCausalUncachedAttackerHashPlan secretKey x s q := by
  rcases q with _ | ⟨index, target⟩
  · exact globalFilteredCausalLeafHashPlan_setCache x secretKey s c
  · cases s
    rfl

theorem globalFilteredCausalAttackerHashPlan_setCache (secretKey : SecretKey)
    (s : GlobalCausalHashState) (c : QueryCache HashSpec) (hc : c x = s.cache x) :
    globalFilteredCausalAttackerHashPlan secretKey x (s.setCache c) =
      globalFilteredCausalAttackerHashPlan secretKey x s := by
  rw [globalFilteredCausalAttackerHashPlan, globalFilteredCausalAttackerHashPlan,
    globalFilteredCausalUncachedAttackerHashPlan_setCache, setCache_cache, hc]

theorem globalCausalRecordedState_frame (secretKey : SecretKey)
    (s : GlobalCausalHashState) :
    globalCausalRecordedState secretKey x (s.setCache (F s.cache)) =
      (globalCausalRecordedState secretKey x s).setCache
        (F (globalCausalRecordedState secretKey x s).cache) := by
  rw [globalCausalRecordedState_setCache, globalCausalRecordedState_cache]

theorem globalCausalHashQuery_run_frame (hread : ∀ c, F c x = c x)
    (hwrite : ∀ c o, F (c.cacheQuery x o) = (F c).cacheQuery x o) (t : GlobalCausalHashState) :
    (globalCausalHashQuery x).run (t.setCache (F t.cache)) =
      (fun z => (z.1, z.2.setCache (F z.2.cache))) <$> (globalCausalHashQuery x).run t := by
  rw [globalCausalHashQuery_run, globalCausalHashQuery_run, setCache_cache,
    randomOracle_run_frame F x hread hwrite, XmssSecurity.RevealProbeOracleSimulation.liftProbComp,
    XmssSecurity.RevealProbeOracleSimulation.liftProbComp, simulateQ_map, Functor.map_map,
    Functor.map_map]
  simp only [setCache_cache, setCache_setCache]

theorem globalFilteredCausalRedirectResultState_frame
    (hwrite : ∀ c o, F (c.cacheQuery x o) = (F c).cacheQuery x o)
    (secretKey : SecretKey) (s : GlobalCausalHashState) (o : HashOutput) :
    globalFilteredCausalRedirectResultState secretKey x (s.setCache (F s.cache)) o =
      (globalFilteredCausalRedirectResultState secretKey x s o).setCache
        (F (globalFilteredCausalRedirectResultState secretKey x s o).cache) := by
  unfold globalFilteredCausalRedirectResultState globalCausalRecordedState
  generalize globalChainInputProbe? secretKey.parameter x = q
  cases s
  cases q <;> simp only [GlobalCausalHashState.recordProbe, GlobalCausalHashState.setCache, hwrite]

theorem globalFilteredCausalRevealResultState_frame
    (hwrite : ∀ c o, F (c.cacheQuery x o) = (F c).cacheQuery x o)
    (secretKey : SecretKey) (s : GlobalCausalHashState)
    (index : GlobalChainValueIndex) (value : XmssSecurity.Digest) (o : HashOutput) :
    globalFilteredCausalRevealResultState secretKey x (s.setCache (F s.cache)) index value o =
      (globalFilteredCausalRevealResultState secretKey x s index value o).setCache
        (F (globalFilteredCausalRevealResultState secretKey x s index value o).cache) := by
  unfold globalFilteredCausalRevealResultState globalCausalRecordedState
  generalize globalChainInputProbe? secretKey.parameter x = q
  cases s
  cases q <;> simp only [GlobalCausalHashState.recordProbe, GlobalCausalHashState.setCache, hwrite]

theorem globalCausalRevealHashQueryFromHigh_frame
    (hwrite : ∀ c o, F (c.cacheQuery x o) = (F c).cacheQuery x o)
    (high : GlobalChainValueIndex → XmssSecurity.Digest) (secretKey : SecretKey)
    (s : GlobalCausalHashState) (index : GlobalChainValueIndex) :
    globalCausalRevealHashQueryFromHigh high secretKey x (s.setCache (F s.cache)) index =
      (fun z => (z.1, z.2.setCache (F z.2.cache))) <$>
        globalCausalRevealHashQueryFromHigh high secretKey x s index := by
  unfold globalCausalRevealHashQueryFromHigh
  simp only [map_bind, map_pure, globalFilteredCausalRevealResultState_frame F x hwrite]

theorem globalFirstLaneFreshEncodingQuery_frame
    (hwrite : ∀ c o, F (c.cacheQuery x o) = (F c).cacheQuery x o) (kind : EncodingSampleKind)
    (leafIndex : XmssSecurity.LeafIndex) (t : GlobalCausalHashState) :
    globalFirstLaneFreshEncodingQuery kind leafIndex x (t.setCache (F t.cache)) =
      (fun z => (z.1, z.2.setCache (F z.2.cache))) <$>
        globalFirstLaneFreshEncodingQuery kind leafIndex x t := by
  unfold globalFirstLaneFreshEncodingQuery
  cases kind <;> simp only [map_bind, map_pure, setCache_cache, setCache_setCache, hwrite]

/-- The own hash call of the first lane commutes with a change of the cache away from its input.

The change keeps the cell at the input and commutes with a write there. -/
theorem globalFirstLaneOracleExecution_frame (hread : ∀ c, F c x = c x)
    (hwrite : ∀ c o, F (c.cacheQuery x o) = (F c).cacheQuery x o)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → XmssSecurity.Digest)
    (s : GlobalCausalHashState) :
    globalFirstLaneOracleExecution keyView edgeHigh (.inr x) (s.setCache (F s.cache)) =
      (fun z => (z.1, z.2.setCache (F z.2.cache))) <$>
        globalFirstLaneOracleExecution keyView edgeHigh (.inr x) s := by
  rw [globalFirstLaneOracleExecution, globalFirstLaneOracleExecution]
  rcases hleaf : XmssSecurity.encodingInputLeafIndex? keyView.secretKey.parameter x with _ | l
  · rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_none _ _ _ _ hleaf,
      globalFirstLaneAttackerHashQueryFromHighRun_eq_none _ _ _ _ hleaf,
      globalCausalAttackerHashQueryFromHigh_run, globalCausalAttackerHashQueryFromHigh_run,
      globalFilteredCausalAttackerHashPlan_setCache x _ s _ (hread s.cache),
      globalCausalRecordedState_frame]
    rcases globalFilteredCausalAttackerHashPlan keyView.secretKey x s with
      o | index | ⟨index, target⟩ | o | _
    · simp only [globalFirstLaneLiftRevealProbe, simulateQ_pure, map_pure]
    · simp only [globalFirstLaneLiftRevealProbe, simulateQ_map,
        globalCausalRevealHashQueryFromHigh_frame F x hwrite]
      rfl
    · simp only [globalFirstLaneLiftRevealProbe, simulateQ_map, simulateQ_bind, map_bind,
        globalCausalHashQuery_run_frame F x hread hwrite]
      rfl
    · simp only [globalFirstLaneLiftRevealProbe, simulateQ_pure, map_pure,
        globalFilteredCausalRedirectResultState_frame F x hwrite]
    · simp only [globalFirstLaneLiftRevealProbe, simulateQ_map,
        globalCausalHashQuery_run_frame F x hread hwrite]
      rfl
  · rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_some _ _ _ _ _ hleaf,
      globalFirstLaneAttackerHashQueryFromHighRun_eq_some _ _ _ _ _ hleaf]
    rcases hc : s.cache x with _ | o
    · rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh _ _ _ _ ((hread s.cache).trans hc),
        globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh _ _ _ _ hc,
        globalCausalRecordedState_frame, globalFirstLaneFreshEncodingQuery_frame F x hwrite]
      rfl
    · rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached _ _ _ _ o
          ((hread s.cache).trans hc),
        globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached _ _ _ _ o hc,
        globalCausalRecordedState_frame, map_pure]

end Frame

end LeanXmssStaged.CappedChain

namespace LeanXmssStaged

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation
open LeanXmssStaged.CappedChain (JointIndex JointWorld jointTable liftSeed liftChain RightStart
  RightState rightImpl mergedCausal)
open XmssSecurity.CappedChain (GlobalChainValueIndex GlobalCausalHashState GlobalFirstLaneWorld
  globalFirstLaneOracleExecution)

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-- The own hash call of the first lane at an input that names no seed keeps `merged`. -/
theorem globalFirstLaneOracleExecution_mergedCausal (r : RightStart) (k : IdealKey)
    (p : PublicParam) (w : Option Words) {x : HashInput} (hc : commitmentParts x = none)
    (hb : baseParts x = none) (causal : GlobalCausalHashState)
    (derived : BaseKey → Option HashOutput) :
    globalFirstLaneOracleExecution r.view r.edgeHigh (.inr x) (mergedCausal k p w causal derived) =
      (fun z => (z.1, mergedCausal k p w z.2 derived)) <$>
        globalFirstLaneOracleExecution r.view r.edgeHigh (.inr x) causal :=
  CappedChain.globalFirstLaneOracleExecution_frame (fun c => merged k p w ⟨c, derived⟩) x
    (fun c => merged_plain k p w ⟨c, derived⟩ hc hb)
    (fun c o => merged_cacheQuery_plain k p w c derived hc hb o) r.view r.edgeHigh causal

/-- An own hash call at an input that names no seed couples.

The first lane answers with the seeded start, and the joint program with its own start. -/
theorem jointOwnHash_plain_couples (r : RightStart) (seeds : SeedTable) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest) {x : HashInput}
    (hc : commitmentParts x = none) (hb : baseParts x = none) (left : RightState)
    (right : JointState) (haligned : CacheAligned (r.withSeeds seeds).key p w left right)
    (hopened : OpenedTrue seeds right) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain)
        ((rightImpl (r.withSeeds seeds) (.inl (.inr x))).run left)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointOwnHash r x right)).run)
      -- The replies are equal, and the caches stay aligned.
      (fun a c => a.1.1 = c.1.1 ∧ CacheAligned (r.withSeeds seeds).key p w a.1.2 c.1.2 ∧
        -- The joint state keeps its seeds and its log.
        OpenedTrue seeds c.1.2 ∧ c.1.2.opened = right.opened ∧ c.1.2.right.log = right.right.log ∧
        -- The joint trace is the first lane trace, with the same hazards.
        c.2 = a.2.map (ObservedAction.reindex Sum.inl) ∧ hazardCount c.2 = hazardCount a.2) := by
  obtain ⟨bL, fL, lL, cL⟩ := left
  obtain ⟨⟨bR, fR, lR, cR⟩, derived, opened⟩ := right
  obtain ⟨hbound, hfound, hlog, hcausal⟩ := haligned
  dsimp only at hbound hfound hlog hcausal
  subst hbound hfound hlog hcausal
  rw [CappedChain.rightImpl.eq_1, StateT.run,
    globalFirstLaneOracleExecution_mergedCausal (r.withSeeds seeds) _ p w hc hb,
    jointOwnHash_plain r _ hc hb]
  unfold jointPlain CacheAligned
  rw [eagerTrace_run_map, eagerTrace_run_map, eagerTrace_run_map, CappedChain.run_liftChain,
    Functor.map_map, Functor.map_map]
  refine relTriple_map_same _ _ _ _ fun ⟨⟨o, t⟩, trace⟩ => ?_
  -- A plain `rfl` makes the kernel compare two states whose caches differ, and unfold `merged`.
  --
  -- Each equation goes through a free variable instead.
  exact ⟨(rfl : _ = o).trans rfl, ⟨(rfl : _ = bL).trans rfl, (rfl : _ = fL).trans rfl,
      (rfl : _ = lL).trans rfl,
      (rfl : _ = mergedCausal (r.withSeeds seeds).key p w t derived).trans rfl⟩,
    hopened, rfl, (rfl : _ = lL).trans rfl, rfl, hazardCount_map_reindex _ _⟩

end LeanXmssStaged

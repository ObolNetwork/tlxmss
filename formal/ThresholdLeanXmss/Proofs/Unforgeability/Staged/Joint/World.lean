module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationRight
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationTrace
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCouplingSim

/-!
# The joint world of the chain values and the seeds

The joint world is `World (GlobalChainValueIndex ⊕ SI)`.

Its hidden table has the chain values on the left and the seeds on the right.

The world of the first lane and the seed world embed in it by a change of the index.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged

open XmssSecurity XmssSecurity.FirstLaneOracleSimulation

variable {I J : Type}

/-! ## The change of the index -/

/-- A query of the world `I` in the world `J`, with each hidden index moved by `f`. -/
def reindexImpl (f : I → J) : QueryImpl (World I) (OracleComp (World J))
  | .uniform n => uniformQuery n
  | .encodingQuery leafIndex => encodingQuery leafIndex
  | .encodingSignAttempt leafIndex => encodingSignAttemptQuery leafIndex
  | .probe index target => probeQuery (f index) target
  | .reveal index => revealQuery (f index)

/-- A program of the world `I` in the world `J`. -/
def reindex (f : I → J) {α : Type} (computation : OracleComp (World I) α) :
    OracleComp (World J) α :=
  simulateQ (reindexImpl f) computation

/-- An observed action with its hidden index moved by `f`. -/
def ObservedAction.reindex (f : I → J) : ObservedAction I → ObservedAction J
  | .encoding action => .encoding action
  | .chain (.probe index target) => .chain (.probe (f index) target)
  | .chain (.reveal index value) => .chain (.reveal (f index) value)

/-- Reindexing along a map `f` of the indices runs the original program on `table ∘ f` and maps
each observed action along `f`. -/
theorem run_reindex {α : Type} (f : I → J) (table : J → Digest)
    (computation : OracleComp (World I) α) :
    (simulateQ (eagerTraceImpl table) (reindex f computation)).run =
      (fun r => (r.1, r.2.map (ObservedAction.reindex f))) <$>
        (simulateQ (eagerTraceImpl (table ∘ f)) computation).run := by
  induction computation using OracleComp.inductionOn with
  | pure x => simp [reindex]
  | query_bind t k ih =>
      unfold reindex at ih ⊢
      simp only [eagerTraceImpl] at ih
      rw [simulateQ_query_bind, simulateQ_bind, WriterT.run_bind', simulateQ_query_bind,
        WriterT.run_bind']
      cases t <;>
        simp [reindexImpl, uniformQuery, encodingQuery, encodingSignAttemptQuery, probeQuery,
          revealQuery, eagerTraceImpl, eagerImpl, traceFragment, WriterT.run_tell, ih,
          ObservedAction.reindex, Prod.map, Function.comp_def]

/-- A moved trace has the hazards of the trace. -/
theorem hazardCount_map_reindex (f : I → J) (trace : ActionTrace I) :
    hazardCount (trace.map (ObservedAction.reindex f)) = hazardCount trace := by
  induction trace with
  | nil => rfl
  | cons action rest ih =>
      rcases action with (_ | _) | (_ | _) <;>
        simp [ObservedAction.reindex, hazardCount, ih]

/-- A moved program has the hazard bound of the program. -/
theorem isQueryBoundP_reindex (f : I → J) {α : Type} (computation : OracleComp (World I) α)
    (fuel : ℕ) (hbound : IsQueryBoundP computation IsHazardQuery fuel) :
    IsQueryBoundP (reindex f computation) IsHazardQuery fuel := by
  unfold reindex
  refine OracleComp.IsQueryBoundP.simulateQ_of_step hbound (fun t ht => ?_) fun t ht => ?_
  · cases t <;> simp_all [reindexImpl, IsHazardQuery, encodingQuery, probeQuery,
      OracleComp.isQueryBoundP_query_iff]
  · cases t <;> simp_all [reindexImpl, IsHazardQuery, uniformQuery, encodingSignAttemptQuery,
      revealQuery, OracleComp.isQueryBoundP_query_iff]

end LeanXmssStaged

namespace LeanXmssStaged.CappedChain

open XmssSecurity XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The joint world and its table -/

/-- The hidden index of the joint world: a chain value or a seed. -/
abbrev JointIndex := GlobalChainValueIndex ⊕ SI

/-- The joint world. One fuel counts the probes of the chain values and of the seeds. -/
abbrev JointWorld := FirstLaneOracleSimulation.World JointIndex

/-- A program of the first lane in the joint world. -/
abbrev liftChain {α : Type} (computation : OracleComp GlobalFirstLaneWorld α) :
    OracleComp JointWorld α :=
  reindex Sum.inl computation

/-- A program of the seed world in the joint world. -/
abbrev liftSeed {α : Type} (computation : OracleComp (FirstLaneOracleSimulation.World SI) α) :
    OracleComp JointWorld α :=
  reindex Sum.inr computation

/-- The joint table of a chain table and a seed table. -/
def jointTable (chain : GlobalChainValueIndex → Digest) (seeds : SeedTable) : JointIndex → Digest :=
  Sum.elim chain seeds

open FirstLaneOracleSimulation (eagerTraceImpl) in
/-- A program of the first lane in the joint world runs on the chain half of the joint table. -/
theorem run_liftChain {α : Type} (chain : GlobalChainValueIndex → Digest) (seeds : SeedTable)
    (computation : OracleComp GlobalFirstLaneWorld α) :
    (simulateQ (eagerTraceImpl (jointTable chain seeds)) (liftChain computation)).run =
      (fun r => (r.1, r.2.map (ObservedAction.reindex Sum.inl))) <$>
        (simulateQ (eagerTraceImpl chain) computation).run :=
  run_reindex Sum.inl (jointTable chain seeds) computation

/-- The uniform joint table is a uniform chain table and a uniform seed table. -/
def JointTableSplits : Prop :=
  RelTriple (RevealProbeOracleSimulation.eagerTableSample (Index := JointIndex))
    (do let chain ← independentGlobalChainValueTable
        let seeds ← $ᵗ SeedTable
        pure (jointTable chain seeds))
    (EqRel (JointIndex → Digest))

/-- The uniform joint table splits. -/
theorem jointTableSplits : JointTableSplits := by
  unfold JointTableSplits
  let : MeasurableSpace (JointIndex → Digest) := ⊤
  let : MeasurableSpace (GlobalChainValueIndex → Digest) := ⊤
  let : MeasurableSpace SeedTable := ⊤
  refine relTriple_eqRel_of_evalDistEq (EvalDistEq.of_evalDist_eq ?_)
  have hrhs : (do
      let chain ← independentGlobalChainValueTable
      let seeds ← $ᵗ SeedTable
      pure (jointTable chain seeds)) =
        jointTable <$> independentGlobalChainValueTable <*> ($ᵗ SeedTable) := by
    simp [seq_eq_bind_map, map_eq_bind_pure_comp, bind_assoc]
  have hbij : Function.Bijective (Function.uncurry jointTable) := by
    refine ⟨fun a b h => ?_, fun table => ⟨(table ∘ Sum.inl, table ∘ Sum.inr), ?_⟩⟩
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · exact congrFun h (Sum.inl i)
      · exact congrFun h (Sum.inr i)
    · funext i
      cases i <;> rfl
  rw [hrhs]
  unfold independentGlobalChainValueTable RevealProbeOracleSimulation.eagerTableSample
  refine (@SampleableType.evalDist_uniformSample _
    RevealProbeOracleSimulation.sampleableTable _ _).trans (Eq.symm
    (evalDist_seq_map_eq_uniformOn _ _ jointTable ?_ ?_ Measurable.of_discrete hbij))
  · exact @SampleableType.evalDist_uniformSample _ globalPresamplingSampleableTable _ _
  · exact SampleableType.evalDist_uniformSample

/-! ## The joint start law -/

/-- The public start with the seeds of a table. -/
def RightStart.withSeeds (r : RightStart) (seeds : SeedTable) : RightStart := { r with seeds }

/-- The law of the joint public start, the public start of the first lane with no draw of seeds.

It is `rightStartLaw` with a zero seed field, which no program of the joint world reads. -/
noncomputable def jointStartLaw : ProbComp RightStart := do
  let parameter ← Concrete.samplePublicParameter
  let material ← programmedGlobalChainTrajectoryMaterial parameter
  let edgeHigh ← independentGlobalChainHigh
  let topWords ← $ᵗ (TopIndex → HashOutput)
  let run ← (simulateQ randomOracle (Concrete.honestKeygenFrom parameter material.1
    fun b => toRandomness (Xmss.halfOf 0 (HashSig.ofOutputLanes (topWords b))))).run material.2.2
  let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
  pure ⟨({ start := material.1, table := globalChainTrajectoryMaterialTable material, run := run } :
    CoupledGlobalChainKeygenView).toProgrammedView parameter, edgeHigh, fun _ => 0, topWords,
    commitmentWords⟩

/-- The public start of the first lane is the joint public start and independent seeds. -/
theorem rightStartLaw_eq_jointStartLaw :
    RelTriple rightStartLaw
      (do let r ← jointStartLaw
          let seeds ← $ᵗ SeedTable
          pure (r.withSeeds seeds))
      (EqRel RightStart) := by
  unfold rightStartLaw jointStartLaw
  simp only [bind_assoc, pure_bind]
  refine relTriple_bind (relTriple_refl _) fun _ _ h => ?_
  cases h
  refine relTriple_bind (relTriple_refl _) fun _ _ h => ?_
  cases h
  refine relTriple_bind (relTriple_refl _) fun _ _ h => ?_
  cases h
  refine relTriple_bind (relTriple_refl _) fun _ _ h => ?_
  cases h
  refine relTriple_bind (relTriple_refl _) fun _ _ h => ?_
  cases h
  exact relTriple_bind_bind_swap_eqRel

/-- The joint start projects to the start of the first lane. -/
theorem jointStart_projects_firstLane (hsplit : JointTableSplits) :
    RelTriple
      (do let r ← rightStartLaw
          let table ← independentGlobalChainValueTable
          pure (r, table))
      (do let r ← jointStartLaw
          let table ← RevealProbeOracleSimulation.eagerTableSample (Index := JointIndex)
          pure (r, table))
      -- The public start takes the right half of the joint table as seeds.
      --
      -- The left half is the chain table.
      --
      -- The pair has the law of the right side of `JointStart`.
      (fun x y => x.1 = y.1.withSeeds (y.2 ∘ Sum.inr) ∧ x.2 = y.2 ∘ Sum.inl) := by
  have hleft : RelTriple
      (do let r ← rightStartLaw
          let table ← independentGlobalChainValueTable
          pure (r, table))
      (do let r ← jointStartLaw
          let seeds ← $ᵗ SeedTable
          let table ← independentGlobalChainValueTable
          pure (r.withSeeds seeds, table))
      (EqRel (RightStart × (GlobalChainValueIndex → Digest))) := by
    have h := relTriple_bind (fa := fun r => do
        let table ← independentGlobalChainValueTable
        pure (r, table))
      (fb := fun r => do
        let table ← independentGlobalChainValueTable
        pure (r, table)) (S := EqRel (RightStart × (GlobalChainValueIndex → Digest)))
      rightStartLaw_eq_jointStartLaw fun a b h => by
        cases h
        exact relTriple_refl _
    simpa only [bind_assoc, pure_bind] using h
  refine relTriple_trans_eqRel_left hleft ?_
  refine relTriple_bind (relTriple_refl _) fun r r' h => ?_
  cases h
  refine relTriple_trans_eqRel_left relTriple_bind_bind_swap_eqRel ?_
  have hright := relTriple_bind (fa := fun table : JointIndex → Digest =>
        (pure (r, table) : ProbComp _))
      (fb := fun table : JointIndex → Digest => (pure (r, table) : ProbComp _))
      (S := EqRel (RightStart × (JointIndex → Digest))) hsplit fun a b h => by
        cases h
        exact relTriple_refl _
  simp only [bind_assoc, pure_bind] at hright
  have hmid : RelTriple
      (do let chain ← independentGlobalChainValueTable
          let seeds ← $ᵗ SeedTable
          pure (r.withSeeds seeds, chain))
      (do let chain ← independentGlobalChainValueTable
          let seeds ← $ᵗ SeedTable
          pure (r, jointTable chain seeds))
      (fun x y => x.1 = y.1.withSeeds (y.2 ∘ Sum.inr) ∧ x.2 = y.2 ∘ Sum.inl) := by
    refine relTriple_bind (relTriple_refl _) fun chain _ h => ?_
    cases h
    refine relTriple_bind (relTriple_refl _) fun seeds _ h => ?_
    cases h
    exact relTriple_pure_pure ⟨rfl, rfl⟩
  exact relTriple_trans_eqRel_right hmid
    (relTriple_post_mono (relTriple_symm hright) fun _ _ h => h.symm)

/-! ## The bound of the joint world -/

/-- The enforced trace of a program of the joint world has a hit with at most `fuel / 2^128`. -/
theorem jointEnforcedHit_probability_le {α : Type} (fuel : ℕ)
    (computation : OracleComp JointWorld α) :
    Pr{let y ← FirstLaneOracleSimulation.eagerExperiment computation}[
        FirstLaneOracleSimulation.CombinedHit y.1
          (FirstLaneOracleSimulation.enforceHazardTrace fuel y.2.2)] ≤
      (fuel : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
  calc
    _ = Pr{let x ← (FirstLaneOracleSimulation.enforceEagerResult fuel <$>
          FirstLaneOracleSimulation.eagerExperiment computation)}[
            FirstLaneOracleSimulation.ExperimentHit x] := by
      rw [prEvent_map]
      rfl
    _ = Pr{let x ← (FirstLaneOracleSimulation.eagerExperiment
          (FirstLaneOracleSimulation.enforceHazardBound fuel computation))}[
            FirstLaneOracleSimulation.ExperimentHit x] := by
      rw [FirstLaneOracleSimulation.eagerExperiment_enforceHazardBound_eq_map]
    _ = Pr{let hit ← (FirstLaneOracleSimulation.structuralExperiment
          (some EncodingMonitor.State.empty) AdaptiveRevealMonitor.State.empty fuel
          (FirstLaneOracleSimulation.enforceHazardBound fuel computation))}[hit = true] :=
      FirstLaneOracleSimulation.combinedHit_probability_eq_structuralExperiment fuel
        (FirstLaneOracleSimulation.enforceHazardBound fuel computation)
        (FirstLaneOracleSimulation.enforceHazardBound_isHazardQueryBoundP fuel computation)
    _ ≤ _ := FirstLaneOracleSimulation.structuralExperiment_empty_true_probability_le fuel
      (FirstLaneOracleSimulation.enforceHazardBound fuel computation)

end LeanXmssStaged.CappedChain

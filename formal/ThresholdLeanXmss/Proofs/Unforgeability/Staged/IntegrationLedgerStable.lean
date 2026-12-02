module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStart
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawSource

/-!
# Proofs: the marked stable law

The stable coupling of the model key generation shares the top bases.
Here it shares the full top words, the seeds and the commitment words, so both public starts
have the same marks. The two runs of key generation have corresponding trees, so the bottom roots
in the top base inputs are equal. The right side draws its table as the base of the material,
and that base is independent of the whole public start.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheReplay.randomOracle_cache_le Concrete.bottomRoot
    Concrete.honestKeygenFrom Concrete.instSampleableTypeForallTopIndexRandomness
    Concrete.samplePublicParameter Concrete.sampleTopBase Digest Encoding HashOutput HashSpec
    KeygenRunRelation PublicKey.mk PublicParameter Randomness TopIndex relTriple_with_support)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The two sides -/

/-- The top bases of the top words. -/
noncomputable def wordTopBase (topWords : TopIndex → HashOutput) : TopIndex → Randomness :=
  fun b => toRandomness (Xmss.halfOf 0 (HashSig.ofOutputLanes (topWords b)))

/-- The model key generation of a public start, from a material and the top words. -/
noncomputable def wordKeygen (parameter : PublicParameter)
    (material : GlobalChainTrajectoryMaterial) (topWords : TopIndex → HashOutput) :
    ProbComp ((Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec) :=
  (simulateQ randomOracle (Concrete.honestKeygenFrom parameter material.1
    (wordTopBase topWords))).run material.2.2

/-- The public start from its draws. -/
noncomputable def rightStartOf (parameter : PublicParameter)
    (material : GlobalChainTrajectoryMaterial) (edgeHigh : GlobalChainEdgeIndex → Digest)
    (topWords : TopIndex → HashOutput)
    (run : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec)
    (seeds : SeedTable) (commitmentWords : Fin UInt32.size → HashOutput) : RightStart :=
  ⟨({ start := material.1, table := globalChainTrajectoryMaterialTable material, run := run } :
    CoupledGlobalChainKeygenView).toProgrammedView parameter, edgeHigh, seeds, topWords,
    commitmentWords⟩

/-- The draws of the public start after the parameter. -/
noncomputable def rightStartAfter (parameter : PublicParameter) : ProbComp RightStart := do
  let material ← programmedGlobalChainTrajectoryMaterial parameter
  let edgeHigh ← independentGlobalChainHigh
  let topWords ← $ᵗ (TopIndex → HashOutput)
  let run ← wordKeygen parameter material topWords
  let seeds ← $ᵗ SeedTable
  let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
  pure (rightStartOf parameter material edgeHigh topWords run seeds commitmentWords)

theorem rightStartLaw_eq :
    rightStartLaw = Concrete.samplePublicParameter >>= rightStartAfter := rfl

/-- The stable side. The public start reads the material of the sampler with base and high.
The second output is the base. It is an external table, apart from `r.view.table`. -/
noncomputable def stableRightStart : ProbComp (RightStart × (GlobalChainValueIndex → Digest)) := do
  let parameter ← Concrete.samplePublicParameter
  let materialBaseHigh ← programmedGlobalChainTrajectoryMaterialWithBaseHigh parameter
  let topWords ← $ᵗ (TopIndex → HashOutput)
  let run ← wordKeygen parameter materialBaseHigh.1.1 topWords
  let seeds ← $ᵗ SeedTable
  let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
  pure (rightStartOf parameter materialBaseHigh.1.1 materialBaseHigh.2 topWords run seeds
    commitmentWords, materialBaseHigh.1.2)

/-! ## The independent right marginal -/

/-- The base of the stable side is independent of its public start. -/
theorem evalDist_stableRightStart :
    stableRightStart =ᵈ (do
      let r ← rightStartLaw
      let table ← independentGlobalChainValueTable
      pure (r, table)) := by
  have hstable : stableRightStart = Concrete.samplePublicParameter >>= fun parameter =>
      independentGlobalChainValueTable >>= fun base =>
        rightStartAfter parameter >>= fun r => pure (r, base) := by
    simp only [stableRightStart, programmedGlobalChainTrajectoryMaterialWithBaseHigh,
      programmedGlobalChainTrajectoryMaterialWithBase, rightStartAfter, bind_assoc, pure_bind]
    rfl
  rw [hstable, rightStartLaw_eq, bind_assoc]
  exact EvalDistEq.bind_right _ fun parameter => OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-! ## The relation of the two starts -/

/-- The material of the sampler with base and high is a material of the material sampler.

It is the private lemma of `CappedGlobalChainHighSetup.lean` with the same proof. -/
theorem withBaseHigh_material_mem_support
    (parameter : PublicParameter)
    (result : (GlobalChainTrajectoryMaterial × (GlobalChainValueIndex → Digest)) ×
      (GlobalChainEdgeIndex → Digest))
    (hresult : result ∈ support (programmedGlobalChainTrajectoryMaterialWithBaseHigh parameter)) :
    result.1.1 ∈ support (programmedGlobalChainTrajectoryMaterial parameter) := by
  rw [programmedGlobalChainTrajectoryMaterialWithBaseHigh.eq_def] at hresult
  obtain ⟨materialBase, hmaterialBase, hrest⟩ := exists_eq_of_mem_support_bind _ _ hresult
  obtain ⟨high, -, hpure⟩ := exists_eq_of_mem_support_bind _ _ (hrest _ rfl)
  replace hpure := hpure _ rfl
  rw [mem_support_pure_iff] at hpure
  rw [programmedGlobalChainTrajectoryMaterialWithBase.eq_def] at hmaterialBase
  obtain ⟨base, -, hrest⟩ := exists_eq_of_mem_support_bind _ _ hmaterialBase
  obtain ⟨material, hmaterial, hpureMaterial⟩ := exists_eq_of_mem_support_bind _ _ (hrest _ rfl)
  replace hpureMaterial := hpureMaterial _ rfl
  rw [mem_support_pure_iff] at hpureMaterial
  exact mem_support_congr hmaterial rfl (by rw [hpure, hpureMaterial])

/-- A view of a material and a run of key generation from any top bases is a view of the model
key generation. -/
theorem toProgrammedView_mem_support (parameter : PublicParameter)
    (hparameter : parameter ∈ support Concrete.samplePublicParameter)
    (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support (programmedGlobalChainTrajectoryMaterial parameter))
    (topBase : TopIndex → Randomness)
    (run : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec)
    (hrun : run ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygenFrom parameter material.1 topBase)).run material.2.2)) :
    ({ start := material.1, table := globalChainTrajectoryMaterialTable material, run := run } :
      CoupledGlobalChainKeygenView).toProgrammedView parameter ∈
      support trajectoryProgrammedGlobalChainKeygen := by
  have htopBase : topBase ∈ support Concrete.sampleTopBase := by
    unfold Concrete.sampleTopBase
    exact @mem_support_uniformSample _ Concrete.instSampleableTypeForallTopIndexRandomness topBase
  have hexperiment : (⟨material.1, globalChainTrajectoryMaterialTable material, run⟩ :
      CoupledGlobalChainKeygenView) ∈
      support (coupledGlobalChainKeygenExperiment parameter) := by
    rw [coupledGlobalChainKeygenExperiment.eq_def]
    refine mem_support_bind_of_eq _ _ hmaterial fun _ same => same ▸ ?_
    refine mem_support_bind_of_eq _ _ htopBase fun _ same => same ▸ ?_
    refine mem_support_bind_of_eq _ _ hrun fun _ same => same ▸ ?_
    rw [mem_support_pure_iff]
  have hcoupled : (⟨material.1, globalChainTrajectoryMaterialTable material, run⟩ :
      CoupledGlobalChainKeygenView).toProgrammedView parameter ∈
      support coupledGlobalChainKeygen := by
    rw [coupledGlobalChainKeygen.eq_def]
    refine mem_support_bind_of_eq _ _ hparameter fun _ same => same ▸ ?_
    refine mem_support_bind_of_eq _ _ hexperiment fun _ same => same ▸ ?_
    rw [mem_support_pure_iff]
  exact (OracleComp.support_eq_of_evalDistEq
    evalDist_coupledGlobalChainKeygen_eq_trajectoryProgrammed).subset hcoupled

/-- The relation of `markedStableLaw` on a public start and the stable side. -/
def MarkedStableRelation (l : RightStart) (y : RightStart × (GlobalChainValueIndex → Digest)) :
    Prop :=
  ProgrammedGlobalChainKeygenBaseHighStableRelation l.view ((y.1.view, y.2), y.1.edgeHigh) ∧
    y.1.view ∈ support trajectoryProgrammedGlobalChainKeygen ∧
    l.seeds = y.1.seeds ∧ l.topWords = y.1.topWords ∧
    l.commitmentWords = y.1.commitmentWords ∧
    l.key = y.1.key ∧ l.side = y.1.side

/-- Two public starts with one key, the same words and the same bottom roots have the same side
entries. -/
theorem RightStart.side_congr {l r : RightStart} (hkey : l.key = r.key)
    (hcommitments : l.commitmentWords = r.commitmentWords) (htop : l.topWords = r.topWords)
    (hroot : ∀ b, Concrete.bottomRoot l.view.cache l.view.secretKey b =
      Concrete.bottomRoot r.view.cache r.view.secretKey b) :
    l.side = r.side := by
  have hinput : l.topBaseInput = r.topBaseInput := funext fun b => by
    unfold RightStart.topBaseInput
    rw [hkey, hroot b]
  unfold RightStart.side
  rw [hkey, hcommitments, htop, hinput]

/-- Two coupled runs of key generation with shared words give the relation of the marks.

The stable relation is the one of `relTriple_coupledGlobalChainKeygen_withBaseHigh_fullCacheStable`.
The bottom roots are equal by `KeygenRunRelation.treeNode_eq`. -/
theorem markedStableRelation_of_runs (parameter : PublicParameter)
    (hparameter : parameter ∈ support Concrete.samplePublicParameter)
    (material : GlobalChainTrajectoryMaterial)
    (materialBaseHigh : (GlobalChainTrajectoryMaterial × (GlobalChainValueIndex → Digest)) ×
      (GlobalChainEdgeIndex → Digest))
    (htable : globalChainTrajectoryMaterialTable material = materialBaseHigh.1.2)
    (hhigh : globalChainEdgeHighTableOfCache material.2.2 parameter
      (globalChainTrajectoryMaterialTable material) = materialBaseHigh.2)
    (hleft : material ∈ support (programmedGlobalChainTrajectoryMaterial parameter))
    (hright : materialBaseHigh.1.1 ∈ support (programmedGlobalChainTrajectoryMaterial parameter))
    (topWords : TopIndex → HashOutput)
    (leftRun rightRun : (Digest × (TopIndex → Option (Randomness × Encoding))) ×
      QueryCache HashSpec)
    (hrunEq : leftRun.1 = rightRun.1)
    (hrunRel : KeygenRunRelation parameter material.1 materialBaseHigh.1.1.1 material.2.2
      materialBaseHigh.1.1.2.2 leftRun.2 rightRun.2)
    (hleftRun : leftRun ∈ support (wordKeygen parameter material topWords))
    (hrightRun : rightRun ∈ support (wordKeygen parameter materialBaseHigh.1.1 topWords))
    (edgeHigh : GlobalChainEdgeIndex → Digest) (seeds : SeedTable)
    (commitmentWords : Fin UInt32.size → HashOutput) :
    MarkedStableRelation (rightStartOf parameter material edgeHigh topWords leftRun seeds
        commitmentWords)
      (rightStartOf parameter materialBaseHigh.1.1 materialBaseHigh.2 topWords rightRun seeds
        commitmentWords, materialBaseHigh.1.2) := by
  have hleftWarm := programmedGlobalChainTrajectoryMaterial_chainsWarm parameter material hleft
  have hrightWarm :=
    programmedGlobalChainTrajectoryMaterial_chainsWarm parameter materialBaseHigh.1.1 hright
  have hmatches := programmedGlobalChainTrajectoryMaterial_edgesMatch parameter material hleft
  have hcacheLe := Concrete.CacheReplay.randomOracle_cache_le _ _ _ hleftRun
  have hhighFinal :=
    (globalChainEdgeHighTableOfCache_mono material.2.2 leftRun.2 parameter
      (globalChainTrajectoryMaterialTable material) hmatches hcacheLe).symm.trans hhigh
  have hleftView := toProgrammedView_mem_support parameter hparameter material hleft _ _ hleftRun
  have hrightView := toProgrammedView_mem_support parameter hparameter materialBaseHigh.1.1 hright
    _ _ hrightRun
  have hleftStart := startSecretKey_keyChainStart parameter material.1 leftRun.1.2
  have hrightStart := startSecretKey_keyChainStart parameter materialBaseHigh.1.1.1 rightRun.1.2
  have hroot : ∀ b,
      Concrete.bottomRoot leftRun.2 (startSecretKey parameter material.1 leftRun.1.2) b =
      Concrete.bottomRoot rightRun.2
        (startSecretKey parameter materialBaseHigh.1.1.1 rightRun.1.2) b :=
    fun b => KeygenRunRelation.treeNode_eq hleftWarm hrightWarm hrunRel _ _
  dsimp only [MarkedStableRelation, rightStartOf, CoupledGlobalChainKeygenView.toProgrammedView]
  refine ⟨⟨⟨⟨⟨htable, ?_, ?_, ?_, ?_⟩, _, _, hrunRel.2.2,
      ?_, ?_⟩,
    trajectoryProgrammedGlobalChainKeygen_support_treeCacheStable _ hleftView,
    trajectoryProgrammedGlobalChainKeygen_support_treeCacheStable _ hrightView,
    trajectoryProgrammedGlobalChainKeygen_support_topCacheStable _ hleftView,
    trajectoryProgrammedGlobalChainKeygen_support_topCacheStable _ hrightView,
    _, _, hrunRel.2.2, ?_, ?_⟩, hhighFinal, hmatches.mono hcacheLe⟩,
    hrightView, rfl, rfl, rfl, rfl, ?_⟩
  · change PublicKey.mk leftRun.1.1 parameter = PublicKey.mk rightRun.1.1 parameter
    rw [hrunEq]
  · change leftRun.1.2 = rightRun.1.2
    rw [hrunEq]
  · intro leafIndex
    exact KeygenRunRelation.authenticationPath_eq hleftWarm hrightWarm hrunRel _ _ leafIndex
  · intro key level
    exact KeygenRunRelation.honestTopPath_eq hleftWarm hrightWarm hrunRel _ _ key level
  · rw [hleftStart]
    exact KeygenRunRelation.leftReplayEndpoints hleftWarm hrunRel
  · rw [hrightStart]
    exact KeygenRunRelation.rightReplayEndpoints hrightWarm hrunRel
  · rw [hleftStart]
    exact KeygenRunRelation.leftReplayEndpoints hleftWarm hrunRel
  · rw [hrightStart]
    exact KeygenRunRelation.rightReplayEndpoints hrightWarm hrunRel
  · exact RightStart.side_congr rfl rfl rfl hroot

/-- The public start couples with the stable side, with the relation of the marks. -/
theorem relTriple_rightStartLaw_stable :
    RelTriple rightStartLaw stableRightStart MarkedStableRelation := by
  rw [rightStartLaw_eq]
  unfold stableRightStart
  apply relTriple_bind (relTriple_with_support (relTriple_refl Concrete.samplePublicParameter))
  rintro parameter _ ⟨rfl, hparameter, -⟩
  unfold rightStartAfter
  apply relTriple_bind (relTriple_with_support
    (relTriple_programmedGlobalChainTrajectoryMaterial_withBaseHigh parameter))
  rintro material materialBaseHigh ⟨⟨htable, hhigh⟩, hleft, hrightSupport⟩
  have hright :=
    withBaseHigh_material_mem_support parameter _ hrightSupport
  refine relTriple_of_evalDistEq_right (EvalDistEq.bind_const independentGlobalChainHigh _) ?_
  apply relTriple_bind (relTriple_true independentGlobalChainHigh independentGlobalChainHigh)
  intro edgeHigh _ _
  apply relTriple_bind (relTriple_refl ($ᵗ (TopIndex → HashOutput)))
  rintro topWords _ rfl
  apply relTriple_bind (relTriple_with_support
    (relTriple_programmedMaterial_honestKeygenFrom_run parameter material materialBaseHigh.1.1
      hleft hright (wordTopBase topWords)))
  rintro leftRun rightRun ⟨⟨hrunEq, hrunRel⟩, hleftRun, hrightRun⟩
  apply relTriple_bind (relTriple_refl ($ᵗ SeedTable))
  rintro seeds _ rfl
  apply relTriple_bind (relTriple_refl ($ᵗ (Fin UInt32.size → HashOutput)))
  rintro commitmentWords _ rfl
  exact relTriple_pure_pure (markedStableRelation_of_runs parameter hparameter material
    materialBaseHigh htable hhigh hleft hright topWords leftRun rightRun hrunEq hrunRel hleftRun
    hrightRun edgeHigh seeds commitmentWords)

/-! ## The marked stable law and the joint start -/

/-- The marked stable law holds. -/
theorem markedStableLaw_holds : markedStableLaw :=
  relTriple_of_evalDistEq_right evalDist_stableRightStart relTriple_rightStartLaw_stable

/-- The marked start alone gives the joint start of the canonical start law. -/
theorem jointStart_startLaw_of_markedStart
    (h : MarkedStart ((simulateQ HashSpec.romImpl WarmKeys).run ∅) viewOf) :
    JointStart startLaw :=
  jointStart_of_marked (markedViewLaw_of_markedStart _ _ h) markedStableLaw_holds

end LeanXmssStaged.CappedChain

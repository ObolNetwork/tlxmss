module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedSteps
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.PlainFrame

/-!
# The step contracts of the start and of the own hash calls

These contracts follow from the step theorems of the start, the base probe and the commitment probe.

The step theorem of the own hash call that names no seed gives the last contract.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open XmssSecurity (Digest HashSpec OracleWorld)
open XmssSecurity.FirstLaneOracleSimulation (ActionTrace ObservedAction CombinedHit eagerTraceImpl)
open XmssSecurity.CappedChain
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-! ## The start -/

/-- The public key reads the view, the reveals and the commitment words, and no seed and no cache.
-/
theorem rightPublicKey_withSeeds_setCache (r : RightStart) (seeds : SeedTable) (s : RightState)
    (cache : QueryCache HashSpec) :
    rightPublicKey (r.withSeeds seeds) { s with causal := s.causal.setCache cache } =
      rightPublicKey r s := rfl

/-- The start contract holds. -/
theorem startCouples (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) : StartCouples r seeds chain := by
  refine relTriple_post_mono (initial_aligned r seeds chain) ?_
  rintro ⟨sl, tl⟩ ⟨sr, tr⟩ ⟨hstate, -, hopened, htrace, -⟩
  dsimp only at hstate hopened htrace ⊢
  subst hstate htrace
  have hnone : ∀ i, sr.opened i = none := fun i => by rw [hopened]
  refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, fun i v hv => ?_, fun i _ v => reveal_inr_not_mem_map_inl tl i v,
    fun e he => absurd (hnone _) he, embeds_map_inl tl⟩, hnone,
    rightPublicKey_withSeeds_setCache r seeds sr.right _⟩
  rw [hnone i] at hv
  cases hv

/-! ## The own hash call that names a seed -/

/-- The step contract of an own hash call at a base input holds. -/
theorem stepCouples_baseHash (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) (x : HashSig.HashInput)
    (hbase : (baseParts x).isSome) : StepCouples r seeds chain (.inl (.inr x)) := by
  obtain ⟨⟨b, d⟩, hb⟩ := Option.isSome_iff_exists.1 hbase
  obtain rfl : x = b.input d := baseParts_spec hb
  refine stepCouples_of_ownHashCouples fun left right pre hcache hopened hpre => ?_
  refine relTriple_post_mono (relTriple_with_support (jointOwnHash_base_couples r seeds _ _ chain
    b d left right pre hcache hopened (hpre _))) ?_
  rintro a c ⟨hpost, -, hc⟩
  rcases hpost with hhit | ⟨hreply, hcache', hopened', ha, hc2⟩
  · exact Or.inl hhit
  rw [jointOwnHash_base r right (commitmentParts_input b d) (baseParts_input b d)] at hc
  refine Or.inr ⟨hreply, hcache', hopened', (jointNamed_support_state _ _ _ _ _ right c hc).2, ?_,
    ?_⟩
  · rw [ha]
    rcases hc2 with hc2 | hc2 <;> rw [hc2]
    · exact .nil
    · exact .extraProbe _ _ .nil
  · intro i v hmem
    rcases hc2 with hc2 | hc2 <;> rw [hc2] at hmem <;> simp at hmem

/-- The step contract of an own hash call at a commitment input holds. -/
theorem stepCouples_commitmentHash (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) (x : HashSig.HashInput)
    (hcommitment : (commitmentParts x).isSome) : StepCouples r seeds chain (.inl (.inr x)) := by
  obtain ⟨⟨p, e, d⟩, hp⟩ := Option.isSome_iff_exists.1 hcommitment
  obtain rfl : x = commitmentInput p e d := commitmentParts_spec hp
  refine stepCouples_of_ownHashCouples fun left right pre hcache hopened hpre => ?_
  refine relTriple_post_mono (relTriple_with_support (jointOwnHash_commitment_couples r seeds chain
    p e d left right pre hcache hopened (hpre _))) ?_
  rintro a c ⟨hpost, -, hc⟩
  rcases hpost with hhit | ⟨hreply, hcache', hopened', ha, hc2⟩
  · exact Or.inl hhit
  rw [jointOwnHash_commitment r right hp] at hc
  refine Or.inr ⟨hreply, hcache', hopened', (jointNamed_support_state _ _ _ _ _ right c hc).2, ?_,
    ?_⟩
  · rw [ha]
    rcases hc2 with hc2 | hc2 <;> rw [hc2]
    · exact .nil
    · exact .extraProbe _ _ .nil
  · intro i v hmem
    rcases hc2 with hc2 | hc2 <;> rw [hc2] at hmem <;> simp at hmem

/-! ## A coin -/

/-- A coin of the first lane is one uniform draw, and it keeps the state. -/
theorem globalFirstLaneOracleExecution_coin (view : View)
    (edgeHigh : GlobalChainEdgeIndex → Digest) (n : ℕ) (state : GlobalCausalHashState) :
    globalFirstLaneOracleExecution view edgeHigh (.inl n) state =
      (fun u => (u, state)) <$> XmssSecurity.FirstLaneOracleSimulation.uniformQuery n := by
  rw [globalFirstLaneOracleExecution.eq_1, map_eq_bind_pure_comp]
  rfl

/-- The step contract of a coin holds. -/
theorem stepCouples_coin (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) (n : ℕ) :
    StepCouples r seeds chain (.inl (.inl n)) := by
  intro left right middle joint haligned
  have hleft : (simulateQ (eagerTraceImpl chain)
      ((rightImpl (r.withSeeds seeds) (.inl (.inl n))).run left)).run =
      (fun w => ((w.1, left), w.2)) <$> (simulateQ (eagerTraceImpl chain)
        (XmssSecurity.FirstLaneOracleSimulation.uniformQuery n)).run := by
    rw [rightImpl.eq_1, StateT.run, globalFirstLaneOracleExecution_coin, eagerTrace_run_map,
      eagerTrace_run_map, Functor.map_map]
  have hright : (simulateQ (eagerTraceImpl (jointTable chain seeds))
      ((jointImpl r (.inl (.inl n))).run right)).run =
      (fun w => ((w.1, right), w.2.map (LeanXmssStaged.ObservedAction.reindex Sum.inl))) <$>
        (simulateQ (eagerTraceImpl chain)
          (XmssSecurity.FirstLaneOracleSimulation.uniformQuery n)).run := by
    rw [jointImpl.eq_1, jointOracle.eq_1, StateT.run, globalFirstLaneOracleExecution_coin,
      eagerTrace_run_map, run_liftChain, eagerTrace_run_map, Functor.map_map, Functor.map_map]
  rw [hleft, hright]
  refine relTriple_map_same _ _ _ _ fun w => Or.inr ⟨rfl, ⟨haligned.cache, haligned.opened, ?_,
    haligned.logged, haligned.embeds.append (embeds_map_inl w.2)⟩, fun i hi => Or.inl hi,
    fun x output i hmem => absurd hmem (by simp [eventOf])⟩
  intro i hi v hmem
  rcases List.mem_append.1 hmem with hmem | hmem
  · exact haligned.unrevealed i hi v hmem
  · exact reveal_inr_not_mem_map_inl w.2 i v hmem

/-! ## The own hash call that names no seed -/

/-- The step contract of an own hash call at an input that names no seed holds. -/
theorem stepCouples_plainHash (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) (x : HashSig.HashInput)
    (hc : commitmentParts x = none) (hb : baseParts x = none) :
    StepCouples r seeds chain (.inl (.inr x)) := by
  refine stepCouples_of_ownHashCouples fun left right pre hcache hopenedTrue _ => ?_
  refine OracleComp.ProgramLogic.Relational.relTriple_post_mono
    (jointOwnHash_plain_couples r seeds _ _ chain hc hb left right hcache hopenedTrue) ?_
  rintro a c ⟨hreply, hcache', -, hopened, hlog, htrace, -⟩
  refine Or.inr ⟨hreply, hcache', hopened, hlog, ?_, ?_⟩
  · rw [htrace]
    exact embeds_map_inl a.2
  · intro i v
    rw [htrace]
    exact reveal_inr_not_mem_map_inl a.2 i v

end LeanXmssStaged.CappedChain

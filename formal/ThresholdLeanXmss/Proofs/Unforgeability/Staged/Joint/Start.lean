module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Program
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerInit
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawEncoding

/-!
# The start of the joint program

The joint program starts from the filtered cache of the view, the top bases and no seed.

The top bases are in its private table, and it then reveals the top ends.

This first state is the first state of the first lane up to `merged`, at each seed table.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open XmssSecurity (Digest HashInput PublicParameter TopIndex TweakFields.tag bytesLE fieldBytes
  fieldBytes_injective hashDomainFields_tag hashDomainTag tweakFields MerkleHashInput)
open XmssSecurity.FirstLaneOracleSimulation (eagerTraceImpl hazardCount)
open XmssSecurity.CappedChain
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] Xmss.Constants.LAYER_HEIGHT

/-! ## The filtered cache has no seed-shaped input -/

/-- An input at an address of type 7 is no Merkle input, at each public parameter. -/
theorem not_merkleHashInput_typeSeven (parameter parameter' : PublicParameter)
    (step hi lo : Nat) (payload : HashInput) :
    ¬ MerkleHashInput parameter
      (bytesLE 16 parameter' ++ fieldBytes (tweakFields 7 step hi lo) ++ payload) := by
  rintro ⟨domain, -, htake, -⟩
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htake
  have hfields : tweakFields 7 step hi lo = XmssSecurity.hashDomainFields domain :=
    fieldBytes_injective (List.append_inj_right htake (by simp))
  have htag := congrArg TweakFields.tag hfields
  have hseven : (tweakFields 7 step hi lo).tag = 7 := rfl
  rw [hashDomainFields_tag, hseven] at htag
  cases domain <;> simp only [hashDomainTag] at htag <;> exact absurd htag (by decide)

/-- The filtered cache of a view has no input at an address of type 7. -/
theorem filteredCache_typeSeven (view : View) (parameter' : PublicParameter) (step hi lo : Nat)
    (payload : HashInput) :
    (globalFilteredCausalKeygenState view).cache
      (bytesLE 16 parameter' ++ fieldBytes (tweakFields 7 step hi lo) ++ payload) = none := by
  simp only [globalFilteredCausalKeygenState, QueryCache.ofFn_apply]
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_merkleHashInput_typeSeven _ _ _ _ _ _))

/-- The filtered cache of a view has no commitment input. -/
theorem filteredCache_commitmentInput (view : View) (publicParam : Xmss.PublicParam)
    (e : UInt32) (seed : Xmss.Digest) :
    (globalFilteredCausalKeygenState view).cache (commitmentInput publicParam e seed) = none := by
  obtain ⟨parameter, rfl⟩ : ∃ parameter : PublicParameter, ofParam parameter = publicParam :=
    ⟨toDigest publicParam, ofDigest_toDigest publicParam⟩
  rw [commitmentInput_eq]
  exact filteredCache_typeSeven _ _ _ _ _ _

/-- The filtered cache of a view has no base input. -/
theorem filteredCache_baseInput (view : View) (b : BaseKey) (seed : Xmss.Digest) :
    (globalFilteredCausalKeygenState view).cache (b.input seed) = none := by
  obtain ⟨publicParam, layer, e, suffix⟩ := b
  obtain ⟨parameter, rfl⟩ : ∃ parameter : PublicParameter, ofParam parameter = publicParam :=
    ⟨toDigest publicParam, ofDigest_toDigest publicParam⟩
  unfold BaseKey.input baseInput
  rw [lanesBytes_thInput, toList_encode_rnd]
  exact filteredCache_typeSeven _ _ _ _ _ _

/-! ## The first cache -/

theorem ofTopIndex_injective : Function.Injective ofTopIndex := fun a b h =>
  Fin.ext (by simpa using congrArg UInt32.toNat h)

theorem RightStart.withSeeds_view (r : RightStart) (seeds : SeedTable) :
    (r.withSeeds seeds).view = r.view := rfl

-- A direct `rfl` here unfolds `ofParam` before the start, and it recurses too deep.
theorem RightStart.withSeeds_publicParam (r : RightStart) (seeds : SeedTable) :
    (r.withSeeds seeds).key.publicParam = r.key.publicParam := by
  show ofParam (r.withSeeds seeds).view.secretKey.parameter = ofParam r.view.secretKey.parameter
  rw [RightStart.withSeeds_view]

-- This rewrite reads the private table, and `rfl` never does.
--
-- The reason is that the instance of its test runs over all bottom trees.
theorem SimHash.derived_mk (cache : Cache) (derived : BaseKey → Option HashSig.HashOutput) :
    (⟨cache, derived⟩ : SimHash).derived = derived := rfl

/-- The top base input of a public start is a base input. -/
theorem RightStart.topBaseInput_eq (r : RightStart) (t : TopIndex) :
    r.topBaseInput t = BaseKey.input (r.key.publicParam, .top, ofTopIndex t,
      (ofDigest (XmssSecurity.Concrete.bottomRoot r.view.cache r.view.secretKey t)).toArray)
      (r.key.seed .top (ofTopIndex t)) := rfl

theorem RightStart.topBaseInput_injective (r : RightStart) : Function.Injective r.topBaseInput :=
  fun a b h => by
    rw [r.topBaseInput_eq, r.topBaseInput_eq] at h
    exact ofTopIndex_injective (congrArg (fun k : BaseKey => k.2.2.1) (BaseKey.input_inj h).1)

/-- The private table of the joint start at the top base of bottom tree `t`. -/
theorem jointDerivedStart_top (r : RightStart) (t : TopIndex) :
    jointDerivedStart r (r.key.publicParam, .top, ofTopIndex t,
      (ofDigest (XmssSecurity.Concrete.bottomRoot r.view.cache r.view.secretKey t)).toArray) =
      some (r.topWords t) := by
  have hex : ∃ t' : TopIndex, ((r.key.publicParam, .top, ofTopIndex t,
      (ofDigest (XmssSecurity.Concrete.bottomRoot r.view.cache r.view.secretKey t)).toArray) :
        BaseKey) = (r.key.publicParam, .top, ofTopIndex t',
      (ofDigest (XmssSecurity.Concrete.bottomRoot r.view.cache r.view.secretKey t')).toArray) :=
    ⟨t, rfl⟩
  unfold jointDerivedStart
  rw [dite_eq_left hex]
  have hchoose := congrArg (fun k : BaseKey => k.2.2.1) (Classical.choose_spec hex)
  rw [← ofTopIndex_injective hchoose]

/-- The private table of the joint start has no other entry. -/
theorem jointDerivedStart_eq_none (r : RightStart) (b : BaseKey)
    (h : ¬ ∃ t : TopIndex, b = (r.key.publicParam, .top, ofTopIndex t,
      (ofDigest (XmssSecurity.Concrete.bottomRoot r.view.cache r.view.secretKey t)).toArray)) :
    jointDerivedStart r b = none := by
  unfold jointDerivedStart
  exact dite_eq_right_of_eq_false (eq_false h)

/-- The first cache of the first lane is `merged` of three parts, at each seed table.

The parts are the filtered cache, the planted words and the private table of the top bases. -/
theorem startCache_eq_merged (r : RightStart) (seeds : SeedTable) (x : HashInput) :
    ((globalFilteredCausalKeygenState r.view).cache x).orElse
        (fun _ => (r.withSeeds seeds).side x) =
      merged (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords)
        ⟨(globalFilteredCausalKeygenState r.view).cache, jointDerivedStart r⟩ x := by
  set k := (r.withSeeds seeds).key with hk
  set C := (globalFilteredCausalKeygenState r.view).cache with hC
  have hside : (r.withSeeds seeds).side = HashSig.cacheFin
      (HashSig.cacheFin ∅ (commitmentInputs (r.withSeeds seeds).key.publicParam k)
        (r.withSeeds seeds).commitmentWords)
      (r.withSeeds seeds).topBaseInput (r.withSeeds seeds).topWords := rfl
  rw [RightStart.withSeeds_publicParam] at hside
  have hwords : (r.withSeeds seeds).commitmentWords = r.commitmentWords := rfl
  have htopw : (r.withSeeds seeds).topWords = r.topWords := rfl
  rw [hwords, htopw] at hside
  rcases hc : commitmentParts x with _ | ⟨p', e, d⟩
  · have hnotc : ∀ i, x ≠ commitmentInputs r.key.publicParam k i := fun i hi => by
      rw [hi] at hc
      simp [commitmentInputs, commitmentParts_commitmentInput] at hc
    rcases hb : baseParts x with _ | ⟨b, d⟩
    · rw [merged_plain _ _ _ _ hc hb]
      have hnot : (r.withSeeds seeds).side x = none := by
        rw [hside, HashSig.cacheFin_apply_of_not_mem,
          HashSig.cacheFin_apply_of_not_mem _ _ _ _ hnotc]
        · rfl
        · intro t ht
          rw [ht, RightStart.topBaseInput_eq, baseParts_input] at hb
          cases hb
      rw [hnot]
      cases C x <;> rfl
    · rw [merged_base _ _ _ _ hc hb]
      have hx := baseParts_spec hb
      have hnone : C x = none := by
        rw [hC, hx]
        exact filteredCache_baseInput _ _ _
      rw [hnone]
      by_cases ht : ∃ t, x = (r.withSeeds seeds).topBaseInput t
      · obtain ⟨t, ht⟩ := ht
        rewrite [hside, ht, HashSig.cacheFin_apply _ _ (RightStart.topBaseInput_injective _)]
        rw [ht, RightStart.topBaseInput_eq, RightStart.withSeeds_publicParam,
          RightStart.withSeeds_view] at hx
        obtain ⟨hbk, hd⟩ := BaseKey.input_inj hx
        subst hbk hd
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), SimHash.derived_mk, jointDerivedStart_top]
        rfl
      · have hnott : ∀ t, x ≠ (r.withSeeds seeds).topBaseInput t := fun t h => ht ⟨t, h⟩
        rewrite [hside, HashSig.cacheFin_apply_of_not_mem _ _ _ _ hnott,
          HashSig.cacheFin_apply_of_not_mem _ _ _ _ hnotc]
        split_ifs with hd
        · have hder : jointDerivedStart r b = none := by
            refine jointDerivedStart_eq_none r b ?_
            rintro ⟨t, rfl⟩
            refine ht ⟨t, ?_⟩
            rw [hx, hd, RightStart.topBaseInput_eq, RightStart.withSeeds_publicParam,
              RightStart.withSeeds_view]
          rewrite [SimHash.derived_mk, hder]
          rfl
        · rfl
  · rw [merged_commitment _ _ _ _ hc]
    have hx := commitmentParts_spec hc
    have hnone : C x = none := by
      rw [hC, hx]
      exact filteredCache_commitmentInput _ _ _ _
    rw [hnone]
    have hnott : ∀ t, x ≠ (r.withSeeds seeds).topBaseInput t := fun t h => by
      rw [h, RightStart.topBaseInput_eq, commitmentParts_input] at hc
      cases hc
    rewrite [hside, HashSig.cacheFin_apply_of_not_mem _ _ _ _ hnott]
    split_ifs with hpd
    · obtain ⟨hp, hd⟩ := hpd
      have hxe : x = commitmentInputs r.key.publicParam k e.toFin := by
        rw [hx]
        simp only [commitmentInputs, hp, hd]
        simp
      rw [hxe, HashSig.cacheFin_apply _ _ (commitmentInputs_injective _ _)]
      rfl
    · rw [HashSig.cacheFin_apply_of_not_mem]
      · rfl
      · intro i hi
        rw [hx] at hi
        obtain ⟨h1, h2, h3⟩ := commitmentInput_inj_all hi
        subst h1 h2
        exact hpd ⟨rfl, h3⟩

/-! ## The first state -/

/-- The first state of the joint program, with the top ends of the table revealed. -/
def jointInitialState (r : RightStart) (chain : GlobalChainValueIndex → Digest) : JointState :=
  ⟨⟨fun _ => none, fun _ => none, [],
    globalIndicesRevealResult chain topEndIndices (globalFilteredCausalKeygenState r.view)⟩,
    jointDerivedStart r, fun _ => none⟩

/-- The start of the joint program. It reveals the top ends, and it has no seed. -/
def jointInitial (r : RightStart) : OracleComp JointWorld JointState :=
  (fun causal => (⟨⟨fun _ => none, fun _ => none, [], causal⟩, jointDerivedStart r,
    fun _ => none⟩ : JointState)) <$>
    liftChain (revealNew topEndIndices (globalFilteredCausalKeygenState r.view))

/-- The start of the joint program is one state, with the moved trace of the reveals. -/
theorem simulate_eagerTrace_jointInitial (r : RightStart) (chain : GlobalChainValueIndex → Digest)
    (seeds : SeedTable) :
    (simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointInitial r)).run =
      pure (jointInitialState r chain,
        (liftGlobalChainTrace (globalIndicesRevealTrace chain topEndIndices)).map
          (LeanXmssStaged.ObservedAction.reindex Sum.inl)) := by
  have hfilter : topEndIndices.filter
      (fun index => ((globalFilteredCausalKeygenState r.view).revealed index).isNone) =
      topEndIndices :=
    List.filter_eq_self.2 fun index _ => by simp [globalFilteredCausalKeygenState]
  rw [jointInitial, simulateQ_map, WriterT.run_map, run_liftChain, simulate_eagerTrace_revealNew,
    hfilter]
  simp [jointInitialState]

/-- The first state of the first lane is the first state of the joint program with `merged`.

The cache is `merged`, and this holds at each seed table. -/
theorem rightInitialState_withSeeds (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) :
    rightInitialState (r.withSeeds seeds) chain =
      { (jointInitialState r chain).right with
        causal := (jointInitialState r chain).right.causal.setCache
          (merged (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords)
            (jointInitialState r chain).hash) } := by
  have hcache : (globalIndicesRevealResult chain topEndIndices
      (globalFilteredCausalKeygenState r.view)).cache =
      (globalFilteredCausalKeygenState r.view).cache :=
    (globalIndicesRevealResult_cache _ _ _).1
  have hmerged : QueryCache.ofFn (fun input => ((globalFilteredCausalKeygenState r.view).cache
      input).orElse fun _ => (r.withSeeds seeds).side input) =
      merged (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords)
        ⟨(globalFilteredCausalKeygenState r.view).cache, jointDerivedStart r⟩ := by
    ext x : 1
    rw [QueryCache.ofFn_apply]
    exact startCache_eq_merged r seeds x
  simp only [rightInitialState, jointInitialState, JointState.hash, hcache]
  rw [← hmerged, ← globalIndicesRevealResult_setCache]
  rfl

/-- The two first states are aligned. The first lane at `seeds` and the joint program run.

They run on the same chain table, and the joint state has the cache, the private table and no seed.
-/
theorem initial_aligned (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) :
    RelTriple ((simulateQ (eagerTraceImpl chain) (rightInitial (r.withSeeds seeds))).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointInitial r)).run)
      -- The cache of the first lane is `merged` of the joint state, and the joint trace is moved.
      (fun x y =>
        x.1 = { y.1.right with
          causal := y.1.right.causal.setCache (merged (r.withSeeds seeds).key r.key.publicParam
            (some r.commitmentWords) y.1.hash) } ∧
        y.1.derived = jointDerivedStart r ∧ y.1.opened = (fun _ => none) ∧
        y.2 = x.2.map (LeanXmssStaged.ObservedAction.reindex Sum.inl) ∧ hazardCount y.2 = 0) := by
  rw [simulate_eagerTrace_rightInitial, simulate_eagerTrace_jointInitial]
  refine relTriple_pure_pure ⟨rightInitialState_withSeeds r seeds chain, ?_, ?_, ?_, ?_⟩
  · simp only [jointInitialState]
  · simp only [jointInitialState]
  · simp only
  · rw [hazardCount_map_reindex]
    exact hazardCount_liftGlobalChainTrace_reveal _ _

end LeanXmssStaged.CappedChain

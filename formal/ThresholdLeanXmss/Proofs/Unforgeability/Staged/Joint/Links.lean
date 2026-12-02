module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Program
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawEncoding
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepBinding

/-!
# The handlers of the first lane on the cache model

A base input and a commitment input are at no address of the model, under each public parameter.

So the own hash call and the signer hash of the first lane answer them as a random oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec
open XmssSecurity (AtHashAddress Concrete.CacheView.encodingInput Concrete.CacheView.keyChainInput
  Concrete.CacheView.keyChainInput_atHashAddress Concrete.CacheView.keyLeafInput HashInput HashSpec
  PublicParameter TweakFields.tag
  atHashAddress_tweakableHashInput_iff bytesLE encodingInputLeafIndex? fieldBytes
  fieldBytes_injective hashDomainFields hashDomainFields_tag hashDomainTag tweakFields)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The state of the first lane from a state of the joint program.

Its cache is `merged` of the public cache and the private table. -/
def mergedCausal (k : IdealKey) (p : Xmss.PublicParam) (w : Option Words)
    (causal : GlobalCausalHashState) (derived : BaseKey → Option HashSig.HashOutput) :
    GlobalCausalHashState :=
  causal.setCache (merged k p w ⟨causal.cache, derived⟩)

/-! ## The address facts -/

/-- An input at an address of type 7, under each public parameter, is at no address of the model.
-/
theorem not_keygenAddressed_typeSeven_of_param (parameter other : PublicParameter)
    (step hi lo : Nat) (payload : HashInput) :
    ¬ KeygenAddressedHashInput parameter
      (bytesLE 16 other ++ fieldBytes (tweakFields 7 step hi lo) ++ payload) := by
  rintro ⟨domain, htake, -⟩
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htake
  have hfields : tweakFields 7 step hi lo = hashDomainFields domain :=
    fieldBytes_injective (List.append_inj htake (by simp)).2
  have htag := congrArg TweakFields.tag hfields
  have hseven : (tweakFields 7 step hi lo).tag = 7 := rfl
  rw [hashDomainFields_tag, hseven] at htag
  cases domain <;> simp only [hashDomainTag] at htag <;> exact absurd htag (by decide)

/-- Each public parameter of the scheme is the image of a public parameter of the model. -/
theorem exists_ofParam (publicParam : Xmss.PublicParam) :
    ∃ parameter : PublicParameter, ofParam parameter = publicParam :=
  ⟨toDigest publicParam, ofDigest_toDigest _⟩

/-- A base input is at no address of the model. -/
theorem not_keygenAddressed_baseInput (parameter : PublicParameter) (b : BaseKey)
    (seed : Xmss.Digest) : ¬ KeygenAddressedHashInput parameter (b.input seed) := by
  obtain ⟨publicParam, layer, e, suffix⟩ := b
  obtain ⟨other, rfl⟩ := exists_ofParam publicParam
  unfold BaseKey.input baseInput
  simp only
  rw [lanesBytes_thInput, toList_encode_rnd]
  exact not_keygenAddressed_typeSeven_of_param _ _ _ _ _ _

/-- A commitment input is at no address of the model. -/
theorem not_keygenAddressed_commitmentInput (parameter : PublicParameter)
    (publicParam : Xmss.PublicParam) (e : UInt32) (seed : Xmss.Digest) :
    ¬ KeygenAddressedHashInput parameter (commitmentInput publicParam e seed) := by
  obtain ⟨other, rfl⟩ := exists_ofParam publicParam
  rw [commitmentInput_eq]
  exact not_keygenAddressed_typeSeven_of_param _ _ _ _ _ _

/-- A base input or a commitment input is at no address of the model. -/
theorem not_keygenAddressed_of_seedShaped (parameter : PublicParameter) {x : HashInput}
    (hx : (commitmentParts x).isSome ∨ (baseParts x).isSome) :
    ¬ KeygenAddressedHashInput parameter x := by
  rcases hx with hc | hb
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
    rw [commitmentParts_spec hc]
    exact not_keygenAddressed_commitmentInput _ _ _ _
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hb
    rw [baseParts_spec hb]
    exact not_keygenAddressed_baseInput _ _ _

/-- An input at no address of the model is no encoding input. -/
theorem encodingInputLeafIndex?_eq_none_of_not_keygenAddressed {parameter : PublicParameter}
    {x : HashInput} (hx : ¬ KeygenAddressedHashInput parameter x) :
    encodingInputLeafIndex? parameter x = none := by
  unfold encodingInputLeafIndex?
  split
  · rename_i h
    obtain ⟨leafIndex, input, hinput⟩ := h
    exact absurd ⟨.encoding leafIndex, by
      rw [← hinput, Concrete.CacheView.encodingInput]
      exact (atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl⟩ hx
  · rfl

/-- An input at no address of the model is no chain input. -/
theorem globalChainInputProbe?_eq_none_of_not_keygenAddressed {parameter : PublicParameter}
    {x : HashInput} (hx : ¬ KeygenAddressedHashInput parameter x) :
    globalChainInputProbe? parameter x = none := by
  unfold globalChainInputProbe?
  split
  · rename_i h
    obtain ⟨data, hdata⟩ := h
    rw [hdata] at hx
    exact absurd ⟨_, Concrete.CacheView.keyChainInput_atHashAddress parameter data.1 data.2.1
      data.2.2.1 data.2.2.2⟩ hx
  · rfl

/-- An input at no address of the model is no leaf input. -/
theorem globalLeafInputData?_eq_none_of_not_keygenAddressed {parameter : PublicParameter}
    {x : HashInput} (hx : ¬ KeygenAddressedHashInput parameter x) :
    globalLeafInputData? parameter x = none := by
  rcases hdata : globalLeafInputData? parameter x with _ | data
  · rfl
  · rw [globalLeafInputData?_eq_some_iff] at hdata
    rw [hdata] at hx
    exact absurd ⟨_, (atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl⟩ hx

/-! ## The handlers of the first lane at an input at no address -/

theorem globalFirstLaneLiftRevealProbe_liftProbComp {α : Type} (c : ProbComp α) :
    globalFirstLaneLiftRevealProbe (XmssSecurity.RevealProbeOracleSimulation.liftProbComp c) =
      XmssSecurity.FirstLaneOracleSimulation.liftProbComp (Index := GlobalChainValueIndex) c := by
  unfold globalFirstLaneLiftRevealProbe XmssSecurity.RevealProbeOracleSimulation.liftProbComp
    XmssSecurity.FirstLaneOracleSimulation.liftProbComp
  rw [← QueryImpl.simulateQ_compose]
  congr 1

/-- The first lane own hash call at an input at no address is a random oracle on its cache.

It makes no action and changes no other part of its state. -/
theorem globalFirstLaneOracleExecution_of_not_keygenAddressed (r : RightStart) {x : HashInput}
    (causal : GlobalCausalHashState)
    (hx : ¬ KeygenAddressedHashInput r.view.secretKey.parameter x) :
    globalFirstLaneOracleExecution r.view r.edgeHigh (.inr x) causal =
      (fun z => (z.1, causal.setCache z.2)) <$>
        XmssSecurity.FirstLaneOracleSimulation.liftProbComp (Index := GlobalChainValueIndex)
          ((XmssSecurity.HashSpec.randomOracle x).run causal.cache) := by
  have hrecorded : globalCausalRecordedState r.view.secretKey x causal = causal := by
    rw [globalCausalRecordedState, globalChainInputProbe?_eq_none_of_not_keygenAddressed hx]
    rfl
  rw [globalFirstLaneOracleExecution, globalFirstLaneAttackerHashQueryFromHighRun_eq_none _ _ _ _
    (encodingInputLeafIndex?_eq_none_of_not_keygenAddressed hx),
    globalCausalAttackerHashQueryFromHigh_run]
  rcases hc : causal.cache x with _ | o
  · have hplan : globalFilteredCausalAttackerHashPlan r.view.secretKey x causal = .fresh := by
      rw [globalFilteredCausalAttackerHashPlan, hc]
      simp only
      rw [globalChainInputProbe?_eq_none_of_not_keygenAddressed hx,
        globalFilteredCausalUncachedAttackerHashPlan, globalFilteredCausalLeafHashPlan]
      simp only [globalLeafInputData?_eq_none_of_not_keygenAddressed hx]
    simp only [hplan, hrecorded]
    rw [globalCausalHashQuery_run, globalFirstLaneLiftRevealProbe, simulateQ_map,
      ← globalFirstLaneLiftRevealProbe, globalFirstLaneLiftRevealProbe_liftProbComp]
  · have hplan : globalFilteredCausalAttackerHashPlan r.view.secretKey x causal = .cached o := by
      rw [globalFilteredCausalAttackerHashPlan, hc]
    simp only [hplan, hrecorded]
    rw [QueryImpl.withCaching_run_some _ hc]
    simp [XmssSecurity.FirstLaneOracleSimulation.liftProbComp, globalFirstLaneLiftRevealProbe]
    rfl

end LeanXmssStaged.CappedChain

namespace LeanXmssStaged

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation
open LeanXmssStaged.CappedChain (JointIndex JointWorld jointTable liftSeed liftChain RightStart
  RightState rightSignerImpl rightBindingDraws rightAnswer rightImpl searchOfKey rightSignerHash
  mergedCausal)
open XmssSecurity.CappedChain (GlobalChainValueIndex GlobalCausalHashState GlobalFirstLaneWorld
  globalFirstLaneOracleExecution)

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## The cache of the first lane as `merged` -/

-- The kernel unfolds `merged` when its two arguments differ only by a projection of a structure.
--
-- So the proofs below unfold `merged` at one point with `toFn_mk_apply`.
theorem merged_cacheQuery_plain (k : IdealKey) (p : PublicParam) (w : Option Words) (c : Cache)
    (d : BaseKey → Option HashOutput) {x : HashInput} (hc : commitmentParts x = none)
    (hb : baseParts x = none) (o : HashOutput) :
    merged k p w ⟨c.cacheQuery x o, d⟩ = (merged k p w ⟨c, d⟩).cacheQuery x o := by
  refine QueryCache.ext fun y => ?_
  by_cases hy : y = x
  · subst hy
    rw [merged_plain _ _ _ _ hc hb]
    simp only [QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    have hcq : (c.cacheQuery x o).toFn y = c.toFn y := QueryCache.cacheQuery_of_ne _ _ hy
    delta merged
    conv_lhs => rw [toFn_mk_apply]
    conv_rhs => rw [toFn_mk_apply]
    generalize commitmentParts y = cp
    generalize baseParts y = bp
    rcases cp with _ | ⟨p', e, d'⟩ <;> rcases bp with _ | ⟨b, d''⟩ <;> simp only [hcq]

theorem merged_update_derived (k : IdealKey) (p : PublicParam) (w : Option Words) (c : Cache)
    (d : BaseKey → Option HashOutput) (b : BaseKey) (o : HashOutput) :
    merged k p w ⟨c, Function.update d b (some o)⟩ =
      (merged k p w ⟨c, d⟩).cacheQuery (b.input (k.seed b.2.1 b.2.2.1)) o := by
  refine QueryCache.ext fun y => ?_
  by_cases hy : y = b.input (k.seed b.2.1 b.2.2.1)
  · subst hy
    rw [merged_input, QueryCache.cacheQuery_self]
    exact Function.update_self _ _ _
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    have hd : ∀ b' d', baseParts y = some (b', d') → d' = k.seed b'.2.1 b'.2.2.1 →
        Function.update d b (some o) b' = d b' := fun b' d' hb hd =>
      Function.update_of_ne (fun hbb => hy (by subst hbb hd; exact baseParts_spec hb)) _ _
    delta merged
    conv_lhs => rw [toFn_mk_apply]
    conv_rhs => rw [toFn_mk_apply]
    generalize commitmentParts y = cp
    generalize hbp : baseParts y = bp
    rcases cp with _ | ⟨p', e, d'⟩ <;> rcases bp with _ | ⟨b', d''⟩
    · rfl
    · by_cases hdd : d'' = k.seed b'.2.1 b'.2.2.1
      · simp only [hdd, ↓reduceIte]
        exact hd b' _ hbp hdd
      · simp only [hdd, ↓reduceIte]
    · rfl
    · rfl

theorem setCache_cache (s : GlobalCausalHashState) (c : Cache) : (s.setCache c).cache = c := rfl

theorem setCache_setCache (s : GlobalCausalHashState) (c c' : Cache) :
    (s.setCache c).setCache c' = s.setCache c' := rfl

theorem mergedCausal_cache (k : IdealKey) (p : PublicParam) (w : Option Words)
    (causal : GlobalCausalHashState) (derived : BaseKey → Option HashOutput) :
    (mergedCausal k p w causal derived).cache = merged k p w ⟨causal.cache, derived⟩ := rfl

theorem mergedCausal_cacheQuery (k : IdealKey) (p : PublicParam) (w : Option Words)
    (causal : GlobalCausalHashState) (derived : BaseKey → Option HashOutput) {x : HashInput}
    (hc : commitmentParts x = none) (hb : baseParts x = none) (o : HashOutput) :
    (mergedCausal k p w causal derived).setCache
        ((mergedCausal k p w causal derived).cache.cacheQuery x o) =
      mergedCausal k p w (causal.setCache (causal.cache.cacheQuery x o)) derived := by
  unfold mergedCausal
  rw [setCache_cache, setCache_cache, setCache_setCache, setCache_setCache,
    merged_cacheQuery_plain k p w _ _ hc hb]

theorem mergedCausal_update (k : IdealKey) (p : PublicParam) (w : Option Words)
    (causal : GlobalCausalHashState) (derived : BaseKey → Option HashOutput) (b : BaseKey)
    (o : HashOutput) :
    (mergedCausal k p w causal derived).setCache
        ((mergedCausal k p w causal derived).cache.cacheQuery
          (b.input (k.seed b.2.1 b.2.2.1)) o) =
      mergedCausal k p w causal (Function.update derived b (some o)) := by
  unfold mergedCausal
  rw [setCache_cache, setCache_setCache, merged_update_derived]

/-! ## The frame of the signer hash of the first lane -/

/-- The signer hash of the first lane at an input that names no seed keeps `merged`.

It reads and writes the cache only at its input, where `merged` is the public cache. -/
theorem rightSignerImpl_mergedCausal (r : RightStart) (k : IdealKey) (p : PublicParam)
    (w : Option Words) (causal : GlobalCausalHashState) (derived : BaseKey → Option HashOutput)
    {t : XmssSecurity.OracleWorld.Domain}
    (ht : ∀ x, t = .inr x → commitmentParts x = none ∧ baseParts x = none) :
    (rightSignerImpl r t).run (mergedCausal k p w causal derived) =
      (fun z => (z.1, mergedCausal k p w z.2 derived)) <$> (rightSignerImpl r t).run causal := by
  cases t with
  | inl n =>
      simp only [show ∀ c, (rightSignerImpl r (.inl n)).run c =
          XmssSecurity.FirstLaneOracleSimulation.uniformQuery n >>= fun output => pure (output, c)
        from fun _ => rfl]
      simp
  | inr x =>
      obtain ⟨hc, hb⟩ := ht x rfl
      have hmerged : (mergedCausal k p w causal derived).cache x = causal.cache x := by
        rw [mergedCausal_cache]
        exact merged_plain _ _ _ _ hc hb
      rcases hcache : causal.cache x with _ | o
      · have hcache' := hmerged.trans hcache
        rcases hleaf : XmssSecurity.encodingInputLeafIndex? r.view.secretKey.parameter x with _ | l
        · rw [CappedChain.rightSignerImpl_fresh r x _ hcache' hleaf,
            CappedChain.rightSignerImpl_fresh r x _ hcache hleaf]
          simp only [Functor.map_map, mergedCausal_cacheQuery k p w causal derived hc hb]
        · rw [CappedChain.rightSignerImpl_encoding r x _ l hcache' hleaf,
            CappedChain.rightSignerImpl_encoding r x _ l hcache hleaf]
          simp only [XmssSecurity.CappedChain.globalFirstLaneFreshEncodingQuery, map_bind,
            map_pure, mergedCausal_cacheQuery k p w causal derived hc hb]
      · rw [CappedChain.rightSignerImpl_cached r x _ o (hmerged.trans hcache),
          CappedChain.rightSignerImpl_cached r x _ o hcache]
        simp

/-! ## The signer hash of the joint program against the signer hash of the first lane -/

theorem eagerTrace_run_map {Index α β : Type} (table : Index → XmssSecurity.Digest) (f : α → β)
    (computation : OracleComp (World Index) α) :
    (simulateQ (eagerTraceImpl table) (f <$> computation)).run =
      (fun z => (f z.1, z.2)) <$> (simulateQ (eagerTraceImpl table) computation).run := by
  rw [simulateQ_map, WriterT.run_map']
  rfl

/-- The signer hash of the joint program at an input that is no base input is a lane hash.

It is the signer hash of the first lane on the public cache. -/
theorem jointSignerImpl_plain (r : RightStart) {t : XmssSecurity.OracleWorld.Domain}
    (ht : ∀ x, t = .inr x → baseParts x = none)
    (st : GlobalCausalHashState × (BaseKey → Option HashOutput)) :
    (jointSignerImpl r t).run st =
      (fun z => (z.1, (z.2, st.2))) <$> liftChain ((rightSignerImpl r t).run st.1) := by
  cases t with
  | inl n => rfl
  | inr x => simp only [jointSignerImpl, StateT.run, ht x rfl]

/-- The signer hash of the joint program at a base input reads the private table, with no seed. -/
theorem jointSignerImpl_base (r : RightStart) (b : BaseKey) (seed : Digest)
    (st : GlobalCausalHashState × (BaseKey → Option HashOutput)) :
    (jointSignerImpl r (.inr (b.input seed))).run st =
      (fun z => (z.1, (st.1, z.2.derived))) <$>
        liftSeed ((derivedHash b).run ⟨st.1.cache, st.2⟩) := by
  simp only [jointSignerImpl, StateT.run, baseParts_input]

theorem derivedHash_run_none_mk (c : Cache) (d : BaseKey → Option HashOutput) (b : BaseKey)
    (hder : d b = none) :
    (derivedHash b).run ⟨c, d⟩ =
      (fun u => (u, (⟨c, Function.update d b (some u)⟩ : SimHash))) <$>
        liftProbComp (Index := SI) ($ᵗ HashOutput) := by
  rw [derivedHash_run_none _ b hder]

theorem derivedHash_run_some_mk (c : Cache) (d : BaseKey → Option HashOutput) (b : BaseKey)
    (u : HashOutput) (hder : d b = some u) :
    (derivedHash b).run ⟨c, d⟩ = pure (u, ⟨c, d⟩) := by
  simp [derivedHash, hder]

/-- One call of the signer hash couples. The first lane runs on `merged` with the true seeds.

The joint program runs on the public cache and the private table, with no seed. -/
theorem jointSignerImpl_step (r : RightStart) (seeds : SeedTable) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest) (x : HashInput)
    (hx : ¬ StrayInput (r.withSeeds seeds).key x) (causal : GlobalCausalHashState)
    (derived : BaseKey → Option HashOutput) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain) ((rightSignerImpl r (.inr x)).run
        (mergedCausal (r.withSeeds seeds).key p w causal derived))).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds))
        ((jointSignerImpl r (.inr x)).run (causal, derived))).run)
      -- The answers are equal, and the caches stay aligned.
      --
      -- The joint trace is the trace of the first lane.
      (fun a b => a.1.1 = b.1.1 ∧
        a.1.2 = mergedCausal (r.withSeeds seeds).key p w b.1.2.1 b.1.2.2 ∧
        b.2 = a.2.map (ObservedAction.reindex Sum.inl)) := by
  by_cases hbase : ∃ (b : BaseKey) (d : Digest), x = b.input d
  · obtain ⟨b, d, rfl⟩ := hbase
    have hd : d = (r.withSeeds seeds).key.seed b.2.1 b.2.2.1 := by
      by_contra hne
      exact hx (.inr ⟨b, d, rfl, hne⟩)
    subst hd
    rw [jointSignerImpl_base]
    have hleaf := CappedChain.encodingInputLeafIndex?_eq_none_of_not_keygenAddressed
      (CappedChain.not_keygenAddressed_baseInput r.view.secretKey.parameter b
        ((r.withSeeds seeds).key.seed b.2.1 b.2.2.1))
    have hcacheL : (mergedCausal (r.withSeeds seeds).key p w causal derived).cache
        (b.input ((r.withSeeds seeds).key.seed b.2.1 b.2.2.1)) = derived b := by
      rw [mergedCausal_cache, merged_input]
    rcases hder : derived b with _ | u
    · rw [CappedChain.rightSignerImpl_fresh r _ _ (hcacheL.trans hder) hleaf,
        derivedHash_run_none_mk _ _ b hder, eagerTrace_run_map,
        simulate_eagerTrace_liftProbComp, eagerTrace_run_map, run_liftSeed, eagerTrace_map_fresh]
      simp only [Functor.map_map, List.map_nil, XmssSecurity.uniformHashOutput]
      exact relTriple_map_same _ _ _ _ fun z =>
        ⟨rfl, mergedCausal_update _ p w causal derived b z, rfl⟩
    · rw [CappedChain.rightSignerImpl_cached r _ _ u (hcacheL.trans hder),
        derivedHash_run_some_mk _ _ b u hder]
      simp only [simulateQ_pure, WriterT.run_pure', map_pure, liftSeed, reindex]
      exact relTriple_pure_pure ⟨rfl, rfl, rfl⟩
  · have hc : commitmentParts x = none :=
      commitmentParts_eq_none fun ⟨p', e, d, hx'⟩ => hx (.inl ⟨p', e, d, hx'⟩)
    have hb : baseParts x = none := baseParts_eq_none hbase
    rw [rightSignerImpl_mergedCausal r _ p w causal derived fun y hy => by
        cases hy
        exact ⟨hc, hb⟩,
      jointSignerImpl_plain r (fun y hy => by cases hy; exact hb), eagerTrace_run_map,
      eagerTrace_run_map, CappedChain.run_liftChain, Functor.map_map]
    exact relTriple_map_same _ _ _ _ fun z => ⟨rfl, rfl, rfl⟩

/-- The signer hash of the joint program, on the hash inputs. -/
def jointSignerHash (r : RightStart) :
    QueryImpl XmssSecurity.HashSpec
      (StateT (GlobalCausalHashState × (BaseKey → Option HashOutput)) (OracleComp JointWorld)) :=
  fun x => jointSignerImpl r (.inr x)

open Classical in
/-- A run of the signer hash couples. A program with no stray input has equal answers.

The first lane holds the seeds, and the joint program holds none. -/
theorem jointSigner_run_step {β : Type} (r : RightStart) (seeds : SeedTable) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest)
    (oa : OracleComp XmssSecurity.HashSpec β)
    (hoa : IsQueryBoundP oa (StrayInput (r.withSeeds seeds).key) 0)
    (causal : GlobalCausalHashState) (derived : BaseKey → Option HashOutput) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain) ((simulateQ (rightSignerHash r) oa).run
        (mergedCausal (r.withSeeds seeds).key p w causal derived))).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds))
        ((simulateQ (jointSignerHash r) oa).run (causal, derived))).run)
      (fun a b => a.1.1 = b.1.1 ∧
        a.1.2 = mergedCausal (r.withSeeds seeds).key p w b.1.2.1 b.1.2.2 ∧
        b.2 = a.2.map (ObservedAction.reindex Sum.inl)) := by
  induction oa using OracleComp.inductionOn generalizing causal derived with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure']
      exact relTriple_pure_pure ⟨rfl, rfl, rfl⟩
  | query_bind x cont ih =>
      rw [isQueryBoundP_query_bind_iff] at hoa
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
        StateT.run_bind, StateT.run_bind, simulateQ_bind, simulateQ_bind, WriterT.run_bind',
        WriterT.run_bind', show rightSignerHash r x = rightSignerImpl r (.inr x) from rfl,
        show jointSignerHash r x = jointSignerImpl r (.inr x) from rfl]
      refine relTriple_bind (jointSignerImpl_step r seeds p w chain x (by simpa using hoa.1)
        causal derived) ?_
      rintro ⟨⟨a, cL⟩, tL⟩ ⟨⟨a', cR, dR⟩, tR⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      subst h1 h2 h3
      refine relTriple_map (relTriple_post_mono (ih a (by simpa using hoa.2 a) cR dR) ?_)
      rintro u v ⟨g1, g2, g3⟩
      exact ⟨g1, g2, by simp [g3]⟩

/-- The signer hash of the joint program reads a base input with no seed. -/
theorem jointSignerImpl_input (r : RightStart) (b : BaseKey) (seed seed' : Digest) :
    jointSignerImpl r (.inr (b.input seed)) = jointSignerImpl r (.inr (b.input seed')) := by
  simp only [jointSignerImpl, baseParts_input]

/-- Two keys with the same public parameter and chain starts have the same derivations.

The derivations are over the signer hash of the joint program. -/
theorem prf_jointSignerHash (r : RightStart) (key key' : IdealKey)
    (hstart : key'.start = key.start) (hparam : key'.publicParam = key.publicParam) :
    key'.prf (fun x => simulateQ (jointSignerHash r) (Unforgeability.H x)) =
      key.prf (fun x => simulateQ (jointSignerHash r) (Unforgeability.H x)) := by
  funext publicParam a suffix
  cases a with
  | rnd layer e =>
      have hx : ∀ seed : Digest, simulateQ (jointSignerHash r)
          (Unforgeability.H (thInput publicParam (.rnd layer e) (seed.toArray ++ suffix))) =
            simulateQ (jointSignerHash r)
              (Unforgeability.H (thInput publicParam (.rnd layer e)
                ((⟨0, 0⟩ : Digest).toArray ++ suffix))) := by
        intro seed
        have := jointSignerImpl_input r (publicParam, layer, e, suffix) seed ⟨0, 0⟩
        simp only [BaseKey.input, baseInput] at this
        simp [jointSignerHash, Unforgeability.H, Unforgeability.queryH, HashSig.queryLanes,
          HashSig.oracleHash, this]
      simp only [IdealKey.prf, hx]
  | _ => simp [IdealKey.prf, hstart, hparam]

theorem searchOfKey_map_monad {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m]
    [LawfulMonad m'] (φ : ∀ {β : Type}, m β → m' β)
    (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
    (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
    (H : Array UInt64 → m Hash.Keccak.Lanes4) (key : IdealKey) (e : LeafIndex) (message : Message) :
    φ (searchOfKey H key e message) = searchOfKey (fun x => φ (H x)) key e message := by
  simp only [searchOfKey, map_bind, randomizerBase_map_monad φ map_pure map_bind,
    findCodeword_map_monad φ map_pure map_bind, prf_map_monad φ map_pure]

/-- The search of the joint program reads no seed.

Over its signer hash, the search with the key of the joint start is the search with the true seeds.
-/
theorem simulateQ_jointSignerImpl_search (r : RightStart) (seeds : SeedTable) (e : LeafIndex)
    (message : Message) :
    simulateQ (jointSignerImpl r)
        (liftM (searchOfKey Unforgeability.H r.key e message) :
          OracleComp XmssSecurity.OracleWorld (Option Found)) =
      simulateQ (jointSignerHash r)
        (searchOfKey Unforgeability.H (r.withSeeds seeds).key e message) := by
  have hlift : ∀ key : IdealKey, simulateQ (jointSignerImpl r)
      (liftM (searchOfKey Unforgeability.H key e message) :
        OracleComp XmssSecurity.OracleWorld (Option Found)) =
      simulateQ (jointSignerHash r) (searchOfKey Unforgeability.H key e message) := fun key => by
    rw [← liftComp_eq_liftM]
    exact QueryImpl.simulateQ_liftComp_right_eq_of_apply _ _ (fun _ => rfl) _
  have hmap := fun key => searchOfKey_map_monad (fun oa => simulateQ (jointSignerHash r) oa)
    (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f) Unforgeability.H key e message
  rw [hlift, hmap, hmap]
  simp only [searchOfKey, prf_jointSignerHash r (r.withSeeds seeds).key r.key rfl rfl]
  rfl

end LeanXmssStaged

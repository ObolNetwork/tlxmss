module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Links

/-!
# The probes of a seed, on the handlers of the first lane

The left side is the right-hand program of the first lane with the seeded start.

The right side is the joint program, whose start has no seed.

An own hash call at a base input or a commitment input gives a joint hit, or equal replies.

The caches then stay aligned.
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
  RightState rightSignerImpl rightBindingDraws rightAnswer rightImpl searchOfKey rightSignerHash
  mergedCausal)
open XmssSecurity.CappedChain (GlobalChainValueIndex GlobalCausalHashState GlobalFirstLaneWorld
  globalFirstLaneOracleExecution)

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## The relation of the two states -/

/-- The state of the first lane and the state of the joint program agree up to the seeds.

The public parts are equal, and the cache of the first lane is `merged`. -/
def CacheAligned (k : IdealKey) (p : PublicParam) (w : Option Words) (left : RightState)
    (right : JointState) : Prop :=
  left.bound = right.right.bound ∧ left.found = right.right.found ∧ left.log = right.right.log ∧
    left.causal = mergedCausal k p w right.right.causal right.derived

/-- Each seed that the joint program has from a reveal is the seed of the table. -/
def OpenedTrue (seeds : SeedTable) (right : JointState) : Prop :=
  ∀ i v, right.opened i = some v → v = seeds i

theorem rightSignerImpl_withSeeds (r : RightStart) (seeds : SeedTable) :
    rightSignerImpl (r.withSeeds seeds) = rightSignerImpl r := by
  funext t
  refine StateT.ext fun st => ?_
  cases t with
  | inl n => rw [CappedChain.rightSignerImpl.eq_1, CappedChain.rightSignerImpl.eq_1]
  | inr x =>
      rcases hcache : st.cache x with _ | o
      · have hleaf' : ∀ v, XmssSecurity.encodingInputLeafIndex? r.view.secretKey.parameter x = v →
            XmssSecurity.encodingInputLeafIndex?
              (r.withSeeds seeds).view.secretKey.parameter x = v := fun _ h => h
        rcases hleaf : XmssSecurity.encodingInputLeafIndex? r.view.secretKey.parameter x with _ | l
        · rw [CappedChain.rightSignerImpl_fresh _ x st hcache (hleaf' _ hleaf),
            CappedChain.rightSignerImpl_fresh r x st hcache hleaf]
        · rw [CappedChain.rightSignerImpl_encoding _ x st l hcache (hleaf' _ hleaf),
            CappedChain.rightSignerImpl_encoding r x st l hcache hleaf]
      · rw [CappedChain.rightSignerImpl_cached _ x st o hcache,
          CappedChain.rightSignerImpl_cached r x st o hcache]

/-! ## The search names only the true seed -/

/-- A hash of the scheme with the genuine payload is no stray input. -/
theorem not_strayInput_of_genuine (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) (hside : GenuinePayload key address payload) :
    ¬ StrayInput key (Hash.Keccak.lanesBytes (thInput publicParam address payload)) := by
  rintro (⟨p, e, seed, h⟩ | ⟨k, seed, h, hne⟩)
  · exact commitmentInput_ne_thInput p publicParam e seed address payload h.symm
  · obtain ⟨p', l, e, suffix⟩ := k
    obtain ⟨-, haddress, hpayload⟩ := thInput_inj (Hash.Keccak.lanesBytes_injective h)
    obtain ⟨suffix', hsuffix⟩ := hside l e haddress
    subst haddress
    have hsize : (key.seed l e).toArray.size = seed.toArray.size := by
      simp [Hash.Keccak.Lanes2.toArray]
    obtain ⟨hseed, -⟩ := Array.append_inj (hsuffix.symm.trans hpayload) hsize
    refine hne ?_
    cases hs : key.seed l e
    cases seed
    rw [hs] at hseed
    simpa [Hash.Keccak.Lanes2.toArray] using hseed.symm

open Classical in
/-- The search of a key calls no commitment input, and a base input only with its seed. -/
theorem noStray_searchOfKey (key : IdealKey) (e : LeafIndex) (message : Message) :
    IsQueryBoundP (searchOfKey Unforgeability.H key e message :
      OracleComp XmssSecurity.HashSpec _) (StrayInput key) 0 :=
  isQueryBoundP_bind_zero _ _
    (genuineCalls_randomizerBase StrayInput
      (fun key publicParam address payload => not_strayInput_of_genuine key publicParam address
        payload) _ _ _ _ _) fun _ =>
    genuineCalls_findCodeword StrayInput
      (fun key publicParam address payload => not_strayInput_of_genuine key publicParam address
        payload) _ _ _ _ _ _ _ _

/-! ## The draws of a request -/

/-- The draws of a request couple. The first lane draws with the seeded start on `merged`.

The joint program draws with its own start on the public cache and the private table. -/
theorem jointBindingDraws_couples (r : RightStart) (seeds : SeedTable) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest) (q : RequestA)
    (s : RightState) (causal : GlobalCausalHashState) (derived : BaseKey → Option HashOutput) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain) ((simulateQ (rightSignerImpl r)
        (rightBindingDraws (r.withSeeds seeds) s q)).run
          (mergedCausal (r.withSeeds seeds).key p w causal derived))).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) ((simulateQ (jointSignerImpl r)
        (rightBindingDraws r s q)).run (causal, derived))).run)
      (fun a b => a.1.1 = b.1.1 ∧
        a.1.2 = mergedCausal (r.withSeeds seeds).key p w b.1.2.1 b.1.2.2 ∧
        b.2 = a.2.map (ObservedAction.reindex Sum.inl)) := by
  have hsearch : ∀ (e : LeafIndex) (m : Message),
      RelTriple
        ((simulateQ (eagerTraceImpl chain) ((simulateQ (rightSignerImpl r)
          (liftM (searchOfKey Unforgeability.H (r.withSeeds seeds).key e m) :
            OracleComp XmssSecurity.OracleWorld (Option Found))).run
            (mergedCausal (r.withSeeds seeds).key p w causal derived))).run)
        ((simulateQ (eagerTraceImpl (jointTable chain seeds)) ((simulateQ (jointSignerImpl r)
          (liftM (searchOfKey Unforgeability.H r.key e m) :
            OracleComp XmssSecurity.OracleWorld (Option Found))).run (causal, derived))).run)
        (fun a b => a.1.1 = b.1.1 ∧
          a.1.2 = mergedCausal (r.withSeeds seeds).key p w b.1.2.1 b.1.2.2 ∧
          b.2 = a.2.map (ObservedAction.reindex Sum.inl)) := fun e m => by
    rw [CappedChain.simulateQ_rightSigner_liftM, simulateQ_jointSignerImpl_search r seeds]
    exact jointSigner_run_step r seeds p w chain _ (noStray_searchOfKey _ e m) causal derived
  have hdraw : ∀ (e : LeafIndex) (m : Message) (f : Option Found →
        (Xmss.LeafIndex → Option Xmss.Message) × (Xmss.LeafIndex → Option Found)),
      RelTriple
        ((simulateQ (eagerTraceImpl chain) ((simulateQ (rightSignerImpl r)
          (f <$> (liftM (searchOfKey Unforgeability.H (r.withSeeds seeds).key e m) :
            OracleComp XmssSecurity.OracleWorld (Option Found)))).run
            (mergedCausal (r.withSeeds seeds).key p w causal derived))).run)
        ((simulateQ (eagerTraceImpl (jointTable chain seeds)) ((simulateQ (jointSignerImpl r)
          (f <$> (liftM (searchOfKey Unforgeability.H r.key e m) :
            OracleComp XmssSecurity.OracleWorld (Option Found)))).run (causal, derived))).run)
        (fun a b => a.1.1 = b.1.1 ∧
          a.1.2 = mergedCausal (r.withSeeds seeds).key p w b.1.2.1 b.1.2.2 ∧
          b.2 = a.2.map (ObservedAction.reindex Sum.inl)) := fun e m f => by
    rw [simulateQ_map, simulateQ_map, StateT.run_map, StateT.run_map, eagerTrace_run_map,
      eagerTrace_run_map]
    refine relTriple_map (relTriple_post_mono (hsearch e m) ?_)
    rintro a b ⟨h1, h2, h3⟩
    exact ⟨congrArg f h1, h2, h3⟩
  have hpure : ∀ v : (Xmss.LeafIndex → Option Xmss.Message) × (Xmss.LeafIndex → Option Found),
      RelTriple
        ((simulateQ (eagerTraceImpl chain) ((simulateQ (rightSignerImpl r)
          (pure v : OracleComp XmssSecurity.OracleWorld _)).run
            (mergedCausal (r.withSeeds seeds).key p w causal derived))).run)
        ((simulateQ (eagerTraceImpl (jointTable chain seeds)) ((simulateQ (jointSignerImpl r)
          (pure v : OracleComp XmssSecurity.OracleWorld _)).run (causal, derived))).run)
        (fun a b => a.1.1 = b.1.1 ∧
          a.1.2 = mergedCausal (r.withSeeds seeds).key p w b.1.2.1 b.1.2.2 ∧
          b.2 = a.2.map (ObservedAction.reindex Sum.inl)) := fun v => by
    rw [simulateQ_pure, simulateQ_pure, StateT.run_pure, StateT.run_pure, simulateQ_pure,
      simulateQ_pure, WriterT.run_pure', WriterT.run_pure']
    exact relTriple_pure_pure ⟨rfl, rfl, rfl⟩
  have hcase : ∀ (e : LeafIndex) (m : Message) (q : RequestA),
      (∀ start : RightStart, rightBindingDraws start s q =
        if (s.bound e).any (· != m) ∨ s.bound e = some m then pure (s.bound, s.found)
        else (fun f => (Function.update s.bound e (some m), Function.update s.found e f)) <$>
          liftM (searchOfKey Unforgeability.H start.key e m)) →
      RelTriple
        ((simulateQ (eagerTraceImpl chain) ((simulateQ (rightSignerImpl r)
          (rightBindingDraws (r.withSeeds seeds) s q)).run
            (mergedCausal (r.withSeeds seeds).key p w causal derived))).run)
        ((simulateQ (eagerTraceImpl (jointTable chain seeds)) ((simulateQ (jointSignerImpl r)
          (rightBindingDraws r s q)).run (causal, derived))).run)
        (fun a b => a.1.1 = b.1.1 ∧
          a.1.2 = mergedCausal (r.withSeeds seeds).key p w b.1.2.1 b.1.2.2 ∧
          b.2 = a.2.map (ObservedAction.reindex Sum.inl)) := fun e m q hq => by
    rw [hq, hq]
    by_cases h : (s.bound e).any (· != m) ∨ s.bound e = some m
    · rw [ite_eq_left h, ite_eq_left h]
      exact hpure _
    · rw [ite_eq_right h, ite_eq_right h]
      exact hdraw e m _
  cases q with
  | opening e m => exact hcase e m _ fun _ => rfl
  | sign e m => exact hcase e m _ fun _ => rfl
  | tree b => exact hpure _
  | find e m => exact hpure _

/-! ## The probe -/

theorem simHash_eta (h : SimHash) : (⟨h.cache, h.derived⟩ : SimHash) = h := rfl

theorem withHash_causal (right : JointState) (h : SimHash) :
    (right.withHash h).right.causal = right.right.causal.setCache h.cache := rfl

theorem withHash_derived (right : JointState) (h : SimHash) :
    (right.withHash h).derived = h.derived := rfl

theorem mergedCausal_withHash (k : IdealKey) (p : PublicParam) (w : Option Words)
    (right : JointState) (h : SimHash) :
    mergedCausal k p w (right.withHash h).right.causal (right.withHash h).derived =
      right.right.causal.setCache (merged k p w h) := by
  rw [withHash_causal, withHash_derived, mergedCausal, setCache_cache, setCache_setCache,
    simHash_eta]

/-- An own hash call at a base input with a wrong seed reads the public cache in the joint world.

It makes no action, after the reveal of its index. -/
theorem jointPublic_step (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    (chain : GlobalChainValueIndex → XmssSecurity.Digest) (t : SeedTable) (b : BaseKey)
    (d : Digest) (hwrong : d ≠ k.seed b.2.1 b.2.2.1) :
    RelTriple ((XmssSecurity.HashSpec.randomOracle (b.input d)).run (merged k p w h))
      ((simulateQ (eagerTraceImpl (jointTable chain t))
        (liftSeed ((publicHash (b.input d)).run h))).run)
      (fun x y => x.1 = y.1.1 ∧ x.2 = merged k p w y.1.2 ∧ y.2 = []) := by
  obtain ⟨W, hW, hR⟩ := publicHash_step k p w h t (b.input d) fun h' => by
    rw [merged_base k p w h' (commitmentParts_input b d) (baseParts_input b d)]
    exact ite_eq_right_of_eq_false _ _ (eq_false hwrong)
  rw [run_liftSeed, hW, hR, Functor.map_map]
  exact relTriple_map_same W _ _ _ fun z => ⟨rfl, rfl, rfl⟩

/-- A base probe couples, or the joint world has a hit.

The joint program guesses the seed once before its reveal, and reads the private table after it. -/
theorem jointOwnHash_base_couples (r : RightStart) (seeds : SeedTable) (p : PublicParam)
    (w : Option Words) (chain : GlobalChainValueIndex → XmssSecurity.Digest) (b : BaseKey)
    (d : Digest) (left : RightState) (right : JointState) (pre : ActionTrace JointIndex)
    (haligned : CacheAligned (r.withSeeds seeds).key p w left right)
    (hopened : OpenedTrue seeds right)
    (hpre : right.opened (seedIndex b.2.1 b.2.2.1) = none →
      ∀ v, ObservedAction.chain (.reveal (Sum.inr (seedIndex b.2.1 b.2.2.1)) v) ∉ pre) :
    RelTriple
      -- The first lane answers the own hash call with the seeded start.
      ((simulateQ (eagerTraceImpl chain)
        ((rightImpl (r.withSeeds seeds) (.inl (.inr (b.input d)))).run left)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointOwnHash r (b.input d) right)).run)
      -- With the true seed before its reveal, the joint trace has a hit.
      (fun a c => CombinedHit (jointTable chain seeds) (pre ++ c.2) ∨
        -- Else the replies are equal and the caches stay aligned.
        (a.1.1 = c.1.1 ∧ CacheAligned (r.withSeeds seeds).key p w a.1.2 c.1.2 ∧
          c.1.2.opened = right.opened ∧ a.2 = [] ∧
          -- The joint trace is empty or the one guess.
          (c.2 = [] ∨
            c.2 = [.chain (.probe (Sum.inr (seedIndex b.2.1 b.2.2.1)) (seedBits d))]))) := by
  obtain ⟨hbound, hfound, hlog, hcausal⟩ := haligned
  have hseed : ∀ l e, (r.withSeeds seeds).key.seed l e = ofDigestLanes (seeds (seedIndex l e)) :=
    fun _ _ => rfl
  have hcache : left.causal.cache = merged (r.withSeeds seeds).key p w right.hash := by
    rw [hcausal, mergedCausal_cache]
    rfl
  have hstate : ∀ h : SimHash, CacheAligned (r.withSeeds seeds).key p w
      { left with causal := left.causal.setCache (merged (r.withSeeds seeds).key p w h) }
      (right.withHash h) := fun h => ⟨hbound, hfound, hlog, by
        rw [hcausal, mergedCausal_withHash, mergedCausal, setCache_setCache]⟩
  have hleft : (simulateQ (eagerTraceImpl chain)
      ((rightImpl (r.withSeeds seeds) (.inl (.inr (b.input d)))).run left)).run =
      (fun z => ((z.1, { left with causal := left.causal.setCache z.2 }),
        ([] : ActionTrace GlobalChainValueIndex))) <$>
        (XmssSecurity.HashSpec.randomOracle (b.input d)).run
          (merged (r.withSeeds seeds).key p w right.hash) := by
    rw [CappedChain.rightImpl.eq_1, StateT.run,
      CappedChain.globalFirstLaneOracleExecution_of_not_keygenAddressed (r.withSeeds seeds)
        left.causal (CappedChain.not_keygenAddressed_baseInput _ b d),
      eagerTrace_run_map, eagerTrace_run_map, simulate_eagerTrace_liftProbComp, hcache]
    simp only [Functor.map_map]
  rw [hleft, jointOwnHash_base r right (commitmentParts_input b d) (baseParts_input b d)]
  unfold jointNamed onSeedHash
  rcases hop : right.opened (seedIndex b.2.1 b.2.2.1) with _ | v
  · simp only
    rw [show liftSeed (probeQuery (seedIndex b.2.1 b.2.2.1) (seedBits d) >>= fun _ =>
        (publicHash (b.input d)).run right.hash) = jointProbe b d right.hash from rfl,
      eagerTrace_run_map]
    by_cases hd : d = (r.withSeeds seeds).key.seed b.2.1 b.2.2.1
    · refine relTriple_post_mono (relTriple_prod (P := fun _ => True)
        (Q := fun y => CombinedHit (jointTable chain seeds) (pre ++ y.2))
        (fun _ _ => trivial) ?_) fun _ _ hy => Or.inl hy.2
      intro y hy
      rw [jointProbe_run] at hy
      simp only [support_map, Set.mem_image] at hy
      obtain ⟨_, ⟨z, -, rfl⟩, rfl⟩ := hy
      subst hd
      exact jointProbe_hit _ chain seeds hseed b pre _ (hpre hop)
    · refine relTriple_map (relTriple_post_mono
        (jointProbe_step _ p w right.hash chain seeds b d hd) ?_)
      rintro x y ⟨h1, h2, h3⟩
      refine Or.inr ⟨h1, ?_, rfl, rfl, Or.inr h3⟩
      rw [h2]
      exact hstate _
  · have hv : v = seeds (seedIndex b.2.1 b.2.2.1) := hopened _ _ hop
    subst hv
    simp only
    by_cases hd : ofDigestLanes (seeds (seedIndex b.2.1 b.2.2.1)) = d
    · rw [ite_eq_left hd, eagerTrace_run_map]
      have hd' : d = (r.withSeeds seeds).key.seed b.2.1 b.2.2.1 := hd.symm
      subst hd'
      refine relTriple_map (relTriple_post_mono
        (jointKnown_step _ p w right.hash chain seeds b) ?_)
      rintro x y ⟨h1, h2, h3⟩
      refine Or.inr ⟨h1, ?_, rfl, rfl, Or.inl h3⟩
      rw [h2]
      exact hstate _
    · rw [ite_eq_right hd, eagerTrace_run_map]
      refine relTriple_map (relTriple_post_mono
        (jointPublic_step _ p w right.hash chain seeds b d fun h => hd (h.trans (hseed _ _)).symm)
        ?_)
      rintro x y ⟨h1, h2, h3⟩
      refine Or.inr ⟨h1, ?_, rfl, rfl, Or.inl h3⟩
      rw [h2]
      exact hstate _

/-! ## The commitment-shaped probe -/

/-- An own hash call that `merged` reads from the public cache reads the public cache.

In the joint world, it makes no action. -/
theorem jointPublicHash_step (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    (chain : GlobalChainValueIndex → XmssSecurity.Digest) (t : SeedTable) (x : HashInput)
    (hx : ∀ h' : SimHash, merged k p w h' x = h'.cache x) :
    RelTriple ((XmssSecurity.HashSpec.randomOracle x).run (merged k p w h))
      ((simulateQ (eagerTraceImpl (jointTable chain t)) (liftSeed ((publicHash x).run h))).run)
      (fun a b => a.1 = b.1.1 ∧ a.2 = merged k p w b.1.2 ∧ b.2 = []) := by
  obtain ⟨W, hW, hR⟩ := publicHash_step k p w h t x hx
  rw [run_liftSeed, hW, hR, Functor.map_map]
  exact relTriple_map_same W _ _ _ fun z => ⟨rfl, rfl, rfl⟩

/-- A guess of a seed, then a call of the public cache, in the joint world. -/
theorem jointGuessHash_run (h : SimHash) (chain : GlobalChainValueIndex → XmssSecurity.Digest)
    (t : SeedTable) (x : HashInput) (i : SI) (v : BitVec 128) :
    (simulateQ (eagerTraceImpl (jointTable chain t))
      (liftSeed (probeQuery i v >>= fun _ => (publicHash x).run h))).run =
      (fun z => (z.1, ObservedAction.chain (.probe (Sum.inr i) v) ::
        z.2.map (ObservedAction.reindex Sum.inr))) <$>
        (simulateQ (eagerTraceImpl t) ((publicHash x).run h)).run := by
  rw [run_liftSeed, simulateQ_bind, WriterT.run_bind']
  simp [probeQuery, eagerTraceImpl, eagerImpl, traceFragment, WriterT.run_tell,
    ObservedAction.reindex, Prod.map]

/-- A commitment-shaped probe couples, or the joint world has a hit.

It is the base probe with the planted word of the commitment in place of the private table. -/
theorem jointOwnHash_commitment_couples (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → XmssSecurity.Digest) (publicParam : PublicParam) (e : UInt32)
    (d : Digest) (left : RightState) (right : JointState) (pre : ActionTrace JointIndex)
    (haligned : CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords)
      left right)
    (hopened : OpenedTrue seeds right)
    (hpre : right.opened (seedIndex .bottom e) = none →
      ∀ v, ObservedAction.chain (.reveal (Sum.inr (seedIndex .bottom e)) v) ∉ pre) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain)
        ((rightImpl (r.withSeeds seeds) (.inl (.inr (commitmentInput publicParam e d)))).run
          left)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds))
        (jointOwnHash r (commitmentInput publicParam e d) right)).run)
      (fun a c => CombinedHit (jointTable chain seeds) (pre ++ c.2) ∨
        (a.1.1 = c.1.1 ∧
          CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords) a.1.2
            c.1.2 ∧
          c.1.2.opened = right.opened ∧ a.2 = [] ∧
          (c.2 = [] ∨ c.2 = [.chain (.probe (Sum.inr (seedIndex .bottom e)) (seedBits d))]))) := by
  obtain ⟨hbound, hfound, hlog, hcausal⟩ := haligned
  set k := (r.withSeeds seeds).key with hk
  set x := commitmentInput publicParam e d with hxdef
  have hparts : commitmentParts x = some (publicParam, e, d) :=
    commitmentParts_commitmentInput publicParam e d
  have hcache : left.causal.cache = merged k r.key.publicParam (some r.commitmentWords)
      right.hash := by
    rw [hcausal, mergedCausal_cache]
    rfl
  have hstate : ∀ h : SimHash, CacheAligned k r.key.publicParam (some r.commitmentWords)
      { left with causal := left.causal.setCache (merged k r.key.publicParam
        (some r.commitmentWords) h) } (right.withHash h) := fun h => ⟨hbound, hfound, hlog, by
        rw [hcausal, mergedCausal_withHash, mergedCausal, setCache_setCache]⟩
  have hleft : (simulateQ (eagerTraceImpl chain)
      ((rightImpl (r.withSeeds seeds) (.inl (.inr x))).run left)).run =
      (fun z => ((z.1, { left with causal := left.causal.setCache z.2 }),
        ([] : ActionTrace GlobalChainValueIndex))) <$>
        (XmssSecurity.HashSpec.randomOracle x).run
          (merged k r.key.publicParam (some r.commitmentWords) right.hash) := by
    rw [CappedChain.rightImpl.eq_1, StateT.run,
      CappedChain.globalFirstLaneOracleExecution_of_not_keygenAddressed (r.withSeeds seeds)
        left.causal (CappedChain.not_keygenAddressed_commitmentInput _ publicParam e d),
      eagerTrace_run_map, eagerTrace_run_map, simulate_eagerTrace_liftProbComp, hcache]
    simp only [Functor.map_map]
    rfl
  have hplain : ¬ (publicParam = r.key.publicParam ∧ d = k.seed .bottom e) →
      ∀ h' : SimHash, merged k r.key.publicParam (some r.commitmentWords) h' x = h'.cache x :=
    fun hne h' => by
      rw [merged_commitment _ _ _ _ hparts]
      exact ite_eq_right_of_eq_false _ _ (eq_false hne)
  rw [hleft, jointOwnHash_commitment r right hparts]
  unfold jointNamed onSeedHash
  rcases hop : right.opened (seedIndex .bottom e) with _ | v
  · simp only
    rw [eagerTrace_run_map]
    by_cases hd : d = k.seed .bottom e
    · refine relTriple_post_mono (relTriple_prod (P := fun _ => True)
        (Q := fun y => CombinedHit (jointTable chain seeds) (pre ++ y.2))
        (fun _ _ => trivial) ?_) fun _ _ hy => Or.inl hy.2
      intro y hy
      rw [jointGuessHash_run] at hy
      simp only [support_map, Set.mem_image] at hy
      obtain ⟨_, ⟨z, -, rfl⟩, rfl⟩ := hy
      have hhit : ∀ post, CombinedHit (jointTable chain seeds) (pre ++
          ObservedAction.chain (.probe (Sum.inr (seedIndex .bottom e))
            (seedBits (k.seed .bottom e))) :: post) := fun post =>
        combinedHit_of_probeHitAt ⟨pre, Sum.inr (seedIndex .bottom e), post, by
          rw [show k.seed .bottom e = ofDigestLanes (seeds (seedIndex .bottom e)) from rfl,
            seedBits_ofDigestLanes]
          rfl, hpre hop⟩
      rw [hd]
      exact hhit _
    · rw [jointGuessHash_run]
      obtain ⟨W, hW, hR⟩ := publicHash_step k r.key.publicParam (some r.commitmentWords)
        right.hash seeds x (hplain fun h => hd h.2)
      rw [hW, hR, Functor.map_map, Functor.map_map, Functor.map_map]
      refine relTriple_map_same W _ _ _ fun z => Or.inr ⟨rfl, ?_, rfl, rfl, Or.inr rfl⟩
      exact hstate _
  · have hv : v = seeds (seedIndex .bottom e) := hopened _ _ hop
    subst hv
    simp only
    by_cases hd : ofDigestLanes (seeds (seedIndex .bottom e)) = d
    · rw [ite_eq_left hd]
      have hd' : d = k.seed .bottom e := hd.symm
      by_cases hp : publicParam = r.key.publicParam
      · have hknown : merged k r.key.publicParam (some r.commitmentWords) right.hash x =
            some (r.commitmentWords e.toFin) := by
          rw [merged_commitment _ _ _ _ hparts]
          exact ite_eq_left ⟨hp, hd'⟩
        rw [jointWord, ite_eq_left hp, QueryImpl.withCaching_run_some _ hknown]
        simp only [StateT.run_pure, map_pure, simulateQ_pure, WriterT.run_pure', liftSeed, reindex]
        refine relTriple_pure_pure (Or.inr ⟨rfl, ?_, rfl, rfl, Or.inl rfl⟩)
        exact hstate right.hash
      · rw [jointWord, ite_eq_right hp, eagerTrace_run_map]
        refine relTriple_map (relTriple_post_mono (jointPublicHash_step _ _ _ right.hash chain
          seeds x (hplain fun h => hp h.1)) ?_)
        rintro a b ⟨h1, h2, h3⟩
        refine Or.inr ⟨h1, ?_, rfl, rfl, Or.inl h3⟩
        rw [h2]
        exact hstate _
    · rw [ite_eq_right hd, eagerTrace_run_map]
      refine relTriple_map (relTriple_post_mono (jointPublicHash_step _ _ _ right.hash chain
        seeds x (hplain fun h => hd (h.2.symm ▸ rfl))) ?_)
      rintro a b ⟨h1, h2, h3⟩
      refine Or.inr ⟨h1, ?_, rfl, rfl, Or.inl h3⟩
      rw [h2]
      exact hstate _

end LeanXmssStaged

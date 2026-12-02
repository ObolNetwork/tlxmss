module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedSteps

/-!
# The finish contract from the step contracts

The check of the forgery is a program of coins and own hash calls, so the step contracts couple it.

The check of an opening is one own hash call at its commitment input.

The final probes read the cache at an encoding input, where the two caches agree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open XmssSecurity (Digest HashSpec OracleWorld PublicParameter)
open XmssSecurity.FirstLaneOracleSimulation (ActionTrace ObservedAction CombinedHit eagerTraceImpl)
open XmssSecurity.CappedChain
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-! ## The final probes -/

/-- The merged cache is the public cache at an encoding input. -/
theorem merged_encodingInput (k : IdealKey) (p : Xmss.PublicParam) (w : Option Words)
    (h : SimHash) (parameter : PublicParameter) (leafIndex : XmssSecurity.LeafIndex)
    (payload : XmssSecurity.Message × XmssSecurity.Randomness) :
    merged k p w h (XmssSecurity.Concrete.CacheView.encodingInput parameter leafIndex payload) =
      h.cache (XmssSecurity.Concrete.CacheView.encodingInput parameter leafIndex payload) := by
  have hleaf := XmssSecurity.encodingInputLeafIndex?_encodingInput parameter leafIndex payload
  refine merged_plain k p w h ?_ ?_
  · by_contra hc
    rw [encodingInputLeafIndex?_eq_none_of_not_keygenAddressed
      (not_keygenAddressed_of_seedShaped parameter (Or.inl (Option.ne_none_iff_isSome.1 hc)))]
      at hleaf
    cases hleaf
  · by_contra hb
    rw [encodingInputLeafIndex?_eq_none_of_not_keygenAddressed
      (not_keygenAddressed_of_seedShaped parameter (Or.inr (Option.ne_none_iff_isSome.1 hb)))]
      at hleaf
    cases hleaf

/-- The final probes of the middle program on the merged cache are those on the public cache. -/
theorem rightProbes_merged (r : RightStart) (seeds : SeedTable) (k : IdealKey)
    (p : Xmss.PublicParam) (w : Option Words) (h : SimHash)
    (y : SufCma.Forgery Xmss.Message AnswerA) (won : Bool) :
    rightProbes (r.withSeeds seeds) (merged k p w h) y won = rightProbes r h.cache y won := by
  have hhash : ∀ (parameter : PublicParameter) (leafIndex : XmssSecurity.LeafIndex)
      (payload : XmssSecurity.Message × XmssSecurity.Randomness),
      XmssSecurity.Concrete.CacheView.encodingHash (merged k p w h) parameter leafIndex payload =
        XmssSecurity.Concrete.CacheView.encodingHash h.cache parameter leafIndex payload :=
    fun parameter leafIndex payload => by
      rw [XmssSecurity.Concrete.CacheView.encodingHash,
        XmssSecurity.Concrete.CacheView.encodingHash, XmssSecurity.Concrete.CacheView.digestAt,
        XmssSecurity.Concrete.CacheView.digestAt, merged_encodingInput]
  have hfun : XmssSecurity.Concrete.CacheView.encodingHash (merged k p w h) =
      XmssSecurity.Concrete.CacheView.encodingHash h.cache :=
    funext fun parameter => funext fun leafIndex => funext fun payload =>
      hhash parameter leafIndex payload
  delta rightProbes
  rw [hfun, RightStart.withSeeds_view]

/-! ## The check on the state of the middle program -/

/-- The oracle of the middle program: its coins and its own hash calls. -/
def rightOracle (r : RightStart) :
    QueryImpl OracleWorld (StateT RightState (OracleComp GlobalFirstLaneWorld)) :=
  fun t => rightImpl r (.inl t)

/-- A coin or an own hash call of the middle program is the first lane call on the hash state.
-/
theorem rightOracle_run (r : RightStart) (t : OracleWorld.Domain) (s : RightState) :
    (rightOracle r t).run s = (fun x => (x.1, { s with causal := x.2 })) <$>
      (globalFirstLaneVerifierImpl r.view r.edgeHigh t).run s.causal := by
  rw [rightOracle, rightImpl.eq_1]
  rfl

/-- A program of coins and hash calls on the middle program state is the program on the hash state.

The other parts of the state stay the same. -/
theorem simulateQ_rightOracle_run (r : RightStart) {β : Type} (oa : OracleComp OracleWorld β) :
    ∀ s : RightState, (simulateQ (rightOracle r) oa).run s =
      (fun z => (z.1, { s with causal := z.2 })) <$>
        (simulateQ (globalFirstLaneVerifierImpl r.view r.edgeHigh) oa).run s.causal := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro s
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind t k ih =>
      intro s
      simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, map_bind, bind_map_left]
      rw [rightOracle_run, bind_map_left]
      exact bind_congr fun a => ih _ _

/-- The finish of the middle program is the check on its own oracle, with the result assembled.
-/
theorem eagerTrace_rightFinishOf (r : RightStart) (chain : GlobalChainValueIndex → Digest)
    (pk : PublicKeyA) (y : SufCma.Forgery Xmss.Message AnswerA × List Event) (s : RightState) :
    (simulateQ (eagerTraceImpl chain) (rightFinishOf r pk Prod.fst y s)).run =
      (fun z => (((((y.1, s.log), z.1.1), y), z.1.2), z.2)) <$>
        (simulateQ (eagerTraceImpl chain) ((simulateQ (rightOracle r)
          (SufCma.checkForgery schemeEager pk (y.1, s.log))).run s)).run := by
  rw [simulateQ_rightOracle_run, eagerTrace_run_map, Functor.map_map]
  unfold rightFinishOf rightFinish
  rw [eagerTrace_run_map, eagerTrace_run_map, Functor.map_map]

/-- The finish of the joint program is the check on its own oracle, with the result assembled.
-/
theorem eagerTrace_jointFinish (r : RightStart) (table : JointIndex → Digest) (pk : PublicKeyA)
    (y : SufCma.Forgery Xmss.Message AnswerA × List Event) (s : JointState) :
    (simulateQ (eagerTraceImpl table) (jointFinish r pk y s)).run =
      (fun z => ((((y, s.right.log), z.1.1), z.1.2), z.2)) <$>
        (simulateQ (eagerTraceImpl table) ((simulateQ (jointOracle r)
          (SufCma.checkForgery schemeEager pk (y.1, s.right.log))).run s)).run := by
  unfold jointFinish checkTraced
  rw [eagerTrace_run_map]

/-- A program on a handler with a state is the program with a trace of events, without the trace.
-/
theorem run_simulateQ_eq_traced {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ β : Type} (event : (t : spec.Domain) → spec.Range t → List Event)
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (prog : OracleComp spec β) (s : σ) :
    (simulateQ impl prog).run s = (fun z => (z.1.1, z.2)) <$>
      (simulateQ impl ((simulateQ ((QueryImpl.id' spec).withTraceAppend event) prog).run)).run
        s := by
  have h : Prod.fst <$> (simulateQ ((QueryImpl.id' spec).withTraceAppend event) prog).run =
      prog := by
    rw [QueryImpl.fst_map_run_withTraceAppend, simulateQ_id']
  conv_lhs => rw [← h]
  rw [simulateQ_map, StateT.run_map]

/-- A program of coins and own hash calls couples, from the step contracts.

The joint trace has a hit, or the results are equal and the final states are aligned. -/
theorem relTriple_oracle_of_steps {r : RightStart} {seeds : SeedTable}
    {chain : GlobalChainValueIndex → Digest} (h : ∀ t, StepCouples r seeds chain t) {β : Type}
    (prog : OracleComp OracleWorld β) (left : RightState) (right : JointState)
    (middle : ActionTrace GlobalChainValueIndex) (joint : ActionTrace JointIndex)
    (haligned : Aligned r seeds left right middle joint) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain)
        ((simulateQ (rightOracle (r.withSeeds seeds)) prog).run left)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds))
        ((simulateQ (jointOracle r) prog).run right)).run)
      (fun a c => CombinedHit (jointTable chain seeds) (joint ++ c.2) ∨
        (a.1.1 = c.1.1 ∧ Aligned r seeds a.1.2 c.1.2 (middle ++ a.2) (joint ++ c.2))) := by
  rw [run_simulateQ_eq_traced (fun _ _ => []) (rightOracle (r.withSeeds seeds)),
    run_simulateQ_eq_traced (fun _ _ => []) (jointOracle r), eagerTrace_run_map,
    eagerTrace_run_map]
  refine relTriple_map (relTriple_post_mono (relTriple_traced_of_step
    (rightOracle (r.withSeeds seeds)) (jointOracle r) (fun _ _ => [])
    (fun left right middle joint _ => Aligned r seeds left right middle joint)
    (fun t left right middle joint _ haligned => ?_) prog left right middle joint [] haligned) ?_)
  · have hstep := h (.inl t) left right middle joint haligned
    rw [jointImpl.eq_1] at hstep
    refine relTriple_post_mono hstep ?_
    rintro a c (hhit | ⟨hreply, hkept⟩)
    · exact Or.inl hhit
    · exact Or.inr ⟨hreply, hkept.aligned⟩
  · rintro a c (hhit | ⟨hresult, haligned'⟩)
    · exact Or.inl hhit
    · exact Or.inr ⟨congrArg Prod.fst hresult, haligned'⟩

/-! ## The finish contract -/

/-- A map of one hash call on a handler with a state is the step of the handler. -/
theorem run_simulateQ_map_hashQuery {ι' : Type} {spec' : OracleSpec ι'} {σ β : Type}
    (impl : QueryImpl (unifSpec + XmssSecurity.HashSpec) (StateT σ (OracleComp spec')))
    (x : HashSig.HashInput) (f : HashSig.HashOutput → β) (s : σ) :
    (simulateQ impl (f <$> (liftM ((unifSpec + XmssSecurity.HashSpec).query (.inr x)) :
      OracleComp (unifSpec + XmssSecurity.HashSpec) HashSig.HashOutput))).run s =
      (fun z => (f z.1, z.2)) <$> (impl (.inr x)).run s := by
  rw [simulateQ_map, StateT.run_map, simulateQ_query, StateT.run_map, Functor.map_map]
  rfl

/-- The final probes of aligned states are equal. -/
theorem resultProbes_eq_of_aligned {r : RightStart} {seeds : SeedTable} {sa : RightState}
    {sc : JointState} {middle : ActionTrace GlobalChainValueIndex}
    {joint : ActionTrace JointIndex} (haligned : Aligned r seeds sa sc middle joint)
    (y : SufCma.Forgery Xmss.Message AnswerA × List Event) (log : SLog) (won : Bool) :
    rightResultProbes (r.withSeeds seeds) (((y.1, log), won), sa) =
      jointResultProbes r (((y, log), won), sc) := by
  show rightProbes (r.withSeeds seeds) sa.causal.cache y.1 won =
    rightProbes r sc.right.causal.cache y.1 won
  rw [haligned.cache.2.2.2, mergedCausal_cache]
  exact rightProbes_merged r seeds _ _ _ ⟨sc.right.causal.cache, sc.derived⟩ y.1 won

/-- The finish contract holds, from the step contracts.

The check of an opening is one own hash call at its commitment input. -/
theorem finishCouples_of_steps {r : RightStart} {seeds : SeedTable}
    {chain : GlobalChainValueIndex → Digest} (h : ∀ t, StepCouples r seeds chain t) :
    FinishCouples r seeds chain := by
  intro pk y left right middle joint haligned
  have hlog : left.log = right.right.log := haligned.cache.2.2.1
  rw [eagerTrace_rightFinishOf, eagerTrace_jointFinish, ← hlog]
  -- With the true seed of a key with no reveal, the check of an opening is a hit.
  --
  -- After a reveal, the log has the same opening, so the check fails.
  by_cases hopening : ∃ e d, y.1.signature = .opening e d
  · obtain ⟨e, d, hsig⟩ := hopening
    rw [checkForgery_opening pk y.1 left.log e d hsig, run_simulateQ_map_hashQuery,
      run_simulateQ_map_hashQuery, eagerTrace_run_map, eagerTrace_run_map, Functor.map_map,
      Functor.map_map]
    have hstep := h (.inl (.inr (commitmentInput pk.publicKey.publicParam e d))) left right middle
      joint haligned
    rw [jointImpl.eq_1] at hstep
    refine relTriple_map (relTriple_post_mono hstep ?_)
    rintro ⟨⟨oa, sa⟩, ta⟩ ⟨⟨oc, sc⟩, tc⟩ (hhit | ⟨hreply, hkept⟩)
    · exact Or.inl hhit
    · dsimp only at hreply hkept ⊢
      subst hreply
      refine Or.inr ⟨rfl, rfl, hkept.aligned.embeds,
        resultProbes_eq_of_aligned hkept.aligned y left.log _, ?_⟩
      rintro ⟨hwon, e', hsig'⟩
      have hsame : AnswerA.opening e d =
          AnswerA.opening e' ((r.withSeeds seeds).key.seed .bottom e') := hsig.symm.trans hsig'
      injection hsame with he hd
      subst he hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwon
      obtain ⟨⟨-, hfresh⟩, hmessage, -⟩ := hwon
      have hopened := hkept.unguessed _ oa (seedIndex .bottom e) (List.mem_singleton.2 rfl)
        (.inl ⟨pk.publicKey.publicParam, e, rfl, rfl⟩)
      obtain ⟨m, hm⟩ := haligned.logged e hopened
      exact hfresh ⟨⟨.opening e m, some (.opening e _)⟩, hm, hmessage.symm, by rw [hsig]⟩
  · refine relTriple_map (relTriple_post_mono
      (relTriple_oracle_of_steps h _ left right middle joint haligned) ?_)
    rintro ⟨⟨wa, sa⟩, ta⟩ ⟨⟨wc, sc⟩, tc⟩ (hhit | ⟨hresult, haligned'⟩)
    · exact Or.inl hhit
    · dsimp only at hresult haligned' ⊢
      subst hresult
      exact Or.inr ⟨rfl, rfl, haligned'.embeds,
        resultProbes_eq_of_aligned haligned' y left.log _,
        fun ⟨_, e, hsig⟩ => hopening ⟨e, _, hsig⟩⟩

end LeanXmssStaged.CappedChain

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepOpening
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepTree

/-!
# Proofs: the adaptive step by request kind

Each kind of call couples, with the ledger. The `sign` step follows from `SignatureAgrees`. The full
step also uses `TreeDataAgrees` for `tree`.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.materializePrecomputation Concrete.precomputedSignWithEncoding Digest
    Encoding FirstLaneOracleSimulation.ActionTrace
    FirstLaneOracleSimulation.ActionTrace.chainActions_append
    FirstLaneOracleSimulation.ActionTrace.encodingActions
    FirstLaneOracleSimulation.ActionTrace.encodingActions_append
    FirstLaneOracleSimulation.eagerTraceImpl FirstLaneOracleSimulation.hazardCount
    FirstLaneOracleSimulation.hazardCount_append HashSpec LeafIndex OracleWorld Randomness
    SigningCacheTrace encodingInputLeafIndex? encodingInputLeafIndex?_encodingInput
    exists_encodingInput_of_encodingInputLeafIndex?_eq_some topKeyOf)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- A `sign` couples, with the ledger. -/
def SignStepCoupling : Prop :=
  ∀ (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA) (initial : StateE)
    (r : RightStart) (used : ℕ) (e : Xmss.LeafIndex) (m : Xmss.Message) (left : CountState)
    (right : RightState) (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
    RightRelLedger v table pk initial r left right trace →
    FirstLaneOracleSimulation.hazardCount trace ≤ used →
    RelTriple ((countImpl v (.inr (.sign e m))).run left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((rightImpl r (.inr (.sign e m))).run right)).run)
      (StepPostLedger v table pk initial r used (.inr (.sign e m)) trace)

/-- The signature of the view is the signature of the right-hand program.

The reveals hold the table at the coordinates of `rightSignIndices`. -/
def SignatureAgrees : Prop :=
  ∀ (v : View) (table : GlobalChainValueIndex → Digest) (r : RightStart)
    (revealed : GlobalChainValueIndex → Option Digest) (e : LeafIndex) (ρ : Randomness)
    (encoding : Encoding),
    ProgrammedGlobalChainKeygenBaseHighStableRelation v ((r.view, table), r.edgeHigh) →
    v ∈ support trajectoryProgrammedGlobalChainKeygen →
    r.view ∈ support trajectoryProgrammedGlobalChainKeygen →
    (r.view.secretKey.topSigned (topKeyOf e)).isSome →
    (∀ index ∈ rightSignIndices r e encoding, revealed index = some (table index)) →
    Concrete.precomputedSignWithEncoding (Concrete.materializePrecomputation v.cache v.secretKey)
      e ρ encoding = rightSignature r revealed e ρ encoding

/-- A coupling with a computation of one result holds on the support of the other side. -/
theorem relTriple_pure_left {α β : Type} {a : α} {ob : ProbComp β} {R : α → β → Prop}
    (h : ∀ b ∈ support ob, R a b) : RelTriple (pure a : ProbComp α) ob R :=
  relTriple_symm (relTriple_pure_right h)

/-- A `sign` at a new binding writes the entry of its search. The signer after the search
reads only the cache, so the cache after the request is the cache after the search. -/
theorem ledgerRequest_sign_new {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} (hs : SourceAt v pk initial st c l)
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen) {e : Xmss.LeafIndex}
    {m : Xmss.Message} {x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec}
    (hnone : st.bound e = none) (hx : x ∈ support ((ledgerRequest v st (.sign e m)).run c)) :
    x.1.2 = [searchedEntry v e m (x.1.1.2.found e) c x.2] ∧
      x.1.1.2.bound e = some m ∧ ∃ next : StateE,
        (next, x.2) ∈ support ((simulateQ HashSpec.romImpl
          (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) :
            OracleComp OracleWorld StateE)).run c) := by
  have hnew : newBinding st (.sign e m) = some (e, m) := by simp [newBinding, hnone]
  have hr : st.refuses e m = false := by simp [StateA.refuses, hnone]
  unfold ledgerRequest at hx
  split at hx
  · rename_i e' m' h
    rw [hnew] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [StateT.run_bind, StateT.run_get, pure_bind, mem_support_bind_iff,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨next, post⟩, hnext, ⟨reply, c₂⟩, hreply, rfl⟩ := hx
    simp only [afterBinding, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hreply
    obtain ⟨y, hy, hpair⟩ := hreply
    obtain ⟨-, hresolves⟩ := run_hash_resolves _ c _ hnext
    have hbound := bindWith_bound st e m post next hresolves
    have hopen := (sourceStepAt_opening e m v pk initial st c l hs
      ((some (.opening e (st.key.seed .bottom e)), next), post) (by
        rw [schemeEager_sign_opening st e m hr]
        simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image]
        exact ⟨(next, post), hnext, rfl⟩)).2
    obtain ⟨hpost, -, -⟩ := signAfterSearch v pk initial next post _ hopen hv e m hbound y hy
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hpair
    exact ⟨by rw [hpost], hbound, next, by rw [hpost]; exact hnext⟩
  · rename_i h
    rw [hnew] at h
    cases h

/-- A coupling of a mapped computation with a bound computation, step by step. -/
theorem relTriple_map_bind {α β γ δ : Type} {oa : ProbComp α} {ob : ProbComp β} {f : α → γ}
    {g : β → ProbComp δ} {R : α → β → Prop} {S : γ → δ → Prop} (h : RelTriple oa ob R)
    (hg : ∀ a b, R a b → RelTriple (pure (f a) : ProbComp γ) (g b) S) :
    RelTriple (f <$> oa) (ob >>= g) S := by
  rw [map_eq_bind_pure_comp]
  exact relTriple_bind h hg

/-- A `sign` couples, with the ledger, from the agreement of the two views at a signature. -/
theorem signStepCoupling (hsig : SignatureAgrees) : SignStepCoupling := by
  intro v table pk initial r used e m left right trace hrel hcount
  obtain ⟨⟨hstart, hbound, hfound, hlog, hparam, hseed⟩, hledger, hlinked⟩ := hrel
  have h1 := ordinaryStepAt_sign e m v ((r.view, table), r.edgeHigh) pk initial left.1.1 left.2
    left.1.2.1 ⟨right.causal, trace.chainActions⟩ hstart
  have h2 := relTriple_of_map_left
    (fun x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec =>
      (x.1.1, x.2)) h1 (ledgerRequest_erase v left.1.1 (.sign e m) left.2)
  obtain ⟨hproj, hsupp⟩ := bindingProjects r table right left.1.1 (.sign e m) hbound hfound
    hparam hseed
  have h3 := relTriple_trans_map
    (fun y : StateE × QueryCache HashSpec => ((y.1.bound, y.1.found), y.2))
    (fun x : (((Xmss.LeafIndex → Option Xmss.Message) × (Xmss.LeafIndex → Option Found)) ×
      GlobalCausalHashState) × FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex =>
        (x.1.1, x.1.2.cache)) h2 hproj
  rw [countImpl_request, rightImpl_request, rightAnswer.eq_4, simulateQ_bind, WriterT.run_bind',
    map_bind]
  refine relTriple_map_bind h3 fun l z hpost => relTriple_pure_left fun w hw => ?_
  obtain ⟨mm, ⟨⟨hb, hf, hreply, -, hstep⟩, hl⟩, hfg, hz⟩ := hpost
  obtain ⟨hchain, hzero, hcausal⟩ := hsupp z hz
  have hmm : mm.1.bound = z.1.1.1 ∧ mm.1.found = z.1.1.2 ∧ mm.2 = z.1.2.cache := by
    simp only [Prod.mk.injEq] at hfg
    exact ⟨congrArg Prod.fst hfg.1, congrArg Prod.snd hfg.1, hfg.2⟩
  have hkey : l.1.1.2.key = left.1.1.key := hstep.1.2.2.1.trans hstart.1.2.2.1.symm
  have hP : r.view.secretKey.parameter = v.secretKey.parameter :=
    programmedGlobal_secretKey_parameter_eq v _ hstart.2.1 hstart.2.2.1 hstart.2.2.2.1
  have hTop : v.secretKey.topSigned = r.view.secretKey.topSigned := hstart.2.1.1.1.1.2.2.1
  obtain ⟨-, -, -, -, hbefore, -⟩ := hstart.2.2.2.2.1
  obtain ⟨-, -, -, -, hafter, -⟩ := hstep.2.2.2.2.1
  have hafterCache : ∀ u, GlobalSigningComparableHashInput v.secretKey.parameter u →
      l.2 u = z.1.2.cache u := by
    intro u hu
    rw [hafter.1 u hu]
    simp only [signStepNext]
    rw [(globalIndicesRevealResult_cache _ _ _).1, ← hmm.2.2]
    rfl
  have hcomparable : ∀ u e', encodingInputLeafIndex? v.secretKey.parameter u = some e' →
      GlobalSigningComparableHashInput v.secretKey.parameter u := by
    intro u e' hu
    obtain ⟨⟨message, randomness⟩, hinput⟩ :=
      exists_encodingInput_of_encodingInputLeafIndex?_eq_some _ u e' hu
    exact ⟨e', message, randomness, hinput.symm⟩
  have hlinkedNew : EncodingLinked v.secretKey (left.1.2.2 ++ l.1.2) l.2
      (trace ++ z.2).encodingActions := by
    rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
    cases hbe : left.1.1.bound e with
    | some m₀ =>
        obtain ⟨-, ⟨-, hnil, -, -⟩ | ⟨e', m', -, -, hnew, -⟩⟩ := mem_support_ledgerRequest hl
        · have hdraws :
              rightBindingDraws r right (.sign e m) = pure (right.bound, right.found) := by
            have hbe' : right.bound e = some m₀ := hbound ▸ hbe
            by_cases hm : m₀ = m
            · subst hm
              simp [rightBindingDraws, hbe']
            · simp [rightBindingDraws, hbe', hm]
          rw [hdraws] at hz
          simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          rw [hnil]
          simp only [List.append_nil, List.empty_eq,
            FirstLaneOracleSimulation.ActionTrace.encodingActions, List.filterMap_nil]
          refine hlinked.congr_cache fun u e' hu => ?_
          rw [hafterCache u (hcomparable u e' hu), hbefore.1 u (hcomparable u e' hu)]
        · simp [newBinding, hbe] at hnew
    | none =>
        obtain ⟨hentries, hboundNew, next, hsearch⟩ :=
          ledgerRequest_sign_new hstart.1 hstart.2.2.1 hbe hl
        have hbeR : right.bound e = none := hbound ▸ hbe
        have hdraws : rightBindingDraws r right (.sign e m) =
            (fun f => (Function.update right.bound e (some m), Function.update right.found e f)) <$>
              liftM (searchOfKey Xmss.Unforgeability.H r.key e m) := by
          simp [rightBindingDraws, hbeR]
        have hparamV : toDigest left.1.1.key.publicParam = v.secretKey.parameter := by
          rw [hstart.1.2.2.1]
          exact hstart.1.2.2.2.2.1
        rw [hentries]
        refine hlinked.bind _ rfl ?_ ?_ (fun _ _ => rfl) ?_ ?_
        · intro hmem
          obtain ⟨b, hb', hleafb⟩ := List.mem_map.1 hmem
          obtain ⟨e'', hleaf'', hsome⟩ := hledger.2.2.1 b hb'
          have he : e = e'' := toLeafIndex_injective (hleafb.symm.trans hleaf'')
          subst he
          rw [hbe] at hsome
          cases hsome
        · intro u e' hu hne
          exact bindWith_otherLeaf v.secretKey.parameter left.1.1 e m hparamV left.2 _ hsearch u e'
            hu hne
        · intro signature hsignature hnoneSel
          change (l.1.1.2.found e).map _ = some signature at hsignature
          cases hfe : l.1.1.2.found e with
          | none => rw [hfe] at hsignature; cases hsignature
          | some f =>
              rw [hfe, Option.map_some, Option.some.injEq] at hsignature
              subst hsignature
              have hres := hstep.1.2.2.2.2.2.2.2.2.1 e m hboundNew
              rw [hfe] at hres
              have hPl : l.1.1.2.key.publicParam = ofParam v.secretKey.parameter := by
                rw [hkey, ← hparamV]
                exact (ofDigest_toDigest _).symm
              obtain ⟨o, ho⟩ := cached_of_search (st := l.1.1.2.toStateA) hPl hres
              simp only [searchedEntry] at hnoneSel ⊢
              have hu := hcomparable _ _ (encodingInputLeafIndex?_encodingInput _ (toLeafIndex e)
                (toMessage m, toRandomness f.1))
              have hRnone := (hbefore.1 _ hu).symm.trans hnoneSel
              have hRsome := (hafterCache _ hu).symm.trans ho
              obtain ⟨before, after, hsuffix⟩ := rightSigner_run_newEncoding r table _
                right.causal z hz _ (toLeafIndex e) o
                (by rw [hP]; exact encodingInputLeafIndex?_encodingInput _ _ _) hRnone hRsome
              exact ⟨o, before, after, ho, hsuffix⟩
        · rw [hdraws] at hz
          simp only [simulateQ_map, StateT.run_map, WriterT.run_map, support_map,
            Set.mem_image] at hz
          obtain ⟨z', hz', rfl⟩ := hz
          exact rightSearch_validSigns r table e m right.causal z' hz'
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨w', ⟨w'', hw'', rfl⟩, rfl⟩ := hw
  have hz12 : z.1.2 = right.causal.setCache mm.2 := hcausal.trans (by rw [← hmm.2.2])
  have finish : ∀ (reply : AdversarySpec.Range (.inr (.sign e m))) (F : List GlobalChainValueIndex)
      (C : GlobalCausalHashState), l.1.1.1 = reply →
      StepStart v ((r.view, table), r.edgeHigh) pk initial l.1.1.2 l.2
        (left.1.2.1 ++ [⟨.sign e m, l.1.1.1⟩])
          ⟨C, trace.chainActions ++ globalIndicesRevealTrace table F⟩ →
      StepPostLedger v table pk initial r used (.inr (.sign e m)) trace
        (l.1.1.1, (l.1.1.2, left.1.2.1 ++ [⟨.sign e m, l.1.1.1⟩], left.1.2.2 ++ l.1.2), l.2)
        ((reply, (⟨z.1.1.1, z.1.1.2, right.log ++ [⟨.sign e m, reply⟩], C⟩ : RightState)),
          z.2 ++ liftGlobalChainTrace (globalIndicesRevealTrace table F)) := by
    intro reply F C hrep hss
    refine Or.inl ⟨hrep, ⟨⟨?_, hb.trans hmm.1, hf.trans hmm.2.1, ?_,
      by rw [hkey]; exact hparam, by rw [hkey]; exact hseed⟩,
      hledger.request hstart.2.2.1 (.sign e m) l hl, ?_⟩, ?_⟩
    · rw [FirstLaneOracleSimulation.ActionTrace.chainActions_append,
        FirstLaneOracleSimulation.ActionTrace.chainActions_append, hchain,
        liftGlobalChainTrace_chainActions, List.nil_append]
      exact hss
    · change left.1.2.1 ++ _ = right.log ++ _
      rw [show left.1.2.1 = right.log from hlog, hrep]
    · rw [← List.append_assoc, FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
        encodingActions_liftGlobalChainTrace, List.append_nil]
      exact hlinkedNew
    · rw [← List.append_assoc, FirstLaneOracleSimulation.hazardCount_append,
        FirstLaneOracleSimulation.hazardCount_append, hzero,
        hazardCount_liftGlobalChainTrace_reveal]
      simpa [stepCost] using hcount
  have hnoneStep : l.1.1.1 = none → StepStart v ((r.view, table), r.edgeHigh) pk initial
      l.1.1.2 l.2 (left.1.2.1 ++ [⟨.sign e m, l.1.1.1⟩]) ⟨z.1.2, trace.chainActions ++ []⟩ := by
    intro hnone
    have h := hstep
    simp only [signStepNext, hnone, signReleaseIndices, List.filter_nil,
      globalIndicesRevealResult, globalIndicesRevealTrace] at h
    rw [hz12, hnone]
    exact h
  by_cases hcond : (right.bound e).any (· != m) = true ∨
      (r.view.secretKey.topSigned (topKeyOf (toLeafIndex e))).isNone = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hw''
    simp only [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hw''
    subst hw''
    have hnone : l.1.1.1 = none := by
      rw [show l.1.1.1 = OrdinaryReply v left.1.1 mm.1 (.sign e m) from hreply]
      have hbound' : left.1.1.bound = right.bound := hbound
      rcases hcond with h | h
      · simp [OrdinaryReply, StateA.refuses, hbound', h]
      · simp [OrdinaryReply, hTop, h]
    exact finish none [] z.1.2 hnone (hnoneStep hnone)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hw''
    cases hfz : z.1.1.2 e with
    | none =>
        simp only [hfz, simulateQ_pure, WriterT.run_pure', support_pure,
          Set.mem_singleton_iff] at hw''
        subst hw''
        have hnone : l.1.1.1 = none := by
          rw [show l.1.1.1 = OrdinaryReply v left.1.1 mm.1 (.sign e m) from hreply]
          simp [OrdinaryReply, hmm.2.1, hfz]
        exact finish none [] z.1.2 hnone (hnoneStep hnone)
    | some f =>
        let enc : Encoding := fun k => f.2[k.val]
        let F := (rightSignIndices r (toLeafIndex e) enc).filter
          fun index => (z.1.2.revealed index).isNone
        let R := globalIndicesRevealResult table F z.1.2
        simp only [hfz, simulateQ_bind, simulate_eagerTrace_revealNew, simulateQ_pure,
          WriterT.run_bind', WriterT.run_pure', pure_bind, map_pure, support_pure,
          Set.mem_singleton_iff, List.empty_eq] at hw''
        subst hw''
        have hcond' := not_or.1 hcond
        have hreplyL : l.1.1.1 = some (.signature (ofSignature (toLeafIndex e)
            (Concrete.precomputedSignWithEncoding
              (Concrete.materializePrecomputation v.cache v.secretKey) (toLeafIndex e)
              (toRandomness f.1) enc))) := by
          have hbound' : left.1.1.bound = right.bound := hbound
          rw [show l.1.1.1 = OrdinaryReply v left.1.1 mm.1 (.sign e m) from hreply]
          simp only [OrdinaryReply, StateA.refuses, hbound', hTop, hmm.2.1, hfz]
          simp only [Bool.not_eq_true] at hcond'
          simp [hcond'.1, hcond'.2]
          rfl
        have hrev : ∀ index ∈ rightSignIndices r (toLeafIndex e) enc,
            R.revealed index = some (table index) := by
          intro index hmem
          by_cases hidx : (z.1.2.revealed index).isNone
          · exact globalIndicesRevealResult_revealed_of_mem table F z.1.2 index
              (List.mem_filter.2 ⟨hmem, by simpa using hidx⟩)
          · rw [globalIndicesRevealResult_revealed_of_not_mem table F z.1.2 index
              fun h => hidx (by simpa using (List.mem_filter.1 h).2)]
            obtain ⟨value, hvalue⟩ := Option.ne_none_iff_exists'.mp (by simpa using hidx)
            rw [hvalue]
            exact congrArg some (hbefore.2.2.2.2 index value (by rw [← hvalue, hz12]; rfl)).symm
        have hagree := hsig v table r R.revealed (toLeafIndex e) (toRandomness f.1) enc hstart.2.1
          hstart.2.2.1 hstart.2.2.2.1 (Option.isSome_iff_ne_none.mpr (by simpa using hcond'.2)) hrev
        obtain ⟨hboundNew, -⟩ := signReply_selected hstart.1 hstart.2.2.1 e m (l.1.1, l.2)
          (mem_support_ledgerRequest hl).1 _ hreplyL
        have hres := hstep.1.2.2.2.2.2.2.2.2.1 e m hboundNew
        rw [show l.1.1.2.found e = some f from (hf.trans hmm.2.1) ▸ hfz] at hres
        have hPl : l.1.1.2.key.publicParam = ofParam v.secretKey.parameter := by
          rw [hkey, hstart.1.2.2.1, ← hstart.1.2.2.2.2.1]
          exact (ofDigest_toDigest _).symm
        have hdecode := decode_of_search (st := l.1.1.2.toStateA) hPl hres
        have hindices : signReleaseIndices l.2 v.secretKey (.sign e m) l.1.1.1 =
            rightSignIndices r (toLeafIndex e) enc := by
          rw [hreplyL]
          simp only [signReleaseIndices, toSignature_ofSignature]
          rw [show (Concrete.precomputedSignWithEncoding
            (Concrete.materializePrecomputation v.cache v.secretKey) (toLeafIndex e)
            (toRandomness f.1) enc).randomness = toRandomness f.1 from rfl, hdecode, hTop]
          rfl
        simp only [Prod.map, List.append_nil]
        refine finish _ F R (hreplyL.trans (by rw [hagree]; rfl)) ?_
        have h := hstep
        simp only [signStepNext, hindices] at h
        rw [← hz12] at h
        exact h

/-- The adaptive step couples, from the `sign` step and the agreement at a tree. -/
theorem rightStepCouplingLedger_of (htree : TreeDataAgrees) (hsign : SignStepCoupling) :
    RightStepCouplingLedger := by
  intro v table pk initial r used input left right trace hrel hcount
  rcases input with t | q
  · exact rightStep_oracle v table pk initial r used t left right trace hrel hcount
  · cases q with
    | tree b => exact rightStep_tree htree v table pk initial r used b left right trace hrel hcount
    | opening e m =>
        exact rightStep_opening v table pk initial r used e m left right trace hrel hcount
    | find e m => exact rightStep_find v table pk initial r used e m left right trace hrel hcount
    | sign e m => exact hsign v table pk initial r used e m left right trace hrel hcount

/-- The adaptive step couples, from the agreement of the two views at a tree and at a
signature. -/
theorem rightStepCouplingLedger_of_agrees (htree : TreeDataAgrees) (hsig : SignatureAgrees) :
    RightStepCouplingLedger :=
  rightStepCouplingLedger_of htree (signStepCoupling hsig)

end LeanXmssStaged.CappedChain

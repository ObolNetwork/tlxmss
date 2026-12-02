module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepBinding
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointOpening

/-!
# Proofs: the adaptive step at an `opening`

The instrumented signer couples with the draws of `bindingDraws` by `ordinaryStepAt_opening`, and
the binding of the right-hand program has those draws by `bindingProjects`.
A new binding writes its entry on the left and makes its sign attempts on the right.
The trial-loop summary keeps the encoding clause.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Digest FirstLaneOracleSimulation.ActionTrace
    FirstLaneOracleSimulation.ActionTrace.chainActions_append
    FirstLaneOracleSimulation.ActionTrace.encodingActions
    FirstLaneOracleSimulation.ActionTrace.encodingActions_append
    FirstLaneOracleSimulation.eagerTraceImpl FirstLaneOracleSimulation.hazardCount
    FirstLaneOracleSimulation.hazardCount_append HashSpec OracleWorld SigningCacheTrace
    encodingInputLeafIndex? encodingInputLeafIndex?_encodingInput
    exists_encodingInput_of_encodingInputLeafIndex?_eq_some
    relTriple_of_evalDist_map_eq_with_support_general relTriple_trans_exists)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## Couplings through projections -/

/-- A coupling with a computation whose projection has the law of a projection of a third. -/
theorem relTriple_trans_map {α β γ δ : Type} {oa : ProbComp α} {ob : ProbComp β}
    {oc : ProbComp γ} {R : α → β → Prop} (f : β → δ) (g : γ → δ) (h : RelTriple oa ob R)
    (hmap : g <$> oc =ᵈ f <$> ob) :
    RelTriple oa oc (fun a c => ∃ b, R a b ∧ f b = g c ∧ c ∈ support oc) := by
  classical
  have h2 := relTriple_of_evalDist_map_eq_with_support_general ob oc f g hmap.symm
  refine relTriple_post_mono (relTriple_trans_exists h h2) ?_
  rintro a c ⟨b, hR, hfg, -, hc⟩
  exact ⟨b, hR, hfg, hc⟩

/-- A coupling with a projection of a computation, on the left. -/
theorem relTriple_of_map_left {α β γ : Type} {oa : ProbComp α} {ob : ProbComp β}
    {oc : ProbComp γ} {R : γ → β → Prop} (f : α → γ) (h : RelTriple oc ob R)
    (hmap : f <$> oa = oc) : RelTriple oa ob (fun a b => R (f a) b ∧ a ∈ support oa) := by
  classical
  have h1 := relTriple_of_evalDist_map_eq_with_support_general oa oc f id
    (EvalDistEq.of_eq (by rw [id_map, hmap]))
  refine relTriple_post_mono (relTriple_trans_exists h1 h) ?_
  rintro a b ⟨c, ⟨hfc, ha, -⟩, hR⟩
  exact ⟨by rw [hfc]; exact hR, ha⟩

/-! ## A new binding on the left -/

/-- An `opening` at a new binding writes the entry of its search. The cache after the request
is the cache after the search. -/
theorem ledgerRequest_opening_new {v : View} {st : StateE} {e : Xmss.LeafIndex}
    {m : Xmss.Message} {c : QueryCache HashSpec}
    {x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec}
    (hnone : st.bound e = none) (hx : x ∈ support ((ledgerRequest v st (.opening e m)).run c)) :
    x.1.2 = [searchedEntry v e m (x.1.1.2.found e) c x.2] ∧
      (x.1.1.2, x.2) ∈ support ((simulateQ HashSpec.romImpl
        (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) :
          OracleComp OracleWorld StateE)).run c) := by
  have hnew : newBinding st (.opening e m) = some (e, m) := by simp [newBinding, hnone]
  unfold ledgerRequest at hx
  split at hx
  · rename_i e' m' h
    rw [hnew] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [StateT.run_bind, StateT.run_get, pure_bind, mem_support_bind_iff,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨next, post⟩, hnext, ⟨reply, c₂⟩, hreply, rfl⟩ := hx
    simp only [afterBinding, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hreply
    obtain ⟨rfl, rfl⟩ := hreply
    exact ⟨rfl, hnext⟩
  · rename_i h
    rw [hnew] at h
    cases h

/-! ## `opening` -/

/-- An `opening` couples, with the ledger. -/
theorem rightStep_opening (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (used : ℕ) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (left : CountState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hrel : RightRelLedger v table pk initial r left right trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple ((countImpl v (.inr (.opening e m))).run left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((rightImpl r (.inr (.opening e m))).run right)).run)
      (StepPostLedger v table pk initial r used (.inr (.opening e m)) trace) := by
  obtain ⟨⟨hstart, hbound, hfound, hlog, hparam, hseed⟩, hledger, hlinked⟩ := hrel
  have h1 := ordinaryStepAt_opening e m v ((r.view, table), r.edgeHigh) pk initial left.1.1 left.2
    left.1.2.1 ⟨right.causal, trace.chainActions⟩ hstart
  have h2 := relTriple_of_map_left
    (fun x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec =>
      (x.1.1, x.2)) h1
    (ledgerRequest_erase v left.1.1 (.opening e m) left.2)
  obtain ⟨hproj, hsupp⟩ := bindingProjects r table right left.1.1 (.opening e m) hbound hfound
    hparam hseed
  have h3 := relTriple_trans_map
    (fun y : StateE × QueryCache HashSpec => ((y.1.bound, y.1.found), y.2))
    (fun x : (((Xmss.LeafIndex → Option Xmss.Message) × (Xmss.LeafIndex → Option Found)) ×
      GlobalCausalHashState) × FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex =>
        (x.1.1, x.1.2.cache)) h2 hproj
  rw [countImpl_request, rightImpl_request, rightAnswer.eq_2, bind_pure_comp, simulateQ_map,
    WriterT.run_map, Functor.map_map]
  apply relTriple_map
  refine relTriple_post_mono h3 ?_
  rintro l z ⟨mm, ⟨⟨hb, hf, hreply, -, hstep⟩, hl⟩, hfg, hz⟩
  obtain ⟨hchain, hzero, hcausal⟩ := hsupp z hz
  have hmm : mm.1.bound = z.1.1.1 ∧ mm.1.found = z.1.1.2 ∧ mm.2 = z.1.2.cache := by
    simp only [Prod.mk.injEq] at hfg
    exact ⟨congrArg Prod.fst hfg.1, congrArg Prod.snd hfg.1, hfg.2⟩
  have hreplyEq : l.1.1.1 =
      if (right.bound e).any (· != m) then none else some (.opening e (r.key.seed .bottom e)) := by
    rw [show l.1.1.1 = OrdinaryReply v left.1.1 left.1.1 (.opening e m) from hreply]
    exact (ordinaryReply_opening_find v r left.1.1 left.1.1 right hbound hfound hseed e m).1
  rw [signStepNext_opening] at hstep
  have hstepNew : StepStart v ((r.view, table), r.edgeHigh) pk initial l.1.1.2 l.2
      (left.1.2.1 ++ [⟨.opening e m, l.1.1.1⟩]) ⟨z.1.2, (trace ++ z.2).chainActions⟩ := by
    rw [FirstLaneOracleSimulation.ActionTrace.chainActions_append, hchain, List.append_nil,
      hcausal, ← hmm.2.2]
    exact hstep
  have hkey : l.1.1.2.key = left.1.1.key := hstepNew.1.2.2.1.trans hstart.1.2.2.1.symm
  have hP : r.view.secretKey.parameter = v.secretKey.parameter :=
    programmedGlobal_secretKey_parameter_eq v _ hstart.2.1 hstart.2.2.1 hstart.2.2.2.1
  obtain ⟨-, -, -, -, hbefore, -⟩ := hstart.2.2.2.2.1
  obtain ⟨-, -, -, -, hafter, -⟩ := hstepNew.2.2.2.2.1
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
              rightBindingDraws r right (.opening e m) = pure (right.bound, right.found) := by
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
          rw [hafter.1 u (hcomparable u e' hu), hbefore.1 u (hcomparable u e' hu)]
        · simp [newBinding, hbe] at hnew
    | none =>
        obtain ⟨hentries, hsearch⟩ := ledgerRequest_opening_new hbe hl
        have hbeR : right.bound e = none := hbound ▸ hbe
        have hdraws : rightBindingDraws r right (.opening e m) =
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
          cases hf : l.1.1.2.found e with
          | none => rw [hf] at hsignature; cases hsignature
          | some f =>
              rw [hf, Option.map_some, Option.some.injEq] at hsignature
              subst hsignature
              have hboundNew : l.1.1.2.bound e = some m := by
                obtain ⟨-, ⟨hnew, -⟩ | ⟨e', m', -, -, hnew, -, -, -, hbnew, -⟩⟩ :=
                  mem_support_ledgerRequest hl
                · simp [newBinding, hbe] at hnew
                · simp only [newBinding, hbe, Option.isNone_none, ite_true, Option.some.injEq,
                    Prod.mk.injEq] at hnew
                  obtain ⟨rfl, rfl⟩ := hnew
                  rw [hbnew, Function.update_self]
              have hres := hstepNew.1.2.2.2.2.2.2.2.2.1 e m hboundNew
              rw [hf] at hres
              have hPl : l.1.1.2.key.publicParam = ofParam v.secretKey.parameter := by
                rw [hkey, ← hparamV]
                exact (ofDigest_toDigest _).symm
              obtain ⟨o, ho⟩ := cached_of_search (st := l.1.1.2.toStateA) hPl hres
              simp only [searchedEntry] at hnoneSel ⊢
              have hu := hcomparable _ _ (encodingInputLeafIndex?_encodingInput _ (toLeafIndex e)
                (toMessage m, toRandomness f.1))
              have hRnone := (hbefore.1 _ hu).symm.trans hnoneSel
              have hRsome := (hafter.1 _ hu).symm.trans ho
              obtain ⟨before, after, hsuffix⟩ := rightSigner_run_newEncoding r table _
                right.causal z hz _ (toLeafIndex e) o
                (by rw [hP]; exact encodingInputLeafIndex?_encodingInput _ _ _) hRnone hRsome
              exact ⟨o, before, after, ho, hsuffix⟩
        · rw [hdraws] at hz
          simp only [simulateQ_map, StateT.run_map, WriterT.run_map, support_map,
            Set.mem_image] at hz
          obtain ⟨z', hz', rfl⟩ := hz
          exact rightSearch_validSigns r table e m right.causal z' hz'
  refine Or.inl ⟨hreplyEq, ⟨⟨hstepNew, hb.trans hmm.1, hf.trans hmm.2.1, ?_,
    by rw [hkey]; exact hparam, by rw [hkey]; exact hseed⟩,
    hledger.request hstart.2.2.1 (.opening e m) l hl, hlinkedNew⟩, ?_⟩
  · change left.1.2.1 ++ _ = right.log ++ _
    rw [show left.1.2.1 = right.log from hlog, hreplyEq]
  · rw [FirstLaneOracleSimulation.hazardCount_append, hzero]
    simpa [stepCost] using hcount

end LeanXmssStaged.CappedChain

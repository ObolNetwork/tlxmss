module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointOpening

/-!
# Proofs: a `sign` of the eager signer keeps the start of a step

A `sign` is the search of a new binding, then the signer after its search.
The search makes the same draws on the source cache and on the monitored cache.
The signer after its search draws nothing at a source state, and its signature is the signature of
the model key. This last fact is the named statement `SignAfterSearch`.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.OnlyQueries HashSpec OracleWorld SecretKey relTriple_with_support)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-- At a source state, the signer after its search draws nothing, its reply is `OrdinaryReply`,
and its signature is the signature of the model key. -/
def SignAfterSearch : Prop :=
  ∀ (v : View) (pk : PublicKeyA) (initial st : StateE) (c : QueryCache HashSpec) (l : SLog),
    SourceAt v pk initial st c l → v ∈ support trajectoryProgrammedGlobalChainKeygen →
    ∀ (e : Xmss.LeafIndex) (m : Xmss.Message), st.bound e = some m →
    ∀ x ∈ support ((simulateQ HashSpec.romImpl
        (liftM (signFrom Xmss.Unforgeability.H st.toStateA e (st.found e)) :
          OracleComp OracleWorld (Except Xmss.XmssError Xmss.Signature × Xmss.SecretKey))).run c),
      x.2 = c ∧
        x.1.1.toOption.map .signature = OrdinaryReply v st st (.sign e m) ∧
        SignReplyMatches v c e m (x.1.1.toOption.map .signature)

/-- The eager signer answers a `sign` that it does not refuse by the binding, then the signer after
its search. -/
theorem schemeEager_sign_sign (st : StateE) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (hr : st.refuses e m = false) :
    schemeEager.sign st (.sign e m) =
      (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) : OracleComp OracleWorld StateE) >>=
        fun next => (fun r : Except Xmss.XmssError Xmss.Signature × Xmss.SecretKey =>
          (r.1.toOption.map AnswerA.signature, ({ next with secretKey := r.2 } : StateE))) <$>
          (liftM (signFrom Xmss.Unforgeability.H next.toStateA e (next.found e)) :
            OracleComp OracleWorld (Except Xmss.XmssError Xmss.Signature × Xmss.SecretKey)) := by
  change liftM (answerEager Xmss.Unforgeability.H st (.sign e m)) = _
  simp only [answerEager, answerEagerWith, hr, Bool.false_eq_true, ite_false, liftM_bind,
    liftM_map, bind_pure_comp]

/-- A binding binds its message. -/
theorem bindWith_bound (st : StateE) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (c : QueryCache HashSpec) (next : StateE)
    (h : Resolves c (st.bindWith (search Xmss.Unforgeability.H) e m) next) :
    next.bound e = some m := by
  by_cases hb : st.bound e = some m
  · simp only [StateE.bindWith, hb, ite_true] at h
    rw [← h.pure_inv]
    exact hb
  · rw [bindWith_search_new Xmss.Unforgeability.H st e m hb, map_eq_bind_pure_comp] at h
    obtain ⟨found, -, h⟩ := h.of_bind
    rw [← h.pure_inv]
    simp [StateA.bind]

/-- A coordinate that a request reveals is in the record of the log with its entry. -/
theorem released_of_mem_signReleaseIndices (c : QueryCache HashSpec) (secretKey : SecretKey)
    (l : SLog) (q : RequestA) (reply : Option AnswerA) (index : GlobalChainValueIndex)
    (h : index ∈ signReleaseIndices c secretKey q reply) :
    Released c secretKey (releaseEntries (l ++ [⟨q, reply⟩])) index := by
  cases q with
  | sign e m =>
      cases reply with
      | none => simp [signReleaseIndices] at h
      | some answer =>
          cases answer with
          | signature signature =>
              have hentry : releaseEntries [⟨.sign e m, some (.signature signature)⟩] =
                  [⟨.sign (toLeafIndex e) (toMessage m),
                    some (.signature (toSignature signature))⟩] := by
                simp [releaseEntries]
              rw [releaseEntries_append, hentry]
              simp only [signReleaseIndices, List.mem_append] at h
              refine Or.inr (Or.inr ⟨toLeafIndex e, toMessage m, toSignature signature,
                List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩)
              rcases h with h | h
              · left
                split at h
                · rename_i encoding hdecode
                  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at h
                  exact ⟨encoding, hdecode, h.1, h.2⟩
                · cases h
              · right
                split at h
                · rename_i randomness topEncoding htop
                  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at h
                  exact ⟨randomness, topEncoding, htop, h.1, h.2⟩
                · cases h
          | _ => simp [signReleaseIndices] at h
  | _ => simp [signReleaseIndices] at h

/-- A `sign` of the eager signer keeps the start of a step, if `SignAfterSearch` holds. -/
theorem ordinaryStepAt_sign_of (hafter : SignAfterSearch) (e : Xmss.LeafIndex)
    (m : Xmss.Message) : OrdinaryStepAt (.sign e m) := by
  intro v w pk initial st c l s hstart
  obtain ⟨hsource, hstable, hview, hright, hmonitor, hcovered⟩ := hstart
  have hstep := sourceStepAt_sign e m v pk initial st c l hsource
  have hparam : toDigest st.key.publicParam = v.secretKey.parameter := by
    rw [hsource.2.2.1]
    exact hsource.2.2.2.2.1
  obtain ⟨-, -, -, -, hcausal, -⟩ := id hmonitor
  have hcore : RelTriple
      ((simulateQ HashSpec.romImpl (schemeEager.sign st (.sign e m))).run c)
      ((simulateQ HashSpec.romImpl (bindingDraws st (.sign e m))).run s.causal.cache)
      (fun x y => x.1.2.bound = y.1.bound ∧ x.1.2.found = y.1.found ∧
        x.1.1 = OrdinaryReply v st y.1 (.sign e m) ∧ c ≤ x.2 ∧
        SignReplyMatches v x.2 e m x.1.1 ∧
        GlobalMonitoredFilteredStateRelation v w.1 x.2 ⟨s.causal.setCache y.2, s.trace⟩) := by
    cases hr : st.refuses e m with
    | true =>
        have hsign : schemeEager.sign st (.sign e m) = pure (none, st) := by
          change liftM (answerEager Xmss.Unforgeability.H st (.sign e m)) = _
          simp only [answerEager, answerEagerWith, hr, ite_true]
          rfl
        rw [hsign]
        simp only [bindingDraws, hr, ite_true, simulateQ_pure, StateT.run_pure]
        exact relTriple_pure_pure ⟨rfl, rfl, by simp [OrdinaryReply, hr], le_rfl,
          (fun signature h => by cases h), hmonitor⟩
    | false =>
        have hqueries : Bridge.OnlyQueries
            (fun u => GlobalSigningComparableHashInput v.secretKey.parameter u ∨ v.cache u = none)
            (st.bindWith (search Xmss.Unforgeability.H) e m) := by
          by_cases hb : st.bound e = some m
          · have hbind : st.bindWith (search Xmss.Unforgeability.H) e m = pure st := by
              simp only [StateE.bindWith, hb, ite_true]
            rw [hbind]
            exact .pure st
          · rw [bindWith_search_new Xmss.Unforgeability.H st e m hb]
            exact (search_onlyQueries e m v st.toStateA hview hparam).map _
        have hdraws := relTriple_with_support (relTriple_run_of_onlyQueries _ v.cache hqueries c
          s.causal.cache hcausal.1 hcausal.2.1)
        rw [schemeEager_sign_sign st e m hr]
        simp only [bindingDraws, hr, Bool.false_eq_true, ite_false, simulateQ_bind, StateT.run_bind,
          simulateQ_map, StateT.run_map]
        rw [← bind_pure ((simulateQ HashSpec.romImpl (liftM (st.bindWith
          (search Xmss.Unforgeability.H) e m) : OracleComp OracleWorld StateE)).run
          s.causal.cache)]
        refine relTriple_bind hdraws ?_
        rintro a b ⟨⟨heq, hagrees, hle, hrightLe, hfiltered⟩, ha, -⟩
        obtain ⟨-, hresolves⟩ := run_hash_resolves _ c a ha
        have hbound := bindWith_bound st e m a.2 a.1 hresolves
        have hra : a.1.refuses e m = false := by simp [StateA.refuses, hbound]
        have hopen := (sourceStepAt_opening e m v pk initial st c l hsource
          ((some (.opening e (st.key.seed .bottom e)), a.1), a.2) (by
            rw [schemeEager_sign_opening st e m hr]
            simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image]
            exact ⟨a, ha, rfl⟩)).2
        refine relTriple_post_mono (relTriple_prod
          (P := fun x : (Option AnswerA × StateE) × QueryCache HashSpec =>
            x.2 = a.2 ∧ x.1.2.bound = a.1.bound ∧ x.1.2.found = a.1.found ∧
              x.1.1 = OrdinaryReply v st b.1 (.sign e m) ∧ SignReplyMatches v a.2 e m x.1.1)
          (Q := fun y : StateE × QueryCache HashSpec => y = b) ?_ (by simp)) ?_
        · intro x hx
          simp only [support_map, Set.mem_image] at hx
          obtain ⟨r, hr', rfl⟩ := hx
          obtain ⟨hcache, hreply, hmatch⟩ :=
            hafter v pk initial a.1 a.2 _ hopen hview e m hbound r hr'
          refine ⟨hcache, rfl, rfl, hreply.trans ?_, hmatch⟩
          rw [← heq]
          simp only [OrdinaryReply, hr, hra]
        · rintro x y ⟨⟨hcache, hb, hf, hreply, hmatch⟩, rfl⟩
          rw [hcache]
          exact ⟨hb.trans (congrArg (fun next : StateE => next.bound) heq),
            hf.trans (congrArg StateE.found heq), hreply, hle, hmatch,
            hmonitor.setCache hle hrightLe hagrees hfiltered⟩
  refine relTriple_post_mono (relTriple_with_support hcore) ?_
  rintro x y ⟨⟨hbound, hfound, hreply, hle, hmatch, hrelation⟩, hx, -⟩
  refine ⟨hbound, hfound, hreply, (fun e' m' h => ?_), ?_⟩
  · obtain ⟨rfl, rfl⟩ := RequestA.sign.inj h
    exact hmatch
  · have hold : ∀ index, Released c v.secretKey (releaseEntries l) index →
        Released x.2 v.secretKey (releaseEntries (l ++ [⟨.sign e m, x.1.1⟩])) index := by
      intro index h
      rw [releaseEntries_append]
      exact (Released.mono_cache hle h).mono_log
    have hnew := released_of_mem_signReleaseIndices x.2 v.secretKey l (.sign e m) x.1.1
    refine ⟨(hstep x hx).2, hstable, hview, hright, hrelation.reveal _,
      fun index value hvalue => ?_, fun index value hvalue => ?_⟩
    · simp only [signStepNext] at hvalue
      by_cases hmem : index ∈ (signReleaseIndices x.2 v.secretKey (.sign e m) x.1.1).filter
          fun index => ((s.causal.setCache y.2).revealed index).isNone
      · exact hnew index (List.mem_filter.mp hmem).1
      · rw [globalIndicesRevealResult_revealed_of_not_mem _ _ _ index hmem] at hvalue
        exact hold index (hcovered.1 index value hvalue)
    · simp only [signStepNext] at hvalue
      rcases List.mem_append.mp hvalue with h | h
      · exact hold index (hcovered.2 index value h)
      · exact hnew index (List.mem_filter.mp (mem_of_reveal_mem_globalIndicesRevealTrace h)).1

end LeanXmssStaged.CappedChain

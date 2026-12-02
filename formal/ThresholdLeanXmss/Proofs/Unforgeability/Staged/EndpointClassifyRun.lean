module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointClassify
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSignAfter

/-!
# Proofs: each returned signature of a run is the signature of the model key

A run of the adversary with the eager signer keeps the source relation.
Each signature in its log is the signature of the model key at the codeword of the final cache.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec OracleWorld xmssRom_cache_le)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-- A signature reply keeps its match in each larger cache. -/
theorem SignReplyMatches.mono {v : View} {c c' : QueryCache HashSpec} (hle : c ≤ c')
    {e : Xmss.LeafIndex} {m : Xmss.Message} {reply : Option AnswerA}
    (h : SignReplyMatches v c e m reply) : SignReplyMatches v c' e m reply := by
  intro signature hreply
  obtain ⟨hleaf, htop, encoding, hdecode, hsig⟩ := h signature hreply
  exact ⟨hleaf, htop, encoding, decodeDigest_encodingHash_mono hle _ _ _ _ hdecode, hsig⟩

/-- A `sign` at a source state returns the signature of the model key, at the codeword of the
cache after it. -/
theorem signReplyMatches_of_sourceAt {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} (hsource : SourceAt v pk initial st c l)
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st (.sign e m))).run c)) :
    SignReplyMatches v x.2 e m x.1.1 := by
  cases hr : st.refuses e m with
  | true =>
      have hsign : schemeEager.sign st (.sign e m) = pure (none, st) := by
        change liftM (answerEager Xmss.Unforgeability.H st (.sign e m)) = _
        simp only [answerEager, answerEagerWith, hr, ite_true]
        rfl
      rw [hsign] at hx
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx
      intro signature h
      cases h
  | false =>
      rw [schemeEager_sign_sign st e m hr] at hx
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_map,
        StateT.run_map, support_map, Set.mem_image] at hx
      obtain ⟨a, ha, r, hr', rfl⟩ := hx
      obtain ⟨-, hresolves⟩ := run_hash_resolves _ c a ha
      have hbound := bindWith_bound st e m a.2 a.1 hresolves
      have hopen := (sourceStepAt_opening e m v pk initial st c l hsource
        ((some (.opening e (st.key.seed .bottom e)), a.1), a.2) (by
          rw [schemeEager_sign_opening st e m hr]
          simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image]
          exact ⟨a, ha, rfl⟩)).2
      obtain ⟨hcache, -, hmatch⟩ :=
        signAfterSearch v pk initial a.1 a.2 _ hopen hv e m hbound r hr'
      change SignReplyMatches v r.2 e m _
      rw [hcache]
      exact hmatch

/-- A source state whose returned signatures are signatures of the model key in its cache. -/
def SignedSource (v : View) (pk : PublicKeyA) (initial st : StateE) (c : QueryCache HashSpec)
    (l : SLog) : Prop :=
  SourceAt v pk initial st c l ∧
    ∀ e m t, (⟨.sign e m, some (.signature t)⟩ : (_ : RequestA) × Option AnswerA) ∈ l →
      SignReplyMatches v c e m (some (.signature t))

/-- The signer of the game with the eager scheme. -/
noncomputable abbrev signerImpl :=
  QueryImpl.ofLift OracleWorld (StateT StateE (WriterT SLog (OracleComp OracleWorld))) +
    SufCma.signingOracle schemeEager

/-- A run of the adversary keeps a signed source state. -/
theorem signedSource_run {α : Type} {v : View}
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen) {pk : PublicKeyA} {initial : StateE}
    (oa : OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (st : StateE) (c : QueryCache HashSpec) (l : SLog) (h : SignedSource v pk initial st c l)
    (z : ((α × StateE) × SLog) × QueryCache HashSpec)
    (hz : z ∈ support ((simulateQ HashSpec.romImpl
      ((simulateQ signerImpl oa).run st).run).run c)) :
    SignedSource v pk initial z.1.1.2 z.2 (l ++ z.1.2) := by
  induction oa using OracleComp.inductionOn generalizing st c l z with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      simpa using h
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
        mem_support_bind_iff] at hz
      obtain ⟨⟨⟨⟨a, next⟩, first⟩, c₁⟩, hfirst, hz⟩ := hz
      simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
      obtain ⟨⟨y, c₂⟩, hy, rfl⟩ := hz
      have hle := xmssRom_cache_le _ c _ hfirst
      have hstep : SignedSource v pk initial next c₁ (l ++ first) := by
        rcases t with t | request
        · have hsource := mem_support_of_mem_support_simulateQ_run _ _ _ hfirst
          simp [signerImpl] at hsource
          obtain ⟨hlift, rfl⟩ := hsource
          erw [WriterT.run_monadLift'] at hlift
          obtain ⟨_, -, hpair⟩ := MonadAttach.canReturn_map_iff.mp hlift
          cases hpair
          rw [show (∅ : SLog) = [] from rfl, List.append_nil]
          exact ⟨h.1.mono hle, fun e m s hmem => (h.2 e m s hmem).mono hle⟩
        · simp only [signerImpl, QueryImpl.add_apply_inr, SufCma.signingOracle, StateT.run_mk,
            WriterT.run_mk, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hfirst
          obtain ⟨x, hx, hxeq⟩ := hfirst
          obtain ⟨⟨reply, after⟩, cx⟩ := x
          simp only [Prod.mk.injEq] at hxeq
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hxeq
          refine ⟨(sourceStep request v pk initial st c l h.1 _ hx).2, fun e m s hmem => ?_⟩
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact (h.2 e m s hmem).mono hle
          · simp only [List.mem_singleton, Sigma.mk.injEq] at hmem
            obtain ⟨rfl, hreply⟩ := hmem
            have hmatch := signReplyMatches_of_sourceAt h.1 hv e m _ hx
            rw [← eq_of_heq hreply] at hmatch
            exact hmatch
      have hrest := ih a next c₁ (l ++ first) hstep (y, c₂) hy
      simpa [List.append_assoc] using hrest

end LeanXmssStaged.CappedChain

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerCount
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepTrials

/-!
# Proofs: the facts of the ledger of the instrumented signer

A search adds to the cache its base and the inputs of the trials that it tests.
Each tested trial before the selected one has a digest that does not decode.
So each entry of the ledger has a growing cache, a cached selection with a valid digest, and no
other new valid encoding input.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.OnlyQueries Bridge.queryH_eq Concrete.CacheView.digestAt
    Concrete.CacheView.encodingHash Concrete.CacheView.encodingInput HashInput HashOutput HashSpec
    LeafIndex Message OracleWorld PublicParameter Randomness SecretKey SigningCacheTrace
    SigningCacheTrace.PreservesOtherValidEncodingInputs
    SigningCacheTrace.SuccessfulEncodingsCached TargetSum.decodeDigest
    TargetSum.decodeDigest_zero_eq_none romImpl_query_cache_le truncateHash)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves cache_le_of_run resolves_of_run)

/-! ## The new inputs of a search -/

/-- A search of the first accepted trial adds only the inputs of tested trials.

Each added input is the input of a trial that the search selects, or of a trial whose test gives
nothing in the final cache. -/
theorem findFirst_new {κ β : Type} (trial : Nat → κ) (test : κ → OracleComp HashSpec (Option β))
    (inp : κ → HashInput) (htest : ∀ k, Bridge.OnlyQueries (· = inp k) (test k)) :
    ∀ (fuel n : Nat) (c : QueryCache HashSpec) (x : Option (κ × β) × QueryCache HashSpec),
      x ∈ support ((simulateQ randomOracle (Wots.findFirst trial test n fuel)).run c) →
      ∀ u, c u = none → x.2 u ≠ none →
        ∃ k, u = inp k ∧ ((∃ y, x.1 = some (k, y)) ∨ Resolves x.2 (test k) none)
  | 0, _, c, x, hx, u, hc, hu => by
      simp only [Wots.findFirst, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hx
      subst hx
      exact absurd hc hu
  | fuel + 1, n, c, x, hx, u, hc, hu => by
      rw [Wots.findFirst] at hx
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
      obtain ⟨⟨r, c₁⟩, hr, hx⟩ := hx
      by_cases hu₁ : c₁ u = none
      · cases r with
        | some y =>
            simp only [simulateQ_pure, StateT.run_pure, support_pure,
              Set.mem_singleton_iff] at hx
            subst hx
            exact absurd hu₁ hu
        | none => exact findFirst_new trial test inp htest fuel (n + 1) c₁ x hx u hu₁ hu
      · have hinp : u = inp (trial n) := by
          by_contra hne
          exact hu₁ ((onlyQueries_run_cache_eq (htest (trial n)) c _ hr u hne).trans hc)
        refine ⟨trial n, hinp, ?_⟩
        cases r with
        | some y =>
            simp only [simulateQ_pure, StateT.run_pure, support_pure,
              Set.mem_singleton_iff] at hx
            subst hx
            exact Or.inl ⟨y, rfl⟩
        | none =>
            exact Or.inr ((resolves_of_run _ c _ hr).mono (cache_le_of_run _ c₁ x hx))

/-- A test of a trial with no result has a digest that does not decode, at a cache that
replays it. -/
theorem trial_decode_none {c : QueryCache HashSpec} {p : PublicParameter} {e : Xmss.LeafIndex}
    {m : Xmss.Message} (rho : Xmss.Randomizer)
    (h : Resolves c ((Xmss.hashTrials Xmss.Unforgeability.H
      (Xmss.thInput (ofParam p) (.msg .bottom e) m.toArray)).codeword rho) none)
    (o : HashOutput)
    (ho : c (Concrete.CacheView.encodingInput p (toLeafIndex e)
      (toMessage m, toRandomness rho)) = some o) :
    TargetSum.decodeDigest (truncateHash o) = none := by
  simp only [Xmss.hashTrials, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, Bridge.queryH_eq] at h
  obtain ⟨out, hout, h⟩ := h.query_inv
  have hcode := h.pure_inv
  rw [Xmss.Unforgeability.halfOf_zero_ofOutput, codeword?_ofDigest] at hcode
  have hinput := trialInput_eq p (toLeafIndex e) (toMessage m) (toRandomness rho)
  rw [ofLeafIndex_toLeafIndex, ofMessage_toMessage, ofRandomizer_toRandomness] at hinput
  rw [hinput, ho, Option.some.injEq] at hout
  subst hout
  cases hdecode : TargetSum.decodeDigest (truncateHash o) with
  | none => rfl
  | some enc => rw [hdecode, Option.map_some] at hcode; cases hcode

/-- A search adds no encoding input but the inputs of its tested trials.

An added encoding input is a trial of the message at the leaf index of the search. The search
selects it, or its digest does not decode. -/
theorem search_new (p : PublicParameter) (st : StateA) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (hP : st.key.publicParam = ofParam p) (pre : QueryCache HashSpec)
    (x : Option Found × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ randomOracle (search Xmss.Unforgeability.H st e m)).run pre))
    (L : LeafIndex) (y : Message × Randomness)
    (hpre : pre (Concrete.CacheView.encodingInput p L y) = none)
    (hpost : x.2 (Concrete.CacheView.encodingInput p L y) ≠ none) :
    ∃ rho : Xmss.Randomizer, Concrete.CacheView.encodingInput p L y =
        Concrete.CacheView.encodingInput p (toLeafIndex e) (toMessage m, toRandomness rho) ∧
      ((∃ cw, x.1 = some (rho, cw)) ∨
        ∀ o, x.2 (Concrete.CacheView.encodingInput p L y) = some o →
          TargetSum.decodeDigest (truncateHash o) = none) := by
  simp only [search, Xmss.randomizerBase, IdealKey.prf, Xmss.Internal.findCodeword, hP,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨base, c₁⟩, ⟨⟨o, c₀⟩, hq, hbase⟩, hx⟩ := hx
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hbase
  obtain ⟨-, rfl⟩ := hbase
  have hc₁ : c₁ (Concrete.CacheView.encodingInput p L y) = none := by
    rw [← hpre]
    refine onlyQueries_run_cache_eq (queryH_onlyQueries (S := fun u => u = _) _ rfl)
      pre _ hq _ fun h => ?_
    rw [lanesBytes_thInput, toList_encode_rnd] at h
    exact not_keygenAddressed_rnd _ _ _ _ (h ▸ keygenAddressed_encodingInput p L y)
  have htest : ∀ rho : Xmss.Randomizer, Bridge.OnlyQueries
      (· = Concrete.CacheView.encodingInput p (toLeafIndex e) (toMessage m, toRandomness rho))
      ((Xmss.hashTrials Xmss.Unforgeability.H
        (Xmss.thInput (ofParam p) (.msg .bottom e) m.toArray)).codeword rho) := fun rho => by
    simp only [Xmss.hashTrials]
    refine ((queryH_onlyQueries _ ?_).bind fun _ => .pure _).map _
    have h := trialInput_eq p (toLeafIndex e) (toMessage m) (toRandomness rho)
    rwa [ofLeafIndex_toLeafIndex, ofMessage_toMessage, ofRandomizer_toRandomness] at h
  obtain ⟨rho, hrho, hcases⟩ := findFirst_new _ _ _ htest _ _ c₁ x hx _ hc₁ hpost
  refine ⟨rho, hrho, hcases.imp id fun hnone o ho => trial_decode_none rho hnone o ?_⟩
  rwa [← hrho]

/-! ## The entry of one binding -/

/-- The entry of a search has the facts of a ledger. -/
theorem searchedEntry_facts (v : View) (st : StateA) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (hP : st.key.publicParam = ofParam v.secretKey.parameter) (pre : QueryCache HashSpec)
    (x : Option Found × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ randomOracle (search Xmss.Unforgeability.H st e m)).run pre)) :
    LedgerFacts v.secretKey [searchedEntry v e m x.1 pre x.2] := by
  have hle : pre ≤ x.2 := cache_le_of_run _ pre x hx
  have hres : Resolves x.2 (search Xmss.Unforgeability.H st e m) x.1 := resolves_of_run _ pre x hx
  -- The selected input of a result decodes in the final cache.
  have hdecode : ∀ r cw, x.1 = some (r, cw) →
      TargetSum.decodeDigest (Concrete.CacheView.encodingHash x.2 v.secretKey.parameter
        (toLeafIndex e) (toMessage m, toRandomness r)) = some (fun k => cw[k.val]) :=
    fun r cw h => decode_of_search hP (h ▸ hres)
  -- A signature of the entry is the selection of a result.
  have hsig : ∀ signature, (searchedEntry v e m x.1 pre x.2).signature = some signature →
      ∃ r cw, x.1 = some (r, cw) ∧ signature.randomness = toRandomness r := by
    intro signature h
    rcases hx1 : x.1 with _ | ⟨r, cw⟩
    · simp [searchedEntry, hx1] at h
    · simp only [searchedEntry, hx1, Option.map_some, Option.some.injEq] at h
      exact ⟨r, cw, rfl, h ▸ rfl⟩
  refine ⟨fun entry hentry => ?_, fun entry hentry => ?_, fun entry hentry => ?_,
    fun entry hentry => ?_⟩ <;> simp only [List.mem_singleton] at hentry <;> subst hentry
  · exact hle
  · intro signature h
    obtain ⟨r, cw, hr, hrand⟩ := hsig signature h
    have hd := hdecode r cw hr
    simp only [Concrete.CacheView.encodingHash, Concrete.CacheView.digestAt] at hd
    change ∃ output, x.2 (Concrete.CacheView.encodingInput v.secretKey.parameter (toLeafIndex e)
      (toMessage m, signature.randomness)) = some output
    rw [hrand]
    revert hd
    cases x.2 (Concrete.CacheView.encodingInput v.secretKey.parameter (toLeafIndex e)
      (toMessage m, toRandomness r)) with
    | none => intro hd; rw [TargetSum.decodeDigest_zero_eq_none] at hd; cases hd
    | some o => exact fun _ => ⟨o, rfl⟩
  · intro signature output h ho
    obtain ⟨r, cw, hr, hrand⟩ := hsig signature h
    have hd := hdecode r cw hr
    change x.2 (Concrete.CacheView.encodingInput v.secretKey.parameter (toLeafIndex e)
      (toMessage m, signature.randomness)) = some output at ho
    rw [hrand] at ho
    simp only [Concrete.CacheView.encodingHash, Concrete.CacheView.digestAt, ho] at hd
    exact ⟨_, hd⟩
  · intro signature h L y enc hd hother hpre
    obtain ⟨r, cw, hr, hrand⟩ := hsig signature h
    change TargetSum.decodeDigest (Concrete.CacheView.encodingHash x.2 v.secretKey.parameter L y) =
      some enc at hd
    change pre (Concrete.CacheView.encodingInput v.secretKey.parameter L y) = none at hpre
    change x.2 (Concrete.CacheView.encodingInput v.secretKey.parameter L y) = none
    by_contra hpost
    obtain ⟨rho, hrho, hcases⟩ := search_new _ st e m hP pre x hx L y hpre hpost
    rcases hcases with ⟨cw', hrho'⟩ | hnone
    · rw [hr, Option.some.injEq, Prod.mk.injEq] at hrho'
      obtain ⟨rfl, -⟩ := hrho'
      exact hother (by rw [hrho]; exact congrArg _ (congrArg _ hrand))
    · simp only [Concrete.CacheView.encodingHash, Concrete.CacheView.digestAt] at hd
      revert hd hnone hpost
      cases x.2 (Concrete.CacheView.encodingInput v.secretKey.parameter L y) with
      | none => exact fun _ hpost _ => absurd rfl hpost
      | some o => exact fun hd _ hnone => by rw [hnone o rfl] at hd; cases hd

/-! ## The ledger of a run -/

/-- The facts of two ledgers are the facts of the joined ledger. -/
theorem LedgerFacts.append {secretKey : SecretKey} {bs bs' : SigningCacheTrace}
    (h : LedgerFacts secretKey bs) (h' : LedgerFacts secretKey bs') :
    LedgerFacts secretKey (bs ++ bs') := by
  refine ⟨fun entry hentry => ?_, fun entry hentry => ?_, fun entry hentry => ?_,
    fun entry hentry => ?_⟩ <;> rcases List.mem_append.mp hentry with hentry | hentry
  exacts [h.mono entry hentry, h'.mono entry hentry, h.cached entry hentry,
    h'.cached entry hentry, h.valid entry hentry, h'.valid entry hentry,
    h.preserves entry hentry, h'.preserves entry hentry]

/-- A request of the instrumented signer writes no entry, or the entry of its search. -/
theorem ledgerRequest_entry {v : View} {st : StateE} {q : RequestA} {c : QueryCache HashSpec}
    {x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec}
    (hx : x ∈ support ((ledgerRequest v st q).run c)) :
    x.1.2 = [] ∨ ∃ e m y, newBinding st q = some (e, m) ∧
      y ∈ support ((simulateQ randomOracle
        (search Xmss.Unforgeability.H st.toStateA e m)).run c) ∧
      x.1.2 = [searchedEntry v e m y.1 c y.2] := by
  unfold ledgerRequest at hx
  split at hx
  · rename_i e m hnew
    simp only [StateT.run_bind, StateT.run_get, pure_bind, mem_support_bind_iff,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨next, post⟩, hnext, ⟨reply, c₂⟩, -, rfl⟩ := hx
    obtain ⟨hnone, -⟩ := newBinding_eq_some hnew
    rw [bindWith_search_new Xmss.Unforgeability.H st e m (by simp [hnone])] at hnext
    simp only [liftM_map, simulateQ_map, StateT.run_map, run_romImpl_liftM, support_map,
      Set.mem_image, Prod.mk.injEq] at hnext
    obtain ⟨y, hy, rfl, rfl⟩ := hnext
    exact Or.inr ⟨e, m, y, hnew, hy, by simp⟩
  · simp only [StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact Or.inl rfl

/-- A request of the instrumented signer keeps the facts of the ledger, at a source state. -/
theorem LedgerFacts.request {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} {bs : SigningCacheTrace}
    (hsource : SourceAt v pk initial st c l) (h : LedgerFacts v.secretKey bs) (q : RequestA)
    (x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec)
    (hx : x ∈ support ((ledgerRequest v st q).run c)) :
    LedgerFacts v.secretKey (bs ++ x.1.2) := by
  have hP : st.toStateA.key.publicParam = ofParam v.secretKey.parameter := by
    rw [hsource.2.2.1, ← hsource.2.2.2.2.1]
    exact (ofDigest_toDigest _).symm
  rcases ledgerRequest_entry hx with hnil | ⟨e, m, y, -, hy, hentry⟩
  · rw [hnil, List.append_nil]
    exact h
  · rw [hentry]
    exact h.append (searchedEntry_facts v st.toStateA e m hP c y hy)

/-- Each prefix of an instrumented run keeps the facts of the ledger, with the invariant of
the ledger. -/
theorem LedgerFacts.run {v : View} {pk : PublicKeyA} {initial : StateE}
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen) {α : Type}
    (oa : OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (s : LedgerState) (c : QueryCache HashSpec)
    (h : LedgerInvariant v pk initial s.1 c s.2.1 s.2.2) (hf : LedgerFacts v.secretKey s.2.2)
    (z : (α × LedgerState) × QueryCache HashSpec)
    (hz : z ∈ support (((simulateQ (ledgerImpl v) oa).run s).run c)) :
    LedgerFacts v.secretKey z.1.2.2.2 := by
  induction oa using OracleComp.inductionOn generalizing s c z with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hf
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hz
      obtain ⟨⟨⟨a, s₁⟩, c₁⟩, hfirst, hz⟩ := hz
      rcases t with t | q
      · simp only [ledgerImpl, StateT.run_lift, StateT.run_bind,
          mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfirst
        obtain ⟨⟨a', c'⟩, hmem, hpair⟩ := hfirst
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpair
        exact ih _ _ _ (h.mono (romImpl_query_cache_le _ c _ hmem)) hf z hz
      · simp only [ledgerImpl, StateT.run_mk, StateT.run_map,
          support_map, Set.mem_image] at hfirst
        obtain ⟨x, hx, hpair⟩ := hfirst
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpair
        exact ih _ _ _ (h.request hv q x hx) (hf.request h.1 q x hx) z hz

/-- The ledger of each instrumented prepared run has the facts of a ledger. -/
theorem ledgerSelectionFacts (j : StartLaw) : LedgerSelectionFacts j := by
  intro hj a z hz
  simp only [ledgerPreparedRun, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨⟨x, v⟩, hx, ⟨⟨y, s⟩, c⟩, hrun, ⟨b, c'⟩, -, rfl⟩ := hz
  have hs := (hj.2.2 _ hx).1
  have hv : v ∈ support trajectoryProgrammedGlobalChainKeygen := by
    rw [← OracleComp.support_eq_of_evalDistEq hj.2.1, support_map]
    exact ⟨(x, v), hx, rfl⟩
  have hnone := (keyGenFromIdeal_resolves _ _ _ hs.2.2.2.2.2.1).2.2.1
  have hstart : LedgerInvariant v x.1.1 x.1.2 x.1.2 x.2 [] [] := by
    refine ⟨hs, ⟨List.nodup_nil, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩,
      fun _ h => by simp at h, fun e m hb => ?_⟩
    have h' := congrFun hnone e
    simp only at h'
    change x.1.2.toStateA.bound e = some m at hb
    simp [h'] at hb
  exact LedgerFacts.run hv (a.main x.1.1) (x.1.2, [], []) x.2 hstart
    ⟨by simp, by simp [SigningCacheTrace.SuccessfulEncodingsCached], by simp,
      by simp [SigningCacheTrace.PreservesOtherValidEncodingInputs]⟩ _ hrun

end LeanXmssStaged.CappedChain

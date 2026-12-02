module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerCount

/-!
# Proofs: the structural count of the second lane

The signer moves no input of the masked target at a source state above the warm cache.
So the moved calls of a run are the own calls of the adversary and the calls of the check.
A structural collision after a clean start costs their expected number over `2^128`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.OnlyQueries Bridge.OnlyQueries.bind CappedMerkle.keygenMerkleTargetInput
    CappedTop.keygenTopTargetInput Ghost.expectedSimulatedCost_le_of_isQueryBoundP
    Ghost.expectedSimulatedQueryCount_liftM_query_eq HashInput HashSpec OracleWorld
    Rom.AdaptiveFreshDigestCollisionWith
    Rom.mixed_adaptiveFreshDigestCollisionWith_le_expected_moved SecretKey
    atHashAddress_tweakableHashInput_iff expectedSimulatedCost expectedSimulatedCost_indicator
    expectedSimulatedCost_query_bind expectedSimulatedQueryCount expectedSimulatedQueryCount_bind
    expectedSimulatedQueryCount_map isQueryBoundP_liftM_hashSpec keygenChainTargetInput
    keygenLeafTargetInput keygenStructuralTargetInput keygenStructuralTargetInput_encodingInput
    romImpl romImpl_query_cache_le topKeyOf tweakableHashInput xmssRom_cache_le)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The run of `countImpl` is the run of the instrumented signer.

The run of `ledgerImpl` gives `((a, s), c)` and the run of `countImpl` gives `(a, (s, c))`. -/
def CountImplRun : Prop :=
  ∀ (v : View) {α : Type} (oa : OracleComp AdversarySpec α) (s : LedgerState)
    (c : QueryCache HashSpec),
    (simulateQ (countImpl v) oa).run (s, c) =
      (fun x => (x.1.1, (x.1.2, x.2))) <$> ((simulateQ (ledgerImpl v) oa).run s).run c

/-- A weighted sum grows with its weight on the support. -/
theorem tsum_prEvent_mul_le_of_support {γ : Type} (oa : ProbComp γ) {f g : γ → ℝ≥0∞}
    (h : ∀ x ∈ support oa, f x ≤ g x) :
    ∑' x, Pr{let y ← oa}[y = x] * f x ≤ ∑' x, Pr{let y ← oa}[y = x] * g x :=
  tsum_le_tsum fun x => by
    by_cases hx : x ∈ support oa
    · exact mul_le_mul' le_rfl (h x hx)
    · simp [prEvent_eq_zero_of_not_mem_support oa hx]

/-! ## The signer calls of the masked class -/

open DeterministicSigning (Resolves) in
/-- A hash computation that a smaller cache replays makes no call of a class that misses that
cache, from each larger cache. -/
theorem count_liftM_eq_zero_of_resolves {R : OracleWorld.Domain → Prop} [DecidablePred R]
    {warm : QueryCache HashSpec} (hR : ∀ u, warm u ≠ none → ¬ R (.inr u)) {δ : Type}
    {oa : OracleComp HashSpec δ} {value : δ} (h : Resolves warm oa value) :
    ∀ c, warm ≤ c →
      expectedSimulatedQueryCount romImpl R (liftM oa : OracleComp OracleWorld δ) c = 0 := by
  induction h with
  | pure value => intros; simp
  | query input answer hanswer next value _ ih =>
      intro c hle
      have hrun : (simulateQ romImpl (liftM (liftM (HashSpec.query input) :
          OracleComp HashSpec _) : OracleComp OracleWorld _)).run c = pure (answer, c) := by
        refine (run_romImpl_liftM _ c).trans ?_
        rw [simulateQ_spec_query]
        exact QueryImpl.withCaching_run_some _ (hle hanswer)
      rw [liftM_bind, expectedSimulatedQueryCount_bind]
      change expectedSimulatedQueryCount romImpl R
          (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _) c + _ = 0
      rw [Ghost.expectedSimulatedQueryCount_liftM_query_eq, hrun,
        OracleComp.tsum_prEvent_pure_mul, ih c hle]
      simp [hR input (by simp [hanswer])]

/-- A hash computation that queries only inputs out of a class makes no call of that class. -/
theorem count_liftM_eq_zero_of_onlyQueries {R : OracleWorld.Domain → Prop} [DecidablePred R]
    {S : HashInput → Prop} (hS : ∀ u, S u → ¬ R (.inr u)) {δ : Type} {oa : OracleComp HashSpec δ}
    (h : Bridge.OnlyQueries S oa) (c : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl R (liftM oa : OracleComp OracleWorld δ) c = 0 := by
  have hbound : IsQueryBoundP oa (fun x => R (.inr x)) 0 := by
    induction h with
    | pure a => trivial
    | query x hx next _ ih =>
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2
          ⟨Or.inl (hS x hx), fun u => by simpa [hS x hx] using ih u⟩
  have h0 := Ghost.expectedSimulatedCost_le_of_isQueryBoundP romImpl (fun _ _ => le_rfl)
    (liftM oa : OracleComp OracleWorld δ) 0 c (isQueryBoundP_liftM_hashSpec oa hbound)
  rw [expectedSimulatedCost_indicator] at h0
  exact le_antisymm (by exact_mod_cast h0) zero_le

/-- The structural target fixes each input at no address of the model key generation. -/
theorem structuralTarget_eq_self (secretKey : SecretKey) (cache : QueryCache HashSpec)
    {u : HashInput} (hu : ¬ KeygenAddressedHashInput secretKey.parameter u) :
    keygenStructuralTargetInput secretKey cache u = u := by
  have hne : ∀ domain payload, u ≠ tweakableHashInput secretKey.parameter domain payload :=
    fun domain payload h => hu ⟨domain, h ▸ (atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl⟩
  have hchain : keygenChainTargetInput secretKey cache u = u := by
    unfold keygenChainTargetInput
    split_ifs with h
    · obtain ⟨_, _, h⟩ := h
      exact absurd h (hne _ _)
    · rfl
  have hleaf : keygenLeafTargetInput secretKey cache u = u := by
    unfold keygenLeafTargetInput
    split_ifs with h
    · obtain ⟨_, _, h⟩ := h
      exact absurd h (hne _ _)
    · rfl
  have hmerkle : CappedMerkle.keygenMerkleTargetInput secretKey cache u = u := by
    unfold CappedMerkle.keygenMerkleTargetInput
    split_ifs with h
    · obtain ⟨_, _, _, h⟩ := h
      exact absurd h (hne _ _)
    · rfl
  have htop : CappedTop.keygenTopTargetInput secretKey cache u = u := by
    unfold CappedTop.keygenTopTargetInput
    split_ifs with h1 h2 h3 h4
    · obtain ⟨_, _, h⟩ := h1
      exact absurd h (hne _ _)
    · obtain ⟨_, _, h⟩ := h2
      exact absurd h (hne _ _)
    · obtain ⟨_, _, _, h⟩ := h3
      exact absurd h (hne _ _)
    · obtain ⟨_, _, h⟩ := h4
      exact absurd h (hne _ _)
    · rfl
  rw [keygenStructuralTargetInput, hchain, hleaf, hmerkle, htop]

/-- An input that the structural target of a start fixes is not in its structural class. -/
theorem not_structuralClass_of_fixed (z : Input × View) {u : HashInput}
    (h : structuralTarget z u = u) : ¬ structuralClass z (.inr u) := fun hmoved =>
  hmoved (by unfold maskedTarget afterWarmTarget; split <;> simp [h])

/-- The search of a binding queries only inputs that the structural target fixes.

Its base is at no address of the model, and its trials are encoding inputs. -/
theorem search_onlyQueries_fixed (z : Input × View) (st : StateA) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (hP : st.key.publicParam = ofParam z.2.secretKey.parameter) :
    Bridge.OnlyQueries (fun u => structuralTarget z u = u)
      (search Xmss.Unforgeability.H st e m) := by
  simp only [search, Xmss.randomizerBase, IdealKey.prf, Xmss.Internal.findCodeword, hP]
  refine Bridge.OnlyQueries.bind ?_ fun base => findFirst_onlyQueries _ _ (fun rho => ?_) _ _
  · refine Bridge.OnlyQueries.bind (queryH_onlyQueries _ ?_) fun _ => .pure _
    rw [lanesBytes_thInput, toList_encode_rnd]
    exact structuralTarget_eq_self _ _ (not_keygenAddressed_rnd _ _ _ _)
  · simp only [Xmss.hashTrials]
    refine ((queryH_onlyQueries _ ?_).bind fun _ => .pure _).map _
    have h := trialInput_eq z.2.secretKey.parameter (toLeafIndex e) (toMessage m) (toRandomness rho)
    rw [ofLeafIndex_toLeafIndex, ofMessage_toMessage, ofRandomizer_toRandomness] at h
    rw [h]
    exact keygenStructuralTargetInput_encodingInput _ _ _ _

/-! ## The warm replay of the trees -/

open DeterministicSigning (Resolves)

/-- The warm cache replays the build and the reply of each tree, from the source relation at
the start. -/
theorem SourceAt.warmTree {v : View} {pk : PublicKeyA} {initial : StateE}
    {warm : QueryCache HashSpec} (hstart : SourceAt v pk initial initial warm [])
    (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT)) :
    ∃ tree a, Resolves warm (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
        (initial.key.prf Xmss.Unforgeability.H) initial.secretKey b.val) tree ∧
      Resolves warm (treeReply initial.key b tree) a := by
  obtain ⟨-, -, -, -, -, hgen, -, -, -, htree⟩ := hstart
  obtain ⟨-, -, -, hinitialCache⟩ := keyGenFromIdeal_resolves _ _ _ hgen
  have hkept : KeptResolve warm initial.key initial.secretKey := fun t ht => by
    rw [show initial.secretKey.cache = [] from hinitialCache] at ht
    cases ht
  obtain ⟨a, t, ha, -⟩ := htree b
  obtain ⟨tree, hbuild, hreply⟩ := tree_resolves_build hkept b a t ha
  exact ⟨tree, a, hbuild, hreply⟩

/-- A fetch whose build the warm cache replays is replayed by the warm cache, when a larger cache
replays the kept trees. -/
theorem KeptResolve.fetch_warm {c warm : QueryCache HashSpec} {key : IdealKey}
    {sk : Xmss.SecretKey} (hkept : KeptResolve c key sk) (hle : warm ≤ c) (b : Nat)
    (tree : Xmss.CachedTree)
    (hbuild : Resolves warm (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
      (key.prf Xmss.Unforgeability.H) sk b) tree) :
    ∃ sk', Resolves warm (Xmss.Internal.fetchTreeWith Xmss.Unforgeability.H
      (key.prf Xmss.Unforgeability.H) sk b) (tree, sk') := by
  unfold Xmss.Internal.fetchTreeWith
  split
  · rename_i kept hfind
    have hindex : kept.index = b := by simpa using List.find?_some hfind
    have hkept' := hkept kept (List.mem_of_find?_eq_some hfind)
    rw [hindex] at hkept'
    obtain rfl := hkept'.unique (hbuild.mono hle)
    exact ⟨_, .pure _⟩
  · exact ⟨_, hbuild.bind (.pure _)⟩

/-- At a source state above the warm cache, the warm cache replays the fetch and the reply of
each tree. The kept trees of a later state are the warm builds, by the uniqueness of replays. -/
theorem SourceAt.warmFetch {v : View} {pk : PublicKeyA} {initial st : StateE}
    {warm c : QueryCache HashSpec} {l : SLog} (hstart : SourceAt v pk initial initial warm [])
    (hs : SourceAt v pk initial st c l) (hle : warm ≤ c)
    (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT)) :
    ∃ tree a sk', Resolves warm (Xmss.Internal.fetchTreeWith Xmss.Unforgeability.H
        (st.key.prf Xmss.Unforgeability.H) st.secretKey b.val) (tree, sk') ∧
      Resolves warm (treeReply st.key b tree) a := by
  obtain ⟨-, -, -, -, -, hgen, -, hprefix, -, -⟩ := hs
  obtain ⟨-, -, -, hinitialCache⟩ := keyGenFromIdeal_resolves _ _ _ hgen
  have hfamily : KeyFamily c initial.toStateA initial.toStateA := ⟨rfl, rfl, rfl, fun t ht => by
    rw [show initial.secretKey.cache = [] from hinitialCache] at ht
    cases ht⟩
  obtain ⟨hkey, hparam, htop, hkept⟩ := hprefix.keyFamily hfamily
  obtain ⟨tree, a, hbuild, hreply⟩ := hstart.warmTree b
  change st.key = initial.key at hkey
  rw [← cacheTreeWith_congr _ initial.secretKey st.secretKey b.val hparam htop, ← hkey] at hbuild
  obtain ⟨sk', hfetch⟩ := hkept.fetch_warm hle b.val tree hbuild
  exact ⟨tree, a, sk', hfetch, hkey ▸ hreply⟩

/-- The warm cache replays the signer after its search, at a source state above it.

It holds for each result of the search and each state with the same keys. -/
theorem SourceAt.warmSignFrom {v : View} {pk : PublicKeyA} {initial st : StateE}
    {warm c : QueryCache HashSpec} {l : SLog} (hstart : SourceAt v pk initial initial warm [])
    (hs : SourceAt v pk initial st c l) (hle : warm ≤ c)
    (hview : v ∈ support trajectoryProgrammedGlobalChainKeygen) (s' : StateA)
    (hkey : s'.key = st.key) (hsk : s'.secretKey = st.secretKey) (e : Xmss.LeafIndex)
    (found : Option Found) :
    ∃ r, Resolves warm (signFrom Xmss.Unforgeability.H s' e found) r := by
  rcases found with _ | ⟨r, y⟩
  · exact ⟨_, .pure _⟩
  obtain ⟨tree, -, sk', hfetch, -⟩ := hstart.warmFetch hs hle (topKeyOf (toLeafIndex e))
  have hstartsE := hs.chainStarts (toLeafIndex e)
  obtain ⟨-, -, hkeySt, hparam, hviewParam, -⟩ := hs
  have hsP : s'.secretKey.publicParam = ofParam v.secretKey.parameter := by
    rw [hsk, hparam, hkeySt, ← hviewParam]
    exact (ofDigest_toDigest _).symm
  have hb : (topKeyOf (toLeafIndex e)).val = Xmss.bottomTree e := by
    rw [← Xmss.Unforgeability.bottomTree_ofLeafIndex, ofLeafIndex_toLeafIndex]
  rw [hb, ← hkey, ← hsk] at hfetch
  have hchains := chains_resolves_of_stable v.secretKey.parameter v.secretKey.chainStart
    (trajectoryProgrammedGlobalChainKeygen_support_treeCacheStable v hview) hstart.2.1
    (toLeafIndex e) y
  rw [ofLeafIndex_toLeafIndex] at hchains hstartsE
  rw [← hkey] at hstartsE
  simp only [signFrom, UInt32.ofNat_toNat, hsP, hstartsE, pure_bind]
  cases htop : tree.top <;>
    exact ⟨_, hchains.bind (hfetch.bind (by simp only [htop]; exact .pure _))⟩

/-! ## The signer moves nothing -/

/-- The binding of a leaf index queries only inputs that the structural target fixes. -/
theorem bindWith_onlyQueries_fixed (z : Input × View) (st : StateE) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (hP : st.key.publicParam = ofParam z.2.secretKey.parameter) :
    Bridge.OnlyQueries (fun u => structuralTarget z u = u)
      (st.bindWith (search Xmss.Unforgeability.H) e m) := by
  unfold StateE.bindWith
  split_ifs
  · exact .pure _
  · exact (search_onlyQueries_fixed z st.toStateA e m hP).bind fun _ => .pure _

/-- A binding keeps the keys of the state. -/
theorem bindWith_keys {c : QueryCache HashSpec} {st next : StateE} {e : Xmss.LeafIndex}
    {m : Xmss.Message} (h : Resolves c (st.bindWith (search Xmss.Unforgeability.H) e m) next) :
    next.key = st.key ∧ next.secretKey = st.secretKey := by
  unfold StateE.bindWith at h
  split_ifs at h
  · rw [← h.pure_inv]
    exact ⟨rfl, rfl⟩
  · obtain ⟨found, -, h⟩ := h.of_bind
    rw [← h.pure_inv]
    exact ⟨rfl, rfl⟩

/-- The signer moves no input of the masked structural target.

A `tree` and the signer after a search replay the warm cache. A search queries only its base and
its trials, which the structural target fixes. -/
theorem signerMovesNothing (j : StartLaw) : SignerMovesNothing j := by
  intro hj z hz st c l hs hwarm q
  have hstart := (hj.2.2 z hz).1
  have hview : z.2 ∈ support trajectoryProgrammedGlobalChainKeygen := by
    rw [← OracleComp.support_eq_of_evalDistEq hj.2.1, support_map]
    exact ⟨z, hz, rfl⟩
  have hR : ∀ u, z.1.2 u ≠ none → ¬ structuralClass z (.inr u) :=
    fun u hu => not_structuralClass_of_cached z hu
  have hfixed : ∀ u, structuralTarget z u = u → ¬ structuralClass z (.inr u) :=
    fun u h => not_structuralClass_of_fixed z h
  have hP : st.key.publicParam = ofParam z.2.secretKey.parameter := by
    rw [hs.2.2.1, ← hs.2.2.2.2.1]
    exact (ofDigest_toDigest _).symm
  cases q with
  | tree b =>
      obtain ⟨tree, a, sk', hfetch, hreply⟩ := hstart.warmFetch hs hwarm b
      have hres : ∃ w, Resolves z.1.2 (answerEager Xmss.Unforgeability.H st (.tree b)) w := by
        simp only [answerEager, answerEagerWith]
        rw [answerA_tree_eq]
        exact ⟨_, (hfetch.bind (by exact hreply.bind (.pure _))).bind (by exact .pure _)⟩
      obtain ⟨w, hw⟩ := hres
      exact count_liftM_eq_zero_of_resolves hR hw c hwarm
  | opening e m =>
      cases hr : st.refuses e m
      · rw [schemeEager_sign_opening st e m hr, expectedSimulatedQueryCount_map]
        exact count_liftM_eq_zero_of_onlyQueries hfixed (bindWith_onlyQueries_fixed z st e m hP) c
      · have hsign : schemeEager.sign st (.opening e m) = pure (none, st) := by
          change liftM (answerEager Xmss.Unforgeability.H st (.opening e m)) = _
          simp only [answerEager, answerEagerWith, hr, ite_true]
          rfl
        rw [hsign]
        rfl
  | find e m =>
      rw [schemeEager_sign_find]
      rfl
  | sign e m =>
      cases hr : st.refuses e m
      · rw [schemeEager_sign_sign st e m hr, expectedSimulatedQueryCount_bind,
          count_liftM_eq_zero_of_onlyQueries hfixed (bindWith_onlyQueries_fixed z st e m hP) c,
          zero_add]
        refine OracleComp.tsum_prEvent_mul_of_const_on_support _ fun r hr' => ?_
        obtain ⟨hle, hres⟩ := run_hash_resolves _ c r hr'
        obtain ⟨hkey, hsk⟩ := bindWith_keys hres
        obtain ⟨w, hw⟩ := hstart.warmSignFrom hs hwarm hview r.1.toStateA hkey hsk e (r.1.found e)
        rw [expectedSimulatedQueryCount_map]
        exact count_liftM_eq_zero_of_resolves hR hw r.2 (hwarm.trans hle)
      · have hsign : schemeEager.sign st (.sign e m) = pure (none, st) := by
          change liftM (answerEager Xmss.Unforgeability.H st (.sign e m)) = _
          simp only [answerEager, answerEagerWith, hr, ite_true]
          rfl
        rw [hsign]
        rfl

/-! ## The calls of a run with the signer -/

/-- With a signer that calls no input of a class, a run calls the class only by own calls.

The signer makes no call of the class at a source state above `warm`. -/
theorem count_signerRun_le (v : View) (pk : PublicKeyA) (initial : StateE)
    (R : OracleWorld.Domain → Prop) [DecidablePred R] (warm : QueryCache HashSpec)
    (hsign : ∀ (st : StateE) (c : QueryCache HashSpec) (l : SLog),
      SourceAt v pk initial st c l → warm ≤ c → ∀ q : RequestA,
        expectedSimulatedQueryCount romImpl R (schemeEager.sign st q) c = 0)
    {α : Type} (oa : OracleComp AdversarySpec α) :
    ∀ (s : LedgerState) (c : QueryCache HashSpec), SourceAt v pk initial s.1 c s.2.1 →
      warm ≤ c →
      expectedSimulatedQueryCount romImpl R ((simulateQ signerImpl oa).run s.1).run c ≤
        expectedSimulatedCost (countImpl v) (fun input _ => if IsOwnQuery R input then 1 else 0)
          oa (s, c) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intros; simp
  | query_bind t k ih =>
      intro s c hs hwarm
      rw [expectedSimulatedCost_query_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind']
      rw [expectedSimulatedQueryCount_bind]
      simp only [expectedSimulatedQueryCount_map]
      rcases t with t | q
      · have hhead : ((signerImpl (.inl t)).run s.1).run =
            (fun a => ((a, s.1), ([] : SLog))) <$>
              (liftM (OracleWorld.query t) : OracleComp OracleWorld _) := by
          change ((StateT.lift (monadLift
            (liftM (OracleWorld.query t) : OracleComp OracleWorld _)) :
              StateT StateE (WriterT SLog (OracleComp OracleWorld)) _).run s.1).run = _
          simp
        have hcount : (countImpl v (.inl t)).run (s, c) =
            (fun x => (x.1, (s, x.2))) <$> (romImpl t).run c := by
          simp [countImpl, ledgerImpl, StateT.run_lift]
          rfl
        rw [hhead, expectedSimulatedQueryCount_map,
          Ghost.expectedSimulatedQueryCount_liftM_query_eq, hcount,
          OracleComp.tsum_prEvent_map_mul, simulateQ_map, StateT.run_map,
          OracleComp.tsum_prEvent_map_mul, simulateQ_spec_query]
        refine add_le_add (by by_cases h : R t <;> simp [IsOwnQuery, h])
          (tsum_prEvent_mul_le_of_support _ fun x hx => ?_)
        have hle := romImpl_query_cache_le _ c x hx
        exact ih x.1 s x.2 (hs.mono hle) (hwarm.trans hle)
      · have hhead : ((signerImpl (.inr q)).run s.1).run =
            (fun x : Option AnswerA × StateE => ((x.1, x.2), ([⟨q, x.1⟩] : SLog))) <$>
              schemeEager.sign s.1 q := by
          simp only [signerImpl, QueryImpl.add_apply_inr, SufCma.signingOracle, StateT.run_mk,
            WriterT.run_mk]
        have hcount : (countImpl v (.inr q)).run (s, c) =
            (fun x => (x.1.1.1, ((x.1.1.2, s.2.1 ++ [⟨q, x.1.1.1⟩], s.2.2 ++ x.1.2), x.2))) <$>
              (ledgerRequest v s.1 q).run c := by
          simp [countImpl, ledgerImpl, StateT.run_map, Functor.map_map]
        have herase : (simulateQ romImpl (schemeEager.sign s.1 q)).run c =
            (fun x => (x.1.1, x.2)) <$> (ledgerRequest v s.1 q).run c :=
          (ledgerRequest_erase v s.1 q c).symm
        rw [hhead, expectedSimulatedQueryCount_map, hsign s.1 c s.2.1 hs hwarm q, hcount,
          OracleComp.tsum_prEvent_map_mul, simulateQ_map, StateT.run_map,
          herase, Functor.map_map, OracleComp.tsum_prEvent_map_mul]
        refine add_le_add (by simp [IsOwnQuery]) (tsum_prEvent_mul_le_of_support _ fun x hx => ?_)
        have hrun := (mem_support_ledgerRequest hx).1
        exact ih x.1.1.1 (x.1.1.2, s.2.1 ++ [⟨q, x.1.1.1⟩], s.2.2 ++ x.1.2) x.2
          (sourceStep q v pk initial s.1 c s.2.1 hs _ hrun).2
          (hwarm.trans (xmssRom_cache_le _ c (x.1.1, x.2) hrun))

/-- The run of the adversary with the signer is the count run without its ledger. -/
theorem runWithSigner_run_eq (hrun : CountImplRun) (z : Input × View) (a : AdvD) :
    (simulateQ romImpl (runWithSigner schemeEager (a.main z.1.1.1) z.1.1.2)).run z.1.2 =
      (fun y => ((y.1, y.2.1.2.1), y.2.2)) <$> countRun z a := by
  have h := congrArg (fun r => (fun w => ((w.1.1.1, w.1.2), w.2)) <$> r)
    (ledgerRun_erase z.2 (a.main z.1.1.1) (z.1.1.2, [], []) z.1.2)
  simp only [Functor.map_map, List.nil_append] at h
  rw [countRun, countStart, hrun, Functor.map_map, runWithSigner, simulateQ_map, StateT.run_map]
  exact h.symm

/-! ## The structural count -/

/-- A signer that moves nothing gives the structural count, with `countImpl_run`. -/
theorem structuralCount_of_signerMovesNothing (hrun : CountImplRun) (j : StartLaw)
    (hmoves : SignerMovesNothing j) : StructuralCount j := by
  intro hj hclean a
  have hevent : Pr{let x ← instrumentedRun j a}[x.1.1.1.2.2 = true ∧ StructuralCollision x] =
      Pr{let r ← preparedRun j a.main (SufCma.checkForgery schemeEager)}[r.1.1.2.2 = true ∧
        Rom.AdaptiveFreshDigestCollisionWith r.2.cache r.1.2
          (keygenStructuralTargetInput r.2.secretKey r.2.cache)] := by
    rw [← ledgerPreparedRun_erase, ← instrumentedRun_ledger, prEvent_map, prEvent_map]
    rfl
  rw [hevent, preparedRun, prEvent_bind_eq_tsum, expectedCharge, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  simp only [mul_assoc]
  refine tsum_prEvent_mul_le_of_support _ fun z hz => ?_
  rcases z with ⟨x, v⟩
  have hsource := (hj.2.2 _ hz).1
  rw [bind_pure_comp, prEvent_map]
  refine (Rom.mixed_adaptiveFreshDigestCollisionWith_le_expected_moved _ _ (maskedTarget (x, v)) _
    fun r hr h => maskedCollision_of_cleanStart hclean hz hsource.2.1
      (xmssRom_cache_le _ _ r hr) h.2).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul' ?_ le_rfl
  rw [expectedSimulatedQueryCount_bind]
  simp only [bind_pure_comp, expectedSimulatedQueryCount_map]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [runWithSigner, expectedSimulatedQueryCount_map]
    exact count_signerRun_le v x.1.1 x.1.2 _ x.2 (hmoves hj _ hz) (a.main x.1.1) (x.1.2, [], [])
      x.2 hsource le_rfl
  · rw [runWithSigner_run_eq hrun (x, v) a, OracleComp.tsum_prEvent_map_mul]
    rfl

/-- The structural count holds, with `countImpl_run`. -/
theorem structuralCount (hrun : CountImplRun) (j : StartLaw) : StructuralCount j :=
  structuralCount_of_signerMovesNothing hrun j (signerMovesNothing j)

end LeanXmssStaged.CappedChain

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawWordsCore
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawMarkedModel

/-!
# Proofs: the law of the words of a warm cache

The warm cache covers the model key generation with hashed top bases and the commitment calls.
So their replay in the warm cache has the law of their run alone.
After key generation the commitment inputs are fresh, so their words are uniform.
The words at the top bases have their law by `topWordsLaw`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.honestKeygen Concrete.honestKeygen_queryBound_zero Digest Encoding
    HashInput HashOutput HashSpec Randomness TopIndex atHashAddress_tweakableHashInput_iff
    tweakableHashInput)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## The commitment calls -/

/-- A commitment input of an ideal key. -/
def CommitmentInput (key : IdealKey) (y : HashInput) : Prop :=
  ∃ e, y = commitmentInputs key.publicParam key e

noncomputable instance (key : IdealKey) : DecidablePred (CommitmentInput key) := Classical.decPred _

/-- A cache without the commitment inputs of an ideal key. -/
noncomputable def eraseCommitments (key : IdealKey) (c : QueryCache HashSpec) :
    QueryCache HashSpec :=
  QueryCache.ofFn fun y => if CommitmentInput key y then none else c y

-- Irreducible, so no check of a term unfolds the `2^32` calls.
/-- The full words at the commitment inputs, as hash calls. -/
@[irreducible] noncomputable def commitmentQueries (key : IdealKey) :
    OracleComp HashSpec (Fin UInt32.size → HashOutput) :=
  HashSig.sequenceFin fun e =>
    (liftM (HashSpec.query (commitmentInputs key.publicParam key e)) :
      OracleComp HashSpec HashOutput)

/-- The model key generation with hashed top bases, then the commitment calls. -/
noncomputable def keygenWithCommitments (key : IdealKey) :
    OracleComp HashSpec ((Digest × (TopIndex → Option (Randomness × Encoding))) ×
      (Fin UInt32.size → HashOutput)) :=
  queriedKeygen key >>= fun r => (fun words => (r, words)) <$> commitmentQueries key

/-- The cache without the extra inputs, the top words and the commitment words of a run. -/
noncomputable def wordsOfRun (key : IdealKey)
    (x : ((Digest × (TopIndex → Option (Randomness × Encoding))) × (Fin UInt32.size → HashOutput)) ×
      QueryCache HashSpec) :=
  (eraseResult key (x.1.1, eraseCommitments key x.2), topWordOf key x.2, x.1.2)

theorem wordsOfRun_mk (key : IdealKey) (a : Digest × (TopIndex → Option (Randomness × Encoding)))
    (words : Fin UInt32.size → HashOutput) (s : QueryCache HashSpec) :
    wordsOfRun key ((a, words), s) =
      (eraseResult key (a, eraseCommitments key s), topWordOf key s, words) :=
  rfl

theorem eraseCommitments_of_none (key : IdealKey) (s : QueryCache HashSpec)
    (hs : ∀ y, CommitmentInput key y → s y = none) : eraseCommitments key s = s := by
  ext y : 1
  simp only [eraseCommitments, QueryCache.ofFn_apply]
  split_ifs with hy
  · exact (hs y hy).symm
  · rfl

/-- A replay of commitment calls changes only commitment inputs. -/
theorem eraseCommitments_replay (key : IdealKey) (c : QueryCache HashSpec) {α : Type}
    (comp : OracleComp HashSpec α) (h : comp.IsQueryBoundP (fun y => ¬ CommitmentInput key y) 0)
    (s : QueryCache HashSpec) :
    eraseCommitments key ((simulateQ (replayImpl c) comp).run s).2 = eraseCommitments key s := by
  induction comp using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind x next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      have hx : CommitmentInput key x := by simpa using h.1
      rw [replay_query_run, ih _ ((h.2 _).mono (by simp))]
      ext y : 1
      simp only [eraseCommitments, QueryCache.ofFn_apply]
      split_ifs with hy
      · rfl
      · rw [QueryCache.cacheQuery_of_ne _ _ fun h => hy (by rw [h]; exact hx)]

theorem commitmentQueries_queryBound (key : IdealKey) :
    (commitmentQueries key).IsQueryBoundP (fun y => ¬ CommitmentInput key y) 0 := by
  unfold commitmentQueries
  exact sequenceFin_queryBound_zero _ _ _ fun e => by
    rw [← bind_pure (liftM (HashSpec.query (commitmentInputs key.publicParam key e))),
      isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simpa using ⟨e, rfl⟩), fun _ => by simp⟩

/-- The model key generation with hashed top bases calls no commitment input. -/
theorem queriedKeygen_queryBound_commitment (key : IdealKey) :
    (queriedKeygen key).IsQueryBoundP (CommitmentInput key) 0 := by
  have htweak : ∀ domain payload, ¬ CommitmentInput key
      (tweakableHashInput (idealParameter key) domain payload) := fun domain payload ⟨e, he⟩ =>
    not_keygenAddressed_warmExtra key ∅ (Or.inl ⟨UInt32.ofNat e.val, rfl⟩) (by
      change KeygenAddressedHashInput (idealParameter key) (commitmentInputs key.publicParam key e)
      rw [← he]
      exact ⟨domain, (atHashAddress_tweakableHashInput_iff (idealParameter key) _ _ _).2 rfl⟩)
  refine Concrete.honestKeygen_queryBound_zero (idealParameter key) _ _ _ _
    (fun domain payload _ => htweak domain payload)
    (fun domain payload _ _ => htweak domain payload)
    fun b root => ?_
  unfold baseQuery
  rw [isQueryBoundP_map_iff]
  change OracleComp.IsQueryBoundP (liftM (HashSpec.query _) >>= pure) _ 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl fun ⟨e, he⟩ => commitmentInput_ne_thInput _ _ _ _ _ _ he.symm, fun _ => by simp⟩

/-! ## The replay in the warm cache -/

/-- The replay of a run and then a mapped run. -/
theorem replayRun_bind_map {α β : Type} (c : QueryCache HashSpec) (q : OracleComp HashSpec α)
    (m : OracleComp HashSpec β) :
    replayRun c (q >>= fun a => (fun b => (a, b)) <$> m) =
      (((replayRun c q).1, ((simulateQ (replayImpl c) m).run (replayRun c q).2).1),
        ((simulateQ (replayImpl c) m).run (replayRun c q).2).2) := by
  simp only [replayRun, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map]
  rfl

/-- The replayed root of a cache that resolves the model key generation stays in a larger cache. -/
theorem replayRoot_mono {key : IdealKey} {c c' : QueryCache HashSpec}
    {r : Digest × (TopIndex → Option (Randomness × Encoding))}
    (h : Resolves c (queriedKeygen key) r) (hle : c ≤ c') (b : TopIndex) :
    replayRoot key c' b = replayRoot key c b := by
  unfold queriedKeygen Concrete.honestKeygen at h
  obtain ⟨signed, hsigned, -⟩ := h.of_bind
  obtain ⟨root, hroot, -⟩ := (Resolves.of_sequenceFin hsigned b).of_bind
  rw [replayRoot_eq hroot, replayRoot_eq (hroot.mono hle)]

theorem topWordOf_of_some {key : IdealKey} {c : QueryCache HashSpec} {b : TopIndex} {o : HashOutput}
    (h : c (topBaseInput key (b, replayRoot key c b)) = some o) :
    topWordOf key c b = o ∧ topWordsOf key c b = o := by
  constructor
  · unfold topWordOf
    rw [h]
    rfl
  · unfold topWordsOf
    rw [h]
    rfl

/-- A larger cache has the same top words as a cache that resolves the model key generation. -/
theorem topWordOf_mono {key : IdealKey} {c c' : QueryCache HashSpec}
    {r : Digest × (TopIndex → Option (Randomness × Encoding))}
    (h : Resolves c (queriedKeygen key) r) (hle : c ≤ c') :
    topWordOf key c' = topWordOf key c ∧ topWordsOf key c' = topWordOf key c := by
  have hword : ∀ b, ∃ o : HashOutput, c (topBaseInput key (b, replayRoot key c b)) = some o ∧
      c' (topBaseInput key (b, replayRoot key c' b)) = some o := fun b => by
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (topBase_of_resolves h b)
    refine ⟨o, ho, ?_⟩
    rw [replayRoot_mono h hle b]
    exact hle ho
  constructor <;> funext b <;> obtain ⟨o, ho, ho'⟩ := hword b
  · rw [(topWordOf_of_some ho').1, (topWordOf_of_some ho).1]
  · rw [(topWordOf_of_some ho').2, (topWordOf_of_some ho).1]

-- The replays are variables here, so the kernel never runs them.
/-- The words of a warm cache from the facts of its two replays. -/
theorem warmWords_of_parts (key : IdealKey) (c : QueryCache HashSpec)
    (X : ((Digest × (TopIndex → Option (Randomness × Encoding))) × (Fin UInt32.size → HashOutput)) ×
      QueryCache HashSpec)
    (Y : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec)
    (Z : (Fin UInt32.size → HashOutput) × QueryCache HashSpec) (hX : X = ((Y.1, Z.1), Z.2))
    (hY : replayRun c (replayKeygen key c) = eraseResult key Y)
    (hnone : ∀ u, CommitmentInput key u → Y.2 u = none)
    (hZ : eraseCommitments key Z.2 = eraseCommitments key Y.2)
    (hwords : topWordsOf key c = topWordOf key X.2) (hcw : X.1.2 = commitmentWordsOf key c) :
    (replayRun c (replayKeygen key c), topWordsOf key c, commitmentWordsOf key c) =
      wordsOfRun key X := by
  subst hX
  rw [wordsOfRun_mk, hY, hZ, eraseCommitments_of_none key _ hnone, hwords, ← hcw]

/-- The words of a warm cache are the words of its replay of key generation with commitments. -/
theorem warmWords_eq (key : IdealKey) (c : QueryCache HashSpec)
    (r : Digest × (TopIndex → Option (Randomness × Encoding)))
    (hres : Resolves c (keygenWithCommitments key)
      (r, fun e => (c (commitmentInputs key.publicParam key e)).getD 0)) :
    (replayRun c (replayKeygen key c), topWordsOf key c, commitmentWordsOf key c) =
      wordsOfRun key (replayRun c (keygenWithCommitments key)) := by
  obtain ⟨hval, hle, hres'⟩ := replayRun_resolves hres
  obtain ⟨r', hr', -⟩ := hres'.of_bind
  exact warmWords_of_parts key c _ (replayRun c (queriedKeygen key))
    ((simulateQ (replayImpl c) (commitmentQueries key)).run (replayRun c (queriedKeygen key)).2)
    (replayRun_bind_map c (queriedKeygen key) (commitmentQueries key))
    (replayRun_replayKeygen_eq key c)
    (replayRun_none_of_queryBound_zero c _ _ (queriedKeygen_queryBound_commitment key))
    (eraseCommitments_replay key c _ (commitmentQueries_queryBound key) _)
    (topWordOf_mono hr' hle).2 (congrArg Prod.snd hval)

-- The computation stays a variable here, so no linter reduces a statement about its support.
/-- The final cache of a run, then a discarded run, has each property of the larger caches of a
resolved first run. -/
theorem run_bind_discard_cache {γ δ : Type} (g : OracleComp HashSpec γ)
    (k : γ → OracleComp HashSpec δ) (P : QueryCache HashSpec → Prop)
    (hP : ∀ c c' v, Resolves c g v → c ≤ c' → P c') :
    ∀ w ∈ support ((simulateQ randomOracle (g >>= fun x => k x >>= fun _ => pure x)).run ∅),
      P w.2 := by
  intro w h
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact hP _ _ _ (resolves_of_mem_run g x hx)
    (DeterministicSigning.cache_le_of_run (k x.1) x.2 y hy)

-- The computation stays a variable here, so no linter reduces a statement about its support.
/-- A run from the empty cache resolves its computation and caches no input that it never calls. -/
theorem run_facts {α : Type} (comp : OracleComp HashSpec α) (p : HashInput → Prop)
    [DecidablePred p] (hbound : comp.IsQueryBoundP p 0) :
    ∀ R ∈ support ((simulateQ randomOracle comp).run ∅),
      Resolves R.2 comp R.1 ∧ ∀ y, p y → R.2 y = none := fun R h =>
  ⟨resolves_of_mem_run comp R h, fun y hy =>
    cache_eq_none_of_mem_support_randomOracle p comp hbound ∅ (fun _ _ => rfl) R h y hy⟩

/-- A warm cache has a full word at each commitment input. -/
theorem warmHash_commitments (key : IdealKey) :
    ∀ w ∈ support ((simulateQ randomOracle (warmHash key)).run ∅),
      ∀ e, ∃ o, w.2 (commitmentInputs key.publicParam key e) = some o := by
  unfold warmHash
  refine run_bind_discard_cache _ warmTrees
    (fun c => ∀ e, ∃ o, c (commitmentInputs key.publicParam key e) = some o)
    fun c c' gen h hle e => ?_
  obtain ⟨o, ho, -⟩ := commitments_of_resolves (pk := gen.1) (st := gen.2) h e
  exact ⟨o, hle ho⟩

/-- A warm cache covers key generation with commitments. -/
theorem warmHash_covers (key : IdealKey) (hk : key ∈ support sampleIdealKey) :
    ∀ w ∈ support ((simulateQ randomOracle (warmHash key)).run ∅), ∃ r,
      Resolves w.2 (keygenWithCommitments key)
        (r, fun e => (w.2 (commitmentInputs key.publicParam key e)).getD 0) := by
  intro w _
  obtain ⟨hcom, r, hr⟩ : (∀ e, ∃ o, w.2 (commitmentInputs key.publicParam key e) = some o) ∧
      ∃ r, Resolves w.2 (queriedKeygen key) r :=
    ⟨warmHash_commitments key w ‹_›, warmHash_covered key hk w ‹_›⟩
  refine ⟨r, hr.bind ?_⟩
  unfold commitmentQueries
  rw [map_eq_bind_pure_comp]
  refine (Resolves.sequenceFin fun e => ?_).bind (.pure _)
  obtain ⟨o, ho⟩ := hcom e
  rw [ho, Option.getD_some, ← bind_pure (liftM (HashSpec.query _))]
  exact .query _ o ho _ o (.pure o)

/-! ## The run with commitments -/

theorem le_cacheFin {n : Nat} (c : QueryCache HashSpec) (inputs : Fin n → HashInput)
    (outputs : Fin n → HashOutput) (hc : ∀ i, c (inputs i) = none) :
    c ≤ HashSig.cacheFin c inputs outputs := fun y a hy => by
  rw [HashSig.cacheFin_apply_of_not_mem _ _ _ _ fun i h => by rw [h, hc i] at hy; cases hy]
  exact hy

theorem eraseCommitments_cacheFin (key : IdealKey) (c : QueryCache HashSpec)
    (outputs : Fin UInt32.size → HashOutput)
    (hc : ∀ e, c (commitmentInputs key.publicParam key e) = none) :
    eraseCommitments key (HashSig.cacheFin c (commitmentInputs key.publicParam key) outputs) =
      c := by
  ext y : 1
  simp only [eraseCommitments, QueryCache.ofFn_apply]
  split_ifs with hy
  · obtain ⟨e, rfl⟩ := hy
    exact (hc e).symm
  · rw [HashSig.cacheFin_apply_of_not_mem _ _ _ _ fun e h => hy ⟨e, h⟩]

/-- The words of a run with commitments have the law of uniform words and the model. -/
theorem evalDist_wordsOfRun (key : IdealKey) :
    (wordsOfRun key <$> (simulateQ randomOracle (keygenWithCommitments key)).run ∅) =ᵈ
      (do
        let topWords ← $ᵗ (TopIndex → HashOutput)
        let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
        let run ← (simulateQ randomOracle (idealWordKeygen key topWords)).run ∅
        pure (run, topWords, commitmentWords)) := by
  have hstep : ∀ R ∈ support ((simulateQ randomOracle (queriedKeygen key)).run ∅),
      (wordsOfRun key <$> (simulateQ randomOracle
        ((fun words => (R.1, words)) <$> commitmentQueries key)).run R.2) =ᵈ
      ((fun words => (eraseResult key R, topWordOf key R.2, words)) <$>
        ($ᵗ (Fin UInt32.size → HashOutput))) := by
    intro R _
    obtain ⟨hres, hnone⟩ := run_facts _ _ (queriedKeygen_queryBound_commitment key) R ‹_›
    have hfresh : ∀ e, R.2 (commitmentInputs key.publicParam key e) = none := fun e =>
      hnone _ ⟨e, rfl⟩
    unfold commitmentQueries
    rw [simulateQ_map, StateT.run_map,
      HashSig.run_sequenceFin_fresh _ (commitmentInputs_injective _ key) R.2 hfresh]
    simp only [bind_pure_comp, Functor.map_map]
    refine (EvalDistEq.of_eq (congrArg (fun f => f <$> _) (funext fun outputs => ?_))).trans
      ((HashSig.evalDist_sequenceFin_uniform (R := HashOutput) UInt32.size).map _)
    rw [wordsOfRun_mk, eraseCommitments_cacheFin key R.2 outputs hfresh,
      (topWordOf_mono hres
        (le_cacheFin R.2 (commitmentInputs key.publicParam key) outputs hfresh)).1]
  unfold keygenWithCommitments
  rw [simulateQ_bind, StateT.run_bind, map_bind]
  refine (EvalDistEq.bind_congr_of_support _ fun R _ => hstep R ‹_›).trans ?_
  have h := (topWordsLaw key).bind_left
    (fun p => (fun words => (p.1, p.2, words)) <$> ($ᵗ (Fin UInt32.size → HashOutput)))
  rw [bind_map_left] at h
  refine h.trans ?_
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun topWords => ?_
  simp only [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- Part 2 of the marked start holds. The replay and the words of a warm cache have the law of
uniform words and the model key generation. -/
theorem sourceWordsLaw : SourceWordsLaw := fun key hk => by
  rw [warmRun_eq]
  refine (evalDist_map_congr_of_support _ _
    (fun w => wordsOfRun key (replayRun w.2 (keygenWithCommitments key))) fun w _ => ?_).trans ?_
  · obtain ⟨r, hr⟩ := warmHash_covers key hk w ‹_›
    exact warmWords_eq key w.2 r hr
  · have h := evalDist_replayRun_of_covered (warmHash key) (keygenWithCommitments key)
      fun w _ => ⟨_, (warmHash_covers key hk w ‹_›).choose_spec⟩
    exact (EvalDistEq.of_eq (Functor.map_map _ _ _).symm).trans
      ((h.map (wordsOfRun key)).trans (evalDist_wordsOfRun key))

end LeanXmssStaged.CappedChain

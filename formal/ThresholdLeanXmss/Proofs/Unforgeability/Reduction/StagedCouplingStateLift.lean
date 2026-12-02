module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingState
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.EagerPrefill

/-!
# The lift of the common completion

`completionLift` proves `CompletionLift`, and `answersSupport` proves `AnswersSupport`. The law on
the random oracle is a mix of the laws under answer functions. The eager commitments of the staged
key generation are in this argument and in no other place.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open ThresholdLeanXmss.Tprf

/-! ## One query under the answers -/

/-- A coin under the answers keeps the cache. -/
theorem answersImpl_coin_run (answers : Answers) (n : ℕ) (cache : Cache) :
    (answersImpl answers (.inl n)).run cache = (fun u => (u, cache)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
  roSim.run_apply_inl _ n cache

/-- A hash call under the answers gives the answer, and the cache after it agrees with the
answers. -/
theorem answersImpl_hash_run (answers : Answers) (input : HashInput) (cache : Cache)
    (hcache : cache.AgreesWithFn answers) :
    ∃ next : Cache, (answersImpl answers (.inr input)).run cache = pure (Id.run (answers input), next) ∧
      next.AgreesWithFn answers ∧ (cache input = none → next = cache.cacheQuery input (Id.run (answers input))) ∧
      (cache input ≠ none → next = cache) := by
  cases h : cache input with
  | some v =>
    refine ⟨cache, ?_, hcache, fun h' => by simp at h', fun _ => rfl⟩
    have hv : Id.run (answers input) = v := hcache h
    rw [hv]
    simpa [answersImpl] using QueryImpl.withCaching_run_some
      (fun input => (pure (Id.run (answers input)) : ProbComp _) : QueryImpl HashSpec ProbComp) (t := input) h
  | none =>
    refine ⟨cache.cacheQuery input (Id.run (answers input)), ?_, fun t r ht => ?_, fun _ => rfl, fun h' => absurd rfl h'⟩
    · simpa [answersImpl] using QueryImpl.withCaching_run_none
        (fun input => (pure (Id.run (answers input)) : ProbComp _) : QueryImpl HashSpec ProbComp) (t := input) h
    · by_cases ht' : t = input
      · subst ht'
        rw [QueryCache.cacheQuery_self] at ht
        exact Option.some.inj ht
      · rw [QueryCache.cacheQuery_of_ne _ _ ht'] at ht
        exact hcache ht

/-! ## An untagged hash call of the adversary under the answers -/

section OwnByte

variable {C : Committee}

/-- The ideal experiment forwards an untagged hash call to the oracle. -/
theorem idealImpl_untagged {x : HashInput} (hx : ¬Tagged x) (st : Log C × DeferredState × SimulatorState C) :
    (idealImpl (C := C) (.inl (.inr x))).run st =
      (fun u => (u, st)) <$> (liftM ((unifSpec + HashSpec).query (.inr x)) : RomComp HashOutput) := by
  show idealStepOver deferredSource st (.inl (.inr x)) = _
  exact ite_eq_right_of_eq_false _ _ (eq_false hx)

/-- An untagged hash call of the adversary on the left side under the answers. -/
theorem leftRun_ownByte (answers : Answers) {x : HashInput} (hx : ¬Tagged x) (s : LeftWorld C)
    (hs : s.cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache, leftRun answers (ownMonitored (C := C) (.inr x)) s =
        pure (Id.run (answers x), { s with cache := next }) ∧ next.AgreesWithFn answers ∧
      (s.cache x = none → next = s.cache.cacheQuery x (Id.run (answers x))) ∧ (s.cache x ≠ none → next = s.cache) := by
  obtain ⟨next, hrun, hnext, hmiss, hhit⟩ := answersImpl_hash_run answers x s.cache hs
  refine ⟨next, ?_, hnext, hmiss, hhit⟩
  simp [leftRun, ownMonitored, answersRun, idealImpl_untagged hx, hrun]

/-- An untagged hash call of the adversary on the right side under the answers. -/
theorem rightRun_ownByte (answers : Answers) {x : HashInput} (hx : ¬Tagged x) (w : StagedRun.World C)
    (hw : w.cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache, rightRun answers (ownR (C := C) (.inr x)) w =
        pure (Id.run (answers x), { w with cache := next }) ∧ next.AgreesWithFn answers ∧
      (w.cache x = none → next = w.cache.cacheQuery x (Id.run (answers x))) ∧ (w.cache x ≠ none → next = w.cache) := by
  obtain ⟨next, hrun, hnext, hmiss, hhit⟩ := answersImpl_hash_run answers x w.cache hw
  refine ⟨next, ?_, hnext, hmiss, hhit⟩
  simp only [rightRun, ownR, hx, ite_false, answersRun]
  simp [StagedRun.signerImpl]
  erw [WriterT.run_monadLift', simulateQ_map, simulateQ_spec_query]
  simp [hrun]

end OwnByte

/-! ## The hash inputs of a game -/

/-- From a cache with the answers at each input of `inputs`, the game on the random oracle is the
game under the answers. -/
def Fixes (inputs : Finset HashInput) {α : Type} (x : RomComp α) : Prop :=
  ∀ (answers : Answers) (cache record : Cache), (∀ i ∈ inputs, cache i = some (Id.run (answers i))) →
    record.AgreesWithFn answers →
      (simulateQ HashSpec.romImpl x).run' cache = (simulateQ (answersImpl answers) x).run' record

/-- Each game has a finite set of hash inputs that fixes it. -/
theorem exists_fixes {α : Type} (x : RomComp α) : ∃ inputs, Fixes inputs x := by
  induction x using OracleComp.inductionOn with
  | pure a => exact ⟨∅, fun answers cache record _ _ => by simp⟩
  | query_bind t k ih =>
    choose F hF using ih
    rcases t with n | input
    · have : Fintype ((unifSpec + HashSpec).Range (.inl n)) := inferInstanceAs (Fintype (Fin (n + 1)))
      refine ⟨Finset.univ.biUnion F, fun answers cache record hcache hrecord => ?_⟩
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run'_eq, StateT.run_bind, map_bind]
      rw [show (HashSpec.romImpl (.inl n)).run cache = _ from roSim.run_apply_inl _ n cache,
        answersImpl_coin_run answers n record]
      simp only [bind_map_left]
      refine bind_congr fun u => ?_
      have := hF u answers cache record (fun i hi => hcache i (Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _, hi⟩)) hrecord
      simpa only [StateT.run'_eq] using this
    · have : Fintype ((unifSpec + HashSpec).Range (.inr input)) := inferInstanceAs (Fintype HashOutput)
      refine ⟨insert input (Finset.univ.biUnion F), fun answers cache record hcache hrecord => ?_⟩
      obtain ⟨next, hrun, hnext, -, -⟩ := answersImpl_hash_run answers input record hrecord
      have hhit : (HashSpec.romImpl (.inr input)).run cache = pure (Id.run (answers input), cache) := by
        simpa using QueryImpl.withCaching_run_some uniformSampleImpl (t := input)
          (hcache input (Finset.mem_insert_self _ _))
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run'_eq, StateT.run_bind, map_bind]
      rw [hhit, hrun]
      simp only [pure_bind]
      have := hF (Id.run (answers input)) answers cache next (fun i hi => hcache i (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hi⟩))) hnext
      simpa only [StateT.run'_eq] using this

/-! ## The lift -/

/-- The common completion lifts to the random oracle. `prefill` of the threshold-PRF experiment
gives uniform values at the hash inputs of a game before the run, with no change of the law. -/
theorem completionLift : CompletionLift := by
  intro α β x y p q h
  obtain ⟨Fx, hx⟩ := exists_fixes x
  obtain ⟨Fy, hy⟩ := exists_fixes y
  let decode : HashInput → Option {i // i ∈ Fx ∪ Fy} := fun i => if hi : i ∈ Fx ∪ Fy then some ⟨i, hi⟩ else none
  have hdecode : ∀ input input' s, decode input = some s → decode input' = some s → input = input' := by
    intro input input' s h₁ h₂
    simp only [decode] at h₁ h₂
    split at h₁ <;> split at h₂ <;> simp_all
    rw [← h₂] at h₁
    exact congrArg Subtype.val h₁
  let ext : ({i // i ∈ Fx ∪ Fy} → HashOutput) → Answers := fun u i => if hi : i ∈ Fx ∪ Fy then u ⟨i, hi⟩ else default
  have key : ∀ {γ : Type} (z : RomComp γ) (Fz : Finset HashInput), Fixes Fz z → Fz ⊆ Fx ∪ Fy → ∀ r : γ → Prop,
      Pr{let a ← runIn (randomOracleModel HashSpec) z}[r a] =
        Pr{let a ← ($ᵗ ({i // i ∈ Fx ∪ Fy} → HashOutput) >>= fun u => runAnswers (ext u) z)}[r a] := by
    intro γ z Fz hz hsub r
    rw [SufCma.runIn_randomOracleModel, (prefill decode hdecode z ∅).prEvent_eq r]
    refine congrArg (fun m : ProbComp γ => Pr{let a ← m}[r a]) (bind_congr fun u => ?_)
    rw [runAnswers, answersRun, ← StateT.run'_eq]
    refine hz (ext u) _ ∅ (fun i hi => ?_) fun t r' ht => by simp at ht
    simp [overlay, decode, ext, Finset.mem_union.1 (hsub hi)]
    rfl
  rw [key x Fx hx Finset.subset_union_left p, key y Fy hy Finset.subset_union_right q]
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  exact tsum_congr fun u => by rw [h (ext u)]

/-- A run under the answers is a run on the random oracle. -/
theorem answersSupport : AnswersSupport := by
  intro answers α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro cache hcache z hz
    simp only [answersRun, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact ⟨by simp [romRun], hcache⟩
  | query_bind t k ih =>
    intro cache hcache z hz
    simp only [answersRun, romRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz ⊢
    obtain ⟨w, hw, hz⟩ := hz
    have hstep : w ∈ support ((HashSpec.romImpl t).run cache) ∧ w.2.AgreesWithFn answers := by
      rcases t with n | input
      · rw [answersImpl_coin_run] at hw
        rw [show (HashSpec.romImpl (.inl n)).run cache = _ from roSim.run_apply_inl _ n cache]
        refine ⟨hw, ?_⟩
        simp only [support_map, Set.mem_image] at hw
        obtain ⟨u, -, rfl⟩ := hw
        exact hcache
      · obtain ⟨next, hrun, hnext, hmiss, hhit⟩ := answersImpl_hash_run answers input cache hcache
        rw [hrun, mem_support_pure_iff] at hw
        subst hw
        refine ⟨?_, hnext⟩
        cases hc : cache input with
        | some v =>
          have hv : Id.run (answers input) = v := hcache hc
          rw [hhit (by simp [hc]), hv]
          have : (HashSpec.romImpl (.inr input)).run cache = pure (v, cache) := by
            simpa using QueryImpl.withCaching_run_some uniformSampleImpl (t := input) hc
          rw [this, mem_support_pure_iff]
        | none =>
          rw [hmiss hc]
          have : (HashSpec.romImpl (.inr input)).run cache =
              (fun v => (v, cache.cacheQuery input v)) <$> ($ᵗ HashOutput : ProbComp HashOutput) := by
            simpa using QueryImpl.withCaching_run_none uniformSampleImpl (t := input) hc
          rw [this, support_map]
          exact ⟨_, mem_support_uniformSample _, rfl⟩
    have hih := ih w.1 w.2 hstep.2 z hz
    exact ⟨⟨w, hstep.1, hih.1⟩, hih.2⟩

end ThresholdLeanXmss.Reduction.StagedCoupling

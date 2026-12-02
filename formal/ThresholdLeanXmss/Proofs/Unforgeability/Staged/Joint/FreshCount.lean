module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Fresh
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStructural
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawEncoding
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLaneRun

/-!
# The three charges of the fresh event

A commitment input is at no address of the model key generation.

So its class is disjoint from the bottom encoding class and from the structural class.

So the three charges of the fresh event share the budgets `q` and `172`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheView.encodingInput Ghost.expectedSimulatedCost_le_of_isQueryBoundP
    HashInput HashOutput HashSpec OracleWorld PublicParameter TweakFields.tag
    atHashAddress_tweakableHashInput_iff digestBits expectedSimulatedCost_indicator
    exists_encodingInput_of_encodingInputLeafIndex?_eq_some expectedSimulatedQueryCount
    expectedSimulatedQueryCount_or_of_disjoint fieldBytes_injective hashDomainFields_tag
    hashDomainTag isQueryBoundP_liftM_hashSpec romImpl tweakFields xmssRom_cache_le)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The commitment class is disjoint from the classes of the second lane -/

/-- A commitment input is at no address of the model key generation, for each parameter. -/
theorem not_keygenAddressed_commitmentInput (parameter : PublicParameter)
    (publicParam : Xmss.PublicParam) (e : UInt32) (seed : Xmss.Digest) :
    ¬ KeygenAddressedHashInput parameter (commitmentInput publicParam e seed) := by
  obtain ⟨p, rfl⟩ : ∃ p : PublicParameter, publicParam = ofParam p :=
    ⟨_, (ofDigest_toDigest publicParam).symm⟩
  rintro ⟨domain, htake, -⟩
  rw [commitmentInput_eq,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htake
  have hfields := fieldBytes_injective (List.append_inj htake (by simp)).2
  have htag := congrArg TweakFields.tag hfields
  have hseven : (tweakFields 7 1 (Xmss.layerHi .bottom 0).val e.toNat).tag = 7 := rfl
  rw [hashDomainFields_tag, hseven] at htag
  cases domain <;> simp only [hashDomainTag] at htag <;> exact absurd htag (by decide)

/-- No input is a bottom encoding input and a commitment input with another seed. -/
theorem encoding_commitment_disjoint (z : Input × View) (t : OracleWorld.Domain) :
    ¬ (encodingClass z t ∧ commitmentClass z t) := by
  rcases t with n | u
  · exact fun h => h.2.elim
  rintro ⟨hencoding, e, s, -, rfl⟩
  change (XmssSecurity.encodingInputLeafIndex? z.2.secretKey.parameter _).isSome at hencoding
  obtain ⟨index, hindex⟩ := Option.isSome_iff_exists.1 hencoding
  obtain ⟨input, hinput⟩ :=
    exists_encodingInput_of_encodingInputLeafIndex?_eq_some _ _ _ hindex
  have h : KeygenAddressedHashInput z.2.secretKey.parameter
      (Concrete.CacheView.encodingInput z.2.secretKey.parameter index input) :=
    ⟨.encoding index, (atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl⟩
  rw [hinput] at h
  exact not_keygenAddressed_commitmentInput _ _ e s h

/-- No input is moved by the masked structural target and a commitment input with another seed. -/
theorem structural_commitment_disjoint (z : Input × View) (t : OracleWorld.Domain) :
    ¬ (structuralClass z t ∧ commitmentClass z t) := by
  rcases t with n | u
  · exact fun h => h.2.elim
  rintro ⟨hmoved, e, s, -, rfl⟩
  exact not_structuralClass_of_fixed z (structuralTarget_eq_self z.2.secretKey z.2.cache
    (not_keygenAddressed_commitmentInput _ _ e s)) hmoved

/-! ## The three charges share the budgets -/

/-- The calls of the check in two disjoint classes add to the calls in their union. -/
theorem checkCount_or (z : Input × View) (a : AdvD) {R S : OracleWorld.Domain → Prop}
    [DecidablePred R] [DecidablePred S] (hdisjoint : ∀ t, ¬ (R t ∧ S t)) :
    checkCount R z a + checkCount S z a = checkCount (fun t => R t ∨ S t) z a := by
  unfold checkCount
  rw [← tsum_add]
  refine tsum_congr fun y => ?_
  rw [← mul_add, expectedSimulatedQueryCount_or_of_disjoint romImpl R S hdisjoint]

/-- The three charges of the fresh event share the budgets `q` and `172`. -/
theorem expectedCharge_fresh_le (j : StartLaw) (q : ℕ) (a : AdvD)
    (hadv : ∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q) :
    expectedCharge j a encodingClass + expectedCharge j a structuralClass +
        expectedCharge j a commitmentClass ≤ ((q + 172 : ℕ) : ℝ≥0∞) := by
  unfold expectedCharge
  rw [← tsum_add, ← tsum_add]
  calc _ ≤ ∑' z, Pr{let s ← j}[s = z] * ((q + 172 : ℕ) : ℝ≥0∞) := tsum_le_tsum fun z => by
        rw [← mul_add, ← mul_add]
        refine mul_le_mul' le_rfl ?_
        have hsecond : ∀ t, ¬ (encodingClass z t ∧ structuralClass z t) :=
          encoding_structural_disjoint z
        have hunion : ∀ t, ¬ ((encodingClass z t ∨ structuralClass z t) ∧ commitmentClass z t) :=
          fun t ⟨h, hc⟩ => h.elim (fun he => encoding_commitment_disjoint z t ⟨he, hc⟩)
            (fun hs => structural_commitment_disjoint z t ⟨hs, hc⟩)
        have hown : ownCount (encodingClass z) z a + ownCount (structuralClass z) z a +
            ownCount (commitmentClass z) z a ≤ q :=
          (add_le_add (ownCount_add_le_of_sub z a (U := fun t => encodingClass z t ∨
            structuralClass z t) hsecond (fun _ h => Or.inl h) (fun _ h => Or.inr h)) le_rfl).trans
            (ownCount_add_le z a q (R := fun t => encodingClass z t ∨ structuralClass z t)
              (S := commitmentClass z) hunion (fun _ => by rintro (h | h) <;> exact h)
              (fun _ h => h) (hadv _))
        have hcheck : checkCount (encodingClass z) z a + checkCount (structuralClass z) z a +
            checkCount (commitmentClass z) z a ≤ 172 := by
          rw [checkCount_or z a hsecond]
          exact checkCount_add_le z a hunion
        calc _ = ownCount (encodingClass z) z a + ownCount (structuralClass z) z a +
              ownCount (commitmentClass z) z a + (checkCount (encodingClass z) z a +
                checkCount (structuralClass z) z a + checkCount (commitmentClass z) z a) := by
              ring
          _ ≤ q + 172 := add_le_add hown hcheck
          _ = _ := by norm_cast
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)


/-! ## The calls at commitment inputs with another seed -/

/-- The eager signer makes no call at a commitment input with another seed. -/
theorem signer_commitmentClass_eq_zero (z : Input × View) (st : StateE) (q : RequestA)
    (c : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl (commitmentClass z) (schemeEager.sign st q) c = 0 := by
  have hbound := isQueryBoundP_answerEager
    (IsOtherCommitment z.1.1.1.publicKey.publicParam fun e => z.1.1.2.key.seed .bottom e)
    (fun publicParam address payload ⟨e, s, _, h⟩ =>
      commitmentInput_ne_thInput _ publicParam e s address payload h.symm) st q
  have h0 := Ghost.expectedSimulatedCost_le_of_isQueryBoundP romImpl (fun _ _ => le_rfl)
    (schemeEager.sign st q) 0 c (isQueryBoundP_liftM_hashSpec (p := commitmentClass z) _ hbound)
  rw [expectedSimulatedCost_indicator] at h0
  exact le_antisymm (by exact_mod_cast h0) zero_le

/-- The answer of a call is in the cache after the call. -/
theorem romImpl_answer_cached {u : HashInput} {c : QueryCache HashSpec}
    {r : HashOutput × QueryCache HashSpec} (hr : r ∈ support ((romImpl (.inr u)).run c)) :
    r.2 u = some r.1 := by
  rw [QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl hr]
  exact QueryCache.cacheQuery_self _ _ _

/-- Each own call of a traced run is in the final cache, with its answer. -/
theorem tracedRun_hash_cached {α : Type} (oa : OracleComp AdversarySpec α) (st : StateE)
    (c : QueryCache HashSpec) (z : ((α × StateE) × List Event) × QueryCache HashSpec)
    (hz : z ∈ support ((simulateQ HashSpec.romImpl ((simulateQ tracedImpl oa).run st).run).run c))
    (u : HashInput) (o : HashOutput) (hmem : Event.hash u o ∈ z.1.2) : z.2 u = some o := by
  induction oa using OracleComp.inductionOn generalizing st c z with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      simp at hmem
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
        simulateQ_map, StateT.run_map, mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, r, hr, rfl⟩ := hz
      rcases List.mem_append.1 hmem with hfirst | hrest
      · refine xmssRom_cache_le _ w.2 r hr ?_
        rcases t with t | q
        · have hlift : ((tracedImpl (.inl t)).run st).run =
              (fun u => ((u, st), eventOf (.inl t) u)) <$>
                (OracleWorld.query t : OracleComp OracleWorld _) := by
            rcases t with n | input <;> simp [tracedImpl, eventOf]
          rw [hlift, simulateQ_map, StateT.run_map, support_map] at hw
          obtain ⟨y, hy, rfl⟩ := hw
          simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map] at hy
          rcases t with n | input
          · simp [eventOf] at hfirst
          · simp only [eventOf, List.mem_singleton, Event.hash.injEq] at hfirst
            obtain ⟨rfl, rfl⟩ := hfirst
            exact romImpl_answer_cached hy
        · change w ∈ support ((simulateQ HashSpec.romImpl ((fun result =>
            (result, [Event.request q result.1])) <$> schemeEager.sign st q)).run c) at hw
          rw [simulateQ_map, StateT.run_map, support_map] at hw
          obtain ⟨x, -, rfl⟩ := hw
          simp at hfirst
      · exact ih w.1.1.1 w.1.1.2 w.2 r hr hrest


/-- Each own call of the prepared run with a trace is in the final cache, with its answer. -/
theorem preparedRun_hash_cached (j : StartLaw) (a : AdvD)
    (w : (((PublicKeyA × StateE) × ((SufCma.Forgery Xmss.Message AnswerA × List Event) × SLog) ×
      Bool) × QueryCache HashSpec) × View)
    (hw : w ∈ support (preparedRun j (withTrace a.main) checkTraced)) (u : HashInput)
    (o : HashOutput) (hmem : Event.hash u o ∈ w.1.1.2.1.1.2) : w.1.2 u = some o := by
  unfold preparedRun at hw
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨⟨x, v⟩, -, r, hr, rfl⟩ := hw
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨y, hy, b, hb, hr⟩ := hr
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
  subst hr
  rw [runWithSigner_withTrace_eq, simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact xmssRom_cache_le _ z.2 b hb (tracedRun_hash_cached _ _ _ z hz u o hmem)


/-! ## The bound of the fresh event -/

/-- The fresh event costs `(q + 172) / 2^128` on the instrumented run, from the three charges.

The match of a forged opening shares the budget `172` of the check. -/
theorem freshEvent_le (j : StartLaw) (hj : Starts j) (hfree : EncodingFreeStart j)
    (hclean : CleanStructuralWarmStart j) (hcommitmentFree : CommitmentFreeStart j)
    (hselection : GuardedSelectionCount j) (hstructural : StructuralCount j)
    (hcommitment : CommitmentMatchCount j) (q : ℕ) (a : AdvD)
    (hadv : ∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q)
    (hq : q < 2 ^ 127) :
    -- The own calls of a run are in its final cache, and the signer calls no commitment input.
    Pr{let x ← instrumentedRun j a}[FreshEvent x] ≤
      ((q + 172 : ℕ) : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
  calc _ ≤ Pr{let x ← instrumentedRun j a}[((x.1.1.1.2.2 = true ∧ GuardedSelection x) ∨
          (x.1.1.1.2.2 = true ∧ StructuralCollision x)) ∨
          (x.1.1.1.2.2 = true ∧ CommitmentMatchOf x)] := by
        refine prEvent_mono_of_support _ _ _ fun x _ => ?_
        rintro ⟨hwin, h | h | h⟩
        · exact Or.inl (Or.inl ⟨hwin, h⟩)
        · exact Or.inl (Or.inr ⟨hwin, h⟩)
        · exact Or.inr ⟨hwin, h⟩
    _ ≤ Pr{let x ← instrumentedRun j a}[x.1.1.1.2.2 = true ∧ GuardedSelection x] +
          Pr{let x ← instrumentedRun j a}[x.1.1.1.2.2 = true ∧ StructuralCollision x] +
          Pr{let x ← instrumentedRun j a}[x.1.1.1.2.2 = true ∧ CommitmentMatchOf x] :=
        (prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl)
    _ ≤ expectedCharge j a encodingClass / ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
          expectedCharge j a structuralClass / ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
          expectedCharge j a commitmentClass / ((2 ^ digestBits : ℕ) : ℝ≥0∞) :=
        add_le_add (add_le_add (hselection hj hfree q a hadv hq) (hstructural hj hclean a))
          (hcommitment hj hcommitmentFree a)
    _ = (expectedCharge j a encodingClass + expectedCharge j a structuralClass +
          expectedCharge j a commitmentClass) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.add_div, ENNReal.add_div]
    _ ≤ _ := ENNReal.div_le_div_right (expectedCharge_fresh_le j q a hadv) _

end LeanXmssStaged.CappedChain

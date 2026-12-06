module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoRun

/-!
# A comparison at the commit prefix

Reading both lists and comparing their digests detects an existing hit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable
variable {C : Committee}

/-- A computation with coins and the stream oracle. -/
abbrev Comp (C : Committee) := OracleComp (unifSpec + StreamWorld HashSpec C)
/-- **Single-guess error**, the reciprocal of the size of the oracle answer space. -/
abbrev unitError : ℝ≥0∞ := (2 ^ 256 : ℝ≥0∞)⁻¹

/-- A byte oracle read at the given input. -/
def read (x : HashInput) : Comp C HashOutput :=
  liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl x)))

/-- The derivation answers for the shared terms in the sender's view, in echo order. -/
def values (v : C.Party → C.Party → Parts C) (i j : C.Party) : Comp C (List Seed) :=
  (sharedTerms i j).mapM fun T => seedOfOutput <$> read (termInput v i T)

/-- Test whether distinct inputs have the same digest. -/
def compareCells (x y : HashInput) : Comp C Bool := do
  if x = y then return false
  let b ← read y
  let a ← read x
  return decide (a = b)

/-- Compare the digests of the shared-term lists in the two operators' views. -/
def compareOpenings (v : C.Party → C.Party → Parts C) (i j : C.Party) : Comp C Bool := do
  let a ← values v i j
  let b ← values v j i
  compareCells (sharedKeysBytes .seedGen a) (sharedKeysBytes .seedGen b)

private theorem read_settled {x : HashInput} {y : HashOutput} {w : World HashSpec C}
    (h : w.1 x = some y) : Settled w (read x) y := by
  unfold Settled read
  rw [simulateQ_spec_query]
  exact hash_run_cached h

private theorem values_settled (v : C.Party → C.Party → Parts C) (i j : C.Party)
    (w : World HashSpec C) (h : ∀ T ∈ sharedTerms i j, (w.1 (termInput v i T)).isSome) :
    Settled w (values v i j) ((sharedTerms i j).map (termSeed w.1 v i)) := by
  apply Settled.mapM'
  intro T hT
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h T hT)
  simpa only [termSeed, hy, Option.map_some, Option.getD_some] using
    (read_settled (w := w) hy).map' seedOfOutput

private theorem settled_then {α β : Type} {w : World HashSpec C} {a : α} {oa : Comp C α}
    (h : Settled w oa a) (k : α → Comp C β) : law (oa >>= k) w = law (k a) w := by
  unfold Settled at h
  simp only [law, simulateQ_bind, StateT.run'_eq, StateT.run_bind, h, pure_bind]

private theorem compareOpenings_comparison (v : C.Party → C.Party → Parts C) (i j : C.Party)
    (w : World HashSpec C) (hi : ∀ T ∈ sharedTerms i j, (w.1 (termInput v i T)).isSome)
    (hj : ∀ T ∈ sharedTerms j i, (w.1 (termInput v j T)).isSome) :
    law (compareOpenings v i j) w = law (compareCells (input w.1 v i j) (input w.1 v j i)) w := by
  unfold compareOpenings
  rw [settled_then (values_settled v i j w hi), settled_then (values_settled v j i w hj)]
  rfl

private theorem hit_compareOpenings (v : C.Party → C.Party → Parts C) (i j : C.Party)
    (w : World HashSpec C) (h : PairHit v i j w.1) : law (compareOpenings v i j) w = pure true := by
  obtain ⟨hne, ⟨y, ha, hb⟩, ht⟩ := h
  rw [compareOpenings_comparison v i j w (fun T h => (ht T h).1) (fun T h => (ht T (sharedTerms_comm j i ▸ h)).2)]
  simp only [compareCells, hne, ↓reduceIte, settled_then (read_settled (w := w) hb),
    settled_then (read_settled (w := w) ha), decide_true, law_pure]

/-- Reading both lists at the start bounds the probability of an echo collision in the final
table. -/
theorem pairHit_le_compareOpenings {α : Type} (v : C.Party → C.Party → Parts C) (i j : C.Party)
    (oa : Comp C α) (w : World HashSpec C) :
    Pr{let z ← (simulateQ worldImpl oa).run w}[PairHit v i j z.2.1] ≤
      Pr{let b ← law (compareOpenings v i j) w}[b = true] := by
  rw [← prEvent_law_drop_all (· = true) oa (compareOpenings v i j) w]
  unfold law
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine prEvent_le_prEvent_bind_of_support _ _ _ _ fun z _ h => ?_
  change Pr{let b ← law (compareOpenings v i j) z.2}[b = true] = 1
  rw [hit_compareOpenings v i j z.2 h]
  simp

private theorem comparison_fresh (x y : HashInput) (w : World HashSpec C) (hx : w.1 x = none) :
    Pr{let b ← law (compareCells x y) w}[b = true] ≤ unitError := by
  unfold compareCells
  split_ifs with hxy
  · simp [law_pure]
  rw [show read (C := C) y = liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl y))) from rfl, law_query_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  have hz' : z.2.1 x = none := by
    cases hy : w.1 y with
    | some b =>
      rw [hash_run_cached hy, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ hx
    | none =>
      rw [hash_run_fresh hy, mem_support_bind_iff] at hz
      obtain ⟨b, -, hz⟩ := hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact (QueryCache.cacheQuery_of_ne _ _ hxy).trans hx
  rw [show read (C := C) x = liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl x))) from rfl,
    law_query_bind, hash_run_fresh hz', bind_assoc]
  simp only [law_pure, bind_pure_comp, map_pure, prEvent_map, decide_eq_true_eq]
  have hc : Fintype.card HashOutput = 2 ^ 256 := by rw [← FinEnum.card_eq_fintypeCard]; rfl
  change Pr{let a ← ($ᵗ HashOutput : ProbComp HashOutput)}[a = z.1] ≤ unitError
  rw [SampleableType.prEvent_uniformSample_eq_singleton, hc, Nat.cast_pow, Nat.cast_ofNat]

/-- Presampling distinct empty cells preserves the law of a Boolean test. -/
theorem presample_law (b : Comp C Bool) (w : World HashSpec C) (xs : List HashInput)
    (hd : xs.Nodup) (he : ∀ x ∈ xs, w.1 x = none) :
    Pr{let z ← law b w}[z = true] =
      Pr{let z ← presampleCells xs w.1 >>= fun s => law b (s, w.2)}[z = true] := by
  have h := (worldImpl_presample_cells b xs hd w.1 w.2 he).prEvent_eq (fun r => r.1 = true)
  simp only [law, StateT.run'_eq, prEvent_map, prEvent_bind_eq_tsum] at h ⊢
  exact h

/-- Key derivation and shared-key hashing use distinct tags. -/
theorem derive_ne_shared (k : KeyKind) (a b : List Seed) :
    deriveBytes .seedGen k a ≠ sharedKeysBytes .seedGen b := by
  intro h
  have hl := congrArg List.length h
  simp only [sharedKeysBytes, deriveBytes, List.length_append,
    Tsig.length_tag "thlxmss-shared-keys" (by decide), Tsig.length_tag "thlxmss-derive" (by decide),
    List.length_cons, List.length_nil, length_seedsBytes] at hl
  omega

/-- With the candidate derive answers fixed, the comparison of two different inputs with a
fresh first cell costs one uniform answer. The remaining derive cells can be filled in advance. -/
theorem compareOpenings_le_of_new (v : C.Party → C.Party → Parts C) (i j : C.Party) (w : World HashSpec C)
    (hnew : ∀ c : HashSpec.QueryCache, w.1 ≤ c → ∀ L, input c v i j = sharedKeysBytes .seedGen L →
      w.1 (sharedKeysBytes .seedGen L) = none) :
    Pr{let b ← law (compareOpenings v i j) w}[b = true] ≤ unitError := by
  let all := (sharedTerms i j).map (termInput v i) ++ (sharedTerms j i).map (termInput v j)
  let xs := all.dedup.filter fun x => (w.1 x).isNone
  have hd : xs.Nodup := (List.nodup_dedup _).filter _
  have he : ∀ x ∈ xs, w.1 x = none := fun x hx => Option.isNone_iff_eq_none.1 (List.mem_filter.1 hx).2
  rw [presample_law _ _ xs hd he]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun c hc => ?_
  have le : w.1 ≤ c := by
    intro x a ha
    rw [presampleCells_keeps xs w.1 c hc x (fun hx => by rw [he x hx] at ha; cases ha)]
    exact ha
  have filled : ∀ x ∈ all, (c x).isSome := by
    intro x hx
    apply Option.isSome_iff_ne_none.2
    by_cases h : w.1 x = none
    · exact presampleCells_filled _ _ _ hc x (.inl (List.mem_filter.2 ⟨List.mem_dedup.2 hx,
        Option.isNone_iff_eq_none.2 h⟩))
    · exact presampleCells_filled _ _ _ hc x (.inr h)
  rw [compareOpenings_comparison v i j _ (fun T ht => filled _ (List.mem_append_left _ (List.mem_map_of_mem ht)))
    (fun T ht => filled _ (List.mem_append_right _ (List.mem_map_of_mem ht)))]
  apply comparison_fresh
  change c (input c v i j) = none
  rw [presampleCells_keeps xs w.1 c hc _ ?_]
  · exact hnew c le _ rfl
  · intro h
    have hmem := List.mem_dedup.1 (List.mem_filter.1 h).1
    have hne : ∀ a T, termInput v a T ≠ input c v i j := fun a T h =>
      derive_ne_shared _ _ _ h
    rcases List.mem_append.1 hmem with h | h <;> obtain ⟨T, -, heq⟩ := List.mem_map.1 h
    · exact hne i T heq
    · exact hne j T heq

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

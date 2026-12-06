module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealRest

/-!
# Cached cells as fixed answers

From a world that holds the cells of a set `S` with the answers `v0`, a computation runs as the
computation with each call at a cell of `S` replaced by its answer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open OracleComp OracleSpec ENNReal

section

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- **Hidden cells** for the parts `own`. These are commitments between honest operators, term
derivations for terms the coalition lacks, and pair derivations between honest operators. -/
def idealHiddenCells (D : Coalition C) (own : C.Party → Parts C) : List HashInput :=
  ((C.parties.filter (· ∉ D.1)).flatMap fun i => (C.parties.filter (· ∉ D.1)).map fun j =>
      commitBytes .seedGen i j (revealTo .seedGen (own i) i j)) ++
    (C.terms.filter fun T => ¬ KnownTo D.1 T).map (fun T => deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)) ++
    ((Finset.univ : Finset C.Pair).toList.filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1).map
      fun p => deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1]

/-- Each hidden cell is a cell of the seed generation. -/
theorem seedGenCell_of_mem_idealHiddenCells {D : Coalition C} {own : C.Party → Parts C}
    {b : HashInput} (h : b ∈ idealHiddenCells D own) : SeedGenCell C b := by
  simp only [idealHiddenCells, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with (⟨i, -, j, -, rfl⟩ | ⟨T, -, rfl⟩) | ⟨p, -, rfl⟩
  · exact Or.inl ⟨i, j, _, rfl⟩
  · exact Or.inr (Or.inl ⟨.term, _, rfl⟩)
  · exact Or.inr (Or.inl ⟨.pair, _, rfl⟩)

/-- The number of pairs of operators. -/
theorem card_pair_le : Fintype.card C.Pair ≤ C.n.choose 2 := by
  have inj : Function.Injective fun p : C.Pair =>
      (⟨{p.1.1, p.1.2}, Finset.card_pair (ne_of_lt p.2)⟩ : {s : Finset C.Party // s.card = 2}) := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
    simp only [Subtype.mk.injEq] at h
    have hc : c ∈ ({a, b} : Finset C.Party) := by rw [h]; simp
    have hd : d ∈ ({a, b} : Finset C.Party) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    simp only at hab hcd
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact absurd hcd (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (hab.trans hcd) (lt_irrefl _)
    · exact absurd hcd (lt_irrefl _)
  have := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_finset_len, Fintype.card_fin] at this

variable (Th : HashInput → HashOutput)

/-- From the start cache, a run of the world has the law of the draw of the hidden cells of
`own` followed by the run from the cache with these cells. -/
private theorem worldImpl_presample_idealHiddenCells {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (D : Coalition C)
    (own : C.Party → Parts C) (c : (StreamInput C →ₒ Bit).QueryCache) :
    (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run (baseCache Th, c) =ᵈ
      (presampleCells (idealHiddenCells D own).dedup (baseCache Th) >>= fun s =>
        (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run (s, c)) :=
  worldImpl_presample_cells oa _ (List.nodup_dedup _) _ c fun _ hx =>
    baseCache_seedGenCell Th (seedGenCell_of_mem_idealHiddenCells (List.mem_dedup.1 hx))

end

section

variable {C : Committee} {κ : Type} [DecidableEq κ] {R : Type} [SampleableType R]

/-- The calls of a computation with each hash call at a cell of `S` replaced by the answer `v0`. -/
def cachedImpl (S : κ → Prop) [DecidablePred S] (v0 : κ → R) :
    QueryImpl (unifSpec + StreamWorld (κ →ₒ R) C) (OracleComp (unifSpec + StreamWorld (κ →ₒ R) C))
  | .inl n => liftM (OracleSpec.query (spec := unifSpec + StreamWorld (κ →ₒ R) C) (.inl n))
  | .inr (.inl x) => if S x then (pure (v0 x) : OracleComp (unifSpec + StreamWorld (κ →ₒ R) C) R)
      else liftM (OracleSpec.query (spec := unifSpec + StreamWorld (κ →ₒ R) C) (.inr (.inl x)))
  | .inr (.inr x) => liftM (OracleSpec.query (spec := unifSpec + StreamWorld (κ →ₒ R) C)
      (.inr (.inr x)))

/-- From a world that holds each cell of `S` with its answer in `v0`, a computation runs as the
computation with these calls replaced by their answers. -/
private theorem run_simulateQ_cachedImpl (S : κ → Prop) [DecidablePred S] (v0 : κ → R) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld (κ →ₒ R) C) α) (w : World (κ →ₒ R) C)
    (hw : ∀ x, S x → w.1 x = some (v0 x)) :
    (simulateQ worldImpl (simulateQ (cachedImpl S v0) oa)).run w =
      (simulateQ worldImpl oa).run w := by
  induction oa using OracleComp.inductionOn generalizing w with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind]
    rcases t with n | x | x
    · simp only [cachedImpl, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map, worldImpl, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun a => ih a w hw
    · have e : ∀ (y : κ) (s : World (κ →ₒ R) C), (worldImpl (C := C) (.inr (.inl y))).run s =
          (fun r => (r.1, (r.2, s.2))) <$> ((κ →ₒ R).randomOracle y).run s.1 := fun _ _ => rfl
      by_cases hS : S x
      · simp only [cachedImpl, hS, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
        rw [e, OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ (hw x hS), map_pure,
          pure_bind]
        exact ih (v0 x) w hw
      · simp only [cachedImpl, hS, ↓reduceIte, simulateQ_query, OracleQuery.cont_query,
          OracleQuery.input_query, id_map, e, bind_map_left]
        cases hc : w.1 x with
        | some v =>
          rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hc, pure_bind, pure_bind]
          exact ih v w hw
        | none =>
          rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hc, bind_map_left,
            bind_map_left]
          refine bind_congr fun u => ih u (w.1.cacheQuery x u, w.2) fun y hy => ?_
          have hne : y ≠ x := fun h => hS (h ▸ hy)
          rw [QueryCache.cacheQuery_of_ne _ _ hne]
          exact hw y hy
    · have e : (worldImpl (hs := κ →ₒ R) (C := C) (.inr (.inr x))).run w =
          (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run w.2 := rfl
      simp only [cachedImpl, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map, e, bind_map_left]
      exact bind_congr fun r => ih r.1 (w.1, r.2) hw

section Hit

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]

attribute [local instance] Classical.propDecidable

/-- The draws of cells of `cells` leave the cache outside `cells`. -/
private theorem presampleCells_bind_region (cells : List ι) {β : Type}
    (f : hs.QueryCache → hs.QueryCache → ProbComp β) :
    ∀ (xs : List ι) (s : hs.QueryCache), (∀ x ∈ xs, x ∈ cells) →
      (presampleCells xs s >>= fun s' => f s' (regionCache (fun y => ¬ y ∈ cells) s')) =
        (presampleCells xs s >>= fun s' => f s' (regionCache (fun y => ¬ y ∈ cells) s))
  | [], s, _ => by simp [presampleCells]
  | x :: xs, s, h => by
    simp only [presampleCells, bind_assoc]
    refine bind_congr fun v => ?_
    rw [presampleCells_bind_region cells f xs _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    have hx : x ∈ cells := h x List.mem_cons_self
    have e : regionCache (fun y => ¬ y ∈ cells) (s.cacheQuery x v) =
        regionCache (fun y => ¬ y ∈ cells) s := by
      refine QueryCache.ext fun t => ?_
      by_cases ht : t ∈ cells
      · simp [regionCache, QueryCache.ofFn_apply, ht]
      · have hne : t ≠ x := fun h => ht (h ▸ hx)
        simp [regionCache, QueryCache.ofFn_apply, ht, QueryCache.cacheQuery_of_ne _ _ hne]
    rw [e]

/-- After the draws of the cells `xs`, each cell of `xs` and each filled cell is filled. -/
theorem presampleCells_filled : ∀ (xs : List ι) (s s' : hs.QueryCache),
    s' ∈ support (presampleCells xs s) → ∀ x, (x ∈ xs ∨ s x ≠ none) → s' x ≠ none
  | [], s, s', h, x, hx => by
    simp only [presampleCells, support_pure, Set.mem_singleton_iff] at h
    subst h
    rcases hx with h | h
    · simp at h
    · exact h
  | y :: xs, s, s', h, x, hx => by
    simp only [presampleCells, support_bind, Set.mem_iUnion] at h
    obtain ⟨v, -, h⟩ := h
    refine presampleCells_filled xs _ s' h x ?_
    by_cases hxy : x = y
    · subst hxy
      right
      simp [QueryCache.cacheQuery_self]
    · rcases hx with h | h
      · left
        simpa [hxy] using h
      · right
        rwa [QueryCache.cacheQuery_of_ne _ _ hxy]

omit [∀ t, SampleableType (hs.Range t)] in
/-- A cache with no cell of `cells` is its own part outside `cells`. -/
private theorem regionCache_of_none (cells : List ι) {s0 : hs.QueryCache}
    (hs0 : ∀ x ∈ cells, s0 x = none) : regionCache (fun y => ¬ y ∈ cells) s0 = s0 := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : t ∈ cells
  · simp [regionCache, QueryCache.ofFn_apply, ht, hs0 t ht]
  · simp [regionCache, QueryCache.ofFn_apply, ht]

/-- Presampling cells changes acceptance by at most the probability that one of those cells is
filled in the run without presampling. The computation can read the sampled cache. -/
theorem presample_abs_sub_le_hit (cells : List ι) (s0 : hs.QueryCache)
    (hs0 : ∀ x ∈ cells, s0 x = none) (c : (StreamInput C →ₒ Bit).QueryCache)
    (oa : hs.QueryCache → OracleComp (unifSpec + StreamWorld hs C) Bool) :
    |(Pr{let b ← presampleCells cells s0 >>= fun s =>
          Prod.fst <$> (simulateQ worldImpl (oa s)).run (s, c)}[b = true]).toReal -
      (Pr{let b ← presampleCells cells s0 >>= fun s =>
          Prod.fst <$> (simulateQ worldImpl (oa s)).run (s0, c)}[b = true]).toReal| ≤
      (Pr{let b ← presampleCells cells s0 >>= fun s =>
          (fun z => decide (∃ y, y ∈ cells ∧ z.2.1 y ≠ none)) <$>
            (simulateQ worldImpl (oa s)).run (s0, c)}[b = true]).toReal := by
  have h := abs_prEvent_bind_sub_le (presampleCells cells s0)
    (fun s => Prod.fst <$> (simulateQ worldImpl (oa s)).run (s, c))
    (fun s => Prod.fst <$> (simulateQ worldImpl (oa s)).run
      (regionCache (fun y => ¬ y ∈ cells) s, c))
    (fun s => (fun z => decide (∃ y, y ∈ cells ∧ z.2.1 y ≠ none)) <$>
      (simulateQ worldImpl (oa s)).run (regionCache (fun y => ¬ y ∈ cells) s, c))
    (fun s => by
      simpa only [prEvent_map, Function.comp_def, decide_eq_true_eq] using
        worldImpl_abs_sub_le_hit (fun y => y ∈ cells) s c (oa s))
  rwa [presampleCells_bind_region cells
      (fun s r => Prod.fst <$> (simulateQ worldImpl (oa s)).run (r, c)) cells s0 fun _ h => h,
    presampleCells_bind_region cells
      (fun s r => (fun z => decide (∃ y, y ∈ cells ∧ z.2.1 y ≠ none)) <$>
        (simulateQ worldImpl (oa s)).run (r, c)) cells s0 fun _ h => h,
    regionCache_of_none cells hs0] at h

end Hit

section Ideal

variable {E : Type} (aes : Aes)

attribute [local instance] Classical.propDecidable

/-- A hash call of an honest operator at a cell of `S` reads its answer in `v0`. -/
private theorem simulateQ_cachedImpl_liftStreams_query (S : HashInput → Prop) [DecidablePred S]
    (v0 : HashInput → HashOutput) {b : HashInput} (hb : S b) :
    simulateQ (cachedImpl (C := C) S v0) (Dkg.liftStreams (C := C)
      ((fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) <$>
        (query (spec := unifSpec + HashSpec) (.inr b) : OracleComp (unifSpec + HashSpec) _))) =
      pure (Lanes4.read ⟨(digestEquiv (v0 b)).toArray⟩ 0) := by
  have e : Dkg.liftStreams (C := C) ((fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) <$>
      (query (spec := unifSpec + HashSpec) (.inr b) : OracleComp (unifSpec + HashSpec) _)) =
      liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl b))) >>=
        fun v => pure (Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) := rfl
  rw [e, simulateQ_bind, simulateQ_query]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map, cachedImpl, hb, ↓reduceIte,
    pure_bind, simulateQ_pure]

/-- A commitment of an honest operator at a cell of `S` reads its answer in `v0`. -/
private theorem simulateQ_cachedImpl_commit (D : Coalition C) (S : HashInput → Prop) [DecidablePred S]
    (v0 : HashInput → HashOutput) {i j : C.Party} {reveal : List Seed}
    (hb : S (commitBytes .seedGen i j reveal)) :
    simulateQ (cachedImpl (C := C) S v0)
        ((hiddenHash (romHash C aes) D).commit .seedGen i j reveal) =
      pure (Lanes4.read ⟨(digestEquiv (v0 (commitBytes .seedGen i j reveal))).toArray⟩ 0) :=
  simulateQ_cachedImpl_liftStreams_query S v0 hb

/-- A derivation of an honest operator at a cell of `S` reads its answer in `v0`. -/
private theorem simulateQ_cachedImpl_derive (D : Coalition C) (S : HashInput → Prop) [DecidablePred S]
    (v0 : HashInput → HashOutput) {kind : KeyKind} {parts : List Seed}
    (hb : S (deriveBytes .seedGen kind parts)) :
    simulateQ (cachedImpl (C := C) S v0)
        ((hiddenHash (romHash C aes) D).derive .seedGen kind parts) =
      pure (Lanes4.read ⟨(digestEquiv (v0 (deriveBytes .seedGen kind parts))).toArray⟩ 0) :=
  simulateQ_cachedImpl_liftStreams_query S v0 hb

/-- **The private values read from the answers** `v0` at the hidden cells of the parts `own`. -/
def cachedPriv (own : C.Party → Parts C) (v0 : HashInput → HashOutput) : SeedPriv C :=
  ⟨fun i j => Lanes4.read ⟨(digestEquiv (v0 (commitBytes .seedGen i j
      (revealTo .seedGen (own i) i j)))).toArray⟩ 0,
    fun T => Lanes4.read ⟨(digestEquiv (v0 (deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)))).toArray⟩ 0,
    fun p => Lanes4.read ⟨(digestEquiv (v0 (deriveBytes .seedGen .pair
      [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1]))).toArray⟩ 0⟩

omit [DecidableEq κ] [SampleableType R] in
private theorem commitBytes_mem_idealHiddenCells {D : Coalition C} (own : C.Party → Parts C) {i j : C.Party}
    (hi : i ∉ D.1) (hj : j ∉ D.1) :
    commitBytes .seedGen i j (revealTo .seedGen (own i) i j) ∈ idealHiddenCells D own := by
  simp only [idealHiddenCells, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
  exact Or.inl (Or.inl ⟨i, ⟨List.mem_finRange i, decide_eq_true hi⟩, j,
    ⟨List.mem_finRange j, decide_eq_true hj⟩, rfl⟩)

/-- The commitments of an honest operator with the hidden answers are its ideal commitments. -/
private theorem simulateQ_cachedImpl_commitments (D : Coalition C) (own : C.Party → Parts C)
    (v0 : HashInput → HashOutput) {i : C.Party} (hi : i ∉ D.1) :
    simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (C.parties.mapM fun j => (hiddenHash (romHash C aes) D).commit .seedGen i j
          (revealTo .seedGen (own i) i j)) =
      simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (idealCommitments (hiddenHash (romHash C aes) D) D (cachedPriv own v0) i (own i)) := by
  unfold idealCommitments
  generalize C.parties = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mapM_cons, simulateQ_bind, ih]
    by_cases hj : j ∈ D.1
    · simp only [hj, not_true_eq_false, ↓reduceIte]
    · simp only [hj, not_false_eq_true, ↓reduceIte, simulateQ_pure,
        simulateQ_cachedImpl_commit aes D _ v0 (commitBytes_mem_idealHiddenCells own hi hj)]
      rfl

/-- The openings that an honest operator checks with the hidden answers are its ideal openings, if
each honest sender revealed its honest reveal. -/
theorem simulateQ_cachedImpl_opens (D : Coalition C) (own : C.Party → Parts C)
    (v0 : HashInput → HashOutput) {i : C.Party} (hi : i ∉ D.1) (revealed : Mail C E)
    (honest : ∀ j, j ∉ D.1 → j ≠ i → Msg.hashesOf (revealed j) = revealTo .seedGen (own j) j i) :
    simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (C.parties.mapM fun j => (hiddenHash (romHash C aes) D).commit .seedGen j i
          (Msg.hashesOf (revealed j))) =
      simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (idealOpens (hiddenHash (romHash C aes) D) D (cachedPriv own v0) i revealed) := by
  unfold idealOpens
  generalize C.parties = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mapM_cons, simulateQ_bind, ih]
    by_cases hj : j ∉ D.1 ∧ j ≠ i
    · simp only [hj, not_false_eq_true, ne_eq, and_self, ↓reduceIte, simulateQ_pure,
        honest j hj.1 hj.2,
        simulateQ_cachedImpl_commit aes D _ v0 (commitBytes_mem_idealHiddenCells own hj.1 hi)]
      rfl
    · simp only [hj, ↓reduceIte]

/-- The keys that an honest operator derives with the hidden answers are its ideal keys, if its
view holds the honest parts at each hidden term and at each pair with an honest operator. -/
private theorem simulateQ_cachedImpl_deriveKeys (D : Coalition C) (own : C.Party → Parts C)
    (v0 : HashInput → HashOutput) {i : C.Party} (hi : i ∉ D.1) (view : C.Party → Parts C)
    (term : ∀ T, ¬ KnownTo D.1 T → i ∈ C.holders T →
      (C.parties.filter (· ∈ C.holders T)).map (fun j => (view j).term T) =
        (C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)
    (pair : ∀ j (h : j ≠ i), j ∉ D.1 →
      [(view (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
        (view (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1] =
      [(own (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
        (own (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]) :
    simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i view) =
      simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (deriveKeysIdeal (hiddenHash (romHash C aes) D) D (cachedPriv own v0) i view) := by
  have terms : ∀ l : List C.Term, simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
      (l.mapM fun T => if i ∈ C.holders T then (hiddenHash (romHash C aes) D).derive .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T) else pure zeroSeed) =
      simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (l.mapM fun T => if i ∈ C.holders T then
          (if KnownTo D.1 T then (hiddenHash (romHash C aes) D).derive .seedGen .term
            ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T)
          else pure ((cachedPriv own v0).term T)) else pure zeroSeed) := by
    intro l
    induction l with
    | nil => rfl
    | cons T l ih =>
      simp only [List.mapM_cons, simulateQ_bind, ih]
      by_cases hT : i ∈ C.holders T
      · by_cases hK : KnownTo D.1 T
        · simp only [hT, hK, ↓reduceIte]
        · have hb : deriveBytes .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map
              fun j => (own j).term T) ∈ idealHiddenCells D own := by
            simp only [idealHiddenCells, List.mem_append, List.mem_map, List.mem_filter]
            exact Or.inl (Or.inr ⟨T, ⟨Finset.mem_toList.2 (Finset.mem_univ T),
              decide_eq_true hK⟩, rfl⟩)
          simp only [hT, hK, ↓reduceIte, term T hK hT, simulateQ_pure,
            simulateQ_cachedImpl_derive aes D _ v0 hb]
          rfl
      · simp only [hT, ↓reduceIte]
  have pairs : ∀ l : List C.Party, simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
      (l.mapM fun j => if h : j = i then pure zeroSeed else
        (hiddenHash (romHash C aes) D).derive .seedGen .pair
          [(view (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
            (view (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]) =
      simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (l.mapM fun j => if h : j = i then pure zeroSeed else
          (if j ∈ D.1 then (hiddenHash (romHash C aes) D).derive .seedGen .pair
            [(view (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
              (view (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]
          else pure ((cachedPriv own v0).pair (C.pairOf i j (Ne.symm h))))) := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.mapM_cons, simulateQ_bind, ih]
      by_cases hji : j = i
      · simp only [hji, ↓reduceDIte]
      · by_cases hj : j ∈ D.1
        · simp only [hji, hj, ↓reduceDIte, ↓reduceIte]
        · have honestPair : (C.pairOf i j (Ne.symm hji)).1.1 ∉ D.1 ∧
              (C.pairOf i j (Ne.symm hji)).1.2 ∉ D.1 := by
            rcases pairOf_cases i j (Ne.symm hji) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rw [h1, h2] <;> exact ⟨by assumption, by assumption⟩
          have hb : deriveBytes .seedGen .pair
              [(own (C.pairOf i j (Ne.symm hji)).1.1).pair (C.pairOf i j (Ne.symm hji)).1.2,
                (own (C.pairOf i j (Ne.symm hji)).1.2).pair (C.pairOf i j (Ne.symm hji)).1.1] ∈
              idealHiddenCells D own := by
            simp only [idealHiddenCells, List.mem_append, List.mem_map, List.mem_filter]
            exact Or.inr ⟨C.pairOf i j (Ne.symm hji), ⟨Finset.mem_toList.2 (Finset.mem_univ _),
              decide_eq_true honestPair⟩, rfl⟩
          simp only [hji, hj, ↓reduceDIte, ↓reduceIte, pair j hji hj, simulateQ_pure,
            simulateQ_cachedImpl_derive aes D _ v0 hb]
          rfl
  simp only [deriveKeys, deriveKeysIdeal, simulateQ_bind, ↓reduceIte, terms, pairs]

/-- The keys that an honest operator derives from its view are its ideal keys, if each honest
sender revealed its honest reveal. -/
theorem simulateQ_cachedImpl_deriveKeys_viewOf (D : Coalition C) (own : C.Party → Parts C)
    (v0 : HashInput → HashOutput) {i : C.Party} (hi : i ∉ D.1) (revealed : Mail C E)
    (honest : ∀ j, j ∉ D.1 → j ≠ i → Msg.hashesOf (revealed j) = revealTo .seedGen (own j) j i) :
    simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i (viewOf i (own i) revealed)) =
      simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (deriveKeysIdeal (hiddenHash (romHash C aes) D) D (cachedPriv own v0) i
          (viewOf i (own i) revealed)) := by
  have view : ∀ j, j ∉ D.1 → j ≠ i → viewOf i (own i) revealed j =
      readReveal .seedGen (revealTo .seedGen (own j) j i) i j := fun j hj hji => by
    simp only [viewOf, hji, ↓reduceIte, honest j hj hji]
  refine simulateQ_cachedImpl_deriveKeys aes D own v0 hi _ (fun T hK hT => ?_) (fun j h hj => ?_)
  · refine List.map_congr_left fun j hj => ?_
    have hjT : j ∈ C.holders T := of_decide_eq_true (List.mem_filter.1 hj).2
    by_cases hji : j = i
    · subst hji
      simp only [viewOf, ↓reduceIte]
    · have hjD : j ∉ D.1 := fun h => hK ⟨j, h, hjT⟩
      rw [view j hjD hji]
      exact readReveal_term (own j) i j
        (List.mem_filter.2 ⟨Finset.mem_toList.2 (Finset.mem_univ T), decide_eq_true ⟨hjT, hT⟩⟩)
  · have self : viewOf i (own i) revealed i = own i := by simp only [viewOf, ↓reduceIte]
    rcases pairOf_cases i j (Ne.symm h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, self, view j hj h, readReveal_pair]
    · rw [h1, h2, self, view j hj h, readReveal_pair]

/-- With fixed hidden answers, an honest operator makes the ideal commitments and uses the real
openings and key derivation. -/
theorem mapParty_seedGenGhostWith (D : Coalition C) (own : C.Party → Parts C)
    (v0 : HashInput → HashOutput) {i : C.Party} (hi : i ∉ D.1) :
    mapParty (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (seedGenGhostWith (E := E) (hiddenHash (romHash C aes) D) i (own i)) =
      (do
        let cs ← localStep (simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (idealCommitments (hiddenHash (romHash C aes) D) D (cachedPriv own v0) i (own i)))
        let committed ← exchange (commitOut i cs)
        let revealed ← exchange (revealOut i (own i))
        let opens ← localStep (simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (C.parties.mapM fun j => (hiddenHash (romHash C aes) D).commit .seedGen j i
            (Msg.hashesOf (revealed j))))
        require (∀ j, j ≠ i →
          (Msg.hashesOf (revealed j)).length = (revealTo .seedGen (own i) j i).length ∧
            [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j))
        let keys ← localStep (simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i (viewOf i (own i) revealed)))
        let shared ← localStep (simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (C.parties.mapM fun j => (hiddenHash (romHash C aes) D).sharedKeys .seedGen
            ((sharedTerms i j).map keys.2.1)))
        let received ← exchange (echoOut i keys shared)
        require (∀ j, j ≠ i → Msg.hashesOf (received j) = echoOf .seedGen keys shared j)
        pure (keysOf keys, viewOf i (own i) revealed) :
          PartyM (StreamWorld HashSpec C) C E RealSpec _) := by
  rw [← simulateQ_cachedImpl_commitments aes D own v0 hi]
  simp only [seedGenGhostWith, commitRevealEchoGhost, mapParty_bind, mapParty_localStep,
    mapParty_exchange, mapParty_require, mapParty_pure, bind_assoc, pure_bind]
  rfl

/-- The ideal seed generation of an operator with the hidden answers, in the form of
`mapParty_seedGenGhostWith`. -/
theorem mapParty_seedGenIdeal (D : Coalition C) (own : C.Party → Parts C)
    (v0 : HashInput → HashOutput) (i : C.Party) :
    mapParty (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (seedGenIdeal (G := RealSpec) (E := E) (hiddenHash (romHash C aes) D) D
          (cachedPriv own v0) i (own i)) =
      (do
        let cs ← localStep (simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (idealCommitments (hiddenHash (romHash C aes) D) D (cachedPriv own v0) i (own i)))
        let committed ← exchange (commitOut i cs)
        let revealed ← exchange (revealOut i (own i))
        let opens ← localStep (simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (idealOpens (hiddenHash (romHash C aes) D) D (cachedPriv own v0) i revealed))
        require (∀ j, j ≠ i →
          (Msg.hashesOf (revealed j)).length = (revealTo .seedGen (own i) j i).length ∧
            [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j))
        let keys ← localStep (simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (deriveKeysIdeal (hiddenHash (romHash C aes) D) D (cachedPriv own v0) i
            (viewOf i (own i) revealed)))
        let shared ← localStep (simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (C.parties.mapM fun j => (hiddenHash (romHash C aes) D).sharedKeys .seedGen
            ((sharedTerms i j).map keys.2.1)))
        let received ← exchange (echoOut i keys shared)
        require (∀ j, j ≠ i → Msg.hashesOf (received j) = echoOf .seedGen keys shared j)
        pure (keysOf keys, viewOf i (own i) revealed) :
          PartyM (StreamWorld HashSpec C) C E RealSpec _) := by
  simp only [seedGenIdeal, idealCommit, idealReveal, idealEcho, mapParty_bind, mapParty_localStep,
    mapParty_exchange, mapParty_require, mapParty_pure]

variable (C) (E) in
/-- **Seed phase with fixed hidden answers**. Substituting the cached answers in the real seed
phase gives the ideal computation with the corresponding private values. -/
def SeedPhaseCachedEq : Prop :=
  ∀ (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E) (own : C.Party → Parts C)
    (v0 : HashInput → HashOutput),
    simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (Prod.fst <$> seedPhaseGhostWith (hiddenHash (romHash C aes) D) D A own) =
      simulateQ (cachedImpl (· ∈ idealHiddenCells D own) v0)
        (Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D) D (cachedPriv own v0) A own)

variable (C) (E) in
/-- **Seed rounds with fixed hidden answers**. The real and ideal rounds agree when both the
adversary and the honest programs use the same answers at hidden cells. -/
def SeedPhaseCachedRounds : Prop :=
  ∀ (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E) (own : C.Party → Parts C)
    (v0 : HashInput → HashOutput) (state : A.State),
    executePhase publicRoles D (A.mapImpl (cachedImpl (· ∈ idealHiddenCells D own) v0)) setupRounds
        state (fun i => mapParty (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (seedGenGhostWith (E := E) (hiddenHash (romHash C aes) D) i (own i))) =
      executePhase publicRoles D (A.mapImpl (cachedImpl (· ∈ idealHiddenCells D own) v0))
        setupRounds state (fun i => mapParty (cachedImpl (· ∈ idealHiddenCells D own) v0)
          (seedGenIdeal (G := RealSpec) (hiddenHash (romHash C aes) D) D (cachedPriv own v0) i
            (own i)))

/-- The seed phase equality from the equality of the rounds. -/
theorem seedPhaseCachedEq_of_rounds (rounds : SeedPhaseCachedRounds C E aes) :
    SeedPhaseCachedEq C E aes := by
  intro D A own v0
  have phase := rounds D A own v0
  simp only [seedPhaseGhostWith, seedPhaseIdealWith, simulateQ_map, simulateQ_bind,
    simulateQ_executePhase_mapImpl, simulateQ_voteRound_mapImpl, phase]

/-- From a world that holds the hidden cells of `own` with the answers `v0`, the real seed
phase with a rest runs as the ideal seed phase with the private values of `v0`. -/
private theorem run_seedPhase_cached (cachedEq : SeedPhaseCachedEq C E aes) (D : Coalition C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (own : C.Party → Parts C)
    (v0 : HashInput → HashOutput) {β : Type}
    (rest : A.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (w : World HashSpec C) (hw : ∀ b, b ∈ idealHiddenCells D own → w.1 b = some (v0 b)) :
    (simulateQ worldImpl (seedPhaseGhostWith (hiddenHash (romHash C aes) D) D A own >>=
        fun r => rest r.1)).run w =
      (simulateQ worldImpl (Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D) D
        (cachedPriv own v0) A own >>= rest)).run w := by
  have real := run_simulateQ_cachedImpl (· ∈ idealHiddenCells D own) v0
    (Prod.fst <$> seedPhaseGhostWith (hiddenHash (romHash C aes) D) D A own >>= rest) w hw
  have ideal := run_simulateQ_cachedImpl (· ∈ idealHiddenCells D own) v0
    (Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D) D (cachedPriv own v0) A own >>=
      rest) w hw
  calc (simulateQ worldImpl (seedPhaseGhostWith (hiddenHash (romHash C aes) D) D A own >>=
          fun r => rest r.1)).run w
      = (simulateQ worldImpl (Prod.fst <$> seedPhaseGhostWith (hiddenHash (romHash C aes) D) D A own
          >>= rest)).run w := by rw [bind_map_left]
    _ = _ := real.symm
    _ = _ := by
      congr 2
      rw [simulateQ_bind, simulateQ_bind, cachedEq D A own v0]
    _ = _ := ideal

/-- The real seed phase with a rest accepts as the draw of the parts, the draw of their hidden
cells, and the ideal seed phase with the private values read from these cells, from the
cache with these cells. -/
theorem streamAccepts_seedPhase_presampled (cachedEq : SeedPhaseCachedEq C E aes)
    (Th : HashInput → HashOutput) (D : Coalition C) (net : NetAdversary HashSpec C E)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    streamAccepts (baseCache Th) (liftComp allParts _ >>= fun own =>
        seedPhaseGhostWith (hiddenHash (romHash C aes) D) D (liftNet net) own >>=
          fun r => rest r.1) =
      (Pr{let b ← allParts >>= fun own =>
          presampleCells (idealHiddenCells D own).dedup (baseCache Th) >>= fun s =>
            Prod.fst <$> (simulateQ worldImpl (Prod.fst <$> seedPhaseIdealWith
              (hiddenHash (romHash C aes) D) D (cachedPriv own fun b => (s b).getD 0) (liftNet net)
                own >>= rest)).run (s, ∅)}[b = true]).toReal := by
  have law : (simulateQ worldImpl (liftComp allParts _ >>= fun own =>
        seedPhaseGhostWith (hiddenHash (romHash C aes) D) D (liftNet net) own >>=
          fun r => rest r.1)).run' (baseCache Th, ∅) =ᵈ
      (allParts >>= fun own =>
        presampleCells (idealHiddenCells D own).dedup (baseCache Th) >>= fun s =>
          Prod.fst <$> (simulateQ worldImpl (Prod.fst <$> seedPhaseIdealWith
            (hiddenHash (romHash C aes) D) D (cachedPriv own fun b => (s b).getD 0) (liftNet net)
              own >>= rest)).run (s, ∅)) := by
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_liftComp_coins, bind_map_left,
      map_bind]
    refine EvalDistEq.bind_right _ fun own => ?_
    have pre := (worldImpl_presample_idealHiddenCells Th
      (seedPhaseGhostWith (hiddenHash (romHash C aes) D) D (liftNet net) own >>= fun r => rest r.1)
      D own ∅).map Prod.fst
    simp only [Functor.map_map, map_bind] at pre
    refine pre.trans (OracleComp.EvalDistEq.bind_congr_of_support _ fun s hs => ?_)
    rw [run_seedPhase_cached aes cachedEq D (liftNet net) own (fun b => (s b).getD 0) rest (s, ∅)
      fun b hb => ?_]
    have filled := presampleCells_filled _ _ s hs b (Or.inl (List.mem_dedup.2 hb))
    cases h : s b with
    | none => exact absurd h filled
    | some v => simp
  rw [streamAccepts_eq_world, law.prEvent_eq]

end Ideal

section Coupled

variable {ι : Type} {hs : OracleSpec ι} {κ' : Type} {spec : OracleSpec κ'} {γ : Type}
  {G : OracleSpec γ} {E : Type} {α : Type}

attribute [local instance] Classical.propDecidable

/-- If a relation of the step families gives equal outputs and equal stops, and each round of
two related families is the image of one computation with equal states and related
families, then the two runs are one computation. -/
theorem executeRounds_coupled (Ro : Roles hs (OracleComp spec)) (D : Coalition C)
    (A : NetAdversary hs C E)
    (Rel : (C.Party → Step hs C E G α) → (C.Party → Step hs C E G α) → Prop)
    (out : ∀ s s', Rel s s' → (∀ i, (s i).output = (s' i).output) ∧
      ((∀ i, i ∉ D.1 → (s i).isDone) ↔ (∀ i, i ∉ D.1 → (s' i).isDone)))
    (round : ∀ s s', Rel s s' → ∀ state, ∃ (X : Type) (m : OracleComp spec X)
      (g g' : X → A.State × (C.Party → Step hs C E G α) × (C.Party → C.Party → Option (Msg E))),
      stepRound Ro D A state s = g <$> m ∧ stepRound Ro D A state s' = g' <$> m ∧
        ∀ x, (g x).1 = (g' x).1 ∧ Rel (g x).2.1 (g' x).2.1) :
    ∀ (fuel : ℕ) (state : A.State) (s s' : C.Party → Step hs C E G α), Rel s s' →
      executeRounds Ro D A fuel state s = executeRounds Ro D A fuel state s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro state s s' h
    simp only [executeRounds]
    congr 2
    funext i
    exact (out s s' h).1 i
  | succ fuel ih =>
    intro state s s' h
    obtain ⟨ho, hd⟩ := out s s' h
    rw [executeRounds.eq_2, executeRounds.eq_2]
    split_ifs with h1 h2 h2
    · congr 2
      funext i
      exact ho i
    · exact absurd (hd.1 h1) h2
    · exact absurd (hd.2 h2) h1
    · obtain ⟨X, m, g, g', e, e', hg⟩ := round s s' h state
      rw [e, e', bind_map_left, bind_map_left]
      refine bind_congr fun x => ?_
      obtain ⟨h1, h2⟩ := hg x
      revert h1 h2
      rcases g x with ⟨a, b, c⟩
      rcases g' x with ⟨a', b', c'⟩
      intro h1 h2
      simp only at h1 h2 ⊢
      rw [h1]
      exact ih a' b b' h2

end Coupled

end

end ThresholdLeanXmss.Dkg.SeedGeneration

module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealDistinct

/-!
# The hidden cells are fresh for each fixed cell

The parts of the operators are the public parts of one draw with the hidden parts of a second draw
(`mixParts`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

section Coord

/-- **Part coordinate** selecting an operator's contribution to a term or its pair part for
another operator. -/
abbrev PartCoord (C : Committee) := (C.Party × C.Term) ⊕ (C.Party × C.Party)

/-- The seed at the coordinate `c` of the parts `own`. -/
def coordGet : PartCoord C → (C.Party → Parts C) → Seed
  | .inl (i, T), own => (own i).term T
  | .inr (i, j), own => (own i).pair j

/-- The parts `own` with the seed `v` at the coordinate `c`. -/
def coordSet : PartCoord C → Seed → (C.Party → Parts C) → C.Party → Parts C
  | .inl (i, T), v, own => Function.update own i (setTermPart (own i) T v)
  | .inr (i, j), v, own => Function.update own i (setPairPart (own i) j v)

/-- Reading the coordinate that was set returns the supplied seed. -/
theorem coordGet_coordSet_self (c : PartCoord C) (v : Seed) (own : C.Party → Parts C) :
    coordGet c (coordSet c v own) = v := by
  rcases c with ⟨i, T⟩ | ⟨i, j⟩ <;> simp [coordGet, coordSet, setTermPart, setPairPart]

private theorem coordGet_coordSet_of_ne {c c' : PartCoord C} (h : c' ≠ c) (v : Seed)
    (own : C.Party → Parts C) : coordGet c' (coordSet c v own) = coordGet c' own := by
  rcases c with ⟨i, T⟩ | ⟨i, j⟩ <;> rcases c' with ⟨i', T'⟩ | ⟨i', j'⟩
  · by_cases hi : i' = i
    · subst hi
      have hT : T' ≠ T := fun e => h (by rw [e])
      simp [coordGet, coordSet, setTermPart, Function.update_of_ne hT]
    · simp [coordGet, coordSet, Function.update_of_ne hi]
  · by_cases hi : i' = i
    · subst hi
      simp [coordGet, coordSet, setTermPart]
    · simp [coordGet, coordSet, Function.update_of_ne hi]
  · by_cases hi : i' = i
    · subst hi
      simp [coordGet, coordSet, setPairPart]
    · simp [coordGet, coordSet, Function.update_of_ne hi]
  · by_cases hi : i' = i
    · subst hi
      have hj : j' ≠ j := fun e => h (by rw [e])
      simp [coordGet, coordSet, setPairPart, Function.update_of_ne hj]
    · simp [coordGet, coordSet, Function.update_of_ne hi]

private theorem coordSet_coordSet (c : PartCoord C) (v w : Seed) (own : C.Party → Parts C) :
    coordSet c w (coordSet c v own) = coordSet c w own := by
  rcases c with ⟨i, T⟩ | ⟨i, j⟩ <;>
    simp [coordSet, setTermPart, setPairPart, Function.update_idem]

private theorem parameter_coordSet (c : PartCoord C) (v : Seed) (own : C.Party → Parts C) (i : C.Party) :
    (coordSet c v own i).parameter = (own i).parameter := by
  rcases c with ⟨i', T⟩ | ⟨i', j⟩ <;> by_cases hi : i = i' <;>
    simp [coordSet, setTermPart, setPairPart, hi, Function.update_of_ne]

/-- The parts with one fresh seed at a coordinate have the law of `allParts`. -/
private theorem allParts_coordSet (c : PartCoord C) :
    (allParts >>= fun own => seedLaw >>= fun v =>
      (pure (coordSet c v own) : ProbComp (C.Party → Parts C))) =ᵈ
      (allParts : ProbComp (C.Party → Parts C)) := by
  rcases c with ⟨i, T⟩ | ⟨i, j⟩
  · exact allParts_set i (fun c v => setTermPart c T v) (sampleParts_setTerm T)
  · exact allParts_set i (fun c v => setPairPart c j v) (sampleParts_setPair j)

/-- Two independent draws of the parts. -/
private def partsPair : ProbComp ((C.Party → Parts C) × (C.Party → Parts C)) :=
  allParts >>= fun a => allParts >>= fun b => pure (a, b)

/-- The two draws with their seeds at the coordinate `c` exchanged. -/
def coordSwap (c : PartCoord C) (p : (C.Party → Parts C) × (C.Party → Parts C)) :
    (C.Party → Parts C) × (C.Party → Parts C) :=
  (coordSet c (coordGet c p.2) p.1, coordSet c (coordGet c p.1) p.2)

/-- Two independent draws with their seeds at one coordinate exchanged have the law of the two
draws. -/
private theorem partsPair_coordSwap (c : PartCoord C) :
    (partsPair >>= fun p => (pure (coordSwap c p) : ProbComp _)) =ᵈ (partsPair (C := C)) := by
  have fresh := allParts_coordSet (C := C) c
  have pairFresh : (partsPair (C := C)) =ᵈ (allParts >>= fun a => seedLaw >>= fun v =>
      allParts >>= fun b => seedLaw >>= fun w =>
        (pure (coordSet c v a, coordSet c w b) : ProbComp _)) := by
    unfold partsPair
    refine (fresh.symm.bind_left _).trans ?_
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun v => ?_
    have := (fresh.symm.bind_left fun b =>
      (pure (coordSet c v a, b) : ProbComp ((C.Party → Parts C) × (C.Party → Parts C))))
    simpa only [bind_assoc, pure_bind] using this
  refine ((pairFresh.bind_left _).trans ?_).trans pairFresh.symm
  simp only [bind_assoc, pure_bind, coordSwap, coordGet_coordSet_self, coordSet_coordSet]
  refine EvalDistEq.bind_right _ fun a => ?_
  calc (seedLaw >>= fun v => allParts >>= fun b => seedLaw >>= fun w =>
        (pure (coordSet c w a, coordSet c v b) : ProbComp _))
      =ᵈ (allParts >>= fun b => seedLaw >>= fun v => seedLaw >>= fun w =>
        (pure (coordSet c w a, coordSet c v b) : ProbComp _)) := EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ (allParts >>= fun b => seedLaw >>= fun w => seedLaw >>= fun v =>
        (pure (coordSet c w a, coordSet c v b) : ProbComp _)) :=
        EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ (seedLaw >>= fun w => allParts >>= fun b => seedLaw >>= fun v =>
        (pure (coordSet c w a, coordSet c v b) : ProbComp _)) :=
        EvalDistEq.bind_bind_swap _ _ _

/-- The two draws with their seeds at each coordinate of a list exchanged. -/
def coordSwapAll : List (PartCoord C) → (C.Party → Parts C) × (C.Party → Parts C) →
    (C.Party → Parts C) × (C.Party → Parts C)
  | [], p => p
  | c :: S, p => coordSwapAll S (coordSwap c p)

private theorem partsPair_coordSwapAll : ∀ S : List (PartCoord C),
    (partsPair >>= fun p => (pure (coordSwapAll S p) : ProbComp _)) =ᵈ (partsPair (C := C))
  | [] => by simp [coordSwapAll]
  | c :: S => by
    have e : (partsPair >>= fun p => (pure (coordSwapAll (c :: S) p) : ProbComp _)) =
        ((partsPair >>= fun p => (pure (coordSwap c p) : ProbComp _)) >>= fun p =>
          (pure (coordSwapAll S p) : ProbComp _)) := by
      simp only [bind_assoc, pure_bind, coordSwapAll]
    rw [e]
    exact ((partsPair_coordSwap c).bind_left _).trans (partsPair_coordSwapAll S)

private theorem coordGet_coordSwapAll : ∀ (S : List (PartCoord C)), S.Nodup →
    ∀ (p : (C.Party → Parts C) × (C.Party → Parts C)) (c : PartCoord C),
      coordGet c (coordSwapAll S p).1 = if c ∈ S then coordGet c p.2 else coordGet c p.1
  | [], _, p, c => by simp [coordSwapAll]
  | c' :: S, hS, p, c => by
    rw [List.nodup_cons] at hS
    rw [coordSwapAll, coordGet_coordSwapAll S hS.2]
    by_cases hc : c = c'
    · subst hc
      simp [hS.1, coordSwap, coordGet_coordSet_self]
    · by_cases hm : c ∈ S
      · simp [hm, coordSwap, coordGet_coordSet_of_ne hc]
      · simp [hm, hc, coordSwap, coordGet_coordSet_of_ne hc]

private theorem parameter_coordSwapAll : ∀ (S : List (PartCoord C))
    (p : (C.Party → Parts C) × (C.Party → Parts C)) (i : C.Party),
      ((coordSwapAll S p).1 i).parameter = (p.1 i).parameter
  | [], _, _ => rfl
  | c :: S, p, i => by
    rw [coordSwapAll, parameter_coordSwapAll S, coordSwap, parameter_coordSet]

end Coord

section Mix

variable (D : Coalition C)

/-- **Hidden coordinate** selecting a term part unknown to the coalition or a pair part for an
honest operator. -/
def IsHiddenCoord : PartCoord C → Prop
  | .inl (_, T) => ¬ KnownTo D.1 T
  | .inr (_, j) => j ∉ D.1

/-- The hidden coordinates. -/
def hiddenCoords : List (PartCoord C) := (Finset.univ.filter (IsHiddenCoord D)).toList

/-- **Mixed parts** use the seeds of `b` at hidden coordinates and the seeds of `a` elsewhere. -/
def mixParts (a b : C.Party → Parts C) : C.Party → Parts C :=
  (coordSwapAll (hiddenCoords D) (a, b)).1

private theorem mem_hiddenCoords {c : PartCoord C} : c ∈ hiddenCoords D ↔ IsHiddenCoord D c := by
  simp [hiddenCoords]

/-- The mixed parts of two independent draws have the law of `allParts`. -/
theorem allParts_mixParts :
    (allParts >>= fun a => allParts >>= fun b =>
      (pure (mixParts D a b) : ProbComp (C.Party → Parts C))) =ᵈ
      (allParts : ProbComp (C.Party → Parts C)) := by
  have h := (partsPair_coordSwapAll (C := C) (hiddenCoords D)).map Prod.fst
  simp only [partsPair, map_bind, map_pure, bind_assoc, pure_bind] at h
  refine h.trans ?_
  exact (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _).trans (by simp)

/-- The second draw supplies each term part that the coalition lacks. -/
theorem mixParts_term (a b : C.Party → Parts C) (i : C.Party) {T : C.Term}
    (hT : ¬ KnownTo D.1 T) : (mixParts D a b i).term T = (b i).term T := by
  have := coordGet_coordSwapAll (hiddenCoords D) (Finset.nodup_toList _) (a, b) (.inl (i, T))
  simpa [coordGet, mixParts, mem_hiddenCoords, IsHiddenCoord, hT] using this

/-- The second draw supplies each pair part for an honest operator. -/
theorem mixParts_pair (a b : C.Party → Parts C) (i : C.Party) {j : C.Party} (hj : j ∉ D.1) :
    (mixParts D a b i).pair j = (b i).pair j := by
  have := coordGet_coordSwapAll (hiddenCoords D) (Finset.nodup_toList _) (a, b) (.inr (i, j))
  simpa [coordGet, mixParts, mem_hiddenCoords, IsHiddenCoord, hj] using this

/-- The mixed parts have the public parts of `a`. -/
theorem publicAgree_mixParts (a b : C.Party → Parts C) : PublicAgree D (mixParts D a b) a := by
  intro i _
  refine ⟨parameter_coordSwapAll _ _ i, fun T hT => ?_, fun j hj => ?_⟩
  · have := coordGet_coordSwapAll (hiddenCoords D) (Finset.nodup_toList _) (a, b) (.inl (i, T))
    simpa [coordGet, mixParts, mem_hiddenCoords, IsHiddenCoord, hT] using this
  · have := coordGet_coordSwapAll (hiddenCoords D) (Finset.nodup_toList _) (a, b) (.inr (i, j))
    simpa [coordGet, mixParts, mem_hiddenCoords, IsHiddenCoord, hj] using this

end Mix

section Guess

/-- If at most one value at a coordinate permits the event, its probability is at most the
reciprocal of the seed space. -/
theorem prEvent_allParts_unique_le (c : PartCoord C) (E : (C.Party → Parts C) → Prop)
    (h : ∀ own v w, E (coordSet c v own) → E (coordSet c w own) → v = w) :
    Pr{let own ← allParts}[E own] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← (allParts_coordSet c).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun own => ?_
  obtain ⟨v0, hv0⟩ : ∃ v0, ∀ v, E (coordSet c v own) → v = v0 := by
    by_cases hex : ∃ v0, E (coordSet c v0 own)
    · obtain ⟨v0, hv0⟩ := hex
      exact ⟨v0, fun v hv => h own v v0 hv hv0⟩
    · exact ⟨zeroSeed, fun v hv => absurd ⟨v, hv⟩ hex⟩
  simp only [← bind_pure_comp]
  refine le_trans ?_ (prEvent_seedLaw_eq_le v0)
  simpa only [prEvent_map, bind_pure_comp] using
    prEvent_mono seedLaw (fun v => E (coordSet c v own)) (· = v0) hv0

variable (D : Coalition C)

/-- The hidden commitments of the parts `own`. -/
def hiddenCommits (own : C.Party → Parts C) : List HashInput :=
  (C.parties.filter (· ∉ D.1)).flatMap fun i => (C.parties.filter (· ∉ D.1)).map fun j =>
    commitBytes .seedGen i j (revealTo .seedGen (own i) i j)

/-- The hidden term cells of the parts `own`. -/
def hiddenTerms (own : C.Party → Parts C) : List HashInput :=
  (C.terms.filter fun T => ¬ KnownTo D.1 T).map fun T => deriveBytes .seedGen .term
    ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)

/-- The hidden pair cells of the parts `own`. -/
def hiddenPairs (own : C.Party → Parts C) : List HashInput :=
  ((Finset.univ : Finset C.Pair).toList.filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1).map
    fun p => deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1]

/-- The hidden cell list orders commitments before term cells and term cells before pair cells. -/
theorem idealHiddenCells_eq_append (own : C.Party → Parts C) :
    idealHiddenCells D own = hiddenCommits D own ++ hiddenTerms D own ++ hiddenPairs D own := rfl

/-- Each ordered sender and receiver pair contributes at most one uniform seed guess for a
fixed commitment cell. -/
theorem prEvent_mem_hiddenCommits_le (q : HashInput) (a : C.Party → Parts C) :
    Pr{let b ← allParts}[q ∈ hiddenCommits D (mixParts D a b)] ≤
      (C.n * C.n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let H := C.parties.filter (· ∉ D.1)
  have hlen : H.length ≤ C.n := (List.length_filter_le _ _).trans (by simp [Committee.parties])
  refine (prEvent_mono _ _ (fun b => ∃ ij ∈ (H ×ˢ H).toFinset,
    q = commitBytes .seedGen ij.1 ij.2 (revealTo .seedGen (mixParts D a b ij.1) ij.1 ij.2))
    fun b hb => ?_).trans ((prEvent_exists_finset_le_card_mul (ε := (2 ^ 256 : ℝ≥0∞)⁻¹) _ _ _
      fun ij hij => ?_).trans ?_)
  · obtain ⟨i, hi, j, hj, e⟩ := by simpa only [hiddenCommits, List.mem_flatMap, List.mem_map] using hb
    exact ⟨(i, j), List.mem_toFinset.2 (List.pair_mem_product.2 ⟨hi, hj⟩), e.symm⟩
  · have hj : ij.2 ∉ D.1 := by
      have := (List.pair_mem_product.1 (List.mem_toFinset.1 hij)).2
      exact (by simpa [H] using this : ij.2 ∈ C.parties ∧ ij.2 ∉ D.1).2
    refine prEvent_allParts_unique_le (.inr ij) _ fun b v w hv hw => ?_
    have e := pair_eq_of_commitBytes_eq (hv.symm.trans hw)
    rwa [mixParts_pair D a _ _ hj, mixParts_pair D a _ _ hj,
      show ((coordSet (.inr ij) v b) ij.1).pair ij.2 = coordGet (.inr ij) (coordSet (.inr ij) v b)
        from rfl,
      show ((coordSet (.inr ij) w b) ij.1).pair ij.2 = coordGet (.inr ij) (coordSet (.inr ij) w b)
        from rfl, coordGet_coordSet_self, coordGet_coordSet_self] at e
  · gcongr
    exact_mod_cast (List.toFinset_card_le _).trans
      (by rw [List.length_product]; exact Nat.mul_le_mul hlen hlen)

/-- Each distinct coordinate contributes an independent uniform seed guess. -/
theorem prEvent_allParts_coords_eq_le : ∀ (cs : List (PartCoord C)), cs.Nodup →
    ∀ v : PartCoord C → Seed,
      Pr{let own ← allParts}[∀ c ∈ cs, coordGet c own = v c] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ ^ cs.length
  | [], _, v => by simp
  | c :: cs, hnd, v => by
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.1 hnd
    have key : ∀ own x, (∀ c' ∈ c :: cs, coordGet c' (coordSet c x own) = v c') ↔
        (x = v c ∧ ∀ c' ∈ cs, coordGet c' own = v c') := by
      intro own x
      have hne : ∀ c' ∈ cs, c' ≠ c := fun c' h e => hc (e ▸ h)
      simp only [List.forall_mem_cons, coordGet_coordSet_self]
      refine and_congr Iff.rfl (forall₂_congr fun c' h => ?_)
      rw [coordGet_coordSet_of_ne (hne c' h)]
    rw [← (allParts_coordSet c).prEvent_eq]
    have hp := prEvent_bind_and_eq_mul allParts (fun _ => seedLaw) (· = v c)
      (fun own => ∀ c' ∈ cs, coordGet c' own = v c') (c := Pr{let x ← seedLaw}[x = v c])
      fun _ => rfl
    simp only [prEvent_norm] at hp ⊢
    simp only [key]
    rw [hp, List.length_cons, pow_succ']
    exact mul_le_mul' (prEvent_seedLaw_eq_le _) (prEvent_allParts_coords_eq_le cs hnd' v)

/-- For each term, a fixed cell specifies one independent term part for every holder. -/
theorem prEvent_mem_hiddenTerms_le_pow (q : HashInput) (a : C.Party → Parts C) :
    Pr{let b ← allParts}[q ∈ hiddenTerms D (mixParts D a b)] ≤
      (termCount C : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ C.t := by
  let L := C.terms.filter fun T => ¬ KnownTo D.1 T
  have hlen : L.length ≤ termCount C := by
    refine (List.length_filter_le _ _).trans (le_of_eq ?_)
    rw [Committee.terms, Finset.length_toList, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin]
    rfl
  refine (prEvent_mono _ _ (fun b => ∃ T ∈ L.toFinset, q = deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun j => (mixParts D a b j).term T))
    fun b hb => ?_).trans ((prEvent_exists_finset_le_card_mul
      (ε := (2 ^ 256 : ℝ≥0∞)⁻¹ ^ C.t) _ _ _ fun T hT => ?_).trans ?_)
  · obtain ⟨T, hT, e⟩ := List.mem_map.1 hb
    exact ⟨T, List.mem_toFinset.2 hT, e.symm⟩
  · have hK : ¬ KnownTo D.1 T := by
      have := (List.mem_filter.1 (List.mem_toFinset.1 hT)).2
      simpa using this
    let holdersT := C.parties.filter (· ∈ C.holders T)
    have hnd : holdersT.Nodup := List.Nodup.filter _ (List.nodup_finRange C.n)
    let cs : List (PartCoord C) := holdersT.map fun j => .inl (j, T)
    have hcs : cs.Nodup := hnd.map fun j j' e => by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at e
      exact e.1
    have hcsl : cs.length = C.t := by
      rw [List.length_map]
      exact length_holderList T
    obtain ⟨v, hv⟩ : ∃ v : PartCoord C → Seed, ∀ b, q = deriveBytes .seedGen .term
        (holdersT.map fun j => (mixParts D a b j).term T) → ∀ c ∈ cs, coordGet c b = v c := by
      by_cases hex : ∃ b₀, q = deriveBytes .seedGen .term
          (holdersT.map fun j => (mixParts D a b₀ j).term T)
      · obtain ⟨b₀, h₀⟩ := hex
        refine ⟨fun c => coordGet c b₀, fun b hb c hc => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
        have e := (deriveBytes_inj (hb.symm.trans h₀)).2
        have := List.map_inj_left.1 e j hj
        simpa only [coordGet, mixParts_term D a _ _ hK] using this
      · exact ⟨fun _ => zeroSeed, fun b hb => absurd ⟨b, hb⟩ hex⟩
    rw [← hcsl]
    exact (prEvent_mono _ _ _ (hv)).trans (prEvent_allParts_coords_eq_le cs hcs v)
  · gcongr
    exact_mod_cast (List.toFinset_card_le _).trans hlen

/-- For each pair of operators, a fixed pair cell specifies a uniform pair part. -/
theorem prEvent_mem_hiddenPairs_le (q : HashInput) (a : C.Party → Parts C) :
    Pr{let b ← allParts}[q ∈ hiddenPairs D (mixParts D a b)] ≤
      (C.n.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let L := (Finset.univ : Finset C.Pair).toList.filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1
  have hlen : L.length ≤ C.n.choose 2 := by
    refine (List.length_filter_le _ _).trans ?_
    rw [Finset.length_toList, Finset.card_univ]
    exact card_pair_le
  refine (prEvent_mono _ _ (fun b => ∃ p ∈ L.toFinset, q = deriveBytes .seedGen .pair
      [(mixParts D a b p.1.1).pair p.1.2, (mixParts D a b p.1.2).pair p.1.1])
    fun b hb => ?_).trans ((prEvent_exists_finset_le_card_mul (ε := (2 ^ 256 : ℝ≥0∞)⁻¹) _ _ _
      fun p hp => ?_).trans ?_)
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 hb
    exact ⟨p, List.mem_toFinset.2 hp, e.symm⟩
  · have hD : p.1.2 ∉ D.1 := by
      have := (List.mem_filter.1 (List.mem_toFinset.1 hp)).2
      exact (by simpa using this : p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1).2
    refine prEvent_allParts_unique_le (.inr (p.1.1, p.1.2)) _ fun b v w hv hw => ?_
    have := (deriveBytes_inj (hv.symm.trans hw)).2
    simp only [List.cons.injEq, mixParts_pair D a _ _ hD] at this
    exact (coordGet_coordSet_self (.inr (p.1.1, p.1.2)) v b).symm.trans
      (this.1.trans (coordGet_coordSet_self (.inr (p.1.1, p.1.2)) w b))
  · gcongr
    exact_mod_cast (List.toFinset_card_le _).trans hlen

end Guess

end ThresholdLeanXmss.Dkg.SeedGeneration

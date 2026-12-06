module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RareHonest

/-!
# Early reads of programmed cells

With the corrupt views fixed before the parts are drawn, matching a programmed input to a fixed
log entry requires guessing a fresh part.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- The parts `c` with the parameter part replaced by `v`. -/
private def setParameterPart (c : Parts C) (v : Seed) : Parts C := ⟨v, c.term, c.pair⟩

private theorem sampleParts_setParameter :
    (sampleParts >>= fun c => seedLaw >>= fun v =>
      (pure (setParameterPart c v) : ProbComp (Parts C))) =ᵈ (sampleParts : ProbComp (Parts C)) := by
  unfold sampleParts seedLaw
  simp only [bind_assoc, pure_bind, setParameterPart, bind_map_left]
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_const _ _

/-- A fixed parameter part costs one guess of a uniform seed. -/
private theorem prEvent_parameterPart_eq_le (k : C.Party) (v : Seed) :
    Pr{let own ← allParts (C := C)}[(own k).parameter = v] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  prEvent_allParts_set_eq_le k setParameterPart sampleParts_setParameter (fun c => c.parameter)
    (fun _ _ => rfl) (fun _ => v) fun _ _ => rfl

/-- A fixed term part costs one guess of a uniform seed. -/
private theorem prEvent_termPart_eq_value_le (k : C.Party) (T : C.Term) (v : Seed) :
    Pr{let own ← allParts (C := C)}[(own k).term T = v] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  prEvent_allParts_set_eq_le k (fun c v => setTermPart c T v) (sampleParts_setTerm T)
    (fun c => c.term T) (fun c v => by simp [setTermPart]) (fun _ => v) fun _ _ => rfl

/-- A fixed pair part costs one guess of a uniform seed. -/
private theorem prEvent_pairPart_eq_value_le (k j : C.Party) (v : Seed) :
    Pr{let own ← allParts (C := C)}[(own k).pair j = v] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  prEvent_allParts_set_eq_le k (fun c v => setPairPart c j v) (sampleParts_setPair j)
    (fun c => c.pair j) (fun c v => by simp [setPairPart]) (fun _ => v) fun _ _ => rfl

/-- An entry of a list of values over a list of indices is at the place of its index. -/
private theorem eq_getD_of_map_eq {α β : Type} [DecidableEq α] {I : List α} {f : α → β} {L : List β}
    (d : β) (h : I.map f = L) {a : α} (ha : a ∈ I) : f a = L.getD (I.idxOf a) d := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf ha]
  rfl

/-- Matching a derivation input that determines a fresh part requires guessing that part. -/
private theorem prEvent_derive_eq_le {k : KeyKind} (F : (C.Party → Parts C) → List Seed)
    (g : (C.Party → Parts C) → Seed) (fix : List Seed → Seed)
    (hF : ∀ own L, F own = L → g own = fix L)
    (hg : ∀ v, Pr{let own ← allParts (C := C)}[g own = v] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹) (x : HashInput) :
    Pr{let own ← allParts (C := C)}[deriveBytes .seedGen k (F own) = x] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  by_cases hx : ∃ L, deriveBytes .seedGen k L = x
  · obtain ⟨L, rfl⟩ := hx
    exact (prEvent_mono _ _ _ fun own h => hF own L (ThresholdLeanXmss.Dkg.SeedGeneration.deriveBytes_inj h).2).trans (hg _)
  · exact (prEvent_mono _ _ (fun _ => False) fun own h => hx ⟨_, h⟩).trans (by simp)

/-- The views of the programming with the corrupt entries of `view` and the honest parts. -/
def mixView (D : Coalition C) (view : C.Party → C.Party → Parts C) (own : C.Party → Parts C)
    (i j : C.Party) : Parts C :=
  if j ∈ D.1 then view i j else own j

/-- If the specified set contains an honest operator, the search returns an honest member of
the set. -/
theorem firstHonest_spec (D : Coalition C) (S : Finset C.Party) (h : ∃ i, i ∉ D.1 ∧ i ∈ S) :
    (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD (firstParty C) ∈ S ∧
      (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD (firstParty C) ∉ D.1 := by
  obtain ⟨i, hi, hiS⟩ := h
  cases hfind : C.parties.find? (fun i => i ∈ S ∧ i ∉ D.1) with
  | none =>
    rw [List.find?_eq_none] at hfind
    have hn := hfind i (by simp [Committee.parties])
    simp [hiS, hi] at hn
  | some k =>
    have hk := List.find?_some hfind
    simp only [decide_eq_true_eq] at hk
    exact hk

variable (D : Coalition C) (view : C.Party → C.Party → Parts C)

private theorem prEvent_parameterCell_eq_le (x : HashInput) :
    Pr{let own ← allParts (C := C)}[deriveBytes .seedGen .parameter (C.parties.map fun j =>
      (mixView D view own ((C.parties.find? fun i => i ∈ Finset.univ ∧ i ∉ D.1).getD
        (firstParty C)) j).parameter) = x] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi⟩ := exists_honest D
  have hfh := firstHonest_spec D Finset.univ ⟨i, hi, Finset.mem_univ _⟩
  set fh := (C.parties.find? fun i => i ∈ Finset.univ ∧ i ∉ D.1).getD (firstParty C)
  refine prEvent_derive_eq_le _ (fun own => (own fh).parameter)
    (fun L => L.getD (C.parties.idxOf fh) zeroSeed) (fun own L hL => ?_)
    (prEvent_parameterPart_eq_le fh) x
  have e := eq_getD_of_map_eq zeroSeed hL (a := fh) (by simp [Committee.parties])
  simpa [mixView, hfh.2] using e

private theorem prEvent_termCell_eq_le (T : C.Term) (x : HashInput) :
    Pr{let own ← allParts (C := C)}[deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun k =>
        (mixView D view own ((C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1).getD
          (firstParty C)) k).term T) = x] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi, hiT⟩ := exists_honest_holder D T
  have hfh := firstHonest_spec D (C.holders T) ⟨i, hi, hiT⟩
  set fh := (C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1).getD (firstParty C)
  refine prEvent_derive_eq_le _ (fun own => (own fh).term T)
    (fun L => L.getD ((C.parties.filter (· ∈ C.holders T)).idxOf fh) zeroSeed) (fun own L hL => ?_)
    (prEvent_termPart_eq_value_le fh T) x
  have e := eq_getD_of_map_eq zeroSeed hL (a := fh) (by simp [Committee.parties, hfh.1])
  simpa [mixView, hfh.2] using e

private theorem prEvent_pairCell_eq_le (j i : C.Party) (h : j ∈ D.1 ∧ i ∉ D.1) (x : HashInput) :
    Pr{let own ← allParts (C := C)}[deriveBytes .seedGen .pair
      [(mixView D view own i (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.1).pair
          (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.2,
        (mixView D view own i (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.2).pair
          (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.1] = x] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rcases pairOf_cases i j (fun e => h.2 (e ▸ h.1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine prEvent_derive_eq_le _ (fun own => (own i).pair j) (fun L => L.getD 0 zeroSeed)
      (fun own L hL => ?_) (prEvent_pairPart_eq_value_le i j) x
    subst hL
    simp [mixView, h1, h2, h.2]
  · refine prEvent_derive_eq_le _ (fun own => (own i).pair j) (fun L => L.getD 1 zeroSeed)
      (fun own L hL => ?_) (prEvent_pairPart_eq_value_le i j) x
    subst hL
    simp [mixView, h1, h2, h.2]

/-- For fixed corrupt views and a fixed input list, sum one seed guess per list entry and
programmed parameter, known term or corrupt-honest pair. -/
theorem prEvent_earlyCell_le_fixed (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed) (X : List HashInput) :
    Pr{let own ← allParts (C := C)}[∃ c ∈ programCells D publicParam corrupt high
      (mixView D view own), c.1 ∈ X] ≤
      ((X.length * (1 + knownTermCount D + D.1.card * (C.n - D.1.card)) : ℕ) : ℝ≥0∞) *
        (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let known : Finset C.Term := (C.terms.filter fun T => decide (KnownTo D.1 T)).toFinset
  let cross : Finset (C.Party × C.Party) := D.1 ×ˢ (Finset.univ \ D.1)
  have hparam := prEvent_exists_finset_le_card_mul X.toFinset allParts
    (fun x own => deriveBytes .seedGen .parameter (C.parties.map fun j =>
      (mixView D view own ((C.parties.find? fun i => i ∈ Finset.univ ∧ i ∉ D.1).getD
        (firstParty C)) j).parameter) = x)
    fun x _ => prEvent_parameterCell_eq_le D view x
  have hterm := prEvent_exists_finset_le_card_mul (known ×ˢ X.toFinset) allParts
    (fun y own => deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders y.1)).map fun k =>
        (mixView D view own ((C.parties.find? fun i => i ∈ C.holders y.1 ∧ i ∉ D.1).getD
          (firstParty C)) k).term y.1) = y.2)
    fun y _ => prEvent_termCell_eq_le D view y.1 y.2
  have hpair := prEvent_exists_finset_le_card_mul (cross ×ˢ X.toFinset) allParts
    (fun y own => if h : y.1.1 ∈ D.1 ∧ y.1.2 ∉ D.1 then deriveBytes .seedGen .pair
      [(mixView D view own y.1.2 (C.pairOf y.1.2 y.1.1 (fun e => h.2 (e ▸ h.1))).1.1).pair
          (C.pairOf y.1.2 y.1.1 (fun e => h.2 (e ▸ h.1))).1.2,
        (mixView D view own y.1.2 (C.pairOf y.1.2 y.1.1 (fun e => h.2 (e ▸ h.1))).1.2).pair
          (C.pairOf y.1.2 y.1.1 (fun e => h.2 (e ▸ h.1))).1.1] = y.2 else False)
    fun y _ => by
      by_cases h : y.1.1 ∈ D.1 ∧ y.1.2 ∉ D.1
      · simp only [h]
        exact prEvent_pairCell_eq_le D view y.1.1 y.1.2 h y.2
      · simp [h]
  have hcard_param : X.toFinset.card ≤ X.length := List.toFinset_card_le X
  have hcard_term : (known ×ˢ X.toFinset).card ≤ knownTermCount D * X.length := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (List.toFinset_card_le _) hcard_param
  have hcard_pair : (cross ×ˢ X.toFinset).card ≤ D.1.card * (C.n - D.1.card) * X.length := by
    rw [Finset.card_product]
    refine Nat.mul_le_mul (le_of_eq ?_) hcard_param
    simp [cross, Finset.card_product, Finset.card_univ_sdiff]
  calc Pr{let own ← allParts (C := C)}[∃ c ∈ programCells D publicParam corrupt high
        (mixView D view own), c.1 ∈ X]
      ≤ Pr{let own ← allParts (C := C)}[(∃ x ∈ X.toFinset, deriveBytes .seedGen .parameter
          (C.parties.map fun j => (mixView D view own ((C.parties.find? fun i =>
            i ∈ Finset.univ ∧ i ∉ D.1).getD (firstParty C)) j).parameter) = x) ∨
          (∃ y ∈ known ×ˢ X.toFinset, deriveBytes .seedGen .term
            ((C.parties.filter (· ∈ C.holders y.1)).map fun k =>
              (mixView D view own ((C.parties.find? fun i => i ∈ C.holders y.1 ∧ i ∉ D.1).getD
                (firstParty C)) k).term y.1) = y.2) ∨
          ∃ y ∈ cross ×ˢ X.toFinset, if h : y.1.1 ∈ D.1 ∧ y.1.2 ∉ D.1 then deriveBytes .seedGen .pair
            [(mixView D view own y.1.2 (C.pairOf y.1.2 y.1.1 (fun e => h.2 (e ▸ h.1))).1.1).pair
                (C.pairOf y.1.2 y.1.1 (fun e => h.2 (e ▸ h.1))).1.2,
              (mixView D view own y.1.2 (C.pairOf y.1.2 y.1.1 (fun e => h.2 (e ▸ h.1))).1.2).pair
                (C.pairOf y.1.2 y.1.1 (fun e => h.2 (e ▸ h.1))).1.1] = y.2 else False] := by
        refine prEvent_mono _ _ _ fun own h => ?_
        obtain ⟨c, hc, hcX⟩ := h
        simp only [programCells, List.mem_cons, List.mem_append, List.mem_filterMap,
          List.mem_flatMap, Option.map_eq_some_iff, Option.dite_none_right_eq_some,
          Option.some.injEq] at hc
        rcases hc with rfl | ⟨T, -, j, hj, rfl⟩ | ⟨j, -, i, -, hji, rfl⟩
        · exact .inl ⟨_, List.mem_toFinset.2 hcX, rfl⟩
        · refine .inr (.inl ⟨(T, _), Finset.mem_product.2 ⟨?_, List.mem_toFinset.2 hcX⟩, rfl⟩)
          have hjT := List.find?_some hj
          simp only [decide_eq_true_eq] at hjT
          simp only [known, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨by simp [Committee.terms], j, hjT.1, hjT.2⟩
        · refine .inr (.inr ⟨((j, i), _), Finset.mem_product.2 ⟨?_, List.mem_toFinset.2 hcX⟩, ?_⟩)
          · simp [cross, hji.1, hji.2]
          · simp only [hji, not_false_eq_true, and_self, dite_true]
    _ ≤ _ := prEvent_or_le _ _ _
    _ ≤ _ := add_le_add hparam (prEvent_or_le _ _ _)
    _ ≤ (X.length : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
        ((knownTermCount D * X.length : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (D.1.card * (C.n - D.1.card) * X.length : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
        have c1 : (X.toFinset.card : ℝ≥0∞) ≤ X.length := Nat.cast_le.2 hcard_param
        have c2 : ((known ×ˢ X.toFinset).card : ℝ≥0∞) ≤ ((knownTermCount D * X.length : ℕ) : ℝ≥0∞) :=
          Nat.cast_le.2 hcard_term
        have c3 : ((cross ×ˢ X.toFinset).card : ℝ≥0∞) ≤
            ((D.1.card * (C.n - D.1.card) * X.length : ℕ) : ℝ≥0∞) := Nat.cast_le.2 hcard_pair
        exact add_le_add (mul_le_mul_of_nonneg_right c1 zero_le)
          (add_le_add (hterm.trans (mul_le_mul_of_nonneg_right c2 zero_le))
            (hpair.trans (mul_le_mul_of_nonneg_right c3 zero_le)))
    _ = _ := by
        rw [← add_mul, ← add_mul]
        congr 1
        push_cast
        ring

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

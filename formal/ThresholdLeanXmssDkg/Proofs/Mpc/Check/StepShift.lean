module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepCoinUniform
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepReshareHalving

/-!
# The coupling of the reshare draws from a shift of the hidden draws

`ShiftDraws` couples the PRSS draws of a round so that each hidden draw of the real run is the draw
of the emulated run plus a fixed shift `δ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (real : Hash C (OracleComp (unifSpec + hs)))

/-- The contract of `check` from the couplings of the reshare draws and the front, for a field
with more than two elements. -/
private theorem checkContract_of_draws [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E)
    (mode : ReshareMode) (slice : SliceReshareDraws K real P)
    (halving : HalvingReshareDraws K real P) (front : FrontStepRight real K P)
    (early : EarlySteps real K P) : CheckContract real K mode P :=
  checkContract_of_reshare K real hE mode (sliceReshareStep_of_draws K real slice)
    (halvingReshareStep_of_draws K real halving) front early

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P) (real : Hash C (OracleComp (unifSpec + hs)))

/-- **Draw relation.** The same honest operators draw in both runs. Each real draw differs by its
key's shift, honest holders agree on hidden unfilled terms, and only the current label gains
stream inputs. -/
private def ShiftMid {ρ₀ : Type} (stL : C.Party → Option ρ₀) (δ : KeyName C → ℕ → E) (count ρ : ℕ)
    (cL cR : World hs C) (x y : (C.Party → Option (PrssOutput C E)) × World hs C) : Prop :=
  (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ stL i = none)) ∧ (y.1 i = none ↔ x.1 i = none)) ∧
  (∀ i rL rR, i ∉ R.D.1 → x.1 i = some rL → y.1 i = some rR →
    (∀ T, ∀ g < count, rL.1 T g = rR.1 T g + if i ∈ C.holders T then δ (.term T) g else 0) ∧
    ∀ j (h : i ≠ j), ∀ g < count, rL.2 j g = rR.2 j g + δ (.pair (C.pairOf i j h)) g) ∧
  ReshareAgree K R count x.1 ∧ ReshareAgree K R count y.1 ∧
  x.2.1 = y.2.1 ∧ cL ≤ x.2 ∧ cR ≤ y.2 ∧
  (∀ z, (x.2.2 z).isSome → (cL.2 z).isSome ∨ z.2.1 = ρ) ∧
  (∀ z, (y.2.2 z).isSome → (cR.2 z).isSome ∨ z.2.1 = ρ)

/-- `ShiftMid` without the agreement of the holders in each run, which the draws of one run give. -/
def ShiftCore {ρ₀ : Type} (stL : C.Party → Option ρ₀) (δ : KeyName C → ℕ → E) (count ρ : ℕ)
    (cL cR : World hs C) (x y : (C.Party → Option (PrssOutput C E)) × World hs C) : Prop :=
  (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ stL i = none)) ∧ (y.1 i = none ↔ x.1 i = none)) ∧
  (∀ i rL rR, i ∉ R.D.1 → x.1 i = some rL → y.1 i = some rR →
    (∀ T, ∀ g < count, rL.1 T g = rR.1 T g + if i ∈ C.holders T then δ (.term T) g else 0) ∧
    ∀ j (h : i ≠ j), ∀ g < count, rL.2 j g = rR.2 j g + δ (.pair (C.pairOf i j h)) g) ∧
  x.2.1 = y.2.1 ∧ cL ≤ x.2 ∧ cR ≤ y.2 ∧
  (∀ z, (x.2.2 z).isSome → (cL.2 z).isSome ∨ z.2.1 = ρ) ∧
  (∀ z, (y.2.2 z).isSome → (cR.2 z).isSome ∨ z.2.1 = ρ)

/-- The draws of a reshare round of any entries couple with each hidden draw shifted by `δ`, for
each shift that is zero at the known keys. -/
def ShiftDraws (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ {σ ρ₀ : Type} (xL xR : (σ × (C.Party → Option ρ₀)) × World hs C)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (ρ count : ℕ),
    (∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome) → xL.2.1 = xR.2.1 →
    FreshFrom R ρ xL.2 → FreshFrom R ρ xR.2 → R.window ρ →
    (∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      ctx a = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ lbl a = ρ) →
    (∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ) →
    ∀ δ : KeyName C → ℕ → E, (∀ n, ¬ Hidden R.D n → δ n = fun _ => 0) →
      Transports 0 (ShiftCore R xL.1.2 δ count ρ xL.2 xR.2)
        ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
          (xL.1.2 i).map (reshareLoc K R real ctx lbl count))) :
            StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xL.2)
        ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
          (xR.1.2 i).map (reshareLoc K R real ctx lbl count))) :
            StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xR.2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The coalition lacks a term that contains every member of the coalition. -/
theorem exists_lacked : ∃ T : C.Term, ¬ KnownTo R.D.1 T := by
  have hcard : R.D.1.card ≤ C.t - 1 := R.D.2
  have hn : C.t - 1 ≤ Fintype.card C.Party := by
    simp only [Fintype.card_fin, Committee.n]
    omega
  obtain ⟨T, hT, hc⟩ := Finset.exists_superset_card_eq hcard hn
  refine ⟨⟨T, hc⟩, fun ⟨j, hj, hh⟩ => ?_⟩
  simp [Committee.holders, hT hj] at hh

/-- A term that the coalition lacks. -/
def shiftTerm : C.Term := (exists_lacked R).choose

/-- If the coalition holds the term an honest operator fills, the shift of the operator's reshare
value is the difference between its products in the two runs. -/
def uShift {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (val : ρ₀ → ℕ → E) (i : C.Party) (g : ℕ) :
    E :=
  if i ∉ R.D.1 ∧ KnownTo R.D.1 (K.filled i) then
    ((stL i).bind fun a => (stR i).map fun b => val b g - val a g).getD 0
  else 0

/-- Some honest operator fills a lacked term. -/
def HubFills : Prop := ∃ k, k ∉ R.D.1 ∧ ¬ KnownTo R.D.1 (K.filled k)

/-- **Hub of the shift.** Choose an honest operator that fills a term the coalition lacks, or use
the owner of such a term if no honest operator fills one. -/
def shiftHub : C.Party :=
  if h : HubFills K R then h.choose else K.owner (shiftTerm R)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem shiftHub_honest : shiftHub K R ∉ R.D.1 := by
  unfold shiftHub
  split_ifs with h
  · exact h.choose_spec.1
  · exact fun m => (exists_lacked R).choose_spec ⟨_, m, K.owner_held _⟩

/-- **Shift of the draws.** The pair streams of the hub carry the other operators' shifts. If no
honest operator fills a term that the coalition lacks, one such term carries the remainder. -/
def reshareShift {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (val : ρ₀ → ℕ → E) :
    KeyName C → ℕ → E
  | .parameter => fun _ => 0
  | .term T => fun g =>
      if ¬ HubFills K R ∧ T = shiftTerm R then
        uShift K R stL stR val (shiftHub K R) g -
          ∑ j ∈ Finset.univ.erase (shiftHub K R), uShift K R stL stR val j g
      else 0
  | .pair p => fun g =>
      if p.1.1 = shiftHub K R then uShift K R stL stR val p.1.2 g
      else if p.1.2 = shiftHub K R then uShift K R stL stR val p.1.1 g else 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem reshareShift_pair {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (val : ρ₀ → ℕ → E)
    (i j : C.Party) (h : i ≠ j) (g : ℕ) :
    reshareShift K R stL stR val (.pair (C.pairOf i j h)) g =
      if j = shiftHub K R then uShift K R stL stR val i g
      else if i = shiftHub K R then uShift K R stL stR val j g else 0 := by
  unfold Committee.pairOf
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [reshareShift]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem uShift_corrupt {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (val : ρ₀ → ℕ → E)
    (i : C.Party) (hi : i ∈ R.D.1) (g : ℕ) : uShift K R stL stR val i g = 0 := by
  unfold uShift
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h => h.1 hi)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The shift is zero at each known key. -/
theorem reshareShift_known {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (val : ρ₀ → ℕ → E)
    (n : KeyName C) (hn : ¬ Hidden R.D n) : reshareShift K R stL stR val n = fun _ => 0 := by
  funext g
  cases n with
  | parameter => rfl
  | term T =>
    simp only [reshareShift]
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨-, rfl⟩
    exact hn (exists_lacked R).choose_spec
  | pair p =>
    simp only [Hidden, not_and_or, not_not] at hn
    have hk := shiftHub_honest K R
    simp only [reshareShift]
    split_ifs with h1 h2
    · rcases hn with hn | hn
      · exact absurd (h1 ▸ hn) hk
      · exact uShift_corrupt K R stL stR val _ hn g
    · rcases hn with hn | hn
      · exact uShift_corrupt K R stL stR val _ hn g
      · exact absurd (h2 ▸ hn) hk
    · rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The sum of the shifts of the pair streams of operator `i`. -/
private theorem sum_pairShift {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (val : ρ₀ → ℕ → E)
    (i : C.Party) (g : ℕ) :
    ∑ j ∈ Finset.univ.erase i,
        (if h : i = j then 0 else reshareShift K R stL stR val (.pair (C.pairOf i j h)) g) =
      if i = shiftHub K R then ∑ j ∈ Finset.univ.erase i, uShift K R stL stR val j g
      else uShift K R stL stR val i g := by
  have e : ∀ j ∈ Finset.univ.erase i,
      (if h : i = j then 0 else reshareShift K R stL stR val (.pair (C.pairOf i j h)) g) =
        if j = shiftHub K R then uShift K R stL stR val i g
        else if i = shiftHub K R then uShift K R stL stR val j g else 0 := fun j hj => by
    rw [dite_eq_right (Finset.ne_of_mem_erase hj).symm, reshareShift_pair]
  rw [Finset.sum_congr rfl e]
  by_cases hi : i = shiftHub K R
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≠ shiftHub K R := hi ▸ Finset.ne_of_mem_erase hj
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj'), ite_eq_left_of_eq_true _ _ (eq_true hi)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi),
      Finset.sum_eq_single_of_mem (shiftHub K R)
        (Finset.mem_erase.2 ⟨Ne.symm hi, Finset.mem_univ _⟩) fun j _ hj => by
          rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_right_of_eq_false _ _ (eq_false hi)],
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When no honest operator fills a lacked term, the lacked term has no filler. -/
private theorem shiftTerm_unfilled (h : ¬ HubFills K R) : shiftTerm R ∉ filledTerms K := by
  intro hm
  simp only [filledTerms, Finset.mem_map, Finset.mem_univ, true_and] at hm
  obtain ⟨m, hm⟩ := hm
  have lacked := (exists_lacked R).choose_spec
  refine h ⟨m, fun d => lacked ⟨m, d, ?_⟩, ?_⟩
  · have := K.filled_held m
    rw [hm] at this
    exact this
  · rw [hm]
    exact lacked

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The sum of the shifts of the unfilled terms that operator `i` owns. -/
private theorem sum_termShift {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (val : ρ₀ → ℕ → E)
    (i : C.Party) (g : ℕ) :
    ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i),
        (if i ∈ C.holders T then reshareShift K R stL stR val (.term T) g else 0) =
      if ¬ HubFills K R ∧ i = shiftHub K R then
        uShift K R stL stR val (shiftHub K R) g -
          ∑ j ∈ Finset.univ.erase (shiftHub K R), uShift K R stL stR val j g
      else 0 := by
  by_cases hc : ¬ HubFills K R ∧ i = shiftHub K R
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have howner : K.owner (shiftTerm R) = i := by
      rw [hc.2]
      unfold shiftHub
      rw [dite_eq_right hc.1]
    have hmem : shiftTerm R ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, shiftTerm_unfilled K R hc.1, howner⟩
    rw [Finset.sum_eq_single_of_mem (shiftTerm R) hmem fun T hT hne => ?_]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (howner ▸ K.owner_held _))]
      simp [reshareShift, hc.1]
    · simp only [reshareShift]
      split_ifs with h1 h2
      · exact absurd h2.2 hne
      · rfl
      · rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    refine Finset.sum_eq_zero fun T hT => ?_
    have howner := (Finset.mem_filter.1 hT).2.2
    simp only [reshareShift]
    split_ifs with h1 h2
    · exfalso
      refine hc ⟨h2.1, ?_⟩
      rw [← howner, h2.2]
      unfold shiftHub
      rw [dite_eq_right h2.1]
    · rfl
    · rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the draws shifted by `reshareShift`, the value `u_i` of an honest operator whose filled
term the coalition holds is equal in the two runs. -/
theorem reshareU_shift {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (val : ρ₀ → ℕ → E) (i : C.Party) (a b : ρ₀) (rL rR : PrssOutput C E) (ha : stL i = some a)
    (hb : stR i = some b) (sa : (ctx a).self = i) (sb : (ctx b).self = i) (hi : i ∉ R.D.1)
    (hK : KnownTo R.D.1 (K.filled i)) (g : ℕ)
    (hT : ∀ T, rL.1 T g = rR.1 T g +
      if i ∈ C.holders T then reshareShift K R stL stR val (.term T) g else 0)
    (hP : ∀ j (h : i ≠ j), rL.2 j g = rR.2 j g +
      reshareShift K R stL stR val (.pair (C.pairOf i j h)) g) :
    reshareU K (ctx a) (val a) rL g = reshareU K (ctx b) (val b) rR g := by
  unfold reshareU
  rw [sa, sb]
  have e1 : ∑ j ∈ Finset.univ.erase i, rL.2 j g = ∑ j ∈ Finset.univ.erase i, rR.2 j g +
      ∑ j ∈ Finset.univ.erase i,
        (if h : i = j then 0 else reshareShift K R stL stR val (.pair (C.pairOf i j h)) g) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      rw [dite_eq_right (Finset.ne_of_mem_erase hj).symm, hP j _]
  have e2 : ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i), rL.1 T g =
      ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i), rR.1 T g +
        ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i),
          (if i ∈ C.holders T then reshareShift K R stL stR val (.term T) g else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => hT T
  rw [e1, e2, sum_pairShift, sum_termShift]
  have hu : uShift K R stL stR val i g = val b g - val a g := by
    unfold uShift
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, hK⟩)]
    simp [ha, hb]
  by_cases hub : i = shiftHub K R
  · have hnf : ¬ HubFills K R := fun hf => by
      have e : shiftHub K R = hf.choose := dite_eq_left hf
      rw [hub, e] at hK
      exact hf.choose_spec.2 hK
    rw [ite_eq_left_of_eq_true _ _ (eq_true hub), ite_eq_left_of_eq_true _ _ (eq_true ⟨hnf, hub⟩),
      ← hub, hu]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hub),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hub h.2), hu]
    ring

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `ShiftMid` with the shift `reshareShift` gives `ReshareMid`. -/
private theorem reshareMid_of_shift {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (val : ρ₀ → ℕ → E) (count ρ : ℕ) (cL cR : World hs C)
    (selfL : ∀ i a, stL i = some a → (ctx a).self = i)
    (selfR : ∀ i b, stR i = some b → (ctx b).self = i)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (h : ShiftMid K R stL (reshareShift K R stL stR val) count ρ cL cR x y) :
    ReshareMid K R stL stR ctx val count ρ cL cR x y := by
  refine ⟨h.1, fun i a b rL rR ha hb hrL hrR => ?_, h.2.2⟩
  have hi : i ∉ R.D.1 := fun m => by
    rw [((h.1 i).1).2 (Or.inl m)] at hrL
    cases hrL
  obtain ⟨hT, hP⟩ := h.2.1 i rL rR hi hrL hrR
  refine ⟨fun hK g hg => reshareU_shift K R stL stR ctx val i a b rL rR ha hb (selfL i a ha)
    (selfR i b hb) hi hK g (fun T => hT T g hg) (fun j hj => hP j hj g hg), fun T hT' g hg => ?_⟩
  rw [hT T g hg, reshareShift_known K R stL stR val (.term T) (fun hid => hid hT')]
  simp

/-- In one run, the honest holders of a hidden term draw the same elements at a reshare, because
they read the same stream inputs. -/
private theorem reshareHolders_agree {ρ₀ : Type} (seeds : C.Term → Seed) (pairs : C.Pair → Seed)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (count ρ : ℕ) (st : C.Party → Option ρ₀) (w : World hs C)
    (keys : ∀ i b, i ∉ R.D.1 → st i = some b →
      ctx b = contextOf i (keysOn R.param seeds pairs i) ∧ lbl b = ρ)
    (x : (C.Party → Option (PrssOutput C E)) × World hs C)
    (hx : x ∈ support ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
      (st i).map (reshareLoc K R real ctx lbl count))) :
        StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run w)) :
    ReshareAgree K R count x.1 := by
  have hall := (sequenceFin_record
    (fun (l : C.Party) (o : Option (PrssOutput C E)) (w' : World hs C) =>
      l ∉ R.D.1 → ∀ rz, o = some rz → ∀ T, l ∈ C.holders T → Hidden R.D (.term T) →
        ∀ g < count, ∀ b : Fin elementBits,
          w'.2 (cell (.term T) (seeds T) ρ (elementBits * g + b) 0) =
            some (K.encode (rz.1 T g) b))
    (fun l o w' w'' hq hw hl rz ho T hT hid g hg b => cached_mono hw (hq hl rz ho T hT hid g hg b))
    _ (fun l w' z' hz' => ?_) w x hx).1
  · intro i j ri rj hi hj hri hrj T hid _ hiT hjT g hg
    refine K.encode.injective (funext fun b => Option.some.inj ?_)
    rw [← hall i hi ri hri T hiT hid g hg b, hall j hj rj hrj T hjT hid g hg b]
  · unfold roundLocal at hz'
    by_cases hl : l ∈ R.D.1
    · simp only [hl, ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨fun _ rz ho => (by cases ho), le_rfl⟩
    · simp only [hl, ite_false] at hz'
      cases ha : st l with
      | none =>
        simp only [ha, Option.map_none, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz'
        subst hz'
        exact ⟨fun _ rz ho => (by cases ho), le_rfl⟩
      | some a =>
        obtain ⟨ca, la⟩ := keys l a hl ha
        simp only [ha, Option.map_some, worldRoles, StateT.run_map, support_map, Set.mem_image,
          reshareLoc, ca, la] at hz'
        obtain ⟨r, hr, rfl⟩ := hz'
        obtain ⟨h1, h2⟩ := checkDraws_record real K R.D seeds pairs l 0 count ρ w' r hr
        refine ⟨fun _ rz ho => ?_, h2⟩
        obtain rfl : r.1 = rz := Option.some.inj ho
        exact h1

/-- `ShiftDraws` with the agreement of the holders in each run. -/
private theorem shiftMid_transports (shift : ShiftDraws K real P) (R : Run C P) (proper : R.Proper)
    {σ ρ₀ : Type} (xL xR : (σ × (C.Party → Option ρ₀)) × World hs C) (ctx : ρ₀ → Context C)
    (lbl : ρ₀ → ℕ) (ρ count : ℕ) (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (hash : xL.2.1 = xR.2.1) (freshL : FreshFrom R ρ xL.2) (freshR : FreshFrom R ρ xR.2)
    (window : R.window ρ)
    (keysL : ∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      ctx a = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ lbl a = ρ)
    (keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ)
    (δ : KeyName C → ℕ → E) (hδ : ∀ n, ¬ Hidden R.D n → δ n = fun _ => 0) :
    Transports 0 (ShiftMid K R xL.1.2 δ count ρ xL.2 xR.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
        (xL.1.2 i).map (reshareLoc K R real ctx lbl count))) :
          StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xL.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
        (xR.1.2 i).map (reshareLoc K R real ctx lbl count))) :
          StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xR.2) :=
  ThresholdLeanXmss.Mpc.transports_mono le_rfl
    (fun _ _ h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2, h.1.2.2⟩)
    (transports_support (shift R proper xL xR ctx lbl ρ count live hash freshL freshR window keysL
        keysR δ hδ) (fun x => ReshareAgree K R count x.1) (fun y => ReshareAgree K R count y.1)
      (fun x hx => reshareHolders_agree K R real R.dealing.seed R.dealing.pair ctx lbl count ρ xL.1.2 xL.2 keysL x hx)
      (fun y hy => reshareHolders_agree K R real R.emuSeeds R.emuPairs ctx lbl count ρ xR.1.2 xR.2 keysR y hy))

section Steps

variable [Fintype E]

omit [Fintype E] in
/-- `SliceReshareDraws` from `ShiftDraws`. -/
theorem sliceReshareDraws_of_shift (shift : ShiftDraws K real P) : SliceReshareDraws K real P := by
  intro R proper s pre path hsym hst net₀ j hj xL xR inv
  obtain ⟨cL₀, cR₀, frame, -⟩ := inv
  have hle : sliceBits ≤ halvings s.tupleBits := Nat.le_add_right _ _
  have window : R.window (R.label pre + 1 + 2 * j) := by
    have w := R.window_check proper hsym path (k := 2 * j + 1) (by omega)
    rwa [show R.label pre + (2 * j + 1) = R.label pre + 1 + 2 * j by omega] at w
  have selfL : ∀ i a, xL.1.2 i = some a → (a.1.ctx).self = i := fun i a ha => by
    rw [(frame.before.scheduleL i a.1 (frame.stateL i a ha)).1]
    rfl
  have selfR : ∀ i b, xR.1.2 i = some b → (b.1.ctx).self = i := fun i b hb => by
    rw [(frame.before.scheduleR i b.1 (frame.stateR i b hb)).1]
    rfl
  exact ThresholdLeanXmss.Mpc.transports_mono le_rfl
    (fun x y h => ⟨reshareMid_of_shift K R xL.1.2 xR.1.2 (fun e => e.1.ctx) (sliceVal K s.tupleBits j)
      2 _ xL.2 xR.2 selfL selfR x y h, _, reshareShift_known K R xL.1.2 xR.1.2 (sliceVal K s.tupleBits j),
      h.2.1⟩)
    (shiftMid_transports K real shift R proper xL xR (fun e => e.1.ctx) (fun e => e.2.2.2.label) _ 2
      frame.live frame.hash
      frame.freshL frame.freshR window
      (fun i a _ ha => ⟨(frame.before.scheduleL i a.1 (frame.stateL i a ha)).1, (frame.runL i a ha).1⟩)
      (fun i b _ hb => ⟨(frame.before.scheduleR i b.1 (frame.stateR i b hb)).1, (frame.runR i b hb).1⟩)
      _ (reshareShift_known K R xL.1.2 xR.1.2 (sliceVal K s.tupleBits j)))

omit [Fintype E] in
/-- `HalvingReshareDraws` from `ShiftDraws`. -/
private theorem halvingReshareDraws_of_shift (shift : ShiftDraws K real P) :
    HalvingReshareDraws K real P := by
  intro R proper s pre path hsym hst net₀ j hj xL xR inv
  obtain ⟨cL₀, cR₀, frame, -⟩ := inv
  have window : R.window (R.label pre + 1 + 2 * (sliceBits + j)) := by
    have w := R.window_check proper hsym path (k := 2 * (sliceBits + j) + 1) (by omega)
    rwa [show R.label pre + (2 * (sliceBits + j) + 1) = R.label pre + 1 + 2 * (sliceBits + j) by
      omega] at w
  have selfL : ∀ i a, xL.1.2 i = some a → (a.1.ctx).self = i := fun i a ha => by
    rw [(frame.before.scheduleL i a.1 (frame.stateL i a ha)).1]
    rfl
  have selfR : ∀ i b, xR.1.2 i = some b → (b.1.ctx).self = i := fun i b hb => by
    rw [(frame.before.scheduleR i b.1 (frame.stateR i b hb)).1]
    rfl
  exact ThresholdLeanXmss.Mpc.transports_mono le_rfl
    (fun x y h => ⟨reshareMid_of_shift K R xL.1.2 xR.1.2 (fun e => e.1.ctx)
      (halvingVal K s.tupleBits j) 2 _ xL.2 xR.2 selfL selfR x y h, _,
      reshareShift_known K R xL.1.2 xR.1.2 (halvingVal K s.tupleBits j), h.2.1⟩)
    (shiftMid_transports K real shift R proper xL xR (fun e => e.1.ctx) (fun e => e.2.2.label) _ 2
      frame.live frame.hash
      frame.freshL frame.freshR window
      (fun i a _ ha => ⟨(frame.before.scheduleL i a.1 (frame.stateL i a ha)).1, (frame.runL i a ha).1⟩)
      (fun i b _ hb => ⟨(frame.before.scheduleR i b.1 (frame.stateR i b hb)).1, (frame.runR i b hb).1⟩)
      _ (reshareShift_known K R xL.1.2 xR.1.2 (halvingVal K s.tupleBits j)))

/-- The contract of `check` from `ShiftDraws` and the front, for a field with more than two
elements. -/
theorem checkContract_of_shift [SampleableType E] (hE : 2 < Fintype.card E) (mode : ReshareMode)
    (shift : ShiftDraws K real P) (front : FrontStepRight real K P) (early : EarlySteps real K P) :
    CheckContract real K mode P :=
  checkContract_of_draws K real hE mode (sliceReshareDraws_of_shift K real shift)
    (halvingReshareDraws_of_shift K real shift) front early

end Steps

end ThresholdLeanXmss.Mpc

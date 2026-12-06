module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepErrEq
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepReshare
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckFold

/-!
# The error of a reshare in the two runs

The coalition reads only known terms, and a shift of the hidden draws cancels in the sum of the
values `u` of the honest operators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open Finset

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P)

/-- A corrupt operator reads only known terms, so its `Conv` share is equal for two sharings with
equal known terms. -/
private theorem conv_corrupt (ctx : Context C) (i : C.Party) (self : ctx.self = i) (hi : i ∈ R.D.1)
    (x x' : Shares C E) (known : ∀ T, KnownTo R.D.1 T → x T = x' T) (k : ℕ) :
    conv K ctx x k = conv K ctx x' k := by
  unfold conv
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [known T ⟨i, hi, self ▸ (Finset.mem_filter.1 hT).2⟩]

/-- `Conv` reads only the operator of its context. -/
theorem conv_eq_of_self (ctx ctx' : Context C) (h : ctx.self = ctx'.self) (x : Shares C E) :
    conv K ctx x = conv K ctx' x := by
  unfold conv; rw [h]

/-- A product share reads only the operator of its context. -/
private theorem productShare_eq_of_self (ctx ctx' : Context C) (h : ctx.self = ctx'.self) (p : Product C E) :
    productShare K ctx p = productShare K ctx' p := by
  cases p <;> simp [productShare, mulSh, mulRep, h]

/-- The `MulSh` products of the honest operators on `Conv` shares differ in the two runs by the
difference of the inner products of the secrets, when the known terms are equal. -/
theorem honest_mulSh_sub [CharP E 2] (ctx ctxR : C.Party → Context C) (self : ∀ i, (ctx i).self = i)
    (selfR : ∀ i, (ctxR i).self = i) (x y x' y' : Shares C E) (n : ℕ)
    (known : ∀ T, KnownTo R.D.1 T → x T = x' T ∧ y T = y' T) :
    ∑ i ∈ univ.filter (· ∉ R.D.1),
        productShare K (ctx i) (.shamir (conv K (ctx i) x) (conv K (ctx i) y) n) -
      ∑ i ∈ univ.filter (· ∉ R.D.1),
        productShare K (ctxR i) (.shamir (conv K (ctxR i) x') (conv K (ctxR i) y') n) =
      ∑ k ∈ range n, (∑ T, x T k) * (∑ T, y T k) - ∑ k ∈ range n, (∑ T, x' T k) * (∑ T, y' T k) := by
  have eR : ∑ i ∈ univ.filter (· ∉ R.D.1),
      productShare K (ctxR i) (.shamir (conv K (ctxR i) x') (conv K (ctxR i) y') n) =
      ∑ i ∈ univ.filter (· ∉ R.D.1),
        productShare K (ctx i) (.shamir (conv K (ctx i) x') (conv K (ctx i) y') n) :=
    Finset.sum_congr rfl fun i _ => by
      have h := (selfR i).trans (self i).symm
      rw [conv_eq_of_self K _ _ h, conv_eq_of_self K _ _ h, productShare_eq_of_self K _ _ h]
  rw [eR]
  have all := sum_productShare_shamir K ctx self (fun i => conv K (ctx i) x)
    (fun i => conv K (ctx i) y) _ _ n (fun k => isShamir_conv K x k ctx self)
    (fun k => isShamir_conv K y k ctx self)
  have all' := sum_productShare_shamir K ctx self (fun i => conv K (ctx i) x')
    (fun i => conv K (ctx i) y') _ _ n (fun k => isShamir_conv K x' k ctx self)
    (fun k => isShamir_conv K y' k ctx self)
  have corrupt : ∑ i ∈ univ.filter (· ∈ R.D.1),
      productShare K (ctx i) (.shamir (conv K (ctx i) x) (conv K (ctx i) y) n) =
      ∑ i ∈ univ.filter (· ∈ R.D.1),
        productShare K (ctx i) (.shamir (conv K (ctx i) x') (conv K (ctx i) y') n) :=
    Finset.sum_congr rfl fun i hi => by
      have hD := (Finset.mem_filter.1 hi).2
      have ex : conv K (ctx i) x = conv K (ctx i) x' :=
        funext (conv_corrupt K R (ctx i) i (self i) hD x x' fun T hT => (known T hT).1)
      have ey : conv K (ctx i) y = conv K (ctx i) y' :=
        funext (conv_corrupt K R (ctx i) i (self i) hD y y' fun T hT => (known T hT).2)
      rw [ex, ey]
  have split := Finset.sum_filter_add_sum_filter_not univ (· ∈ R.D.1)
    (fun i => productShare K (ctx i) (.shamir (conv K (ctx i) x) (conv K (ctx i) y) n))
  have split' := Finset.sum_filter_add_sum_filter_not univ (· ∈ R.D.1)
    (fun i => productShare K (ctx i) (.shamir (conv K (ctx i) x') (conv K (ctx i) y') n))
  linear_combination split - split' + all - all' - corrupt

/-- The `MulRep` products of the honest operators differ in the two runs by the difference of the
products of the secrets, when the honest holders have the sharings `X`, `Y`, `X'`, `Y'` and the
known terms are equal. -/
private theorem honest_mulRep_sub (ctx ctxR : C.Party → Context C) (self : ∀ i, (ctx i).self = i)
    (selfR : ∀ i, (ctxR i).self = i)
    (xv yv xv' yv' : C.Party → Shares C E) (X Y X' Y' : Shares C E) (n : ℕ)
    (hx : ∀ i T, i ∉ R.D.1 → i ∈ C.holders T → xv i T = X T ∧ yv i T = Y T)
    (hx' : ∀ i T, i ∉ R.D.1 → i ∈ C.holders T → xv' i T = X' T ∧ yv' i T = Y' T)
    (known : ∀ T, KnownTo R.D.1 T → X T = X' T ∧ Y T = Y' T) :
    ∑ i ∈ univ.filter (· ∉ R.D.1), productShare K (ctx i) (.replicated (xv i) (yv i) n) -
      ∑ i ∈ univ.filter (· ∉ R.D.1), productShare K (ctxR i) (.replicated (xv' i) (yv' i) n) =
      ∑ g ∈ range n, (∑ T, X T g) * (∑ T, Y T g) -
        ∑ g ∈ range n, (∑ T, X' T g) * (∑ T, Y' T g) := by
  have eR : ∑ i ∈ univ.filter (· ∉ R.D.1), productShare K (ctxR i) (.replicated (xv' i) (yv' i) n) =
      ∑ i ∈ univ.filter (· ∉ R.D.1), productShare K (ctx i) (.replicated (xv' i) (yv' i) n) :=
    Finset.sum_congr rfl fun i _ => productShare_eq_of_self K _ _ ((selfR i).trans (self i).symm) _
  rw [eR]
  -- `MulRep` at operator `i` reads only the terms that `i` holds.
  have read : ∀ i (a b a' b' : Shares C E), (∀ T, i ∈ C.holders T → a T = a' T ∧ b T = b' T) →
      productShare K (ctx i) (.replicated a b n) = productShare K (ctx i) (.replicated a' b' n) :=
    fun i a b a' b' h => by
      simp only [productShare, mulRep, self]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun AB hAB => ?_
      obtain ⟨h1, h2⟩ := K.pairs_held i AB hAB
      rw [(h AB.1 h1).1, (h AB.2 h2).2]
  have honest : ∀ (v w : C.Party → Shares C E) (V W : Shares C E),
      (∀ i T, i ∉ R.D.1 → i ∈ C.holders T → v i T = V T ∧ w i T = W T) →
      ∑ i ∈ univ.filter (· ∉ R.D.1), productShare K (ctx i) (.replicated (v i) (w i) n) =
        ∑ g ∈ range n, (∑ T, V T g) * (∑ T, W T g) -
          ∑ i ∈ univ.filter (· ∈ R.D.1), productShare K (ctx i) (.replicated V W n) :=
    fun v w V W h => by
      have all := ThresholdLeanXmss.Mpc.sum_productShare_replicated K ctx self (fun _ => V) (fun _ => W) V W n
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      have split := Finset.sum_filter_add_sum_filter_not univ (· ∈ R.D.1)
        (fun i => productShare K (ctx i) (.replicated V W n))
      have same : ∑ i ∈ univ.filter (· ∉ R.D.1), productShare K (ctx i) (.replicated (v i) (w i) n) =
          ∑ i ∈ univ.filter (· ∉ R.D.1), productShare K (ctx i) (.replicated V W n) :=
        Finset.sum_congr rfl fun i hi => read i _ _ _ _ fun T hT =>
          h i T (Finset.mem_filter.1 hi).2 hT
      rw [same]
      linear_combination split + all
  have corrupt : ∑ i ∈ univ.filter (· ∈ R.D.1), productShare K (ctx i) (.replicated X Y n) =
      ∑ i ∈ univ.filter (· ∈ R.D.1), productShare K (ctx i) (.replicated X' Y' n) :=
    Finset.sum_congr rfl fun i hi => read i _ _ _ _ fun T hT =>
      known T ⟨i, (Finset.mem_filter.1 hi).2, hT⟩
  rw [honest xv yv X Y hx, honest xv' yv' X' Y' hx', corrupt]
  ring

/-- Exchanging the operators gives the same unordered pair. -/
theorem pairOf_comm (i j : C.Party) (h : i ≠ j) : C.pairOf i j h = C.pairOf j i (Ne.symm h) := by
  unfold Committee.pairOf
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · rfl
  · rfl
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) h

omit [Algebra Bit E] in
/-- The pair streams of two honest operators cancel in a sum over the honest operators. -/
private theorem sum_pairShift_honest [CharP E 2] (δ : KeyName C → ℕ → E) (g : ℕ) :
    ∑ i ∈ univ.filter (· ∉ R.D.1), ∑ j ∈ univ.filter (· ∉ R.D.1),
      (if h : i = j then 0 else δ (.pair (C.pairOf i j h)) g) = 0 := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun a _ => (a.2, a.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    by_cases h : i = j
    · subst h; simp
    · simp only [dite_eq_right h, dite_eq_right (Ne.symm h), ← pairOf_comm i j h]
      linear_combination δ (.pair (C.pairOf i j h)) g * two
  · rintro ⟨i, j⟩ _ hne heq
    simp only [Prod.mk.injEq] at heq
    exact hne (dite_eq_left heq.2)
  · rintro ⟨i, j⟩ ha
    simp only [Finset.mem_product] at ha ⊢
    exact ⟨ha.2, ha.1⟩
  · intros; rfl

/-- The values `u` of the honest operators, with draws that differ by a shift `δ` that is zero at
the known keys, sum to the sum of their products plus the shifts of the unfilled lacked terms. -/
private theorem sum_reshareU_sub [CharP E 2] (ctxL ctxR : C.Party → Context C)
    (selfL : ∀ i, (ctxL i).self = i) (selfR : ∀ i, (ctxR i).self = i)
    (vL vR : C.Party → ℕ → E) (rL rR : C.Party → PrssOutput C E) (δ : KeyName C → ℕ → E) (g : ℕ)
    (hδ : ∀ n, ¬ Hidden R.D n → δ n g = 0)
    (hT : ∀ i, i ∉ R.D.1 → ∀ T, (rL i).1 T g = (rR i).1 T g +
      if i ∈ C.holders T then δ (.term T) g else 0)
    (hP : ∀ i, i ∉ R.D.1 → ∀ j (h : i ≠ j), (rL i).2 j g = (rR i).2 j g +
      δ (.pair (C.pairOf i j h)) g) :
    ∑ i ∈ univ.filter (· ∉ R.D.1),
        (reshareU K (ctxL i) (vL i) (rL i) g - reshareU K (ctxR i) (vR i) (rR i) g) =
      ∑ i ∈ univ.filter (· ∉ R.D.1), (vL i g - vR i g) +
        ∑ T ∈ univ.filter (fun T => T ∉ filledTerms K ∧ ¬ KnownTo R.D.1 T), δ (.term T) g := by
  set pairSum := fun i : C.Party => ∑ j, (if h : i = j then 0 else δ (.pair (C.pairOf i j h)) g)
    with hpair
  have point : ∀ i ∈ univ.filter (· ∉ R.D.1),
      reshareU K (ctxL i) (vL i) (rL i) g - reshareU K (ctxR i) (vR i) (rR i) g =
        (vL i g - vR i g) + pairSum i +
          ∑ T, if T ∉ filledTerms K ∧ K.owner T = i then δ (.term T) g else 0 := fun i hi => by
    have hiD := (Finset.mem_filter.1 hi).2
    unfold reshareU
    rw [selfL i, selfR i]
    have e1 : ∑ j ∈ univ.erase i, (rL i).2 j g = ∑ j ∈ univ.erase i, (rR i).2 j g + pairSum i := by
      have er : ∑ j ∈ univ.erase i, (if h : i = j then 0 else δ (.pair (C.pairOf i j h)) g) =
          pairSum i := Finset.sum_erase _ (dite_eq_left rfl)
      rw [← er, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [dite_eq_right hij, hP i hiD j hij]
    have e2 : ∑ T ∈ univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i), (rL i).1 T g =
        ∑ T ∈ univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i), (rR i).1 T g +
          ∑ T, if T ∉ filledTerms K ∧ K.owner T = i then δ (.term T) g else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hmem => ?_
      obtain ⟨_, ho⟩ := (Finset.mem_filter.1 hmem).2
      rw [hT i hiD T, ite_eq_left (ho ▸ K.owner_held T)]
    rw [e1, e2]
    ring
  have pairs : ∑ i ∈ univ.filter (· ∉ R.D.1), pairSum i = 0 := by
    rw [← sum_pairShift_honest R δ g]
    refine Finset.sum_congr rfl fun i hi => (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    have hjD : j ∈ R.D.1 := by simpa using hj
    by_cases hij : i = j
    · rw [dite_eq_left hij]
    · rw [dite_eq_right hij]
      refine hδ _ fun hid => ?_
      have hp := pairOf_comm i j hij
      unfold Committee.pairOf at hid
      split_ifs at hid
      · exact hid.2 hjD
      · exact hid.1 hjD
  have terms : ∑ i ∈ univ.filter (· ∉ R.D.1),
      (∑ T, if T ∉ filledTerms K ∧ K.owner T = i then δ (.term T) g else 0) =
      ∑ T ∈ univ.filter (fun T => T ∉ filledTerms K ∧ ¬ KnownTo R.D.1 T), δ (.term T) g := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hf : T ∉ filledTerms K
    · have inner : ∑ i ∈ univ.filter (· ∉ R.D.1),
          (if T ∉ filledTerms K ∧ K.owner T = i then δ (.term T) g else 0) =
          if K.owner T ∉ R.D.1 then δ (.term T) g else 0 := by
        simp only [hf, not_false_eq_true, true_and]
        rw [Finset.sum_ite_eq]
        simp
      rw [inner]
      by_cases hl : KnownTo R.D.1 T
      · have z : δ (.term T) g = 0 := hδ _ fun hid => hid hl
        simp [z]
      · have ho : K.owner T ∉ R.D.1 := fun m => hl ⟨_, m, K.owner_held T⟩
        simp [ho, hf, hl]
    · simp [hf]
  rw [Finset.sum_congr rfl point, Finset.sum_add_distrib, Finset.sum_add_distrib, pairs, terms]
  ring

/-- The new shares of the lacked terms after a reshare, with draws that differ by a shift `δ` that
is zero at the known keys, sum to the sum of the products of the honest operators. The term that an
honest operator fills gets its value `u`, an unfilled lacked term moves by its shift, and an honest
operator that fills a known term sends the same value `u` in the two runs. -/
private theorem sum_lacked_reshare_sub [CharP E 2] (ctxL ctxR : C.Party → Context C)
    (selfL : ∀ i, (ctxL i).self = i) (selfR : ∀ i, (ctxR i).self = i)
    (vL vR : C.Party → ℕ → E) (rL rR : C.Party → PrssOutput C E) (δ : KeyName C → ℕ → E) (g : ℕ)
    (hδ : ∀ n, ¬ Hidden R.D n → δ n g = 0)
    (hT : ∀ i, i ∉ R.D.1 → ∀ T, (rL i).1 T g = (rR i).1 T g +
      if i ∈ C.holders T then δ (.term T) g else 0)
    (hP : ∀ i, i ∉ R.D.1 → ∀ j (h : i ≠ j), (rL i).2 j g = (rR i).2 j g +
      δ (.pair (C.pairOf i j h)) g)
    (zL zR : Shares C E)
    (filledOut : ∀ i, ¬ KnownTo R.D.1 (K.filled i) →
      zL (K.filled i) g = reshareU K (ctxL i) (vL i) (rL i) g ∧
        zR (K.filled i) g = reshareU K (ctxR i) (vR i) (rR i) g)
    (unfilledOut : ∀ T, T ∉ filledTerms K → ¬ KnownTo R.D.1 T → zL T g = zR T g + δ (.term T) g)
    (knownU : ∀ i, i ∉ R.D.1 → KnownTo R.D.1 (K.filled i) →
      reshareU K (ctxL i) (vL i) (rL i) g = reshareU K (ctxR i) (vR i) (rR i) g) :
    ∑ T ∈ univ.filter (fun T => ¬ KnownTo R.D.1 T), (zL T g - zR T g) =
      ∑ i ∈ univ.filter (· ∉ R.D.1), (vL i g - vR i g) := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  set du := fun i => reshareU K (ctxL i) (vL i) (rL i) g - reshareU K (ctxR i) (vR i) (rR i) g
    with hdu
  set D := ∑ T ∈ univ.filter (fun T => T ∉ filledTerms K ∧ ¬ KnownTo R.D.1 T), δ (.term T) g
    with hD
  have sumU := sum_reshareU_sub K R ctxL ctxR selfL selfR vL vR rL rR δ g hδ hT hP
  -- The filled lacked terms carry the values `u` of their honest fillers.
  have filledPart : ∑ T, (if T ∈ filledTerms K ∧ ¬ KnownTo R.D.1 T then zL T g - zR T g else 0) =
      ∑ i ∈ univ.filter (· ∉ R.D.1), du i := by
    have reindex : ∑ T, (if T ∈ filledTerms K ∧ ¬ KnownTo R.D.1 T then zL T g - zR T g else 0) =
        ∑ i, (if ¬ KnownTo R.D.1 (K.filled i) then du i else 0) := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hs : univ.filter (fun T => T ∈ filledTerms K ∧ ¬ KnownTo R.D.1 T) =
          (univ.filter fun i => ¬ KnownTo R.D.1 (K.filled i)).map K.filled := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, filledTerms]
        constructor
        · rintro ⟨⟨i, rfl⟩, hl⟩
          exact ⟨i, hl, rfl⟩
        · rintro ⟨i, hl, rfl⟩
          exact ⟨⟨i, rfl⟩, hl⟩
      rw [hs, Finset.sum_map]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨e1, e2⟩ := filledOut i (Finset.mem_filter.1 hi).2
      rw [e1, e2]
    rw [reindex, ← Finset.sum_filter]
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun m => hi ⟨i, m, K.filled_held i⟩
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hn
      simp only [hdu, knownU i hi hn, sub_self]
  have unfilledPart : ∑ T, (if T ∉ filledTerms K ∧ ¬ KnownTo R.D.1 T then zL T g - zR T g else 0) =
      D := by
    rw [hD, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : T ∉ filledTerms K ∧ ¬ KnownTo R.D.1 T
    · rw [ite_eq_left h, ite_eq_left h, unfilledOut T h.1 h.2]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
  have split : ∑ T ∈ univ.filter (fun T => ¬ KnownTo R.D.1 T), (zL T g - zR T g) =
      ∑ T, (if T ∈ filledTerms K ∧ ¬ KnownTo R.D.1 T then zL T g - zR T g else 0) +
        ∑ T, (if T ∉ filledTerms K ∧ ¬ KnownTo R.D.1 T then zL T g - zR T g else 0) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hl : KnownTo R.D.1 T <;> by_cases hf : T ∈ filledTerms K <;> simp [hl, hf]
  rw [split, filledPart, unfilledPart]
  have hsum : ∑ i ∈ univ.filter (· ∉ R.D.1), du i =
      ∑ i ∈ univ.filter (· ∉ R.D.1), (vL i g - vR i g) + D := sumU
  rw [hsum]
  linear_combination D * two

/-- **The error of a reshare.** With draws that differ by a shift `δ` that is zero at the known
keys, the values of the honest `Conv` shares of the new sharings differ in the two runs by the
difference of the sums of the products of the honest operators. -/
theorem reshare_honestValue_sub [CharP E 2] (ctxL ctxR : C.Party → Context C)
    (selfL : ∀ i, (ctxL i).self = i) (selfR : ∀ i, (ctxR i).self = i)
    (vL vR : C.Party → ℕ → E) (rL rR : C.Party → PrssOutput C E) (δ : KeyName C → ℕ → E) (g : ℕ)
    (hδ : ∀ n, ¬ Hidden R.D n → δ n g = 0)
    (hT : ∀ i, i ∉ R.D.1 → ∀ T, (rL i).1 T g = (rR i).1 T g +
      if i ∈ C.holders T then δ (.term T) g else 0)
    (hP : ∀ i, i ∉ R.D.1 → ∀ j (h : i ≠ j), (rL i).2 j g = (rR i).2 j g +
      δ (.pair (C.pairOf i j h)) g)
    (W W' : C.Party → Shares C E)
    (known : ∀ i T, i ∉ R.D.1 → KnownTo R.D.1 T → i ∈ C.holders T → W i T g = W' i T g)
    (zL zR : Shares C E)
    (lacked : ∀ i T, i ∉ R.D.1 → ¬ KnownTo R.D.1 T → i ∈ C.holders T →
      W i T g = zL T g ∧ W' i T g = zR T g)
    (filledOut : ∀ i, ¬ KnownTo R.D.1 (K.filled i) →
      zL (K.filled i) g = reshareU K (ctxL i) (vL i) (rL i) g ∧
        zR (K.filled i) g = reshareU K (ctxR i) (vR i) (rR i) g)
    (unfilledOut : ∀ T, T ∉ filledTerms K → ¬ KnownTo R.D.1 T → zL T g = zR T g + δ (.term T) g)
    (knownU : ∀ i, i ∉ R.D.1 → KnownTo R.D.1 (K.filled i) →
      reshareU K (ctxL i) (vL i) (rL i) g = reshareU K (ctxR i) (vR i) (rR i) g) :
    interpolate K R.D.1 (fun i => conv K (ctxL i) (W i) g) 0 -
        interpolate K R.D.1 (fun i => conv K (ctxR i) (W' i) g) 0 =
      ∑ i ∈ univ.filter (· ∉ R.D.1), (vL i g - vR i g) := by
  rw [interpolate_conv_sub K R W W' ctxL ctxR selfL selfR g known (fun T => zL T g)
    (fun T => zR T g) lacked]
  exact sum_lacked_reshare_sub K R ctxL ctxR selfL selfR vL vR rL rR δ g hδ hT hP zL zR filledOut
    unfilledOut knownU

/-- `Conv` commutes with the fold of the high half of a vector. -/
private theorem conv_addHigh (ctx : Context C) (x : Shares C E) (h len : ℕ) :
    conv K ctx (fun T k => x T k + if k + h < len then x T (k + h) else 0) =
      fun k => conv K ctx x k + if k + h < len then conv K ctx x (k + h) else 0 :=
  funext fun k => by by_cases hk : k + h < len <;> simp [conv, hk, mul_add, Finset.sum_add_distrib]

/-- The two products of a halving reshare at the honest operators, on `Conv` shares of sharings with
equal known terms, differ in the two runs by the difference of `halvingProd` of the secrets. -/
theorem honest_halvingProducts_sub [CharP E 2] (N j : ℕ) (ctxL ctxR : C.Party → Context C)
    (selfL : ∀ i, (ctxL i).self = i) (selfR : ∀ i, (ctxR i).self = i) (U V U' V' : Shares C E)
    (cL cR : C.Party → E) (known : ∀ T, KnownTo R.D.1 T → U T = U' T ∧ V T = V' T) (m : ℕ)
    (hm : m < 2) :
    ∑ i ∈ univ.filter (· ∉ R.D.1), productValues K (ctxL i)
        (halvingProducts N j (conv K (ctxL i) U, conv K (ctxL i) V, cL i)) m -
      ∑ i ∈ univ.filter (· ∉ R.D.1), productValues K (ctxR i)
        (halvingProducts N j (conv K (ctxR i) U', conv K (ctxR i) V', cR i)) m =
      halvingProd N j (fun k => ∑ T, U T k) (fun k => ∑ T, V T k) m -
        halvingProd N j (fun k => ∑ T, U' T k) (fun k => ∑ T, V' T k) m := by
  interval_cases m
  · simp only [productValues, halvingProducts, List.getElem?_cons_zero, halvingProd, ↓reduceIte]
    exact honest_mulSh_sub K R ctxL ctxR selfL selfR U V U' V' _ known
  · simp only [productValues, halvingProducts, List.getElem?_cons_succ, List.getElem?_cons_zero,
      halvingProd, one_ne_zero, ↓reduceIte]
    have e := honest_mulSh_sub K R ctxL ctxR selfL selfR
      (fun T k => U T k + if k + halvedLength (halvedLength^[j] (sliceWidth N)) <
        halvedLength^[j] (sliceWidth N) then U T (k + halvedLength (halvedLength^[j] (sliceWidth N)))
        else 0)
      (fun T k => V T k + if k + halvedLength (halvedLength^[j] (sliceWidth N)) <
        halvedLength^[j] (sliceWidth N) then V T (k + halvedLength (halvedLength^[j] (sliceWidth N)))
        else 0)
      (fun T k => U' T k + if k + halvedLength (halvedLength^[j] (sliceWidth N)) <
        halvedLength^[j] (sliceWidth N) then U' T (k + halvedLength (halvedLength^[j] (sliceWidth N)))
        else 0)
      (fun T k => V' T k + if k + halvedLength (halvedLength^[j] (sliceWidth N)) <
        halvedLength^[j] (sliceWidth N) then V' T (k + halvedLength (halvedLength^[j] (sliceWidth N)))
        else 0)
      (halvedLength (halvedLength^[j] (sliceWidth N))) fun T hT => by
        obtain ⟨e1, e2⟩ := known T hT
        exact ⟨by simp only [e1], by simp only [e2]⟩
    simp only [conv_addHigh, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e

/-- The two products of a slice reshare at the honest operators, on vectors with one value at the
honest holders and equal known terms, differ in the two runs by the difference of `sliceProd` of the
secrets. -/
theorem honest_sliceProducts_sub (N j : ℕ) (τ : List E) (ctxL ctxR : C.Party → Context C)
    (selfL : ∀ i, (ctxL i).self = i) (selfR : ∀ i, (ctxR i).self = i)
    (xv yv xv' yv' : C.Party → Shares C E) (X Y X' Y' : Shares C E) (cL cR : C.Party → E)
    (hx : ∀ i T, i ∉ R.D.1 → i ∈ C.holders T → xv i T = X T ∧ yv i T = Y T)
    (hx' : ∀ i T, i ∉ R.D.1 → i ∈ C.holders T → xv' i T = X' T ∧ yv' i T = Y' T)
    (known : ∀ T, KnownTo R.D.1 T → X T = X' T ∧ Y T = Y' T) (m : ℕ) (hm : m < 2) :
    ∑ i ∈ univ.filter (· ∉ R.D.1), productValues K (ctxL i)
        (sliceProducts N τ j (xv i, yv i, cL i)) m -
      ∑ i ∈ univ.filter (· ∉ R.D.1), productValues K (ctxR i)
        (sliceProducts N τ j (xv' i, yv' i, cR i)) m =
      sliceProd N j τ (fun k => ∑ T, X T k) (fun k => ∑ T, Y T k) m -
        sliceProd N j τ (fun k => ∑ T, X' T k) (fun k => ∑ T, Y' T k) m := by
  interval_cases m
  · simp only [productValues, sliceProducts, List.getElem?_cons_zero, sliceProd, ↓reduceIte]
    rw [honest_mulRep_sub K R ctxL ctxR selfL selfR
      (fun i T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) * xv i T k) yv
      (fun i T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) * xv' i T k) yv'
      (fun T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) * X T k) Y
      (fun T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) * X' T k) Y' _
      (fun i T hi hT => ⟨by simp only [(hx i T hi hT).1], (hx i T hi hT).2⟩)
      (fun i T hi hT => ⟨by simp only [(hx' i T hi hT).1], (hx' i T hi hT).2⟩)
      (fun T hT => ⟨by simp only [(known T hT).1], (known T hT).2⟩)]
    simp only [← Finset.mul_sum]
  · simp only [productValues, sliceProducts, List.getElem?_cons_succ, List.getElem?_cons_zero,
      sliceProd, one_ne_zero, ↓reduceIte]
    rw [honest_mulRep_sub K R ctxL ctxR selfL selfR
      (fun i T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) *
        (xv i T k + xv i T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j))))
      (fun i T k => yv i T k + yv i T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j)))
      (fun i T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) *
        (xv' i T k + xv' i T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j))))
      (fun i T k => yv' i T k + yv' i T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j)))
      (fun T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) *
        (X T k + X T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j))))
      (fun T k => Y T k + Y T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j)))
      (fun T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) *
        (X' T k + X' T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j))))
      (fun T k => Y' T k + Y' T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j))) _
      (fun i T hi hT => ⟨by simp only [(hx i T hi hT).1], by simp only [(hx i T hi hT).2]⟩)
      (fun i T hi hT => ⟨by simp only [(hx' i T hi hT).1], by simp only [(hx' i T hi hT).2]⟩)
      (fun T hT => ⟨by simp only [(known T hT).1], by simp only [(known T hT).2]⟩)]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]

end ThresholdLeanXmss.Mpc

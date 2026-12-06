module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepHalving

/-!
# The claim error of the check in the two runs

When each honest operator is live and the cut before the check has no split, the claim error of each
stage of the head is one value in the two runs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P) {σ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- If shares match on known terms and honest holders agree on each remaining term, the converted
honest values differ by the sum of the differences on those remaining terms. -/
theorem interpolate_conv_sub (W W' : C.Party → Shares C E) (ctxL ctxR : C.Party → Context C)
    (selfL : ∀ i, (ctxL i).self = i) (selfR : ∀ i, (ctxR i).self = i) (g : ℕ)
    (known : ∀ i T, i ∉ R.D.1 → KnownTo R.D.1 T → i ∈ C.holders T → W i T g = W' i T g)
    (w w' : C.Term → E)
    (lacked : ∀ i T, i ∉ R.D.1 → ¬ KnownTo R.D.1 T → i ∈ C.holders T →
      W i T g = w T ∧ W' i T g = w' T) :
    interpolate K R.D.1 (fun i => conv K (ctxL i) (W i) g) 0 -
        interpolate K R.D.1 (fun i => conv K (ctxR i) (W' i) g) 0 =
      ∑ T ∈ Finset.univ.filter fun T : C.Term => ¬ KnownTo R.D.1 T, (w T - w' T) := by
  let X : Shares C E := fun T _ => if KnownTo R.D.1 T then 0 else w T - w' T
  have hX := sound_interpolate_conv K R.D (fun i T _ => W i T g - W' i T g) X
    (fun i hi T hT => funext fun _ => by
      by_cases hk : KnownTo R.D.1 T
      · simp only [X, hk, ite_true, known i T hi hk hT, sub_self]
      · simp only [X, hk, ite_false, (lacked i T hi hk hT).1, (lacked i T hi hk hT).2]) g
  have lin : ∀ i, conv K (ctxL i) (W i) g - conv K (ctxR i) (W' i) g =
      conv K (localContext i) (fun T _ => W i T g - W' i T g) g := fun i => by
    simp only [conv, selfL, selfR, localContext, mul_sub, Finset.sum_sub_distrib]
    congr 1
  have sub : interpolate K R.D.1 (fun i => conv K (ctxL i) (W i) g) 0 -
      interpolate K R.D.1 (fun i => conv K (ctxR i) (W' i) g) 0 =
      interpolate K R.D.1 (fun i => conv K (ctxL i) (W i) g - conv K (ctxR i) (W' i) g) 0 := by
    unfold interpolate
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sub, funext lin, hX]
  unfold shareValue
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun T _ => by by_cases hk : KnownTo R.D.1 T <;> simp [X, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The claim error after the coin of halving step `j` is a fixed polynomial in the coin `r` of the
claim error before it and of the errors of the two reshared values. -/
private theorem halvingErr_next (N j : ℕ) {ρ : Type} (y : C.Party → Option ρ) (ctx : ρ → Context C)
    (acc : ρ → (ℕ → E) × (ℕ → E) × E) (p : ρ → Shares C E) (r : E) :
    honestValue K R (fun i => (y i).map fun e => (halvingNext K N (ctx e) j (acc e) (p e) r).2.2) -
        ∑ k ∈ Finset.range (halvedLength^[j + 1] (sliceWidth N)),
          honestValue K R (fun i => (y i).map fun e =>
            (halvingNext K N (ctx e) j (acc e) (p e) r).1 k) *
          honestValue K R (fun i => (y i).map fun e =>
            (halvingNext K N (ctx e) j (acc e) (p e) r).2.1 k) =
      (honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (p e) 0) -
          halvingProd N j (fun k => honestValue K R fun i => (y i).map fun e => (acc e).1 k)
            (fun k => honestValue K R fun i => (y i).map fun e => (acc e).2.1 k) 0) +
        ((honestValue K R (fun i => (y i).map fun e => (acc e).2.2) -
            ∑ k ∈ Finset.range (halvedLength^[j] (sliceWidth N)),
              honestValue K R (fun i => (y i).map fun e => (acc e).1 k) *
                honestValue K R (fun i => (y i).map fun e => (acc e).2.1 k)) +
          (honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (p e) 1) -
            halvingProd N j (fun k => honestValue K R fun i => (y i).map fun e => (acc e).1 k)
              (fun k => honestValue K R fun i => (y i).map fun e => (acc e).2.1 k) 1)) * r +
        (honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (p e) 1) -
          halvingProd N j (fun k => honestValue K R fun i => (y i).map fun e => (acc e).1 k)
            (fun k => honestValue K R fun i => (y i).map fun e => (acc e).2.1 k) 1) * r ^ 2 := by
  let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
  set len := halvedLength^[j] (sliceWidth N)
  set a := fun k => honestValue K R fun i => (y i).map fun e => (acc e).1 k
  set b := fun k => honestValue K R fun i => (y i).map fun e => (acc e).2.1 k
  set hi := fun (v : ℕ → E) k => if k + halvedLength len < len then v (k + halvedLength len) else 0
  have hfold : ∀ (v : ρ → ℕ → E) k, honestValue K R (fun i => (y i).map fun e =>
      halvFold len r (v e) k) = halvFold len r (fun k => honestValue K R fun i => (y i).map
        fun e => v e k) k := fun v k => by
    unfold honestValue
    rw [← interpolate_halvFold]
    congr 1
    funext i
    cases h : y i <;> simp [h, halvFold]
  have hclaim : honestValue K R (fun i => (y i).map fun e =>
      (halvingNext K N (ctx e) j (acc e) (p e) r).2.2) =
      honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (p e) 0) +
        (honestValue K R (fun i => (y i).map fun e => (acc e).2.2) +
          honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (p e) 1)) * r +
        honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (p e) 1) * r ^ 2 := by
    unfold honestValue
    rw [← interpolate_halvingClaim]
    congr 1
    funext i
    cases h : y i <;> simp [h, halvingNext]
  have hA : ∀ k, honestValue K R (fun i => (y i).map fun e =>
      (halvingNext K N (ctx e) j (acc e) (p e) r).1 k) = halvFold len r a k := fun k =>
    hfold (fun e => (acc e).1) k
  have hB : ∀ k, honestValue K R (fun i => (y i).map fun e =>
      (halvingNext K N (ctx e) j (acc e) (p e) r).2.1 k) = halvFold len r b k := fun k =>
    hfold (fun e => (acc e).2.1) k
  have hid : (∑ k ∈ Finset.range (halvedLength len), halvFold len r a k * halvFold len r b k) =
      halvingProd N j a b 0 + ((∑ k ∈ Finset.range len, a k * b k) + halvingProd N j a b 1) * r +
        halvingProd N j a b 1 * r ^ 2 := by
    simpa only [halvFold, halvingProd, hi, len, sum_range_padded a b len, ite_true,
      one_ne_zero, ite_false] using sum_range_halving_fold a b (hi a) (hi b) (halvedLength len) r
  rw [hclaim, Function.iterate_succ_apply']
  simp only [hA, hB]
  rw [hid]
  ring

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The fold of the vectors of a slice step commutes with `Conv` and with the interpolation. -/
private theorem honestValue_conv_sliceFold {ρ : Type} (y : C.Party → Option ρ) (ctx : ρ → Context C)
    (v : ρ → Shares C E) (h : ℕ) (r : E) (k : ℕ) :
    honestValue K R (fun i => (y i).map fun e =>
        conv K (ctx e) (fun T k => v e T k + r * (v e T k + v e T (k + h))) k) =
      honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (v e) k) +
        r * (honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (v e) k) +
          honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (v e) (k + h))) := by
  have hconv : ∀ e, conv K (ctx e) (fun T k => v e T k + r * (v e T k + v e T (k + h))) k =
      conv K (ctx e) (v e) k + r * (conv K (ctx e) (v e) k + conv K (ctx e) (v e) (k + h)) :=
    fun e => by
      simp only [conv, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hmap : (fun i => ((y i).map fun e =>
      conv K (ctx e) (fun T k => v e T k + r * (v e T k + v e T (k + h))) k).getD 0) =
      fun i => ((y i).map fun e => conv K (ctx e) (v e) k).getD 0 +
        r * (((y i).map fun e => conv K (ctx e) (v e) k).getD 0 +
          ((y i).map fun e => conv K (ctx e) (v e) (k + h)).getD 0) :=
    funext fun i => by cases y i <;> simp [hconv]
  unfold honestValue
  rw [hmap]
  simp only [interpolate, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The claim error after the coin of slice step `j` is a fixed expression in the coin `r` of the
claim error before it and of the errors of the two reshared values. -/
private theorem sliceErr_next (N j : ℕ) (hj : j < sliceBits) {ρ : Type} (y : C.Party → Option ρ)
    (ctx : ρ → Context C) (τ : List E) (acc : ρ → Shares C E × Shares C E × E) (t : ρ → Shares C E)
    (r : E) (hc : τ.getD (sliceBits - 1 - j) 0 ≠ 0) :
    let X := fun k => honestValue K R fun i => (y i).map fun e => conv K (ctx e) (acc e).1 k
    let Y := fun k => honestValue K R fun i => (y i).map fun e => conv K (ctx e) (acc e).2.1 k
    let h := sliceWidth N * 2 ^ (sliceBits - 1 - j)
    let cp := fun k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N)
    honestValue K R (fun i => (y i).map fun e => (sliceNext K N (ctx e) τ j (acc e) (t e) r).2.2) -
        sliceTarget N (j + 1) τ
          (fun k => honestValue K R fun i => (y i).map fun e =>
            conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).1 k)
          (fun k => honestValue K R fun i => (y i).map fun e =>
            conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).2.1 k) =
      (1 + r) * (honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (t e) 0) -
          ∑ k ∈ Finset.range h, cp k * X k * Y k) +
        r * (((honestValue K R (fun i => (y i).map fun e => (acc e).2.2) - sliceTarget N j τ X Y) +
          (honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (t e) 0) -
            ∑ k ∈ Finset.range h, cp k * X k * Y k)) / τ.getD (sliceBits - 1 - j) 0) +
        r * (1 + r) * (honestValue K R (fun i => (y i).map fun e => conv K (ctx e) (t e) 1) -
          ∑ k ∈ Finset.range h, cp k * (X k + X (k + h)) * (Y k + Y (k + h))) := by
  intro X Y h cp
  let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
  have hclaim : honestValue K R (fun i => (y i).map fun e =>
      (sliceNext K N (ctx e) τ j (acc e) (t e) r).2.2) =
      sliceClaim τ j r (honestValue K R fun i => (y i).map fun e => (acc e).2.2)
        (honestValue K R fun i => (y i).map fun e => conv K (ctx e) (t e) 0)
        (honestValue K R fun i => (y i).map fun e => conv K (ctx e) (t e) 1) := by
    unfold honestValue
    rw [← interpolate_sliceClaim]
    congr 1
    funext i
    cases hy : y i <;> simp [hy, sliceNext, sliceClaim]
  have hX : ∀ k, (honestValue K R fun i => (y i).map fun e =>
      conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).1 k) =
      X k + r * (X k + X (k + h)) := fun k =>
    honestValue_conv_sliceFold K R y ctx (fun e => (acc e).1) h r k
  have hY : ∀ k, (honestValue K R fun i => (y i).map fun e =>
      conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).2.1 k) =
      Y k + r * (Y k + Y (k + h)) := fun k =>
    honestValue_conv_sliceFold K R y ctx (fun e => (acc e).2.1) h r k
  have hw : sliceBits - j = (sliceBits - 1 - j) + 1 := by omega
  have hD : sliceTarget N j τ X Y = ∑ k ∈ Finset.range h, cp k * X k * Y k +
      τ.getD (sliceBits - 1 - j) 0 * ∑ k ∈ Finset.range h, cp k * X (k + h) * Y (k + h) := by
    unfold sliceTarget
    rw [hw]
    rcases Nat.eq_zero_or_pos (sliceWidth N) with h0 | hpos
    · simp [h, h0]
    · exact slice_sum_split τ (sliceWidth N) _ hpos X Y
  have fold := sum_range_slice_fold cp X Y h r _ _ hc hD
  have target : sliceTarget N (j + 1) τ
      (fun k => honestValue K R fun i => (y i).map fun e =>
        conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).1 k)
      (fun k => honestValue K R fun i => (y i).map fun e =>
        conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).2.1 k) =
      ∑ k ∈ Finset.range h, cp k * (X k + r * (X k + X (k + h))) * (Y k + r * (Y k + Y (k + h))) := by
    unfold sliceTarget
    rw [show sliceBits - (j + 1) = sliceBits - 1 - j by omega]
    exact Finset.sum_congr rfl fun k _ => by simp only [hX, hY, cp]
  rw [hclaim, target, ← fold]
  unfold sliceClaim
  ring

/-- **Halving claim error.** Subtract the inner product of the honest vector values from the
honest claim. -/
private def halvingErrOf (N j : ℕ) {ρ : Type} (y : C.Party → Option ρ) (acc : ρ → (ℕ → E) × (ℕ → E) × E) :
    E :=
  honestValue K R (fun i => (y i).map fun e => (acc e).2.2) -
    ∑ k ∈ Finset.range (halvedLength^[j] (sliceWidth N)),
      honestValue K R (fun i => (y i).map fun e => (acc e).1 k) *
        honestValue K R (fun i => (y i).map fun e => (acc e).2.1 k)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The halving coin preserves equal claim errors when both reshared values also have equal errors
across runs. -/
private theorem halvingErrOf_next_eq (N j : ℕ) {ρ : Type} (ctx : ρ → Context C)
    (acc : ρ → (ℕ → E) × (ℕ → E) × E) (p : ρ → Shares C E) (cL₀ : Cut C P (World hs C) σ)
    (stL stR : C.Party → Option ρ) (all : ∀ i, i ∉ R.D.1 → (stL i).isSome) (hn : NoSplit cL₀.1.2)
    (r : E) (err : halvingErrOf K R N j stL acc = halvingErrOf K R N j stR acc)
    (resh : ReshareErrEq K R ctx p
      (halvingProd N j (fun k => honestValue K R fun i => (stL i).map fun e => (acc e).1 k)
        (fun k => honestValue K R fun i => (stL i).map fun e => (acc e).2.1 k))
      (halvingProd N j (fun k => honestValue K R fun i => (stR i).map fun e => (acc e).1 k)
        (fun k => honestValue K R fun i => (stR i).map fun e => (acc e).2.1 k)) cL₀ stL stR) :
    halvingErrOf K R N (j + 1) stL (fun e => halvingNext K N (ctx e) j (acc e) (p e) r) =
      halvingErrOf K R N (j + 1) stR (fun e => halvingNext K N (ctx e) j (acc e) (p e) r) := by
  have e0 := resh all hn 0 (by norm_num)
  have e1 := resh all hn 1 (by norm_num)
  have hL := halvingErr_next K R N j stL ctx acc p r
  have hR := halvingErr_next K R N j stR ctx acc p r
  unfold halvingErrOf at err ⊢
  linear_combination hL - hR + e0 + r * err + (r + r ^ 2) * e1

/-- **Slice claim error.** Subtract the slice target of the honest converted shares from the
claim. -/
private def sliceErrOf (N j : ℕ) (τ : List E) {ρ : Type} (y : C.Party → Option ρ) (ctx : ρ → Context C)
    (acc : ρ → Shares C E × Shares C E × E) : E :=
  honestValue K R (fun i => (y i).map fun e => (acc e).2.2) -
    sliceTarget N j τ
      (fun k => honestValue K R fun i => (y i).map fun e => conv K (ctx e) (acc e).1 k)
      (fun k => honestValue K R fun i => (y i).map fun e => conv K (ctx e) (acc e).2.1 k)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The slice coin preserves equal claim errors when both reshared values also have equal errors
across runs. -/
private theorem sliceErrOf_next_eq (N j : ℕ) (hj : j < sliceBits) (τ : List E)
    (hc : τ.getD (sliceBits - 1 - j) 0 ≠ 0) {ρ : Type} (ctx : ρ → Context C)
    (acc : ρ → Shares C E × Shares C E × E) (t : ρ → Shares C E) (cL₀ : Cut C P (World hs C) σ)
    (stL stR : C.Party → Option ρ) (all : ∀ i, i ∉ R.D.1 → (stL i).isSome) (hn : NoSplit cL₀.1.2)
    (r : E) (err : sliceErrOf K R N j τ stL ctx acc = sliceErrOf K R N j τ stR ctx acc)
    (resh : ReshareErrEq K R ctx t
      (sliceProd N j τ (fun k => honestValue K R fun i => (stL i).map fun e => conv K (ctx e) (acc e).1 k)
        (fun k => honestValue K R fun i => (stL i).map fun e => conv K (ctx e) (acc e).2.1 k))
      (sliceProd N j τ (fun k => honestValue K R fun i => (stR i).map fun e => conv K (ctx e) (acc e).1 k)
        (fun k => honestValue K R fun i => (stR i).map fun e => conv K (ctx e) (acc e).2.1 k))
      cL₀ stL stR) :
    sliceErrOf K R N (j + 1) τ stL ctx (fun e => sliceNext K N (ctx e) τ j (acc e) (t e) r) =
      sliceErrOf K R N (j + 1) τ stR ctx (fun e => sliceNext K N (ctx e) τ j (acc e) (t e) r) := by
  have e0 := resh all hn 0 (by norm_num)
  have e1 := resh all hn 1 (by norm_num)
  have hL := sliceErr_next K R N j hj stL ctx τ acc t r hc
  have hR := sliceErr_next K R N j hj stR ctx τ acc t r hc
  simp only [sliceProd, ↓reduceIte, one_ne_zero] at e0 e1
  unfold sliceErrOf at err ⊢
  linear_combination hL - hR + (1 + r) * e0 + r / τ.getD (sliceBits - 1 - j) 0 * (err + e0) +
    r * (1 + r) * e1

/-- The interpolation reads only the honest operators. -/
theorem interpolate_congr_honest (D : Finset C.Party) (f f' : C.Party → E)
    (h : ∀ i, i ∉ D → f i = f' i) (x : E) : interpolate K D f x = interpolate K D f' x := by
  unfold interpolate
  refine Finset.sum_congr rfl fun l hl => ?_
  have hm := List.mem_of_mem_take (List.mem_toFinset.1 hl)
  rw [h l (by simpa using (List.mem_filter.1 hm).2)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `SliceErrEq` reads the entries only through the state, the first coin, and the vectors and the
claim, when each honest operator is live in the left run. -/
theorem sliceErrEq_congr (N j : ℕ) (cL₀ : Cut C P (World hs C) σ)
    (x y x' y' : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (hx : (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∀ {β : Type}
      (F : ExecState C P × List E × (Shares C E × Shares C E × E) → β) (i : C.Party),
      (x.1.2 i).map (fun e => F (e.1, e.2.1, e.2.2.1)) =
        (x'.1.2 i).map (fun e => F (e.1, e.2.1, e.2.2.1)))
    (hy : (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∀ {β : Type}
      (F : ExecState C P × List E × (Shares C E × Shares C E × E) → β) (i : C.Party),
      (y.1.2 i).map (fun e => F (e.1, e.2.1, e.2.2.1)) =
        (y'.1.2 i).map (fun e => F (e.1, e.2.1, e.2.2.1)))
    (h : SliceErrEq K R N j cL₀ x' y') : SliceErrEq K R N j cL₀ x y := by
  intro all hn
  have hx' := @hx all
  have hy' := @hy all
  have all' : ∀ i, i ∉ R.D.1 → (x'.1.2 i).isSome := fun i hi => by
    have e := hx' (fun _ => ()) i
    have hs := all i hi
    cases h1 : x.1.2 i with
    | none => rw [h1] at hs; cases hs
    | some a =>
      rw [h1] at e
      cases h2 : x'.1.2 i with
      | none => rw [h2] at e; cases e
      | some _ => rfl
  obtain ⟨p1, p2⟩ := h all' hn
  refine ⟨fun i i' a b ha hb T hT hi hi' => ?_, fun τ hτ => ?_⟩
  · have ea := hx' (fun p => (p.2.2.1, p.2.2.2.1)) i
    have eb := hx' (fun p => (p.2.2.1, p.2.2.2.1)) i'
    rw [ha] at ea
    rw [hb] at eb
    obtain ⟨a', ha', ea'⟩ := Option.map_eq_some_iff.1 ea.symm
    obtain ⟨b', hb', eb'⟩ := Option.map_eq_some_iff.1 eb.symm
    simp only [Prod.mk.injEq] at ea' eb'
    rw [← ea'.1, ← ea'.2, ← eb'.1, ← eb'.2]
    exact p1 i i' a' b' ha' hb' T hT hi hi'
  · have hτ' : ∀ i e, x'.1.2 i = some e → e.2.1 = τ := fun i e he => by
      have e1 := hx' (fun p => p.2.1) i
      rw [he] at e1
      obtain ⟨a, ha, ea⟩ := Option.map_eq_some_iff.1 e1
      simp only at ea
      rw [← ea]
      exact hτ i a ha
    have m1 : ∀ i, (x.1.2 i).map (fun e => e.2.2.1.2.2) = (x'.1.2 i).map (fun e => e.2.2.1.2.2) :=
      fun i => hx' (fun p => p.2.2.2.2) i
    have m2 : ∀ k i, (x.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.1 k) =
        (x'.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.1 k) :=
      fun k i => hx' (fun p => conv K p.1.ctx p.2.2.1 k) i
    have m3 : ∀ k i, (x.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.2.1 k) =
        (x'.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.2.1 k) :=
      fun k i => hx' (fun p => conv K p.1.ctx p.2.2.2.1 k) i
    have n1 : ∀ i, (y.1.2 i).map (fun e => e.2.2.1.2.2) = (y'.1.2 i).map (fun e => e.2.2.1.2.2) :=
      fun i => hy' (fun p => p.2.2.2.2) i
    have n2 : ∀ k i, (y.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.1 k) =
        (y'.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.1 k) :=
      fun k i => hy' (fun p => conv K p.1.ctx p.2.2.1 k) i
    have n3 : ∀ k i, (y.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.2.1 k) =
        (y'.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.2.1 k) :=
      fun k i => hy' (fun p => conv K p.1.ctx p.2.2.2.1 k) i
    simp only [m1, m2, m3, n1, n2, n3]
    exact p2 τ hτ'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- **The claim error after the coin of slice step `j`.** When each honest operator is live after the
coin and each live entry is the fold `sliceNext` of a live entry before it with one coin `r` in the
two runs, `SliceErrEq j` of the
entries before the reshare and `ReshareErrEq` of the reshared values give `SliceErrEq (j + 1)`. -/
theorem sliceErrEq_coin (N j : ℕ) (hj : j < sliceBits) (cL₀ : Cut C P (World hs C) σ)
    (xL xR : (σ × (C.Party → Option (SliceEntry C P E × Shares C E))) × World hs C)
    (yL yR : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (post : (∀ i, i ∉ R.D.1 → (yL.1.2 i).isSome) → ∃ r : E,
      (∀ i e, yL.1.2 i = some e → ∃ a, xL.1.2 i = some a ∧ e.1 = a.1.1 ∧ e.2.1 = a.1.2.1 ∧
        e.2.2.1 = sliceNext K N a.1.1.ctx a.1.2.1 j a.1.2.2.1 a.2 r) ∧
      ∀ i e, yR.1.2 i = some e → ∃ a, xR.1.2 i = some a ∧ e.1 = a.1.1 ∧ e.2.1 = a.1.2.1 ∧
        e.2.2.1 = sliceNext K N a.1.1.ctx a.1.2.1 j a.1.2.2.1 a.2 r)
    (live : ∀ i, (yL.1.2 i).isSome = (yR.1.2 i).isSome)
    (corruptL : ∀ i, i ∈ R.D.1 → xL.1.2 i = none) (corruptR : ∀ i, i ∈ R.D.1 → xR.1.2 i = none)
    (coins : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.1.2.1 = b.1.2.1)
    (nonzero : ∀ i a, xL.1.2 i = some a → a.1.2.1.getD (sliceBits - 1 - j) 0 ≠ 0)
    (err : SliceErrEq K R N j cL₀ (fstCut xL) (fstCut xR))
    (resh : ∀ τ : List E, (∀ i a, xL.1.2 i = some a → a.1.2.1 = τ) →
      ReshareErrEq K R (fun a => a.1.1.ctx) (·.2)
        (sliceProd N j τ
          (fun k => honestValue K R fun i => (xL.1.2 i).map fun a => conv K a.1.1.ctx a.1.2.2.1.1 k)
          (fun k => honestValue K R fun i => (xL.1.2 i).map fun a => conv K a.1.1.ctx a.1.2.2.1.2.1 k))
        (sliceProd N j τ
          (fun k => honestValue K R fun i => (xR.1.2 i).map fun a => conv K a.1.1.ctx a.1.2.2.1.1 k)
          (fun k => honestValue K R fun i => (xR.1.2 i).map fun a => conv K a.1.1.ctx a.1.2.2.1.2.1 k))
        cL₀ xL.1.2 xR.1.2) :
    SliceErrEq K R N (j + 1) cL₀ yL yR := by
  intro allY hn
  obtain ⟨r, postL, postR⟩ := post allY
  have allX : ∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome := fun i hi => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allY i hi)
    obtain ⟨a, ha, -⟩ := postL i e he
    simp [ha]
  have allYR : ∀ i, i ∉ R.D.1 → (yR.1.2 i).isSome := fun i hi => by rw [← live i]; exact allY i hi
  have allXR : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allYR i hi)
    obtain ⟨a, ha, -⟩ := postR i e he
    simp [ha]
  have allF : ∀ i, i ∉ R.D.1 → ((fstCut xL).1.2 i).isSome := fun i hi => by
    simp only [fstCut, Option.isSome_map]
    exact allX i hi
  have honestOf : ∀ i a, xL.1.2 i = some a → i ∉ R.D.1 := fun i a ha m => by
    rw [corruptL i m] at ha
    cases ha
  obtain ⟨p1, p2⟩ := err allF hn
  refine ⟨fun i i' e e' he he' T hT hi hi' => ?_, fun τ hτ => ?_⟩
  · obtain ⟨a, ha, -, -, ea⟩ := postL i e he
    obtain ⟨b, hb, -, -, eb⟩ := postL i' e' he'
    have q := p1 i i' a.1 b.1 (by simp [fstCut, ha]) (by simp [fstCut, hb]) T hT hi hi'
    rw [ea, eb]
    simp [sliceNext, q.1, q.2]
  · have hτX : ∀ i a, xL.1.2 i = some a → a.1.2.1 = τ := fun i a ha => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allY i (honestOf i a ha))
      obtain ⟨a', ha', -, e2, -⟩ := postL i e he
      rw [ha] at ha'
      cases ha'
      rw [← e2]
      exact hτ i e he
    have hτXR : ∀ i b, xR.1.2 i = some b → b.1.2.1 = τ := fun i b hb => by
      have hi : i ∉ R.D.1 := fun m => by rw [corruptR i m] at hb; cases hb
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allX i hi)
      rw [← coins i a b ha hb]
      exact hτX i a ha
    have zero : ∀ f : C.Party → Option E, (¬ ∃ i, i ∉ R.D.1) → honestValue K R f = 0 :=
      fun f hne => by
        unfold honestValue
        rw [interpolate_congr_honest K R.D.1 _ (fun _ => 0) (fun i hi => absurd ⟨i, hi⟩ hne)]
        simp [interpolate]
    by_cases hne : ∃ i, i ∉ R.D.1
    swap
    · simp only [zero _ hne]
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 (allX i₀ hi₀)
    have hc : τ.getD (sliceBits - 1 - j) 0 ≠ 0 := hτX i₀ a₀ ha₀ ▸ nonzero i₀ a₀ ha₀
    have yxL : ∀ f : Shares C E × Shares C E × E → Context C → E,
        (honestValue K R fun i => (yL.1.2 i).map fun e => f e.2.2.1 e.1.ctx) =
          honestValue K R fun i => (xL.1.2 i).map fun a =>
            f (sliceNext K N a.1.1.ctx τ j a.1.2.2.1 a.2 r) a.1.1.ctx := fun f => by
      unfold honestValue
      exact interpolate_congr_honest K R.D.1 _ _ (fun i hi => by
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allY i hi)
        obtain ⟨a, ha, e1, -, e3⟩ := postL i e he
        simp only [he, ha, Option.map_some, Option.getD_some, e1, e3, hτX i a ha]) 0
    have yxR : ∀ f : Shares C E × Shares C E × E → Context C → E,
        (honestValue K R fun i => (yR.1.2 i).map fun e => f e.2.2.1 e.1.ctx) =
          honestValue K R fun i => (xR.1.2 i).map fun a =>
            f (sliceNext K N a.1.1.ctx τ j a.1.2.2.1 a.2 r) a.1.1.ctx := fun f => by
      unfold honestValue
      exact interpolate_congr_honest K R.D.1 _ _ (fun i hi => by
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allYR i hi)
        obtain ⟨a, ha, e1, -, e3⟩ := postR i e he
        simp only [he, ha, Option.map_some, Option.getD_some, e1, e3, hτXR i a ha]) 0
    have hτF : ∀ i e, (fstCut xL).1.2 i = some e → e.2.1 = τ := fun i e he => by
      simp only [fstCut, Option.map_eq_some_iff] at he
      obtain ⟨a, ha, rfl⟩ := he
      exact hτX i a ha
    have errX := p2 τ hτF
    simp only [fstCut, Option.map_map, Function.comp_def] at errX
    have rs := resh τ hτX
    have next := sliceErrOf_next_eq K R N j hj τ hc (ρ := SliceEntry C P E × Shares C E)
      (fun a => a.1.1.ctx) (fun a => a.1.2.2.1) (fun a => a.2) cL₀ xL.1.2 xR.1.2 allX hn r
      (by unfold sliceErrOf; exact errX) (by exact rs)
    unfold sliceErrOf at next
    rw [yxL fun acc _ => acc.2.2, yxR fun acc _ => acc.2.2,
      funext fun k => yxL fun acc ctx => conv K ctx acc.1 k,
      funext fun k => yxL fun acc ctx => conv K ctx acc.2.1 k,
      funext fun k => yxR fun acc ctx => conv K ctx acc.1 k,
      funext fun k => yxR fun acc ctx => conv K ctx acc.2.1 k]
    exact next

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- **The claim error after the coin of halving step `j`.** When each honest operator is live after
the coin and each live entry is `halvingNext` of a live entry before it with one coin `r` in the two
runs, `HalvingErrEq j` of the
entries before the reshare and `ReshareErrEq` of the reshared values give `HalvingErrEq (j + 1)`. -/
theorem halvingErrEq_coin (N j : ℕ) (cL₀ : Cut C P (World hs C) σ)
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E × Shares C E))) × World hs C)
    (yL yR : HeadCut C P E (World hs C) σ)
    (post : (∀ i, i ∉ R.D.1 → (yL.1.2 i).isSome) → ∃ r : E,
      (∀ i e, yL.1.2 i = some e → ∃ a, xL.1.2 i = some a ∧
        e.1 = a.1.1 ∧ e.2.1 = halvingNext K N a.1.1.ctx j a.1.2.1 a.2 r) ∧
      ∀ i e, yR.1.2 i = some e → ∃ a, xR.1.2 i = some a ∧
        e.1 = a.1.1 ∧ e.2.1 = halvingNext K N a.1.1.ctx j a.1.2.1 a.2 r)
    (live : ∀ i, (yL.1.2 i).isSome = (yR.1.2 i).isSome)
    (err : HalvingErrEq K R N j cL₀ (fstCut xL) (fstCut xR))
    (resh : ReshareErrEq K R (fun a => a.1.1.ctx) (·.2)
      (halvingProd N j (fun k => honestValue K R fun i => (xL.1.2 i).map fun a => a.1.2.1.1 k)
        (fun k => honestValue K R fun i => (xL.1.2 i).map fun a => a.1.2.1.2.1 k))
      (halvingProd N j (fun k => honestValue K R fun i => (xR.1.2 i).map fun a => a.1.2.1.1 k)
        (fun k => honestValue K R fun i => (xR.1.2 i).map fun a => a.1.2.1.2.1 k)) cL₀ xL.1.2 xR.1.2) :
    HalvingErrEq K R N (j + 1) cL₀ yL yR := by
  intro allY hn
  obtain ⟨r, postL, postR⟩ := post allY
  have allX : ∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome := fun i hi => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allY i hi)
    obtain ⟨a, ha, -⟩ := postL i e he
    simp [ha]
  have allYR : ∀ i, i ∉ R.D.1 → (yR.1.2 i).isSome := fun i hi => by rw [← live i]; exact allY i hi
  have allF : ∀ i, i ∉ R.D.1 → ((fstCut xL).1.2 i).isSome := fun i hi => by
    simp only [fstCut, Option.isSome_map]
    exact allX i hi
  obtain ⟨⟨U, V, U', V', agree, convs⟩, p2⟩ := err allF hn
  refine ⟨⟨fun i => halvingFold N j r (U i), fun i => halvingFold N j r (V i),
    fun i => halvingFold N j r (U' i), fun i => halvingFold N j r (V' i),
    fun i i' T hi hi' hT hT' => ?_, fun i e e' he he' => ?_⟩, ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := agree i i' T hi hi' hT hT'
    exact ⟨halvingFold_congr N j r _ _ T a1, halvingFold_congr N j r _ _ T a2,
      halvingFold_congr N j r _ _ T a3, halvingFold_congr N j r _ _ T a4⟩
  · obtain ⟨a, ha, e1, e2⟩ := postL i e he
    obtain ⟨b, hb, f1, f2⟩ := postR i e' he'
    obtain ⟨c1, c2, c3, c4, c5⟩ := convs i a.1 b.1 (by simp [fstCut, ha]) (by simp [fstCut, hb])
    obtain ⟨n1, n2⟩ := halvingNext_conv K N j a.1.1.ctx a.1.2.1 a.2 r (U i) (V i) c1 c2
    obtain ⟨m1, m2⟩ := halvingNext_conv K N j b.1.1.ctx b.1.2.1 b.2 r (U' i) (V' i) c3 c4
    rw [e1, e2, f1, f2]
    exact ⟨n1, n2, m1, m2, fun T hT => ⟨halvingFold_congr N j r _ _ T (c5 T hT).1,
      halvingFold_congr N j r _ _ T (c5 T hT).2⟩⟩
  · have yxL : ∀ f : ((ℕ → E) × (ℕ → E) × E) → E,
        (honestValue K R fun i => (yL.1.2 i).map fun e => f e.2.1) =
          honestValue K R fun i => (xL.1.2 i).map fun a =>
            f (halvingNext K N a.1.1.ctx j a.1.2.1 a.2 r) := fun f => by
      unfold honestValue
      exact interpolate_congr_honest K R.D.1 _ _ (fun i hi => by
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allY i hi)
        obtain ⟨a, ha, -, e2⟩ := postL i e he
        simp only [he, ha, Option.map_some, Option.getD_some, e2]) 0
    have yxR : ∀ f : ((ℕ → E) × (ℕ → E) × E) → E,
        (honestValue K R fun i => (yR.1.2 i).map fun e => f e.2.1) =
          honestValue K R fun i => (xR.1.2 i).map fun a =>
            f (halvingNext K N a.1.1.ctx j a.1.2.1 a.2 r) := fun f => by
      unfold honestValue
      exact interpolate_congr_honest K R.D.1 _ _ (fun i hi => by
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allYR i hi)
        obtain ⟨a, ha, -, e2⟩ := postR i e he
        simp only [he, ha, Option.map_some, Option.getD_some, e2]) 0
    simp only [fstCut, Option.map_map, Function.comp_def] at p2
    have next := halvingErrOf_next_eq K R N j (ρ := HeadEntry C P E × Shares C E)
      (fun a => a.1.1.ctx) (fun a => a.1.2.1) (fun a => a.2) cL₀ xL.1.2 xR.1.2 allX hn r
      (by unfold halvingErrOf; exact p2) (by exact resh)
    unfold halvingErrOf at next
    have u1 : ∀ k, (honestValue K R fun i => (yL.1.2 i).map fun e => e.2.1.1 k) =
        honestValue K R fun i => (xL.1.2 i).map fun a =>
          (halvingNext K N a.1.1.ctx j a.1.2.1 a.2 r).1 k := fun k => yxL fun acc => acc.1 k
    have u2 : ∀ k, (honestValue K R fun i => (yL.1.2 i).map fun e => e.2.1.2.1 k) =
        honestValue K R fun i => (xL.1.2 i).map fun a =>
          (halvingNext K N a.1.1.ctx j a.1.2.1 a.2 r).2.1 k := fun k => yxL fun acc => acc.2.1 k
    have w1 : ∀ k, (honestValue K R fun i => (yR.1.2 i).map fun e => e.2.1.1 k) =
        honestValue K R fun i => (xR.1.2 i).map fun a =>
          (halvingNext K N a.1.1.ctx j a.1.2.1 a.2 r).1 k := fun k => yxR fun acc => acc.1 k
    have w2 : ∀ k, (honestValue K R fun i => (yR.1.2 i).map fun e => e.2.1.2.1 k) =
        honestValue K R fun i => (xR.1.2 i).map fun a =>
          (halvingNext K N a.1.1.ctx j a.1.2.1 a.2 r).2.1 k := fun k => yxR fun acc => acc.2.1 k
    rw [yxL fun acc => acc.2.2, yxR fun acc => acc.2.2]
    simp only [u1, u2, w1, w2]
    exact next

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `HalvingErrEq` reads the entries only through the state and the vectors and the claim, when each
honest operator is live in the left run. -/
theorem halvingErrEq_congr (N j : ℕ) (cL₀ : Cut C P (World hs C) σ)
    (x y x' y' : HeadCut C P E (World hs C) σ)
    (hx : (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∀ {β : Type}
      (F : ExecState C P × ((ℕ → E) × (ℕ → E) × E) → β) (i : C.Party),
      (x.1.2 i).map (fun e => F (e.1, e.2.1)) = (x'.1.2 i).map (fun e => F (e.1, e.2.1)))
    (hy : (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∀ {β : Type}
      (F : ExecState C P × ((ℕ → E) × (ℕ → E) × E) → β) (i : C.Party),
      (y.1.2 i).map (fun e => F (e.1, e.2.1)) = (y'.1.2 i).map (fun e => F (e.1, e.2.1)))
    (h : HalvingErrEq K R N j cL₀ x' y') : HalvingErrEq K R N j cL₀ x y := by
  intro all hn
  have hx' := @hx all
  have hy' := @hy all
  have all' : ∀ i, i ∉ R.D.1 → (x'.1.2 i).isSome := fun i hi => by
    have e := hx' (fun _ => ()) i
    have hs := all i hi
    cases h1 : x.1.2 i with
    | none => rw [h1] at hs; cases hs
    | some a =>
      rw [h1] at e
      cases h2 : x'.1.2 i with
      | none => rw [h2] at e; cases e
      | some _ => rfl
  obtain ⟨⟨U, V, U', V', agree, convs⟩, p2⟩ := h all' hn
  refine ⟨⟨U, V, U', V', agree, fun i a b ha hb => ?_⟩, ?_⟩
  · have ea := hx' (fun p => p) i
    have eb := hy' (fun p => p) i
    rw [ha] at ea
    rw [hb] at eb
    obtain ⟨a', ha', ea'⟩ := Option.map_eq_some_iff.1 ea.symm
    obtain ⟨b', hb', eb'⟩ := Option.map_eq_some_iff.1 eb.symm
    simp only [Prod.mk.injEq] at ea' eb'
    rw [← ea'.1, ← ea'.2, ← eb'.1, ← eb'.2]
    exact convs i a' b' ha' hb'
  · have m1 : ∀ i, (x.1.2 i).map (fun e => e.2.1.2.2) = (x'.1.2 i).map (fun e => e.2.1.2.2) :=
      fun i => hx' (fun p => p.2.2.2) i
    have m2 : ∀ k i, (x.1.2 i).map (fun e => e.2.1.1 k) = (x'.1.2 i).map (fun e => e.2.1.1 k) :=
      fun k i => hx' (fun p => p.2.1 k) i
    have m3 : ∀ k i, (x.1.2 i).map (fun e => e.2.1.2.1 k) = (x'.1.2 i).map (fun e => e.2.1.2.1 k) :=
      fun k i => hx' (fun p => p.2.2.1 k) i
    have n1 : ∀ i, (y.1.2 i).map (fun e => e.2.1.2.2) = (y'.1.2 i).map (fun e => e.2.1.2.2) :=
      fun i => hy' (fun p => p.2.2.2) i
    have n2 : ∀ k i, (y.1.2 i).map (fun e => e.2.1.1 k) = (y'.1.2 i).map (fun e => e.2.1.1 k) :=
      fun k i => hy' (fun p => p.2.1 k) i
    have n3 : ∀ k i, (y.1.2 i).map (fun e => e.2.1.2.1 k) = (y'.1.2 i).map (fun e => e.2.1.2.1 k) :=
      fun k i => hy' (fun p => p.2.2.1 k) i
    simp only [m1, m2, m3, n1, n2, n3]
    exact p2

end ThresholdLeanXmss.Mpc

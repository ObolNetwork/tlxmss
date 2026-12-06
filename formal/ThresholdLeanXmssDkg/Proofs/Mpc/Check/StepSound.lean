module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckInv

/-!
# Root bounds at a cut

When all honest operators are live, a wrong slice or halving claim can become correct only at a
root of the quadratic discrepancy, as in Goyal and Song.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P)

/-- The honest value of a map of the entries, when each honest operator has an entry. -/
private theorem honestValue_of_all {ρ : Type} (y : C.Party → Option ρ)
    (all : ∀ i, i ∉ R.D.1 → (y i).isSome) (f : ρ → E) (G : C.Party → E)
    (hfG : ∀ i e, y i = some e → f e = G i) :
    honestValue K R (fun i => (y i).map f) = interpolate K R.D.1 G 0 :=
  interpolate_honest_congr K R.D.1 _ _ 0 fun i hi => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (all i hi)
    dsimp only
    rw [he, Option.map_some, Option.getD_some, hfG i e he]

/-- `Conv` at a context reads only the operator of the context. -/
private theorem conv_self (ctx : Context C) {i : C.Party} (h : ctx.self = i) :
    conv K ctx = conv K (localContext i) := by
  funext v g
  simp only [conv, h]
  rfl

/-- The root count of slice step `j` on the entries `y` with the contexts `ctx`, the vectors and
the claim `acc` and the reshared shares `t`, under the first coin `τ`. -/
theorem sliceNext_card [Fintype E] [DecidableEq E] (N j : ℕ) (hw : 0 < sliceWidth N)
    (hj : j < sliceBits) (τ : List E) (hc : τ.getD (sliceBits - 1 - j) 0 ≠ 0) {ρ : Type}
    (y : C.Party → Option ρ) (ctx : ρ → Context C) (acc : ρ → Shares C E × Shares C E × E)
    (t : ρ → Shares C E) (all : ∀ i, i ∉ R.D.1 → (y i).isSome)
    (hself : ∀ i e, y i = some e → (ctx e).self = i)
    (wrong : honestValue K R (fun i => (y i).map fun e => (acc e).2.2) ≠ sliceTarget N j τ
        (fun k => honestValue K R fun i => (y i).map fun e => conv K (ctx e) (acc e).1 k)
        (fun k => honestValue K R fun i => (y i).map fun e => conv K (ctx e) (acc e).2.1 k)) :
    (Finset.univ.filter fun r : E =>
      honestValue K R (fun i => (y i).map fun e => (sliceNext K N (ctx e) τ j (acc e) (t e) r).2.2) =
        sliceTarget N (j + 1) τ
          (fun k => honestValue K R fun i => (y i).map fun e =>
            conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).1 k)
          (fun k => honestValue K R fun i => (y i).map fun e =>
            conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).2.1 k)).card ≤ 2 := by
  let xs : C.Party → Shares C E := fun i => ((y i).map fun e => (acc e).1).getD 0
  let ys : C.Party → Shares C E := fun i => ((y i).map fun e => (acc e).2.1).getD 0
  let V : C.Party → E := fun i => ((y i).map fun e => (acc e).2.2).getD 0
  let q0 : C.Party → E := fun i => ((y i).map fun e => conv K (ctx e) (t e) 0).getD 0
  let qInf : C.Party → E := fun i => ((y i).map fun e => conv K (ctx e) (t e) 1).getD 0
  have eV := honestValue_of_all K R y all (fun e => (acc e).2.2) V fun i e he => by
    simp only [V, he, Option.map_some, Option.getD_some]
  have ex : (fun k => honestValue K R fun i => (y i).map fun e => conv K (ctx e) (acc e).1 k) =
      fun k => interpolate K R.D.1 (fun i => conv K (localContext i) (xs i) k) 0 :=
    funext fun k => honestValue_of_all K R y all _ _ fun i e he => by
      simp only [xs, he, Option.map_some, Option.getD_some, conv_self K (ctx e) (hself i e he)]
  have ey : (fun k => honestValue K R fun i => (y i).map fun e => conv K (ctx e) (acc e).2.1 k) =
      fun k => interpolate K R.D.1 (fun i => conv K (localContext i) (ys i) k) 0 :=
    funext fun k => honestValue_of_all K R y all _ _ fun i e he => by
      simp only [ys, he, Option.map_some, Option.getD_some, conv_self K (ctx e) (hself i e he)]
  have eD : ∀ r : E, honestValue K R (fun i => (y i).map fun e =>
      (sliceNext K N (ctx e) τ j (acc e) (t e) r).2.2) =
      interpolate K R.D.1 (fun i => sliceClaim τ j r (V i) (q0 i) (qInf i)) 0 :=
    fun r => honestValue_of_all K R y all _ _ fun i e he => by
      simp only [V, q0, qInf, he, Option.map_some, Option.getD_some]
      rfl
  have ex' : ∀ r : E, (fun k => honestValue K R fun i => (y i).map fun e =>
      conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).1 k) =
      fun k => interpolate K R.D.1
        (fun i => conv K (localContext i) (sliceFold N j r (xs i)) k) 0 :=
    fun r => funext fun k => honestValue_of_all K R y all _ _ fun i e he => by
      simp only [xs, he, Option.map_some, Option.getD_some, conv_self K (ctx e) (hself i e he)]
      rfl
  have ey' : ∀ r : E, (fun k => honestValue K R fun i => (y i).map fun e =>
      conv K (ctx e) (sliceNext K N (ctx e) τ j (acc e) (t e) r).2.1 k) =
      fun k => interpolate K R.D.1
        (fun i => conv K (localContext i) (sliceFold N j r (ys i)) k) 0 :=
    fun r => funext fun k => honestValue_of_all K R y all _ _ fun i e he => by
      simp only [ys, he, Option.map_some, Option.getD_some, conv_self K (ctx e) (hself i e he)]
      rfl
  rw [eV, ex, ey] at wrong
  refine le_trans (Finset.card_le_card fun r hr => ?_)
    (sound_sliceFold_card K R.D τ N j hw hj xs ys V q0 qInf hc wrong)
  rw [Finset.mem_filter] at hr ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have h := hr.2
  rw [eD r, ex' r, ey' r] at h
  exact h

/-- The root count of halving step `j` on the entries `y` with the contexts `ctx`, the vectors and
the claim `acc` and the reshared shares `p`. -/
theorem halvingNext_card [Fintype E] [DecidableEq E] (N j : ℕ) {ρ : Type}
    (y : C.Party → Option ρ) (ctx : ρ → Context C) (acc : ρ → (ℕ → E) × (ℕ → E) × E)
    (p : ρ → Shares C E) (all : ∀ i, i ∉ R.D.1 → (y i).isSome)
    (wrong : honestValue K R (fun i => (y i).map fun e => (acc e).2.2) ≠
      ∑ k ∈ Finset.range (halvedLength^[j] (sliceWidth N)),
        honestValue K R (fun i => (y i).map fun e => (acc e).1 k) *
          honestValue K R (fun i => (y i).map fun e => (acc e).2.1 k)) :
    (Finset.univ.filter fun r : E =>
      honestValue K R (fun i => (y i).map fun e => (halvingNext K N (ctx e) j (acc e) (p e) r).2.2) =
        ∑ k ∈ Finset.range (halvedLength^[j + 1] (sliceWidth N)),
          honestValue K R (fun i => (y i).map fun e => (halvingNext K N (ctx e) j (acc e) (p e) r).1 k) *
            honestValue K R (fun i => (y i).map fun e =>
              (halvingNext K N (ctx e) j (acc e) (p e) r).2.1 k)).card ≤ 2 := by
  let A : C.Party → ℕ → E := fun i => ((y i).map fun e => (acc e).1).getD 0
  let B : C.Party → ℕ → E := fun i => ((y i).map fun e => (acc e).2.1).getD 0
  let V : C.Party → E := fun i => ((y i).map fun e => (acc e).2.2).getD 0
  let q0 : C.Party → E := fun i => ((y i).map fun e => conv K (ctx e) (p e) 0).getD 0
  let q2 : C.Party → E := fun i => ((y i).map fun e => conv K (ctx e) (p e) 1).getD 0
  have eV := honestValue_of_all K R y all (fun e => (acc e).2.2) V fun i e he => by
    simp only [V, he, Option.map_some, Option.getD_some]
  have eA : ∀ k, honestValue K R (fun i => (y i).map fun e => (acc e).1 k) =
      interpolate K R.D.1 (fun i => A i k) 0 := fun k =>
    honestValue_of_all K R y all _ _ fun i e he => by
      simp only [A, he, Option.map_some, Option.getD_some]
  have eB : ∀ k, honestValue K R (fun i => (y i).map fun e => (acc e).2.1 k) =
      interpolate K R.D.1 (fun i => B i k) 0 := fun k =>
    honestValue_of_all K R y all _ _ fun i e he => by
      simp only [B, he, Option.map_some, Option.getD_some]
  have eD : ∀ r : E, honestValue K R (fun i => (y i).map fun e =>
      (halvingNext K N (ctx e) j (acc e) (p e) r).2.2) =
      interpolate K R.D.1 (fun i => q0 i + (V i + q2 i) * r + q2 i * r ^ 2) 0 :=
    fun r => honestValue_of_all K R y all _ _ fun i e he => by
      simp only [V, q0, q2, he, Option.map_some, Option.getD_some]
      rfl
  have eA' : ∀ (r : E) k, honestValue K R (fun i => (y i).map fun e =>
      (halvingNext K N (ctx e) j (acc e) (p e) r).1 k) =
      interpolate K R.D.1 (fun i => halvFold (halvedLength^[j] (sliceWidth N)) r (A i) k) 0 :=
    fun r k => honestValue_of_all K R y all _ _ fun i e he => by
      simp only [A, he, Option.map_some, Option.getD_some]
      rfl
  have eB' : ∀ (r : E) k, honestValue K R (fun i => (y i).map fun e =>
      (halvingNext K N (ctx e) j (acc e) (p e) r).2.1 k) =
      interpolate K R.D.1 (fun i => halvFold (halvedLength^[j] (sliceWidth N)) r (B i) k) 0 :=
    fun r k => honestValue_of_all K R y all _ _ fun i e he => by
      simp only [B, he, Option.map_some, Option.getD_some]
      rfl
  rw [eV] at wrong
  simp only [eA, eB] at wrong
  refine le_trans (Finset.card_le_card fun r hr => ?_)
    (sound_halvFold_card K R.D (halvedLength^[j] (sliceWidth N)) A B V q0 q2 wrong)
  rw [Finset.mem_filter] at hr ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have h := hr.2
  rw [eD r, Function.iterate_succ_apply'] at h
  simp only [eA' r, eB' r] at h
  exact h

end ThresholdLeanXmss.Mpc

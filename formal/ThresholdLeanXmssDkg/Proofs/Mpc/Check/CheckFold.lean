module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteBack

/-!
# Inner products after a fold

Gruen's slice fold and the halving step of Goyal and Song preserve a correct inner product claim.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open Finset Polynomial

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} [Field E]

section Shares

variable [Algebra Bit E] (K : Constants C E)

variable {K} in
/-- Adding Shamir shares gives shares of the sum. -/
theorem _root_.ThresholdLeanXmss.Dkg.IsShamir.add {f g : C.Party → E} {a b : E} (hf : IsShamir K f a) (hg : IsShamir K g b) :
    IsShamir K (fun i => f i + g i) (a + b) :=
  (hf.lin hg 1 1).congr (fun i => by ring) (by ring)

variable {K} in
/-- Left multiplication by a scalar scales the shared value. -/
theorem _root_.ThresholdLeanXmss.Dkg.IsShamir.mul_left {f : C.Party → E} {a : E} (hf : IsShamir K f a) (c : E) :
    IsShamir K (fun i => c * f i) (c * a) :=
  (hf.lin (IsShamir.const K 0) c 0).congr (fun i => by ring) (by ring)

variable {K} in
/-- Right multiplication by a scalar scales the shared value. -/
theorem _root_.ThresholdLeanXmss.Dkg.IsShamir.mul_right {f : C.Party → E} {a : E} (hf : IsShamir K f a) (c : E) :
    IsShamir K (fun i => f i * c) (a * c) :=
  (hf.mul_left c).congr (fun i => by ring) (by ring)

variable {K} in
/-- Dividing each Shamir share by a scalar divides the shared value by that scalar. -/
theorem _root_.ThresholdLeanXmss.Dkg.IsShamir.div {f : C.Party → E} {a : E} (hf : IsShamir K f a) (c : E) :
    IsShamir K (fun i => f i / c) (a / c) :=
  (hf.mul_left c⁻¹).congr (fun i => by ring) (by ring)

/-- The `MulSh` shares of two Shamir sharings sum to the product of their values. -/
private theorem sum_lagrangeAll_shamir [CharP E 2] {f g : C.Party → E} {a b : E} (hf : IsShamir K f a)
    (hg : IsShamir K g b) : ∑ i, lagrangeAll K i * (f i * g i) = a * b := by
  obtain ⟨P, hP, hP0, hPi⟩ := hf
  obtain ⟨Q, hQ, hQ0, hQi⟩ := hg
  have hdeg : (P * Q).natDegree ≤ C.n - 1 :=
    natDegree_mul_le.trans (by simp only [Committee.n]; omega)
  have := sum_lagrangeAll_mul_eval K (P * Q) hdeg
  simp only [eval_mul] at this
  rw [← hP0, ← hQ0, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [hPi, hQi]

private theorem sum_lagrangeAll_shamir_sum [CharP E 2] {f g : C.Party → ℕ → E} {a b : ℕ → E}
    (hf : ∀ k, IsShamir K (fun i => f i k) (a k)) (hg : ∀ k, IsShamir K (fun i => g i k) (b k))
    (n : ℕ) :
    ∑ i, lagrangeAll K i * ∑ k ∈ range n, f i k * g i k = ∑ k ∈ range n, a k * b k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => sum_lagrangeAll_shamir K (hf k) (hg k)

/-- The `MulSh` products of the operators sum to the inner product of the shared vectors. -/
theorem sum_productShare_shamir [CharP E 2] (ctx : C.Party → Context C)
    (self : ∀ i, (ctx i).self = i) (xv yv : C.Party → ℕ → E) (X Y : ℕ → E) (n : ℕ)
    (hx : ∀ k, IsShamir K (fun i => xv i k) (X k)) (hy : ∀ k, IsShamir K (fun i => yv i k) (Y k)) :
    ∑ i, productShare K (ctx i) (.shamir (xv i) (yv i) n) = ∑ k ∈ range n, X k * Y k := by
  simp only [productShare, mulSh, self]
  exact sum_lagrangeAll_shamir_sum K hx hy n

/-- The `MulRep` products of the operators sum to the products of the shared vectors. -/
theorem sum_productShare_replicated (ctx : C.Party → Context C) (self : ∀ i, (ctx i).self = i)
    (xv yv : C.Party → Shares C E) (X Y : Shares C E) (n : ℕ)
    (hx : ∀ i T, i ∈ C.holders T → xv i T = X T) (hy : ∀ i T, i ∈ C.holders T → yv i T = Y T) :
    ∑ i, productShare K (ctx i) (.replicated (xv i) (yv i) n) =
      ∑ g ∈ range n, (∑ T, X T g) * ∑ T, Y T g := by
  simp only [productShare]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : ∀ i, mulRep K (ctx i) (xv i) (yv i) g = ∑ AB ∈ K.pairs i, X AB.1 g * Y AB.2 g := by
    intro i
    unfold mulRep
    rw [self i]
    refine Finset.sum_congr rfl fun AB hAB => ?_
    obtain ⟨h1, h2⟩ := K.pairs_held i AB hAB
    rw [hx i AB.1 h1, hy i AB.2 h2]
  simp_rw [h]
  rw [sum_sum_pairs K (fun AB => X AB.1 g * Y AB.2 g), Finset.sum_mul_sum, ← Finset.sum_product',
    Finset.univ_product_univ]

end Shares

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.CheckAlgebra
public import ThresholdLeanXmss.Proofs.Bytes.Refinement

/-!
# Interpolation and hidden terms

Interpolation at the first threshold of evaluation points gives the weighted sum used for the
coin of Goyal and Song. Each coalition lacks a term.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmss.Dkg

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
attribute [local instance] Classical.propDecidable

variable {I O R : Type} [AddCommGroup R] [SampleableType R]

section Field
variable [Field E] [Algebra Bit E]
open Polynomial

/-- The first `t` operators. -/
abbrev firstParties (C : Committee) : Finset C.Party := Finset.univ.filter fun l : C.Party => l.val
    < C.t

/-- The interpolation set contains exactly the threshold number of operators. -/
theorem card_firstParties : (firstParties C).card = C.t := by
  have ht : C.t ≤ C.n := by simp only [Committee.n]; have := C.one_le_t; omega
  rw [firstParties, Fin.card_filter_val_lt]; omega

end Field

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

section CoinRobust
variable [Field E] [Algebra Bit E]
open Polynomial

/-- The interpolation of `t` values at the first `t` points. -/
theorem eval_interpolate_first (K : Constants C E) (share : C.Party → E) (x : E) :
    (Lagrange.interpolate (firstParties C) K.point share).eval x =
      ∑ l ∈ firstParties C, lagrangeFirst K x l * share l := by
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
      Lagrange.eval_basis_eq_prod, lagrangeFirst]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end CoinRobust

section CoinSim
variable [Field E] [Algebra Bit E]

/-- `lackedTerm` selects a term for which the coalition has no holder. -/
theorem lackedTerm_spec (D : Coalition C) : ∃ T, lackedTerm D.1 = some T ∧ ¬ KnownTo D.1 T := by
  obtain ⟨T, hDT, hT⟩ := Finset.exists_superset_card_eq D.2 (by simp [Committee.n]; omega)
  have hunk : ¬ KnownTo D.1 ⟨T, hT⟩ := by
    rintro ⟨j, hj, hjh⟩
    exact (by simpa [Committee.holders] using hjh : j ∉ T) (hDT hj)
  cases h : lackedTerm D.1 with
  | none =>
    exfalso
    have := List.find?_eq_none.mp h ⟨T, hT⟩ (by simp [Committee.terms])
    exact this (by simpa using hunk)
  | some T' =>
    exact ⟨T', rfl, by simpa using List.find?_some h⟩

end CoinSim

end ThresholdLeanXmss.Dkg

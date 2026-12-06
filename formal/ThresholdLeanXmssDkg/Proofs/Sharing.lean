module

public import ThresholdLeanXmssDkg.Proofs.StreamOracle

/-!
# Replicated shares and interpolation

The sharing operations reconstruct a replicated value and interpolate a Shamir polynomial from
honest shares.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-- Operator `i` with no keys, for the building blocks that read only `self`. -/
def localContext (i : C.Party) : Context C :=
  ⟨i, ⟨⟨0, 0⟩, fun _ => zeroSeed, fun _ => zeroSeed⟩, ⟨fun _ => zeroSeed, fun _ => zeroSeed⟩⟩

attribute [local instance] Classical.propDecidable

section CheckField

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

section Functionalities

variable {I O L R : Type}

/-- The value of a replicated sharing at position `g`. -/
def shareValue {R : Type} [AddCommMonoid R] (v : Shares C R) (g : ℕ) : R := ∑ T, v T g

/-- The Lagrange weight of `α_l` at `x` among the points of `S`. -/
def lagrangeAt (K : Constants C E) (S : Finset C.Party) (x : E) (l : C.Party) : E :=
  ∏ k ∈ S.erase l, (x - K.point k) / (K.point l - K.point k)

/-- The value at `x` of the polynomial through the shares of the first `t` honest operators. -/
def interpolate (K : Constants C E) (D : Finset C.Party) (share : C.Party → E) (x : E) : E :=
  let S := ((C.parties.filter (· ∉ D)).take C.t).toFinset
  ∑ l ∈ S, lagrangeAt K S x l * share l

end Functionalities

/-- The default signing keys use zero for the parameter, term seeds and pair keys. -/
instance instInhabitedKeys : Inhabited (Tsig.Keys C) :=
  ⟨⟨⟨0, 0⟩, fun _ => zeroSeed, fun _ => zeroSeed⟩⟩

end CheckField

end ThresholdLeanXmss.Dkg

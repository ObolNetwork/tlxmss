module

public import ThresholdLeanXmssDkg.Operator

/-!
# The keys held by a coalition

The terms that a coalition holds, and the first term that it lacks.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

variable {C : Committee}

/-- A term that some operator of `D` holds. -/
def KnownTo (D : Finset C.Party) (T : C.Term) : Prop := ∃ j ∈ D, j ∈ C.holders T

/-- The first term that no operator of `D` holds.
It exists when `D` is a coalition. -/
def lackedTerm (D : Finset C.Party) : Option C.Term :=
  open Classical in C.terms.find? fun T => ¬ KnownTo D T

end ThresholdLeanXmss.Dkg

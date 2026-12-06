module

public import ThresholdLeanXmssDkg.Vote

/-!
# Outputs after a unanimous vote

A successful vote keeps every operator's output.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg

noncomputable section

namespace ThresholdLeanXmss.Dkg.Vote

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E α : Type}

/-- A successful vote preserves the complete family of operator outputs. -/
@[simp] theorem committed_true (outputs : C.Party → Option α) : committed true outputs = outputs := rfl

end ThresholdLeanXmss.Dkg.Vote

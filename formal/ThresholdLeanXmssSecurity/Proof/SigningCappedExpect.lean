import ThresholdLeanXmssSecurity.Proof.SigningOpening

/-!
# The capped hybrid

`cappedHybrid` is `revealImpl` over `countImpl` with no output-side flag. The secrets `s : K → T`
are uniform and the handler never reads them. So each secret is in effect sampled at its reveal.
`SigningLedgerExpect` bounds a run of it.
-/

set_option pp.deepTerms false
set_option pp.maxSteps 2000

open OracleComp OracleSpec ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

namespace SigningCappedExpectProof

open SigningOpeningProof

section CappedExpect

attribute [local instance] Classical.propDecidable

variable {κ σ β K T : Type} {spec : OracleSpec κ}
  [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T] [SampleableType (K → T)]

variable (impl : QueryImpl spec (StateT σ ProbComp)) (inputSide : κ → Prop) (p : κ → Prop)
  (keyOf : κ → K) (point : κ → T)

/-- The capped hybrid. Only input-side calls raise the flag. The output side is in the potential. -/
abbrev cappedHybrid (q : ℕ) (s : K → T) :=
  revealImpl (countImpl impl p) (cappedCall p q) inputSide (fun _ _ _ => False) keyOf point s

end CappedExpect

end SigningCappedExpectProof

end ThresholdLeanXmssSecurity


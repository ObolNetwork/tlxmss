import ThresholdLeanXmssSecurity.Base.SecureComputation
import ThresholdLeanXmss.Statement

/-!
# The budgets of the signing proofs

The forms of the signing claim that the proofs use. No field of `Theorems` is in this file, and
`Statement.lean` does not import it.

* `SigningOwnBudgetStatement` is `ThresholdLeanXmssStronglyUnforgeable` with the count as a predicate
  (`IsQueryBoundP` of VCVio). `SigningOwnBudget.signingOwnBudget` proves it, and
  `SigningStronglyUnforgeable.stronglyUnforgeable_iff` proves that the two are equivalent.
-/

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmss

attribute [local instance] Classical.propDecidable

variable {C : Committee} (prims : Primitives)

/-- The bound `q / 2^127` for `q` calls. Each call costs two units of `2^-128`. One unit
pays a call whose output hits an honest output at its tweak. The other pays a call that meets a
hidden honest input, namely a chain value below an opened position or `ρ_e` before round 1, or the
output of a digest that a later search selects. -/
def signingHashError (q : ℕ) : ℝ := q / 2 ^ 127

/-! ## The budget of every party -/

/-! ## The budget of the forger alone -/

/-- The queries that `adversaryCost` counts, as a predicate. -/
def SigningOwnCounted : (LocalSpec C + TsigSpec C).Domain → Prop
  | .inl (.inr _) => True
  | .inr (.round2 ..) => True
  | _ => False

/-- The forger makes at most `q` own calls of `H` and `PRG` and round-2 requests together, on every
path of its program and for every answer. A rejected round-2 request counts too. -/
def HasSigningOwnBound (A : TsigAdversary C) (q : ℕ) : Prop :=
  ∀ pk top, IsQueryBoundP (A pk top) SigningOwnCounted q

/-- The slack of `SigningOwnBudgetStatement`, in calls. It is equal to `securitySlack`. -/
def signingSlack : ℕ := 2 ^ 15 + 384

/-- `ThresholdLeanXmssStronglyUnforgeable` with the budget `HasSigningOwnBound` and the bound
`signingHashError (q + signingSlack)`. -/
def SigningOwnBudgetStatement (C : Committee) : Prop :=
  ∀ (A : TsigAdversary C) (q : ℕ), HasSigningOwnBound A q →
    tsigAdvantage prims A ≤ signingHashError (q + signingSlack) + seedHitError C q + seedCollisionError C

end ThresholdLeanXmss

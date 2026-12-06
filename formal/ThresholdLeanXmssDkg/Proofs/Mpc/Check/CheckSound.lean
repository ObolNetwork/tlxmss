module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.Shares

/-!
# Soundness of the halving step and final challenge

For fixed reshare errors, a wrong claim can pass only at a root of a nonzero quadratic, as in the
challenge tests of Goyal and Song.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open Finset

variable {E : Type} [Field E] [Fintype E] [DecidableEq E]


/-- For any masks and reshare errors, a wrong product claim can pass only at a root of a nonzero
quadratic. Thus at most two challenges pass. -/
theorem tailClaim_card [CharP E 2] (wa wb A B D e₀ e₂ : E) (wrong : D ≠ A * B) :
    (univ.filter fun r : E =>
      (wa + r * (wa + A)) * (wb + r * (wb + B)) =
        (wa * wb + e₀) + (D + (wa * wb + e₀) + ((wa + A) * (wb + B) + e₂)) * r +
          ((wa + A) * (wb + B) + e₂) * r ^ 2).card ≤ 2 := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  apply card_filter_le_two_of_quadratic e₀ (D - A * B + e₀ + e₂) e₂
  · by_contra! h
    apply wrong
    linear_combination h.2.1 - h.1 - h.2.2
  · intro r hr
    linear_combination -hr - (A * B * r) * two

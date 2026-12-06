module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.Shares

/-!
# Local folds and the first coin

The slice fold combines the two halves at the opened challenge. The start phase opens the first
coin before the slice loop.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open Finset

namespace ThresholdLeanXmss.Dkg

attribute [local instance] Classical.propDecidable

section Stages

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType
        E]

variable {Ia : Type}

/-! ### The loops -/

/-- The halving vectors after a step with challenge `r`. -/
def halvFold (len : ℕ) (r : E) (v : ℕ → E) : ℕ → E := fun k =>
  v k + r * (v k + (if k + halvedLength len < len then v (k + halvedLength len) else 0))

end Stages

section

/-! ## The slice loop -/

section Slice

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType
        E]
variable {Ia : Type}

/-- The half length of slice step `j`. -/
def sliceHalf (count j : ℕ) : ℕ := sliceWidth count * 2 ^ (sliceBits - 1 - j)

/-- The vectors after slice step `j` with challenge `r`. -/
def sliceFold (count j : ℕ) (r : E) (v : Shares C E) : Shares C E := fun T k =>
  v T k + r * (v T k + v T (k + sliceHalf count j))

/-- The claim after slice step `j`. -/
def sliceClaim (τ : List E) (j : ℕ) (r V t0 tInf : E) : E :=
  (1 + r) * t0 + r * ((V + t0) / τ.getD (sliceBits - 1 - j) 0) + r * (1 + r) * tInf

/-- The length of the vectors before slice step `j`. -/
def sliceLen (count j : ℕ) : ℕ := sliceWidth count * 2 ^ (sliceBits - j)

/-- The weight of position `k` before slice step `j`. -/
def sliceWeight (τ : List E) (count j k : ℕ) : E := coinProduct τ 0 (sliceBits - j)
    (k / sliceWidth count)

end Slice

end

end ThresholdLeanXmss.Dkg

end

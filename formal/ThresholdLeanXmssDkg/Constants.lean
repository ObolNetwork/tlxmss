module

public import ThresholdLeanXmssDkg.Hash

/-!
# The DKG: the public constants

The constants of a committee, the settings of the ceremonies, and the sizes of the check of GS20,
Section 5.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

/-- The bits of an element of the check field `F_{2^128}`. -/
def elementBits : ℕ := 128

/-- A word of the check holds `2 ^ wordBits` tuples, as the 64-bit tuple words of
`src/dkg/check.rs`. -/
def wordBits : ℕ := 6

/-- The check folds `2 ^ sliceBits` slices with the slice steps, as `SLICES` of
`src/dkg/check.rs`. -/
def sliceBits : ℕ := 7

/-- **The public constants** of a committee.
Every choice with these properties is allowed. -/
structure Constants (C : Committee) (E : Type) [Field E] [Algebra Bit E] where
  point : C.Party ↪ E
  point_ne_zero : ∀ i, point i ≠ 0
  pairs : C.Party → Finset (C.Term × C.Term)
  pairs_unique : ∀ AB, ∃! i, AB ∈ pairs i
  pairs_held : ∀ i AB, AB ∈ pairs i → i ∈ C.holders AB.1 ∧ i ∈ C.holders AB.2
  filled : C.Party ↪ C.Term
  filled_held : ∀ i, i ∈ C.holders (filled i)
  collector : ℕ → C.Term × C.Party
  collector_held : ∀ g, (collector g).2 ∈ C.holders (collector g).1
  owner : C.Term → C.Party
  owner_held : ∀ T, owner T ∈ C.holders T
  publicTerm : C.Term
  weight : Fin (2 ^ wordBits) → E
  weight_independent : LinearIndependent Bit weight
  encode : E ≃ (Fin elementBits → Bit)

/-- The reshare of the AND gates. -/
inductive ReshareMode
  | peer
  | collector
deriving DecidableEq

/-- The rounds of one reshare. -/
def ReshareMode.rounds : ReshareMode → ℕ
  | .peer => 1
  | .collector => 2

/-- **The settings** of the ceremonies, which every operator uses. -/
structure Settings where
  mode : ReshareMode
  batchSize : ℕ

/-- The words of a slice of `count` tuples, a multiple of 8. -/
def sliceLength (count : ℕ) : ℕ :=
  (((count + 2 ^ wordBits - 1) / 2 ^ wordBits + 2 ^ sliceBits - 1) / 2 ^ sliceBits + 7) / 8 * 8

/-- The tuples of a slice. -/
def sliceWidth (count : ℕ) : ℕ := 2 ^ wordBits * sliceLength count

/-- The length after one halving step. -/
def halvedLength (length : ℕ) : ℕ :=
  (if 16 < length then (length + 15) / 16 * 16 else (length + 1) / 2 * 2) / 2

/-- The halving steps from `length` elements down to one element. -/
def halvingSteps (length : ℕ) : ℕ := if 1 < length then halvingSteps
    (halvedLength length) + 1 else 0
termination_by length
decreasing_by unfold halvedLength; split_ifs <;> omega

/-- The number `R` of halving steps of a check of `count` tuples, the slice steps included. -/
def halvings (count : ℕ) : ℕ := sliceBits + halvingSteps (sliceWidth count)

/-- The number `d` of coins of the weights. -/
def coins (count : ℕ) : ℕ := Nat.clog 2 (2 ^ sliceBits * sliceLength count)

/-- The tries of a challenge. -/
def challengeTries : ℕ := 2 ^ 64

end ThresholdLeanXmss.Dkg

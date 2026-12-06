module

public import ThresholdLeanXmssDkg.Proofs.ForgeryGame

/-!
# Error terms of the DKG claims

The check error follows Goyal and Song, Lemmas 8 to 10. The setup bounds also charge hash
queries, key collisions and randomizer search failure.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

/-- **The search failure probability** raises the fraction of digests outside the code to the
number of independent randomizer trials. -/
def searchFailure : ℝ := (((2 ^ 128 - CODE_SIZE : ℕ) : ℝ) / 2 ^ 128) ^ MAX_RANDOMIZER_TRIALS

section

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-! ## The error terms of the setup -/

/-- **The term count** counts subsets of the committee of size one less than the threshold. -/
def termCount (C : Committee) : ℕ := C.n.choose (C.t - 1)

/-- Counting the enumerated terms gives the binomial term count. -/
theorem terms_length_eq (C : Committee) : C.terms.length = termCount C := by
  simp [Committee.terms, termCount, Fintype.card_finset_len]

/-- The hashes of two values of each term at each operator. -/
def termHashes (C : Committee) : ℕ := 2 * C.n * termCount C

/-- The soundness error of one check with `d` coins and `R` halving steps (Goyal and Song, Lemmas 8 to 10),
with `q / |E|²` for each coin key that a counted call can hit. -/
def checkErrorOf (d R q : ℕ) : ℝ :=
  (d + 2 * (R + 1) : ℕ) / (Fintype.card E - 2 : ℝ) + ((R + 2) * q : ℕ) / (Fintype.card E : ℝ) ^ 2

/-- A bound on the probability that the coins of an honest check with `R` halving steps fail. -/
def coinFailure (R : ℕ) : ℝ :=
  (sliceBits : ℝ) / Fintype.card E + (R + 1 : ℕ) * (2 / Fintype.card E : ℝ) ^ challengeTries

/-- The honest points of `H` in the seed generation that a counted call must not hit. -/
def seedGenSecrets (C : Committee) : ℕ :=
  C.n * (1 + termCount C + C.n) + 1 + termCount C + C.n.choose 2 + C.n ^ 2

/-- The birthday bound of the counted calls and the honest points of the seed generation. -/
def seedGenHashError (C : Committee) (q : ℕ) : ℝ := ((q + seedGenSecrets C) ^ 2 : ℕ) / 2 ^ 256

/-- A bound on the probability that two derived keys of one kind are equal. -/
def derivedKeyCollision (C : Committee) : ℝ :=
  (termCount C ^ 2 + C.n.choose 2 ^ 2 : ℕ) / 2 ^ 256

/-- The PRSS keys of one setup, one for each term and one for each pair. -/
def prssKeyCount (C : Committee) : ℕ := termCount C + C.n.choose 2

/-- A bound on the probability that a counted call hits a hidden PRSS key or that two dealt keys are
equal. -/
def prssRandHashError (C : Committee) (q : ℕ) : ℝ := (prssKeyCount C *
    (q + prssKeyCount C) : ℕ) / 2 ^ 256

end

end ThresholdLeanXmss.Dkg

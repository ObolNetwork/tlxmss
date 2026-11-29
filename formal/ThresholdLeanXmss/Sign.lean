import ThresholdLeanXmss.Games

/-!
# The signing claims

Strong unforgeability and correctness of the signing with the trusted dealer.
-/

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmss

attribute [local instance] Classical.propDecidable

section

variable {C : Committee} (prims : Primitives)

/-- The probability `p` that one uniform digest is a codeword. -/
def codewordProbability : ℝ :=
  ((Finset.univ.filter fun x : Encoding => Codeword.sum x = targetSum).card : ℝ) / 2 ^ digestBits

/-- The probability `(1 - p)^L` that `L` fresh random-oracle trials find no codeword. -/
def searchFailure : ℝ := (1 - codewordProbability) ^ randomizerAttemptLimit

/-- An honest quorum fails with probability at most `2 (1 - p)^L`, and each signature that it outputs
verifies (PRAWNS, Section 3.1).

* The bound has two randomizer searches, for the bottom root and for the message (the note). -/
def SigningCorrectnessStatement (C : Committee) : Prop :=
  ∀ (J : C.Quorum) (e : KeyIndex) (m : Message),
    (∀ r ∈ support (runWorld prims (honestSigning J e m)), r.1 ≠ some false) ∧
      (Pr{let r ← runWorld prims (honestSigning J e m)}[r.1 = none]).toReal ≤ 2 * searchFailure

/-- A bound on the probability that one of `q` calls hits one of at most `C(n, t - 1) + n²` keys. -/
def seedHitError (C : Committee) (q : ℕ) : ℝ :=
  ((C.n.choose (C.t - 1) + C.n ^ 2) * q : ℕ) / 2 ^ 256

/-- A bound on the probability that two of the at most `C(n, t - 1) + n²` keys are equal. -/
def seedCollisionError (C : Committee) : ℝ :=
  ((C.n.choose (C.t - 1) + C.n ^ 2) ^ 2 : ℕ) / 2 ^ 256

/-- `securityBits` bits of strong unforgeability with adaptive corruption (PRAWNS, Definition 3.2) in
the random-oracle model. A forger with own cost at most `q` on every path wins `tsigGame` with
probability at most `(q + slack) / 2 ^ securityBits` plus two terms of the hidden keys.

* `OSign` has two rounds with a quorum (the note, Section 2.3, and PRAWNS, Section 4).
* `breaksOneMessagePerKey` replaces line 8 of PRAWNS, Figure 3. The first accepted round 1 fixes the
  message of its key for all quorums (PRAWNS, Section 1).
* Round 2 checks the commitment `c_e` of the randomizer value. No source.
* `OCorrupt` stops at `t - 1` operators (the note).
* `Eval'` adds one mask under the common key `K_ij` (the note).
* The forger gets the top tree, and on request a bottom tree with the opened randomizer value of its
  top key (the note).
* A verified forgery that differs from the honest signature also wins (leanXMSS, strong
  unforgeability).
* `H` is a random oracle (leanXMSS, the random-oracle step).
* One cost counts the calls and the round-2 requests, with two terms more in the bound. No source.
* The committee is a parameter of the claim. No source. -/
def StronglyUnforgeable (C : Committee) (slack securityBits : ℕ) : Prop :=
  ∀ q, ∀ A : TsigAdversary C, (∀ pk top, QueryCostAtMost (A pk top) adversaryCost q) →
    tsigAdvantage prims A ≤ (q + slack) / 2 ^ securityBits + seedHitError C q + seedCollisionError C

/-- The fixed slack in calls. At two units of `2^-128` for each call, it pays the first read of each
of the `2^16` top keys and the at most 384 calls of the verification. -/
def securitySlack : ℕ := 2 ^ 15 + 384

/-- `StronglyUnforgeable` at 127 bits. A forger wins with probability at most
`(q + 2^15 + 384) / 2^127 + N q / 2^256 + N² / 2^256`, with `N = C(n, t - 1) + n²`. -/
abbrev ThresholdLeanXmssStronglyUnforgeable (C : Committee) : Prop :=
  StronglyUnforgeable prims C securitySlack 127

end

end ThresholdLeanXmss

import ThresholdLeanXmss.Dkg
import ThresholdLeanXmss.Reduction

/-!
# Threshold leanXMSS security statement

`Theorems` bundles the five game-based claims of `Sign.lean` and `Dkg.lean`. `formal/doc/model.md`
describes the model, and `formal/doc/differences.md` gives each adaptation in detail.
-/

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmss

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

/-- The five claims, for one committee, one check field with its constants, one `Th` with AES-128,
one circuit family, one setting and one run limit. Each claim of the setup has the premise that the
circuits compute `prims.Th`. -/
structure Theorems (prims : Primitives) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ) : Prop where
  /-- Strong unforgeability of the signing with the trusted dealer and adaptive corruption in the
  random-oracle model (PRAWNS, Definition 3.2). A forger with own cost `q` wins `tsigGame` with
  probability at most `(q + 2^15 + 384) / 2^127` plus two terms of the hidden keys. -/
  stronglyUnforgeable : ThresholdLeanXmssStronglyUnforgeable prims C
  /-- An honest quorum fails with probability at most `2 (1 - p)^L` for its two randomizer searches,
  and each signature that it outputs verifies (PRAWNS, Section 3.1). -/
  signingCorrectness : SigningCorrectnessStatement prims C
  /-- The setup by DKG preserves the security of the signing (Gurkan and others, Definition 8). For a
  static coalition and the fixed `Th`, the forger `dkgReduction` costs at most `q + dkgOverhead`. Its
  relative win bound `dkgError` plus the PRF advantage is a target. -/
  dkgSecurityPreservation : CircuitsCompute circuits prims.Th →
    DkgSecurityPreservation prims K circuits settings runLimit (dkgReduction K circuits settings runLimit)
  /-- Against a static coalition, inconsistent honest seeds, a wrong output of a tree or a split of
  the honest operators after a vote occur with probability at most `dkgCorrectnessError` plus the
  PRF advantage. -/
  dkgCorrectness : CircuitsCompute circuits prims.Th → DkgCorrectness prims K circuits settings runLimit
  /-- In the honest run, each operator ends with its keys, the top tree and bottom tree `b`, except
  with probability at most `dkgAbortError`. The outputs are within `dkgCompletenessError` of the
  outputs of `dealerKeyGen` in statistical distance. -/
  dkgCompleteness : CircuitsCompute circuits prims.Th → DkgCompleteness prims K circuits settings runLimit

end ThresholdLeanXmss

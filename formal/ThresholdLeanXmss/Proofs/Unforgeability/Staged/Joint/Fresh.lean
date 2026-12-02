module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Program
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatch
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawSource

/-!
# The fresh event of a win on the instrumented run

A fresh event is a fresh answer of the random oracle that meets a fixed value.

It is a guarded cached selection, a structural collision or a match of a public commitment.

It is no guess of a hidden value, so the expected calls of the run bound it.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec OracleWorld digestBits)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The fresh event -/

/-- The forgery opens key `e` with a seed that is not the seed of `e`. -/
def OpeningWithOtherSeed (x : Instrumented) : Prop :=
  ∃ e seed, x.1.1.1.2.1.1.signature = .opening e seed ∧ seed ≠ x.1.1.1.1.2.key.seed .bottom e

/-- An own call or the forged opening meets a public commitment with another seed. -/
def CommitmentMatchOf (x : Instrumented) : Prop :=
  CommitmentMatch x.1.1.1.1.2.key x.1.1.1.1.1 x.2.2 ∨ OpeningWithOtherSeed x

/-- The fresh event of a win. The ledger, the caches and the trace of the run fix it. -/
def FreshEvent (x : Instrumented) : Prop :=
  x.1.1.1.2.2 = true ∧ (GuardedSelection x ∨ StructuralCollision x ∨ CommitmentMatchOf x)

/-! ## The charge of the match of a commitment -/

/-- The class of the commitment inputs with another seed than the seed of the start. -/
abbrev commitmentClass (z : Input × View) : OracleWorld.Domain → Prop :=
  XmssSecurity.Rom.IsRelevantHashQuery
    (IsOtherCommitment z.1.1.1.publicKey.publicParam fun e => z.1.1.2.key.seed .bottom e)

/-- The warm cache of each start has no commitment input with another seed. -/
def CommitmentFreeStart (j : StartLaw) : Prop :=
  ∀ z ∈ support j, ∀ u, IsOtherCommitment z.1.1.1.publicKey.publicParam
    (fun e => z.1.1.2.key.seed .bottom e) u → z.1.2 u = none

/-- The charge of the match of a commitment. A win with such a match costs a count over `2^128`.

The count is the expected calls at commitment inputs with another seed, of adversary and check. -/
def CommitmentMatchCount (j : StartLaw) : Prop :=
  Starts j → CommitmentFreeStart j → ∀ a : AdvD,
    Pr{let x ← instrumentedRun j a}[x.1.1.1.2.2 = true ∧ CommitmentMatchOf x] ≤
      expectedCharge j a commitmentClass / ((2 ^ digestBits : ℕ) : ℝ≥0∞)

end LeanXmssStaged.CappedChain

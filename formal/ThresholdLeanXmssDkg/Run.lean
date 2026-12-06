module

public import ThresholdLeanXmssDkg.Check

/-!
# The DKG: a run of the circuits of some jobs

The input sharings of the jobs, the AND layers, `Rerand`, the check and `OpenRep` of the outputs
(GS20, Protocol 19).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-- The building blocks that a run calls, namely `F_mult` for the AND gates in `mode` and for
`Rerand`, and `F_multVerify` for the check (GS20, Protocol 19). -/
structure RunBuildingBlocks (hs : OracleSpec ι) (C : Committee) (E : Type) {κ : Type}
    (G : OracleSpec κ) where
  mode : ReshareMode
  mult : Shares C Bit → Shares C Bit → ℕ → RunM hs C E G (Shares C Bit)
  rerand : Shares C Bit → ℕ → RunM hs C E G (Shares C Bit)
  verify : List (Tuple C) → RunM hs C E G Unit
  /-- `OpenRep` of the outputs. -/
  output : Shares C Bit → ℕ → RunM hs C E G (ℕ → Bit)

section Run

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (ctx : Context C)

/-- An affine function of the wires of a replicated sharing, with the constant in `publicTerm`. -/
def Affine.share (a : Affine) (w : C.Term → List Bit) (publicTerm T : C.Term) : Bit :=
  (a.wires.map fun k => (w T).getD k 0).sum + if T = publicTerm then a.const else 0

/-- The sharing of the PRF values of the points of a job, as its input wires.
Each holder of `T` computes term `T` as `H16(seed_T ‖ x)`, a `Rand` with chosen input
(`doc/dkg.md` 3.1). -/
def inputShares (job : Job) : PartyM hs C E G (C.Term → List Bit) := do
  let terms ← localStep (C.terms.mapM fun T =>
    if ctx.self ∈ C.holders T then job.points.flatMapM fun x => bitsOfDigest <$> hash.prf
        (ctx.keys.seed T) x
    else pure [])
  pure fun T => terms.getD (C.terms.idxOf T) []

/-- The building blocks of the real run in `mode`, from the PRSS keys of the ceremony. -/
def realRunBuildingBlocks (mode : ReshareMode) : RunBuildingBlocks hs C E G where
  mode := mode
  mult x y count := do
    reshareWith hash K ctx mode (← prssRandomness ctx (bitCodec hash) 0 count)
        (mulRep K ctx x y) count
  rerand v count := do
    reshare K ctx (bitCodec hash) (← prssRandomness ctx (bitCodec hash) 0 count)
        (ownerSum K ctx v) count
  verify := check hash K ctx (realCheckBuildingBlocks hash K ctx)
  output v count := StateT.lift (openRep hash K ctx v count)

end Run

end ThresholdLeanXmss.Dkg

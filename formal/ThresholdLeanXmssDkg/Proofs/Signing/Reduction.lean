module

public import ThresholdLeanXmssDkg.Proofs.Signing.Game

/-!
# Simulated ceremonies and signing requests

The reduction uses the simulator of Goyal and Song, Theorem 2, and forwards eligible signing
requests to the dealer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The network adversary in the world with the stream oracle. It never calls that oracle. -/
def liftNet (A : NetAdversary hs C E) : NetAdversary (StreamWorld hs C) C E where
  State := A.State
  start := Dkg.liftStreams A.start
  round state sent := Dkg.liftStreams (A.round state sent)

/-- A simulated ceremony opens the forger's top tree or the dealer's bottom tree. A failed
bottom tree request gives no output. -/
def Dealt.tree (data : Dealt C) : Tree → Option GenTree
  | .top => some data.top
  | .bottom b => (data.bottom b).map fun answer =>
      ⟨answer.1.cpk, answer.1.commitments, answer.1.root⟩

section Forger

variable (w : ForgerWorld HashSpec C) (D : Coalition C) [Field E] [Algebra Bit E]
  (K : Constants C E) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- The simulator of Goyal and Song, Theorem 2, uses the emulated keys and the dealer tree. All
honest operators abort if the dealer gives no tree. -/
def forgerParties (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) :
    OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree) :=
  match data.tree tree with
  | some publicTree =>
      simulatedCeremonyParties (w.emulatedHash D) K circuits settings D seeds publicTree keys
        session tree
  | none => pure fun _ => failure

/-- One simulated ceremony of `tree` and its vote, after which each honest operator that keeps an
output keeps the tree of the dealer (as `deliveredRequest`). -/
def forgerCeremonyRequest (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (tree : Tree) : StateT (CeremonyState C A.State Unit) (SetupM C) (C.Party → Option GenTree) := do
  let s ← get
  let kept ← ceremonyRequest w.roles (w.emulatedHash D) circuits settings D ceremonies
    (forgerParties w D K circuits settings data seeds keys) noBaseMonitor.tree A tree
  match data.tree tree with
  | some reference =>
      if s.held.kept.length < ceremonies then do
        let delivered := deliver D reference kept
        modify fun s' => { s' with held := ⟨s'.held.keys, (tree, delivered) :: s'.held.kept.tail⟩ }
        pure delivered
      else pure kept
  | none => pure kept

/-- A request of the forger to the honest operators. A corruption gives nothing. A tree request
gives the answer of the dealer if the emulated operators hold the trees. A signing request goes to
the dealer if the operator holds its keys, and for round 2 also the trees of the leaf index. -/
def forgerSignRequest {σ : Type} (data : Dealt C) (s : CeremonyState C σ Unit) :
    (request : Tsig.Request C) → TableM C (Tsig.OperatorSpec C request)
  | .corrupt _ => pure none
  | .tree b =>
      if (heldParam D s.held.public).isSome ∧ (heldTree D s.held.public .top).isSome ∧
        (heldTree D s.held.public (.bottom b)).isSome then pure (data.bottom b) else pure none
  | .round1 i J leafIndex message =>
      if (s.held.public.publicParam i).isSome then operatorCall (.round1 i J leafIndex message)
      else pure none
  | .round2 i J leafIndex message parts =>
      if (s.held.public.publicParam i).isSome ∧ (heldParam D s.held.public).isSome ∧
        (heldTree D s.held.public .top).isSome ∧
        (heldTree D s.held.public (.bottom (Tsig.treeOf leafIndex))).isSome then
        operatorCall (.round2 i J leafIndex message parts)
      else pure none

end Forger

/-! ## The cost of the forger -/

section Cost

variable (C) (ceremonies : ℕ)

/-- **The hash overhead** pays for the top commitments and the simulated ceremonies up to the
ceremony limit. -/
def dkgOverhead : ℕ := 2 ^ LAYER_HEIGHT + ceremonies * genReductionCalls C

/-- **The request overhead** allows `t - 1` corruptions, the most for a coalition, and one request
per bottom tree. -/
def dkgRequestOverhead : ℕ := (C.t - 1) + 2 ^ LAYER_HEIGHT

end Cost

end ThresholdLeanXmss.Dkg.TreeGeneration

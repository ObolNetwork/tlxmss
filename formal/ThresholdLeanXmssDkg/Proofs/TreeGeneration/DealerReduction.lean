module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.CeremonyGame

/-!
# Dealer data and query costs for simulated ceremonies

The forger collects bottom trees and constructs its public top tree from dealer chain ends,
sampled masks and randomizer openings.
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

/-! ## The values of the dealer -/

/-- **A pad index** selects a top key, quorum, operator and either the randomizer point or a
chain. -/
abbrev PadIndex (C : Committee) :=
  Fin (2 ^ LAYER_HEIGHT) × C.Quorum × Option (Fin V) × C.Party

/-- **Dealer data for the reduction** includes the coalition keys, saved bottom tree answers,
generated top tree and simulation pads. -/
structure Dealt (C : Committee) where
  corrupt : C.Party → Option (Tsig.Keys C)
  bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)
  top : GenTree
  pads : PadIndex C → Digest

/-- The simulator reads opened rows in key and chain order and then reads commitments from the
public tree. -/
def genLeak (size : ℕ) (t : GenTree) : List (List Bit) :=
  (chunks size
    (((List.finRange (2 ^ LAYER_HEIGHT)).flatMap fun k => (List.finRange V).map fun i =>
        bitsOfDigest t.cpk[k][i].1 ++ bitsOfDigest t.cpk[k][i].2.1 ++
          bitsOfDigest t.cpk[k][i].2.2) ++
      (List.finRange (2 ^ LAYER_HEIGHT)).map fun k => bitsOfDigest t.commitments[k])).map
    List.flatten

/-- The forger keeps the dealer's chain ends and root, samples the masked row entries and
commits to each supplied opening. -/
def forgerTop (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (publicParam : PublicParam)
    (top : Tsig.TopTree) (first second : Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128)
    (ρ : Fin (2 ^ LAYER_HEIGHT) → Digest) : OracleComp (unifSpec + hs) GenTree := do
  let commitments ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun b =>
    commitmentAt hash publicParam .top (topKey b) (ρ b)
  pure ⟨Vector.ofFn fun b => Vector.ofFn fun l =>
      (Tsig.lanes2 (first (b, l)), Tsig.lanes2 (second (b, l)), top.chainEnds[b][l]),
    commitments, top.root⟩

/-! ## The forger -/

section Forger

variable (w : ForgerWorld hs C) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (runLimit : ℕ) (quorum : ℕ → C.Quorum)

/-- Request each bottom tree from the dealer and save its answer by index. -/
def treePhase : TableM C (Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) := do
  let trees ← (List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b =>
    (operatorCall (.tree b) : TableM C (Option (Tsig.BottomTree × Digest)))
  pure fun b => trees.getD b.val none

end Forger

/-! ## The cost of the forger -/

section Cost

variable (C) (runLimit : ℕ)

/-- Each key contributes three PRF points per chain for the start and two masks, plus the
randomizer point for its commitment. -/
def genPoints : ℕ := 2 ^ LAYER_HEIGHT * (3 * V + 1)

/-- For at least two operators, `Signing.QueryCount.ceremonyCalls_le` bounds the hash calls of one ceremony by this count. -/
def genReductionCalls : ℕ := C.n * (2 * termCount C * genPoints + 2 ^ (LAYER_HEIGHT + 2))

end Cost

end ThresholdLeanXmss.Dkg.TreeGeneration

module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.DealerOutputs

/-!
# Hash table, monitors and vote of a tree ceremony

The monitors inspect honest tree and top signing outputs before the vote. The vote commits to
the public data for the layer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (Model runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The table of the fixed function -/

/-- **An MPC hash input** encodes a chain step or key commitment in either layer. -/
def BaseMpcInput (input : HashInput) : Prop :=
  MpcInput input ∨
  ∃ (P : PublicParam) (e : UInt32) (ρ : Digest),
    input = lanesBytes #[P.lo, P.hi, (Tsig.tweak 7 1 (layerHi .top 0) e).lo,
      (Tsig.tweak 7 1 (layerHi .top 0) e).hi, ρ.lo, ρ.hi, 0, 0]

/-- **The initial byte table** fixes the value of `Th` on the inputs that the MPC evaluates. -/
def baseCache (Th : HashInput → HashOutput) : HashSpec.QueryCache :=
  QueryCache.ofFn fun input => if BaseMpcInput input then some (Th input) else none

/-- **The byte oracle model** starts the random oracle from the fixed table of chain steps and
commitments in both layers. -/
def baseModel (Th : HashInput → HashOutput) : Model HashSpec := Tsig.romFrom (baseCache Th)

/-! ## The adversary and its budgets -/

section Budgets

variable (C) (circuits : RowCircuits) (settings : Settings) (runLimit : ℕ)

/-- The rounds of one run of `treeGen` on the network, at the worst parameter and tree. -/
def baseTreeFuel : ℕ :=
  Finset.univ.sup fun x : PublicParam × Option (Fin (2 ^ LAYER_HEIGHT)) =>
    Program.rounds settings.mode Sym.start
      (treeGen (C := C) circuits settings.batchSize x.1
        (match x.2 with
          | none => Tree.top
          | some b => Tree.bottom b) (2 ^ LAYER_HEIGHT))

end Budgets

/-! ## The monitors -/

/-- **A top opening** contains the opened randomizer value and the randomizer and codeword found
by the search. -/
structure TopOpening where
  ρ : Digest
  randomizer : Randomizer
  codeword : Vector (Fin CHAIN_LENGTH) V

/-- **The ceremony monitor** tests honest outputs before the tree vote and after each top
signing round. -/
structure BaseMonitor (hs : OracleSpec ι) (C : Committee) where
  tree : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + hs) Bool
  opening : (C.Party → Option (Tsig.Keys C)) → Fin (2 ^ LAYER_HEIGHT) →
    (C.Party → Option TopOpening) → OracleComp (unifSpec + hs) Bool
  signed : (C.Party → Option (Tsig.Keys C)) → Fin (2 ^ LAYER_HEIGHT) →
    (C.Party → Option Tsig.BottomTree) → OracleComp (unifSpec + hs) Bool

/-- The tests that never fail. -/
def noBaseMonitor : BaseMonitor hs C :=
  ⟨fun _ _ _ => pure false, fun _ _ _ => pure false, fun _ _ _ => pure false⟩

/-- An honest operator has an output of a run of a tree that is not the tree of the dealer on the
seeds and the parameter of the game. -/
def wrongTree (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) :
    BaseMonitor hs C where
  tree keys tree outputs := do
    let reference ← dealerTree hash (gameParam D keys) (gameSeeds D keys) tree
    pure (decide (∃ i, i ∉ D.1 ∧ (outputs i).isSome ∧ outputs i ≠ some reference))
  opening _ _ _ := pure false
  signed _ _ _ := pure false

/-! ## The runs of `treeGen` -/

/-- The top signature of a bottom tree before its signing session. -/
def zeroSignature : LayerSignature :=
  ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate LAYER_HEIGHT ⟨0, 0⟩⟩

/-- The vote of an operator after a run of a tree, on its public result. A top tree votes on its
leaves and its root. A bottom tree votes on its rows, its commitments and its root. -/
def genVote {m : Type → Type} [Monad m] (hash : Hash C m) (publicParam : PublicParam) :
    Tree → GenTree → m Seed
  | .top, t => do
      let leaves ← topLeaves hash.toHash publicParam t.toTop.chainEnds
      hash.voteTop leaves t.root
  | .bottom b, t => hash.voteBottom b (t.toBottom zeroSignature)

/-! ## The signing session of a top key -/

/-- The bottom root supplies the mask context for signing that root with its top key. -/
def rootMessage (root : Digest) : Message := ⟨root.lo, root.hi, 0, 0⟩

end ThresholdLeanXmss.Dkg.TreeGeneration

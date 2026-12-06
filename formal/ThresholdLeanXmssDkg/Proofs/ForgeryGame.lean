module

public import ThresholdLeanXmssDkg.Ceremony
public import ThresholdLeanXmssDkg.Vote
public import ThresholdLeanXmssDkg.Proofs.ByteOracle

/-!
# State and round budgets of the real DKG game

The game records keys after seed generation and the first tree output each operator keeps after
a vote. The signing log records message locks and released operators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {m : Type → Type} [Monad m]

/-! ## The adversary and its budgets -/

/-- A read or a write of the state of the adversary. -/
inductive StateQuery (σ : Type)
  | read
  | write (state : σ)

/-- The state oracle of the adversary.
A read gives the state, and a write sets it. -/
def StateSpec (σ : Type) : OracleSpec (StateQuery σ)
  | .read => σ
  | .write _ => Unit

/-- A hash call of the adversary on the network. -/
def IsNetHash (hs : OracleSpec ι) : (unifSpec + hs).Domain → Prop
  | .inr _ => True
  | .inl _ => False

/-- The network query tag distinguishes a hash call from a coin. -/
instance : DecidablePred (IsNetHash hs) := by
  rintro (_ | _) <;> simp only [IsNetHash] <;> infer_instance

/-! ## The rounds of a game -/

/-- The most of a measure over all batches of all ceremonies. -/
def maxBatch (circuits : Circuits) (settings : Settings) (measure : List Circuit → ℕ) : ℕ :=
  Finset.univ.sup fun x : PublicParam × Fin (2 ^ LAYER_HEIGHT) × Vector (Fin CHAIN_LENGTH) V =>
    (([topJobs, bottomJobs x.2.1, signJobs x.2.1 x.2.2].flatMap (chunks settings.batchSize)).map
      fun jobs => measure (runCircuits circuits x.1 jobs)).foldl max 0

/-- The batches of the ceremonies of a tree, at most. -/
def ceremonyBatches (settings : Settings) : ℕ :=
  (chunks settings.batchSize topJobs).length ⊔
    ((chunks settings.batchSize (bottomJobs 0)).length +
      (chunks settings.batchSize (signJobs 0 (Vector.replicate V (digit 0)))).length)

/-- A bound on the rounds of one ceremony. -/
def ceremonyFuel (circuits : Circuits) (settings : Settings) : ℕ :=
  setupRounds + ceremonyBatches settings * maxBatch circuits settings (runRounds settings.mode)

section Budgets

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The rounds of one run of a tree on the network. -/
def treeFuel : ℕ := setupRounds + ceremonyFuel circuits settings

end Budgets

/-! ## The state of the game -/

/-- The log of the signing requests. -/
structure SignLog (C : Committee) where
  /-- The one message that the honest operators sign at a leaf index, over all quorums and
  aborts. -/
  bound : LeafIndex → Option Message
  /-- The honest operators whose round 2 gave chain parts at a leaf index for a message. -/
  released : List (LeafIndex × Message × C.Party)

/-- The state of the game after the seed generation. -/
structure RealState (C : Committee) (σ : Type) where
  adversary : σ
  operators : C.Party → OperatorState C
  /-- The output of the kept top run of each operator, with the opened chain ends.
  The game records it, and no operator holds it. -/
  topOutput : C.Party → Option Tsig.TopTree
  runs : Tree → ℕ
  closed : Fin (2 ^ LAYER_HEIGHT) → Bool
  flag : Bool
  log : SignLog C

/-- The seeds of the game, namely `seed_T` at the first honest holder of `T` with keys. -/
def gameSeeds (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) (T : C.Term) : Seed :=
  match C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1 ∧ (keys i).isSome with
  | some i => ((keys i).map (·.seed T)).getD zeroSeed
  | none => zeroSeed

/-- The parameter `P` at the first honest operator with keys. -/
def gameParam (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) : PublicParam :=
  match C.parties.find? fun i => i ∉ D.1 ∧ (keys i).isSome with
  | some i => ((keys i).map (·.publicParam)).getD ⟨0, 0⟩
  | none => ⟨0, 0⟩

/-- Two honest operators hold different seeds of a term, different pair keys or different
parameters. -/
def seedsDiffer (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) : Bool :=
  decide (∃ i j ki kj, i ∉ D.1 ∧ j ∉ D.1 ∧ keys i = some ki ∧ keys j = some kj ∧
    (ki.publicParam ≠ kj.publicParam ∨ (∃ T, i ∈ C.holders T ∧ j ∈ C.holders T ∧ ki.seed T ≠
        kj.seed T) ∨
      (i ≠ j ∧ ki.pairKey j ≠ kj.pairKey i)))

/-- What an operator keeps of an output of `tree`.
It keeps its first output.
Of a top output it keeps the leaves and the root. -/
def OperatorState.keep (operator : OperatorState C) (output : Option TreeOutput) : Tree →
    OperatorState C
  | .top => { operator with top := operator.top <|> match output with
      | some (.top tree leaves) => some ⟨leaves, tree.root⟩
      | _ => none }
  | .bottom b =>
      { operator with bottom :=
          Function.update operator.bottom b (operator.bottom b <|> match output with
      | some (.bottom tree) => some tree
      | _ => none) }

/-- The opened top tree that the game records for an operator after a run of `tree`. -/
def recordTop (recorded : Option Tsig.TopTree) (held : Option HeldTop)
    (output : Option TreeOutput) :
    Tree → Option Tsig.TopTree
  | .top => match held, output with
      | none, some (.top tree _) => some tree
      | _, _ => recorded
  | .bottom _ => recorded

/-! ## The runs of the trees -/

/-- A test of the honest outputs after a run of a tree, before its vote. -/
abbrev TreeMonitor (hs : OracleSpec ι) (C : Committee) :=
  (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option TreeOutput) → OracleComp
      (unifSpec + hs) Bool

/-- The monad of the game after the seed generation. -/
abbrev RealM (C : Committee) (σ : Type) (m : Type → Type) := StateT (RealState C σ) m

/-- The state after a run of `tree` with the outputs `outputs`, the answer `bad` of the monitor
before the vote and the vote `ok`.
Each operator keeps its first output that a vote keeps.
The flag records the monitor on the outputs before the vote and a split after it. -/
def afterRun {σ : Type} (D : Coalition C) (s : RealState C σ) (state : σ)
    (outputs : C.Party → Option TreeOutput)
    (bad ok : Bool) (tree : Tree) : RealState C σ :=
  ⟨state, fun i => (s.operators i).keep (committed ok outputs i) tree,
    fun i => recordTop (s.topOutput i) (s.operators i).top (committed ok outputs i) tree,
    Function.update s.runs tree (s.runs tree + 1), s.closed, s.flag || bad || split D
        (committed ok outputs), s.log⟩

variable (Ro : Roles hs m) (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits)
    (settings : Settings)
  (D : Coalition C) (runLimit : ℕ) (program : C.Party → OperatorState C → Tree → PartyM hs C E
      RealSpec TreeOutput)

/-! ## The games -/

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The empty coalition. -/
def noCoalition : Coalition C := ⟨∅, by simp⟩

/-- The adversary of an honest run on the network.
It sends nothing. -/
def honestNet : NetAdversary hs C E := ⟨Unit, pure (), fun _ _ => pure ((), fun _ _ => none)⟩

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- The probability that a game outputs `true` when its hash oracles are lazy from `cache`. -/
def accepts (cache : hs.QueryCache) (game : OracleComp (unifSpec + hs) Bool) : ℝ :=
  (Pr{let b ← runIn (lazyFrom cache) game}[b = true]).toReal

end ThresholdLeanXmss.Dkg

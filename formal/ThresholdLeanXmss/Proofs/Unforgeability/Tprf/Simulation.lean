module

public import ThresholdLeanXmss.Proofs.Correctness.Statement
public import EthLib.Cryptography.Proofs.HashSig.Permutation

/-!
# The simulation claim of the threshold PRF

The threshold PRF of PRAWNS, Section 5, as `doc/sign.md` adapts it, in the random-oracle model.

- The real experiment is `G^tprf` of PRAWNS, Figure 1, with `value` in the place of `OChallenge`.
- `value x` gives `F(msk, x)` at each point, with no condition.
- In the ideal experiment `value` is a random function `f`.
- One fixed simulator answers the tagged hash calls, the corruptions and the shares.
- The simulator reads `f(x)` only at an exposed point, and it has no access to the random oracle.
- With `oneContext`, a point has one evaluation context, as a leaf index has one message in the signing.

## The adaptations of PRAWNS

| Part of the statement | Source |
| --- | --- |
| `Log.Exposed`, with `D` and `Q[x, ec]` | PRAWNS, Definition 2.2 and Figure 1 |
| The quorum `J` as an argument of a share, beside the context | PRAWNS, Section 4 |
| The terms, `L_i`, `F` and the masks of `Eval'` | PRAWNS, Section 5.1 |
| `n = 2t - 1`, one key `K_ij` for each unordered pair, two tags | The note and `doc/sign.md`, Sections 1.2 and 2.1 |
| One context for each point (`oneContext`) | `doc/sign.md`, Section 4.1. PRAWNS, Figure 3, has one message for each operator |
| The corruption stops at `t - 1` operators | The condition `f < t` of PRAWNS, Section 2. The refusal has no source |
| A refused query has the answer `none` and changes no log | No source |
| The message of 32 bytes as the context | `doc/sign.md`, Section 1.1 |
| `F` and the masks as one hash on tagged bytes, cut to 16 bytes | `doc/sign.md`, Section 2.1. PRAWNS has a PRF and a random oracle |
| The four bytes of a quorum | The Rust code. No source in a paper |
| Only the tagged hash calls of the distinguisher count | No source |
| `value` with no condition, also before an exposure | No source |
| The read of `f` under the log after the query | No source. Figure 1 has the condition, and it has no oracle for a simulator |
| One fixed online simulator in the place of two games | No source as a statement. The framework is the simulation framework of Canetti 2000 |
| The corruption answer with no public parameter | No source |
| One charge `simulationError` for the two experiments | No source. PRAWNS, Theorem 5.1, has the loss `2 * C(n, t - 1) * eps` by a guess |

PRAWNS, Theorem 5.1, does not give this claim. One fixed online simulator answers tagged hashes and
accepted share and corruption requests. `value` has no condition, and the simulator gets no answer
of a call to `value`. A later exposure of the point gives the simulator the read of `f`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput queryLanes)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4 digestEquiv)
open EthLib.Base (listEquivByteArray)
open Tsig (Point Hash Keys lanes4 prfInput)

variable {C : Committee}

/-! ## The keys -/

/-- `msk` of `KeyGen'` of PRAWNS, Section 5.1, namely one seed for each term and one key for each
pair. -/
structure MasterKey (C : Committee) where
  seeds : C.Term → Seed
  pairKeys : C.Pair → Seed

/-- `sk'_i`, the answer to a corruption. It has the seeds of the held terms and the pair keys of one
operator, and it has no public parameter. -/
structure OperatorKeys (C : Committee) where
  seed : C.Term → Seed
  pairKey : C.Party → Seed

/-- The keys of operator `i`. A term that `i` does not hold has the zero seed. -/
def MasterKey.keys (master : MasterKey C) (i : C.Party) : OperatorKeys C :=
  ⟨fun T => if i ∈ C.holders T then master.seeds T else ⟨0, 0, 0, 0⟩,
    fun j => if h : j = i then ⟨0, 0, 0, 0⟩ else master.pairKeys (C.pairOf i j (Ne.symm h))⟩

/-- The keys of an operator of the signing, with the public parameter `P` of the dealer. -/
def OperatorKeys.withParam (keys : OperatorKeys C) (publicParam : PublicParam) : Keys C :=
  ⟨publicParam, keys.seed, keys.pairKey⟩

/-- `Eval'` of PRAWNS, Section 5.1, as `Tsig.eval`. It does not read the public parameter. -/
def evalShare {m : Type → Type} [Monad m] (hash : Hash C m) (keys : OperatorKeys C) (i : C.Party)
    (J : C.Quorum) (x : Point) (ec : Message) : m Digest :=
  Tsig.eval hash (keys.withParam ⟨0, 0⟩) i J x ec

/-- A uniform master key, as `Tsig.dealerKeyGen` samples it. -/
def sampleMasterKey : ProbComp (MasterKey C) := do
  let seeds ← $ᵗ (C.Term → BitVec 256)
  let pairKeys ← $ᵗ (C.Pair → BitVec 256)
  return ⟨fun T => lanes4 (seeds T), fun p => lanes4 (pairKeys p)⟩

/-! ## The queries and the log -/

/-- A query of the threshold PRF experiment, adapted from PRAWNS, Figure 1. -/
inductive Request (C : Committee)
  | corrupt (i : C.Party)
  | eval (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message)
  | value (x : Point)

/-- The answer to each query. A refused query has no answer. -/
def RequestSpec (C : Committee) : OracleSpec (Request C)
  | .corrupt _ => Option (OperatorKeys C)
  | .eval .. => Option Digest
  | .value _ => Digest

/-- `D` and `Q[x, ec]` of PRAWNS, Figure 1, and the first evaluation context of each point. -/
structure Log (C : Committee) where
  corrupt : Finset C.Party
  queried : Point → Message → Finset C.Party
  context : Point → Option Message

/-- The log at the start. -/
def Log.empty : Log C := ⟨∅, fun _ _ => ∅, fun _ => none⟩

/-- A point with `t` shares under one context (PRAWNS, Figure 1, `OChallenge`, line 1). -/
def Log.Exposed (log : Log C) (x : Point) : Prop :=
  ∃ ec, C.t ≤ (log.corrupt ∪ log.queried x ec).card

/-- The log after a query, or nothing for a refused query. A corruption stops at `t - 1` operators.
A corrupt operator or an operator outside the quorum gives no share. With `oneContext`, a point
gives no share under a second evaluation context. -/
def Log.step (oneContext : Bool) (log : Log C) : Request C → Option (Log C)
  | .corrupt i =>
      if C.t - 1 < (insert i log.corrupt).card then none else some { log with corrupt := insert i log.corrupt }
  | .eval i J x ec =>
      if i ∈ log.corrupt ∨ i ∉ J.1 ∨ (oneContext = true ∧ (log.context x).any (· ≠ ec)) then none
      else
        let shares := Function.update (log.queried x) ec (insert i (log.queried x ec))
        some { log with
          queried := Function.update log.queried x shares
          context := Function.update log.context x (some ((log.context x).getD ec)) }
  | .value _ => some log

/-! ## The real experiment -/

/-- `H` of leanXMSS on whole lanes, as one query to the random oracle on bytes. -/
def lanesRom (input : Array UInt64) : OracleComp (unifSpec + HashSpec) Lanes4 :=
  liftM (queryLanes input : OracleComp HashSpec _)

/-- The hash calls of the threshold signing, each as one query to the random oracle on bytes. -/
def hashRom (C : Committee) : Hash C (OracleComp (unifSpec + HashSpec)) :=
  Hash.ofBytes lanesRom fun input => digestEquiv <$> liftM (HashSpec.query (listEquivByteArray.symm input))

/-- The real answers, by `Eval'` and by `F` of the scheme. -/
def realStep (oneContext : Bool) (master : MasterKey C) (log : Log C) :
    (request : Request C) → OracleComp (unifSpec + HashSpec) (RequestSpec C request × Log C)
  | .corrupt i =>
      match log.step oneContext (.corrupt i) with
      | none => pure (none, log)
      | some next => pure (some (master.keys i), next)
  | .eval i J x ec =>
      match log.step oneContext (.eval i J x ec) with
      | none => pure (none, log)
      | some next => do
          let share ← evalShare (hashRom C) (master.keys i) i J x ec
          pure (some share, next)
  | .value x => do
      let value ← Tsig.F (hashRom C) master.seeds x
      pure (value, log)

/-- The oracles of a distinguisher, namely coins, the hash and the threshold PRF. -/
abbrev DistinguisherSpec (C : Committee) := (unifSpec + HashSpec) + RequestSpec C

/-- The real experiment. -/
def realExperiment (oneContext : Bool) (distinguisher : OracleComp (DistinguisherSpec C) Bool) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let master ← (liftM (sampleMasterKey (C := C)) : OracleComp (unifSpec + HashSpec) _)
  let oracle : QueryImpl (RequestSpec C) (StateT (Log C) (OracleComp (unifSpec + HashSpec))) :=
    fun request => StateT.mk fun log => realStep oneContext master log request
  (simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (StateT (Log C) (OracleComp (unifSpec + HashSpec))) +
    oracle) distinguisher).run' Log.empty

/-! ## The ideal experiment -/

/-- A hash input that starts with the tag of the PRF or with the tag of the mask. No hash call of
leanXMSS has such an input. -/
def Tagged (input : HashInput) : Prop :=
  input.take 32 = Tsig.tag "thlxmss-prf" ∨ input.take 32 = Tsig.tag "thlxmss-mask"

instance : DecidablePred Tagged := fun input =>
  inferInstanceAs (Decidable (input.take 32 = Tsig.tag "thlxmss-prf" ∨ input.take 32 = Tsig.tag "thlxmss-mask"))

/-- The oracles of a simulator, namely coins and the random function at an exposed point. A
simulator has no access to the random oracle. -/
abbrev SimulatorSpec := unifSpec + (Point →ₒ Option Digest)

/-- A simulator of the threshold PRF. It answers each query when the query comes. -/
structure Simulator (C : Committee) where
  State : Type
  init : ProbComp State
  hash : HashInput → StateT State (OracleComp SimulatorSpec) HashOutput
  corrupt : C.Party → StateT State (OracleComp SimulatorSpec) (OperatorKeys C)
  eval : C.Party → C.Quorum → Point → Message → StateT State (OracleComp SimulatorSpec) Digest

/-- The table of the random function `f` of PRAWNS, Figure 1, sampled at the first read. -/
abbrev Table := Point → Option Digest

/-- `f(x)`. -/
def readTable (x : Point) : StateT Table (OracleComp (unifSpec + HashSpec)) Digest := do
  match (← get) x with
  | some value => pure value
  | none => do
      let value ← (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
      modify fun table => Function.update table x (some (Tsig.lanes2 value))
      pure (Tsig.lanes2 value)

open Classical in
/-- `f(x)` for an exposed point, and nothing for another point. -/
def exposedValue (log : Log C) : QueryImpl (Point →ₒ Option Digest) (StateT Table (OracleComp (unifSpec + HashSpec))) :=
  fun x => if log.Exposed x then some <$> readTable x else pure none

/-- One step of a simulator, with its read access to `f` under the log after the query. -/
def runSimulator {σ α : Type} (log : Log C) (step : StateT σ (OracleComp SimulatorSpec) α) (state : σ) :
    StateT Table (OracleComp (unifSpec + HashSpec)) (α × σ) :=
  simulateQ (QueryImpl.ofLift unifSpec (StateT Table (OracleComp (unifSpec + HashSpec))) +
    exposedValue log) (step.run state)

/-- The ideal answers. `value` is the random function, a hash query with no tag goes to the random
oracle, and the simulator gives the rest. -/
def idealStep (oneContext : Bool) (simulator : Simulator C) (st : Log C × Table × simulator.State) :
    (t : (DistinguisherSpec C).Domain) →
      OracleComp (unifSpec + HashSpec) ((DistinguisherSpec C).Range t × (Log C × Table × simulator.State))
  | .inl (.inl n) => (fun u => (u, st)) <$> liftM ((unifSpec + HashSpec).query (.inl n))
  | .inl (.inr input) =>
      if Tagged input then do
        let ((output, state), table) ← (runSimulator st.1 (simulator.hash input) st.2.2).run st.2.1
        pure (output, st.1, table, state)
      else (fun u => (u, st)) <$> liftM ((unifSpec + HashSpec).query (.inr input))
  | .inr (.corrupt i) =>
      match st.1.step oneContext (.corrupt i) with
      | none => pure (none, st)
      | some next => do
          let ((keys, state), table) ← (runSimulator next (simulator.corrupt i) st.2.2).run st.2.1
          pure (some keys, next, table, state)
  | .inr (.eval i J x ec) =>
      match st.1.step oneContext (.eval i J x ec) with
      | none => pure (none, st)
      | some next => do
          let ((share, state), table) ← (runSimulator next (simulator.eval i J x ec) st.2.2).run st.2.1
          pure (some share, next, table, state)
  | .inr (.value x) => do
      let (value, table) ← (readTable x).run st.2.1
      pure (value, st.1, table, st.2.2)

/-- The ideal experiment. -/
def idealExperiment (oneContext : Bool) (simulator : Simulator C)
    (distinguisher : OracleComp (DistinguisherSpec C) Bool) : OracleComp (unifSpec + HashSpec) Bool := do
  let state ← (liftM simulator.init : OracleComp (unifSpec + HashSpec) _)
  let oracle : QueryImpl (DistinguisherSpec C)
      (StateT (Log C × Table × simulator.State) (OracleComp (unifSpec + HashSpec))) :=
    fun t => StateT.mk fun st => idealStep oneContext simulator st t
  (simulateQ oracle distinguisher).run' (Log.empty, fun _ => none, state)

/-! ## The simulator -/

/-- The state of the simulator, namely its own master key, its table of the tagged hash inputs, the
points with a share, and the points whose terms sum to `f(x)` in the table. -/
structure SimulatorState (C : Committee) where
  master : MasterKey C
  table : HashInput → Option HashOutput
  points : List Point
  completed : List Point

/-- The monad of the simulator. -/
abbrev SimulatorM (C : Committee) := StateT (SimulatorState C) (OracleComp SimulatorSpec)

/-- `f(x)` if `x` is exposed, by the oracle of the simulator. -/
def readValue (x : Point) : SimulatorM C (Option Digest) :=
  (liftM (SimulatorSpec.query (.inr x)) : OracleComp SimulatorSpec _)

/-- A hash value of the table, sampled at the first read. -/
def readHash (input : HashInput) : SimulatorM C HashOutput := do
  match (← get).table input with
  | some output => pure output
  | none => do
      let output ← (liftM ($ᵗ HashOutput : ProbComp _) : OracleComp SimulatorSpec _)
      modify fun st => { st with table := Function.update st.table input (some output) }
      pure output

/-- The hash calls of `F` and of `Eval'` on the table of the simulator. -/
def simulatorHash : Hash C (SimulatorM C) :=
  Hash.ofBytes (fun _ => pure ⟨0, 0, 0, 0⟩) fun input => digestEquiv <$> readHash (listEquivByteArray.symm input)

/-- The oracle answer with the bytes of `value` as its first 16 bytes and with the last 16 bytes of
`rest`. -/
def programmed (value : Digest) (rest : HashOutput) : HashOutput :=
  digestEquiv.symm (Vector.ofFn fun k : Fin 32 => if h : k.val < 16 then value.bytes[k.val] else (digestEquiv rest)[k.val])

/-- The table gets `f(x) = value`. The first term of `x` with no hash value in the table gets the
value that makes the sum of all terms equal to `value`. Each other term gets its hash value
first. -/
def complete (x : Point) (value : Digest) : SimulatorM C Unit := do
  let st ← get
  if x ∈ st.completed then return
  match C.terms.find? fun T => (st.table (listEquivByteArray.symm (prfInput (st.master.seeds T) x))).isNone with
  | none => pure ()
  | some slack => do
      let others ← (C.terms.filter (· ≠ slack)).mapM fun T => (simulatorHash (C := C)).prf (st.master.seeds T) x
      let rest ← (liftM ($ᵗ HashOutput : ProbComp _) : OracleComp SimulatorSpec _)
      let input := listEquivByteArray.symm (prfInput (st.master.seeds slack) x)
      let output := programmed (others.foldl Tsig.xor value) rest
      modify fun st => { st with table := Function.update st.table input (some output) }
  modify fun st => { st with completed := x :: st.completed }

/-- The simulator. It has its own master key and a table for the tagged hash inputs.

- A hash query reads the table.
- A share is `Eval'` on the table. If the point is exposed, the table gets `f(x)` first.
- A corruption gives the keys of the operator. Each point that the corruption exposes gets `f(x)` first. -/
def simulator (C : Committee) : Simulator C where
  State := SimulatorState C
  init := do
    let master ← sampleMasterKey
    return ⟨master, fun _ => none, [], []⟩
  hash := readHash
  corrupt i := do
    (← get).points.forM fun x => do
      match ← readValue x with
      | some value => complete x value
      | none => pure ()
    return (← get).master.keys i
  eval i J x ec := do
    match ← readValue x with
    | some value => complete x value
    | none => modify fun st => { st with points := x :: st.points }
    evalShare simulatorHash ((← get).master.keys i) i J x ec

/-! ## The claim -/

/-- A query of the distinguisher that is a tagged hash call. Only such a call can hold a key. -/
def IsDistinguisherHash (C : Committee) : (DistinguisherSpec C).Domain → Prop
  | .inl (.inr input) => Tagged input
  | _ => False

instance : DecidablePred (IsDistinguisherHash C) := by
  rintro ((_ | _) | _) <;> simp only [IsDistinguisherHash] <;> infer_instance

/-- The error of the simulation for `q` tagged hash calls, namely a call with a hidden key or two
equal keys. -/
def simulationError (C : Committee) (q : ℕ) : ℝ≥0∞ :=
  ((hiddenKeys C * q + hiddenKeys C ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256

/-- A simulator is good if no distinguisher with `q` tagged hash calls gives `true` in the real
experiment more often than in the ideal experiment, up to `simulationError C q`. -/
def Simulates (oneContext : Bool) (simulator : Simulator C) : Prop :=
  ∀ (q : ℕ) (distinguisher : OracleComp (DistinguisherSpec C) Bool),
    IsQueryBoundP distinguisher (IsDistinguisherHash C) q →
      Pr{let b ← runIn (randomOracleModel HashSpec) (realExperiment oneContext distinguisher)}[b = true] ≤
        Pr{let b ← runIn (randomOracleModel HashSpec) (idealExperiment oneContext simulator distinguisher)}[b = true] +
          simulationError C q

/-- The simulation claim. The threshold PRF of PRAWNS, Section 5, with one evaluation context for
each point, is a random function with the fixed online simulator `simulator C`, in the
random-oracle model. -/
def SimulationClaim (C : Committee) : Prop := Simulates true (simulator C)

end ThresholdLeanXmss.Tprf

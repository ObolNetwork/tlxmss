module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Statements
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Stopped

/-!
# The two runners of the coupling

`IdealLeShadow C` compares two runs up to the first alternative opening, and this file fixes them.
The ideal side is the code of `D` with a monitor, and `D` and `R` do not change. The staged side
is the run of `R` with its flag `alternative`. After the stop, the two sides refuse and log each
query to the operators, and coins and hash calls go on.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA IdealKey sampleIdealKey)
open ThresholdLeanXmss.Tprf
open Tsig (Point PublicOutput OperatorSpec SignerState Dealer)

variable {C : Committee}

/-! ## What a runner shows -/

/-- The oracles of a threshold adversary. -/
abbrev AdversarySpec (C : Committee) := (unifSpec + HashSpec) + OperatorSpec C

/-- A program of a threshold adversary with a result of type `α`. -/
abbrev Program (C : Committee) (α : Type) := PublicOutput → OracleComp (AdversarySpec C) α

/-- What a run of a program shows, namely the public outputs, the result, the log of the queries to
the operators, and the first alternative opening with its leaf index and its combined seed. -/
structure Observation (C : Committee) (α : Type) where
  out : PublicOutput
  result : α
  log : QueryLog (OperatorSpec C)
  stop : Option (LeafIndex × Digest)

/-- What a run of an adversary with the check at its end shows. -/
structure Completion (C : Committee) where
  view : View C
  result : Bool
  stop : Option (LeafIndex × Digest)

/-- A run with marks, for each program and for each adversary with the check at the end. A cut of
a run of an adversary is such a program. -/
structure Runner (C : Committee) where
  observe : {α : Type} → Program C α → ProbComp (Observation C α)
  complete : Tsig.Adversary HashSpec C → ProbComp (Completion C)

/-! ## The ideal side: the code of `D` with the monitor -/

/-- The state of the operators of `D` with the monitor. -/
structure MonitorState (C : Committee) where
  signer : SignerState C
  log : QueryLog (OperatorSpec C)
  stop : Option (LeafIndex × Digest)

/-- The monad of the operators of `D` with the monitor. -/
abbrev MonitorM (C : Committee) := StateT (MonitorState C) (OracleComp (DistinguisherSpec C))

/-- The answer of the operators of `D` with no monitor. -/
def answerPlain (publicParam : PublicParam) (request : Tsig.Request C) : MonitorM C (OperatorSpec C request) := do
  let (answer, signer) ← answerWith (hashD C) shareD (keysD publicParam) (← get).signer request
  modify fun st => { st with signer := signer }
  pure answer

/-- The test of the monitor. The combined seed opens the commitment, and it is not the value of `f`
at the randomizer point. -/
def isAlternative (commitment c combined genuine : Digest) : Bool :=
  decide (c = commitment ∧ combined ≠ genuine)

/-- The answer of the operators of `D` with the monitor. A round 2 is the round 2 of `answerWith`
with one step more. After the own share, the monitor reads `f` at the randomizer point by one query
`value`. A combined seed that opens the commitment and is not that value sets `stop`, and the
answer is `none`. -/
def answerMonitored (publicParam : PublicParam) : (request : Tsig.Request C) → MonitorM C (OperatorSpec C request)
  | .corrupt i => answerPlain publicParam (.corrupt i)
  | .tree b => answerPlain publicParam (.tree b)
  | .round1 i J leafIndex message => answerPlain publicParam (.round1 i J leafIndex message)
  | .round2 i J leafIndex message parts => do
      let st := (← get).signer
      if i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message then pure none else do
        let (tree, signer) ← (Tsig.bottomOnce (hashD C) st (Tsig.treeOf leafIndex) : OracleComp (DistinguisherSpec C) _)
        modify fun st => { st with signer := signer }
        match tree with
        | none => pure none
        | some tree => do
            let own ← shareD i J (.randomizer .bottom leafIndex) message
            let combined := Tsig.combine J (Function.update parts i own)
            let c ← (Tsig.commitment (hashD C) signer.dealer.publicParam leafIndex combined :
              OracleComp (DistinguisherSpec C) Digest)
            let genuine ← (askB (.value (.randomizer .bottom leafIndex)) : OracleComp (DistinguisherSpec C) Digest)
            if isAlternative tree.commitments[Tsig.keyOf leafIndex] c combined genuine then do
              modify fun st => { st with stop := some (leafIndex, combined) }
              pure none
            else
              (signRound2With (hashD C) (fun x => shareD i J x message) signer.dealer.publicParam J
                tree.commitments[Tsig.keyOf leafIndex] leafIndex message (Function.update parts i own) :
                  OracleComp (DistinguisherSpec C) _)

/-- The operators of `D` with the monitor and the log. After the stop they refuse each query. -/
def operatorMonitored (publicParam : PublicParam) : QueryImpl (OperatorSpec C) (MonitorM C) :=
  fun request => do
    let answer ← if (← get).stop.isSome then pure (refused request) else answerMonitored publicParam request
    modify fun st => { st with log := st.log ++ [⟨request, answer⟩] }
    pure answer

/-- A coin or a hash call of the adversary, as the same query of the distinguisher. -/
def ownMonitored : QueryImpl (unifSpec + HashSpec) (MonitorM C) :=
  fun t => (liftM ((DistinguisherSpec C).query (.inl t)) : OracleComp (DistinguisherSpec C) _)

/-- The dealer of `D` for the public parameter `P`, and a program with the operators of `D` and the
monitor. `runD A` is this run with a uniform `P`, with `A.main` and with no monitor. -/
def runMonitored {α : Type} (publicParam : PublicParam) (program : Program C α) :
    OracleComp (DistinguisherSpec C) (Dealer C × α × MonitorState C) := do
  let top ← Tsig.topTree (hashD C) publicParam (valueSeeds C)
  let dealer : Dealer C := ⟨publicParam, valueSeeds C, fun _ => ⟨0, 0, 0, 0⟩, top⟩
  let run : MonitorM C α :=
    simulateQ (ownMonitored (C := C) + operatorMonitored (C := C) publicParam) (program (dealerOut dealer))
  let x ← run.run ⟨⟨dealer, ∅, fun _ => none, fun _ => none⟩, [], none⟩
  pure (dealer, x.1, x.2)

/-- The run of an adversary with the monitor, and then `checkD`. -/
def completeMonitored (publicParam : PublicParam) (A : Tsig.Adversary HashSpec C) :
    OracleComp (DistinguisherSpec C) (Completion C) := do
  let x ← runMonitored publicParam A.main
  let run : DRun C := ⟨x.1, x.2.1, x.2.2.log⟩
  let result ← checkD run
  pure ⟨run.view, result, x.2.2.stop⟩

/-! ## The source of `f` in the ideal experiment -/

/-- A source of the random function `f` of the ideal experiment, with the public parameter `P` of
the dealer. A read of `f` can make hash calls. -/
structure TableSource where
  State : Type
  init : RomComp (PublicParam × State)
  read : Point → StateT State RomComp Digest

/-- The source of the threshold-PRF experiment, namely a uniform `P` and the table that is sampled
at the first read. -/
def lazySource : TableSource where
  State := Table
  init := do
    let publicParam ← (liftM ($ᵗ BitVec 128 : ProbComp _) : RomComp _)
    pure (Tsig.lanes2 publicParam, fun _ => none)
  read := readTable

/-- The table of the masked row entries, for each bottom key and each chain. The last index is
false for position 1 and true for position 2. -/
abbrev RowTable := Fin UInt32.size × Fin V × Bool → BitVec 128

instance : SampleableType RowTable := SampleableType.ofFintype RowTable

/-- The key and the rows that the two sides share. The staged ideal key, the masked row
entries of `cpk`, and the values of `f` at each other point. -/
structure RowState where
  key : IdealKey
  rows : RowTable
  rest : Point → BitVec 128

/-- The start of chain `i` of a key, namely the half `i mod 2` of the start of the pair `i / 2`,
as `chainStarts` cuts it and as `thresholdPrf` packs it. With `RowState`, it is the key interface
of the three hops. -/
def keyStart (key : IdealKey) (layer : Layer) (e : UInt32) (i : Fin V) : Digest :=
  halfOf ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
    (key.start layer e ⟨i.val / 2, by have := i.isLt; simp only [V] at *; omega⟩)

/-- `f(x)` from the shared key and rows, the row interface of the three hops. -/
def rowRead (st : RowState) : Point → RomComp Digest
  -- A randomizer point is the seed of the staged key.
  | .randomizer layer e => pure (st.key.seed layer e)
  | .chain layer e i mu =>
      -- Position 0 of a chain is the start of the staged key.
      if mu.val = 0 then pure (keyStart st.key layer e i)
      -- Position 1 or 2 of a bottom chain is the saved row entry plus the chain value there, as
      -- `Tsig.unmask` reads it from a signature. The chain value needs hash calls.
      else if layer = .bottom ∧ mu.val ≤ 2 then do
        let y₁ ← chainStep lanesRom st.key.publicParam .bottom e i ⟨0, by decide⟩ (keyStart st.key .bottom e i)
        if mu.val = 1 then pure (Tsig.xor (Tsig.lanes2 (st.rows (e.toFin, i, false))) y₁)
        else do
          let y₂ ← chainStep lanesRom st.key.publicParam .bottom e i ⟨1, by decide⟩ y₁
          pure (Tsig.xor (Tsig.lanes2 (st.rows (e.toFin, i, true))) y₂)
      -- Each other point has its value of `rest`.
      else pure (Tsig.lanes2 (st.rest (.chain layer e i mu)))

/-- The source of the staged side, namely `P` of the staged ideal key and `rowRead`. -/
def rowSource : TableSource where
  State := RowState
  init := do
    let key ← (liftM sampleIdealKey : RomComp _)
    let rows ← (liftM ($ᵗ RowTable : ProbComp _) : RomComp _)
    let rest ← (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _)
    pure (key.publicParam, ⟨key, rows, rest⟩)
  read x := StateT.mk fun st => (fun value => (value, st)) <$> rowRead st x

/-! ## The ideal experiment over a source -/

open Classical in
/-- `exposedValue` over a source. -/
def exposedOver (source : TableSource) (log : Log C) :
    QueryImpl (Point →ₒ Option Digest) (StateT source.State RomComp) :=
  fun x => if log.Exposed x then some <$> source.read x else pure none

/-- `runSimulator` for `simulator C` over a source. -/
def runSimulatorOver (source : TableSource) {α : Type} (log : Log C)
    (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) (state : SimulatorState C) :
    StateT source.State RomComp (α × SimulatorState C) :=
  simulateQ (QueryImpl.ofLift unifSpec (StateT source.State RomComp) + exposedOver source log) (step.run state)

/-- `idealStep true (simulator C)` over a source. -/
def idealStepOver (source : TableSource) (st : Log C × source.State × SimulatorState C) :
    (t : (DistinguisherSpec C).Domain) →
      RomComp ((DistinguisherSpec C).Range t × (Log C × source.State × SimulatorState C))
  | .inl (.inl n) => (fun u => (u, st)) <$> liftM ((unifSpec + HashSpec).query (.inl n))
  | .inl (.inr input) =>
      if Tagged input then do
        let ((output, state), table) ← (runSimulatorOver source st.1 ((simulator C).hash input) st.2.2).run st.2.1
        pure (output, st.1, table, state)
      else (fun u => (u, st)) <$> liftM ((unifSpec + HashSpec).query (.inr input))
  | .inr (.corrupt i) =>
      match st.1.step true (.corrupt i) with
      | none => pure (none, st)
      | some next => do
          let ((keys, state), table) ← (runSimulatorOver source next ((simulator C).corrupt i) st.2.2).run st.2.1
          pure (some keys, next, table, state)
  | .inr (.eval i J x ec) =>
      match st.1.step true (.eval i J x ec) with
      | none => pure (none, st)
      | some next => do
          let ((share, state), table) ← (runSimulatorOver source next ((simulator C).eval i J x ec) st.2.2).run st.2.1
          pure (some share, next, table, state)
  | .inr (.value x) => do
      let (value, table) ← (source.read x).run st.2.1
      pure (value, st.1, table, st.2.2)

/-- The ideal threshold-PRF experiment with `simulator C` over a source, for a distinguisher that
gets the public parameter of the source. -/
def idealOver (source : TableSource) {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) :
    RomComp α := do
  let state ← (liftM (simulator C).init : RomComp _)
  let (publicParam, table) ← source.init
  let oracle : QueryImpl (DistinguisherSpec C) (StateT (Log C × source.State × SimulatorState C) RomComp) :=
    fun t => StateT.mk fun st => idealStepOver source st t
  (simulateQ oracle (body publicParam)).run' (Log.empty, table, state)

/-- The ideal runner over a source, namely the code of `D` with the monitor in the ideal
experiment. -/
def monitorRunner (C : Committee) (source : TableSource) : Runner C where
  observe program := runIn (randomOracleModel HashSpec) (idealOver source fun publicParam =>
    (fun x => ⟨dealerOut x.1, x.2.1, x.2.2.log, x.2.2.stop⟩) <$> runMonitored publicParam program)
  complete A := runIn (randomOracleModel HashSpec) (idealOver source fun publicParam =>
    completeMonitored publicParam A)

/-! ## The staged side: the run of `R` with its flag -/

/-- `runR` for a program. -/
def runRWith {α : Type} (program : Program C α) (pk : PublicKeyA) : OracleComp StagedSpec (α × RState C) := do
  let sim ← (liftM (simulator C).init : OracleComp StagedSpec _)
  let run : RM C α := simulateQ (ownR (C := C) + operatorR (C := C) pk) (program (publicOutput pk))
  run.run (RState.init sim)

/-- What the run of a program with the reduction in the staged game shows. -/
def observeStaged {α : Type} (program : Program C α) : OracleComp (unifSpec + HashSpec) (Observation C α) := do
  let keys ← schemeA.keyGen
  let x ← ((simulateQ (QueryImpl.ofLift (unifSpec + HashSpec)
      (StateT StateA (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA)) (OracleComp (unifSpec + HashSpec)))) +
    SufCma.signingOracle schemeA) (runRWith program keys.1)).run keys.2).run
  pure ⟨publicOutput keys.1, x.1.1.1, x.1.1.2.operatorLog, x.1.1.2.alternative⟩

/-- The staged runner, namely the run of `R` with its flag `alternative` as the stop. Its
completion is `stagedShadow A`. -/
def stagedRunner (C : Committee) : Runner C where
  observe program := runIn (randomOracleModel HashSpec) (observeStaged program)
  complete A := (fun trace => ⟨trace.view, trace.shadow, trace.state.alternative⟩) <$>
    runIn (randomOracleModel HashSpec) (stagedShadow A)

/-! ## Checks -/

/-- The ideal experiment over the source of the threshold-PRF experiment has the steps of the
threshold-PRF experiment. -/
theorem idealStepOver_lazy (st : Log C × Table × SimulatorState C) (t : (DistinguisherSpec C).Domain) :
    idealStepOver lazySource st t = idealStep true (simulator C) st t := by
  rcases t with (n | input) | (i | ⟨i, J, x, ec⟩ | x) <;> rfl

/-- The row of `D` is the saved row. With `f = row ⊕ y` of `rowRead`, the entry `y ⊕ f` of
`chainRow` is the saved row entry. -/
theorem xor_xor_cancel (y f : Digest) : Tsig.xor y (Tsig.xor f y) = f := by
  cases y; cases f
  simp [Tsig.xor]

end ThresholdLeanXmss.Reduction

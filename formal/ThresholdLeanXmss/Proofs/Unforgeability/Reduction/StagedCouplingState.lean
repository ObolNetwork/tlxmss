module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.CouplingControls
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Canonical
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MarkedInduction
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.RealIdentityStep
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayFailed
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling

/-!
# The shared interface of the staged hop

`StagedHop C` compares the code of `D` with the monitor over the row source and the run of `R` in
the staged game. This file fixes the interface of its proof. The common completion is one total
answer function of the hash. The start, query and terminal contracts are couplings `RelTriple` of
VCVio. They couple the two starts, one query step of the two runs, and the two final checks. The
other fields of `Contracts`, for example `lift`, are equations of laws.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling

open OracleComp OracleSpec ENNReal DeterministicSigning
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA IdealKey schemeA sampleIdealKey)
open LeanXmssStaged.CappedChain (KeyFamily)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open Tsig (Point PublicOutput OperatorSpec Dealer BottomTree)

variable {C : Committee}

/-! ## The common completion -/

/-- The answers of the common completion, one for each input of the hash. The two sides run under
the same answers, so a staged lane call, a threshold lane call and an untagged query of the
adversary at equal bytes have one answer. -/
abbrev Answers := QueryImpl HashSpec Id

/-- The oracles of the games under the answers. The cache records the inputs that a run asks. -/
def answersImpl (answers : Answers) : QueryImpl (unifSpec + HashSpec) (StateT HashSpec.QueryCache ProbComp) :=
  unifFwdImpl HashSpec +
    QueryImpl.withCaching (spec := HashSpec) (m := ProbComp) fun input => pure (Id.run (answers input))

/-- A computation of the games under the answers from a cache. Each contract uses this one
definition. -/
def answersRun (answers : Answers) {α : Type} (oa : RomComp α) (cache : HashSpec.QueryCache) :
    ProbComp (α × HashSpec.QueryCache) :=
  (simulateQ (answersImpl answers) oa).run cache

/-- A game under the answers, from the empty cache. -/
def runAnswers (answers : Answers) {α : Type} (oa : RomComp α) : ProbComp α :=
  Prod.fst <$> answersRun answers oa ∅

/-- Two games that give two events with one chance under each answer function give them with one
chance on the random oracle. -/
def CompletionLift : Prop :=
  ∀ (α β : Type) (x : RomComp α) (y : RomComp β) (p : α → Prop) (q : β → Prop),
    (∀ answers : Answers, Pr{let z ← runAnswers answers x}[p z] = Pr{let z ← runAnswers answers y}[q z]) →
      Pr{let z ← runIn (randomOracleModel HashSpec) x}[p z] = Pr{let z ← runIn (randomOracleModel HashSpec) y}[q z]

/-- A run under the answers is a run on the random oracle. From a cache that agrees with the
answers, each result is a result on the random oracle. The cache after it agrees with the
answers. -/
def AnswersSupport : Prop :=
  ∀ (answers : Answers) (α : Type) (oa : RomComp α) (cache : HashSpec.QueryCache), cache.AgreesWithFn answers →
    ∀ z ∈ support (answersRun answers oa cache), z ∈ support (romRun oa cache) ∧ z.2.AgreesWithFn answers

/-! ## The rows at the first read -/

/-- The pads of one bottom tree, as `treeR` samples them. The last index is false for position 1 and
true for position 2. -/
abbrev PadSlice := Fin (2 ^ LAYER_HEIGHT) × Fin V × Bool → BitVec 128

/-- The row table that has the pads of one bottom tree at each bottom key. -/
def padRows (slice : PadSlice) : RowTable :=
  fun x => slice (⟨x.1.val % 2 ^ LAYER_HEIGHT, Nat.mod_lt _ (by decide)⟩, x.2.1, x.2.2)

/-- The key, the pads of each bottom tree with a read, and the values of `f` at each other point. -/
structure DeferredState where
  key : IdealKey
  rows : Fin (2 ^ LAYER_HEIGHT) → Option PadSlice
  rest : Point → BitVec 128

/-- `rowRead` with the pads of a bottom tree sampled at the first read of position 1 or 2 in it. -/
def deferredRead : Point → StateT DeferredState RomComp Digest
  | .chain .bottom e i mu => do
      let st ← get
      if 0 < mu.val ∧ mu.val ≤ 2 then do
        let slice ← match st.rows (Tsig.treeOf e) with
          | some slice => pure slice
          | none => do
              let slice ← (liftM ($ᵗ PadSlice : ProbComp _) : RomComp _)
              set { st with rows := Function.update st.rows (Tsig.treeOf e) (some slice) }
              pure slice
        (rowRead ⟨st.key, padRows slice, st.rest⟩ (.chain .bottom e i mu) : RomComp _)
      else (rowRead ⟨st.key, fun _ => 0, st.rest⟩ (.chain .bottom e i mu) : RomComp _)
  | x => do
      let st ← get
      (rowRead ⟨st.key, fun _ => 0, st.rest⟩ x : RomComp _)

/-- The source of the coupling, namely `rowSource` with the pads of each bottom tree at the first
read. -/
def deferredSource : TableSource where
  State := DeferredState
  init := do
    let key ← (liftM sampleIdealKey : RomComp _)
    let rest ← (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _)
    pure (key.publicParam, ⟨key, fun _ => none, rest⟩)
  read := deferredRead

/-- The code of `D` with the monitor has one law on the row table of the start and on the pads of
the first read. This is the hop from `rowSource` to `deferredSource`. -/
def RowsDeferred (C : Committee) : Prop :=
  (monitorRunner C rowSource).Agrees (monitorRunner C deferredSource)

/-! ## The two runs -/

/-- The state of the left side, namely the operators of `D` with the monitor, the state of the ideal
experiment, and the record of the asked hash inputs. -/
structure LeftWorld (C : Committee) where
  monitor : MonitorState C
  ideal : Log C × DeferredState × SimulatorState C
  cache : HashSpec.QueryCache

/-- The log of the threshold-PRF experiment on the left side. -/
abbrev LeftWorld.log (s : LeftWorld C) : Log C := s.ideal.1

/-- The key and the pads of the left side. -/
abbrev LeftWorld.table (s : LeftWorld C) : DeferredState := s.ideal.2.1

/-- The state of the simulator on the left side. -/
abbrev LeftWorld.sim (s : LeftWorld C) : SimulatorState C := s.ideal.2.2

/-- The ideal experiment over `deferredSource`, as `idealOver` runs it. -/
def idealImpl : QueryImpl (DistinguisherSpec C) (StateT (Log C × DeferredState × SimulatorState C) RomComp) :=
  fun t => StateT.mk fun st => idealStepOver deferredSource st t

/-- The run of the left side, namely a step of the code of `D` with the monitor in the ideal
experiment under the answers. -/
def leftRun (answers : Answers) {α : Type} (m : MonitorM C α) (s : LeftWorld C) : ProbComp (α × LeftWorld C) :=
  (fun z => (z.1.1.1, ⟨z.1.1.2, z.1.2, z.2⟩)) <$>
    answersRun answers ((simulateQ idealImpl (m.run s.monitor)).run s.ideal) s.cache

/-- The run of the right side, namely `StagedRun.runW` under the answers. -/
def rightRun (answers : Answers) {α : Type} (m : RM C α) (w : StagedRun.World C) : ProbComp (α × StagedRun.World C) :=
  (fun z => (z.1.1.1.1, ⟨z.1.1.1.2, z.1.1.2, w.log ++ z.1.2, z.2⟩)) <$>
    answersRun answers ((simulateQ signerImpl (m.run w.r)).run w.signer).run w.cache

theorem leftRun_pure (answers : Answers) {α : Type} (a : α) (s : LeftWorld C) :
    leftRun answers (pure a : MonitorM C α) s = pure (a, s) := by
  simp [leftRun, answersRun]

theorem leftRun_bind (answers : Answers) {α β : Type} (m : MonitorM C α) (f : α → MonitorM C β) (s : LeftWorld C) :
    leftRun answers (m >>= f) s = leftRun answers m s >>= fun z => leftRun answers (f z.1) z.2 := by
  simp [leftRun, answersRun]

theorem rightRun_pure (answers : Answers) {α : Type} (a : α) (w : StagedRun.World C) :
    rightRun answers (pure a : RM C α) w = pure (a, w) := by
  simp [rightRun, answersRun]

theorem rightRun_bind (answers : Answers) {α β : Type} (m : RM C α) (f : α → RM C β) (w : StagedRun.World C) :
    rightRun answers (m >>= f) w = rightRun answers m w >>= fun z => rightRun answers (f z.1) z.2 := by
  simp [rightRun, answersRun, List.append_assoc]

/-- A query of the adversary on the left side. -/
def leftImpl (answers : Answers) (publicParam : PublicParam) :
    QueryImpl (AdversarySpec C) (StateT (LeftWorld C) ProbComp) :=
  fun t => StateT.mk fun s =>
    leftRun answers ((ownMonitored (C := C) + operatorMonitored (C := C) publicParam) t) s

/-- A query of the adversary on the right side. -/
def rightImpl (answers : Answers) (pk : PublicKeyA) : QueryImpl (AdversarySpec C) (StateT (StagedRun.World C) ProbComp) :=
  fun t => StateT.mk fun w => rightRun answers ((ownR (C := C) + operatorR (C := C) pk) t) w

/-- The run of a program of the adversary on the left side is the run of its queries. -/
theorem leftRun_simulateQ (answers : Answers) (publicParam : PublicParam) {α : Type}
    (oa : OracleComp (AdversarySpec C) α) (s : LeftWorld C) :
    leftRun answers (simulateQ (ownMonitored (C := C) + operatorMonitored (C := C) publicParam) oa) s =
      (simulateQ (leftImpl answers publicParam) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp [leftRun_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, leftRun_bind]
    exact bind_congr fun z => ih z.1 z.2

/-- The run of a program of the adversary on the right side is the run of its queries. -/
theorem rightRun_simulateQ (answers : Answers) (pk : PublicKeyA) {α : Type}
    (oa : OracleComp (AdversarySpec C) α) (w : StagedRun.World C) :
    rightRun answers (simulateQ (ownR (C := C) + operatorR (C := C) pk) oa) w =
      (simulateQ (rightImpl answers pk) oa).run w := by
  induction oa using OracleComp.inductionOn generalizing w with
  | pure a => simp [rightRun_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, rightRun_bind]
    exact bind_congr fun z => ih z.1 z.2

/-- The start of the left side, namely the start of the simulator, the key with no pads, and the top
tree of the dealer of `D`. -/
def leftStart (answers : Answers) : ProbComp (LeftWorld C) :=
  (fun z =>
    let dealer : Dealer C := ⟨z.1.1.1, valueSeeds C, fun _ => ⟨0, 0, 0, 0⟩, z.1.1.2⟩
    ⟨⟨⟨dealer, ∅, fun _ => none, fun _ => none⟩, [], none⟩, z.1.2, z.2⟩) <$>
  answersRun answers (do
    let sim ← (liftM (simulator C).init : RomComp _)
    let start ← deferredSource.init
    let x ← (simulateQ idealImpl (Tsig.topTree (hashD C) start.1 (valueSeeds C))).run (Log.empty, start.2, sim)
    pure ((start.1, x.1), x.2)) ∅

/-- The start of the right side, namely the key generation of `schemeA` and the start of the
simulator. -/
def rightStart (answers : Answers) : ProbComp (PublicKeyA × StagedRun.World C) :=
  (fun z => (z.1.1, ⟨RState.init z.1.2.1.1, z.1.2.1.2, z.1.2.2, z.2⟩)) <$> answersRun answers (startRun C) ∅

/-- What the run of a program shows on the left side. -/
def leftObserve (answers : Answers) {α : Type} (program : Program C α) : ProbComp (Observation C α) := do
  let start ← leftStart answers
  let dealer := start.monitor.signer.dealer
  let z ← (simulateQ (leftImpl answers dealer.publicParam) (program (dealerOut dealer))).run start
  pure ⟨dealerOut dealer, z.1, z.2.monitor.log, z.2.monitor.stop⟩

/-- What the run of a program shows on the right side. -/
def rightObserve (answers : Answers) {α : Type} (program : Program C α) : ProbComp (Observation C α) := do
  let start ← rightStart answers
  let z ← (simulateQ (rightImpl answers start.1) (program (publicOutput start.1))).run start.2
  pure ⟨publicOutput start.1, z.1, z.2.r.operatorLog, z.2.r.alternative⟩

/-- `checkD` on the left side. -/
def leftCheck (answers : Answers) (dealer : Dealer C) (forgery : Tsig.Forgery) (s : LeftWorld C) : ProbComp Bool :=
  Prod.fst <$> leftRun answers (liftM (checkD ⟨dealer, forgery, s.monitor.log⟩) : MonitorM C Bool) s

/-- The verification of the staged game and the signature of the staged signer for the threshold
forgery, as `stagedShadow` computes them after the run. -/
def rightCheck (answers : Answers) (pk : PublicKeyA) (forgery : Tsig.Forgery) (w : StagedRun.World C) :
    ProbComp (Bool × Option Signature) :=
  Prod.fst <$> answersRun answers (do
    let output := outputR (forgery, w.r)
    let verified ← schemeA.verify pk output.message output.signature
    let canonical ← (liftM (Internal.signWithTrials Unforgeability.H (w.signer.key.prf Unforgeability.H)
      w.signer.secretKey forgery.signature.leafIndex forgery.message (hashTrials Unforgeability.H)) :
        OracleComp (unifSpec + HashSpec) _)
    pure (verified, canonical.1.toOption)) w.cache

/-- The run of an adversary with the check at its end on the left side. -/
def leftComplete (answers : Answers) (A : Tsig.Adversary HashSpec C) : ProbComp (Completion C) := do
  let start ← leftStart answers
  let dealer := start.monitor.signer.dealer
  let z ← (simulateQ (leftImpl answers dealer.publicParam) (A.main (dealerOut dealer))).run start
  let result ← leftCheck answers dealer z.1 z.2
  pure ⟨⟨dealerOut dealer, z.1, z.2.monitor.log⟩, result, z.2.monitor.stop⟩

/-- The completion that a staged run shows. -/
def completionOf (pk : PublicKeyA) (forgery : Tsig.Forgery) (w : StagedRun.World C) (check : Bool × Option Signature) :
    Completion C :=
  let trace : StagedTrace C := ⟨pk, forgery, w.r, w.log, check.1, check.2⟩
  ⟨trace.view, trace.shadow, w.r.alternative⟩

/-- The run of an adversary with the check at its end on the right side. -/
def rightComplete (answers : Answers) (A : Tsig.Adversary HashSpec C) : ProbComp (Completion C) := do
  let start ← rightStart answers
  let z ← (simulateQ (rightImpl answers start.1) (A.main (publicOutput start.1))).run start.2
  let check ← rightCheck answers start.1 z.1 z.2
  pure (completionOf start.1 z.1 z.2 check)

/-- The two runs are the two runners under the answers. These four equations are facts on the
shape of the programs. They have no probability argument. -/
structure Shapes (C : Committee) : Prop where
  leftObserve : ∀ (answers : Answers) {α : Type} (program : Program C α) (p : Observation C α → Prop),
    Pr{let z ← runAnswers answers (idealOver deferredSource fun publicParam =>
      (fun x => (⟨dealerOut x.1, x.2.1, x.2.2.log, x.2.2.stop⟩ : Observation C α)) <$>
        runMonitored publicParam program)}[p z] = Pr{let z ← leftObserve answers program}[p z]
  leftComplete : ∀ (answers : Answers) (A : Tsig.Adversary HashSpec C) (p : Completion C → Prop),
    Pr{let z ← runAnswers answers (idealOver deferredSource fun publicParam => completeMonitored publicParam A)}[p z] =
      Pr{let z ← leftComplete answers A}[p z]
  rightObserve : ∀ (answers : Answers) {α : Type} (program : Program C α) (p : Observation C α → Prop),
    Pr{let z ← runAnswers answers (observeStaged program)}[p z] = Pr{let z ← rightObserve answers program}[p z]
  rightComplete : ∀ (answers : Answers) (A : Tsig.Adversary HashSpec C) (p : Completion C → Prop),
    Pr{let trace ← runAnswers answers (stagedShadow A)}[p ⟨trace.view, trace.shadow, trace.state.alternative⟩] =
      Pr{let z ← rightComplete answers A}[p z]

/-! ## The relation -/

/-- The dealer of `D` for a staged public key. It holds no key. -/
def dealerOf (pk : PublicKeyA) : Dealer C :=
  ⟨pk.publicKey.publicParam, valueSeeds C, fun _ => ⟨0, 0, 0, 0⟩, ⟨pk.topChainEnds, pk.publicKey.root⟩⟩

/-- The part of the relation that holds at each point of a run, also inside a callback of the
simulator. It has the key, the public outputs, the bindings, and the saved trees with their pads. -/
structure Shared (pk : PublicKeyA) (s : LeftWorld C) (w : StagedRun.World C) : Prop where
  /-- The two sides have one ideal key. -/
  key : s.table.key = w.signer.key
  /-- The dealer of `D` has `P` and the top tree of the staged public key. -/
  dealer : s.monitor.signer.dealer = dealerOf pk
  /-- The two sides bind one message at each leaf index. -/
  bound : s.monitor.signer.bound = w.r.bound
  /-- The saved answer to each bottom tree is the full optional tree of `bottomOnce`. -/
  trees : ∀ b, s.monitor.signer.trees b = (w.r.trees b).map (Option.map Prod.fst)
  /-- The saved top seed is the seed of the key. -/
  topSeed : ∀ b (tree : BottomTree) seed, w.r.trees b = some (some (tree, seed)) → seed = w.signer.key.seed .top (UInt32.ofNat b.val)
  /-- The two masked entries of each saved row are the two pads of the left side at that row. -/
  pads : ∀ b (tree : BottomTree) seed, w.r.trees b = some (some (tree, seed)) → ∃ slice, s.table.rows b = some slice ∧
    ∀ k i, (tree.cpk[k][i]).1 = Tsig.lanes2 (slice (k, i, false)) ∧ (tree.cpk[k][i]).2.1 = Tsig.lanes2 (slice (k, i, true))
  /-- A bottom tree with no request has no pads on the left side. So the first build samples them on
  the two sides. -/
  fresh : ∀ b, w.r.trees b = none → s.table.rows b = none
  /-- The saved seed of `opening` is the seed of the key. -/
  openings : ∀ e seed, w.r.openings e = some (some seed) → seed = w.signer.key.seed .bottom e

/-- `Shared` at a cut that can evaluate a hash. The left record also has the answers of the common
completion, so a hit of the left cache gives the answer of the right side. -/
def SharedAt (answers : Answers) (pk : PublicKeyA) (s : LeftWorld C) (w : StagedRun.World C) : Prop :=
  Shared pk s w ∧ s.cache.AgreesWithFn answers

/-- The part of the relation between two steps of the operators. It has the state of the
simulator, the log of the threshold-PRF experiment with its guard context, the log of the operators
and the stop pair. -/
structure Synced (s : LeftWorld C) (w : StagedRun.World C) : Prop where
  sim : s.sim = w.r.sim
  log : s.log = w.r.log
  /-- The guards of the operators of `D` are the guards of the threshold-PRF experiment (the real
  identity). -/
  guard : RealIdentity.LogInv s.monitor.signer.corrupt s.monitor.signer.bound s.log
  operatorLog : s.monitor.log = w.r.operatorLog
  stop : s.monitor.stop = w.r.alternative

/-- The staged public key and the first state of the staged signer, from the key under the
answers. -/
def KeygenUnder (answers : Answers) (key : IdealKey) (pk : PublicKeyA) (initial : StateA) : Prop :=
  evalWithAnswerFn answers (LeanXmssStaged.keyGenFromIdeal Unforgeability.H key) = (pk, initial)

/-- The facts on the staged side at a point of a run where `next` is the log in force and
`pending` is the query in work. -/
structure Inner (answers : Answers) (pk : PublicKeyA) (pending : Pending C) (next : Log C) (w : StagedRun.World C) : Prop where
  /-- The asked inputs have the answers of the common completion. -/
  agrees : w.cache.AgreesWithFn answers
  /-- The log obligations, `logObligations`. -/
  logInv : LogInv pk w
  /-- The replay obligations, `replayObligations`. -/
  replay : ReplayFacts.Replay w
  /-- The saved searches, `FindsAll`. Each saved `find`, also `none`, has the two bindings and is
  an executed search. -/
  findAll : ReplayFailed.FindsAll w
  /-- The staged signer has a first state from the key generation under the answers, and
  `KeyFamily` links it to that state. -/
  family : ∃ initial, KeygenUnder answers w.signer.key pk initial ∧ KeyFamily w.cache initial w.signer
  /-- The content of the pending-query induction. -/
  read : ReadInvariant pending next ⟨false, w.r, w.signer, w.log, w.cache⟩

/-- After a successful `opening`, the staged signer binds the bound message of the reduction. -/
theorem Inner.opened {answers : Answers} {pk : PublicKeyA} {pending : Pending C} {next : Log C}
    {w : StagedRun.World C} (h : Inner answers pk pending next w) (e : LeafIndex) (seed : Digest)
    (hopen : w.r.openings e = some (some seed)) : w.signer.bound e = w.r.bound e :=
  h.findAll.opened_eq e seed hopen

/-- The relation between two queries of the adversary, for the invariant `d` of the pending-query
induction. -/
structure Rel (d : PendingInduction C) (answers : Answers) (pk : PublicKeyA) (s : LeftWorld C) (w : StagedRun.World C) :
    Prop where
  shared : SharedAt answers pk s w
  synced : Synced s w
  inner : Inner answers pk .idle w.r.log w
  /-- The invariant of the pending-query induction between two queries. -/
  pending : d.Inv pk .idle w.r.log ⟨false, w.r, w.signer, w.log, w.cache⟩

/-! ## The contracts -/

section Contracts

variable (d : PendingInduction C)

/-- A step of the two sides from related states returns the same reply and gives the relation
again. -/
def Coupled {α : Type} (answers : Answers) (pk : PublicKeyA) (left : MonitorM C α) (right : RM C α) : Prop :=
  ∀ s w, Rel d answers pk s w →
    RelTriple (leftRun answers left s) (rightRun answers right w) fun a b => a.1 = b.1 ∧ Rel d answers pk a.2 b.2

/-- The contract of one query of the adversary. The left side is the code of `D` with the monitor
and the log, and the right side is `R` with its flag and its log. After a stop, the operator
requests are refused and the own coin and hash calls continue. -/
def QueryContract (t : (AdversarySpec C).Domain) : Prop :=
  ∀ (answers : Answers) (pk : PublicKeyA),
    Coupled d answers pk ((ownMonitored (C := C) + operatorMonitored (C := C) pk.publicKey.publicParam) t)
      ((ownR (C := C) + operatorR (C := C) pk) t)

/-- At the start, the key generation of the two sides gives the relation, so the public outputs
are equal. -/
def StartContract : Prop :=
  ∀ answers : Answers, RelTriple (leftStart (C := C) answers) (rightStart answers) fun a b => Rel d answers b.1 a b.2

/-- In the terminal comparison with no stop, `checkD` on the dealer of `D` gives the Boolean of the
shadow. It is the verification and the test against the signature of the staged signer. -/
def TerminalContract : Prop :=
  ∀ (answers : Answers) (pk : PublicKeyA) (forgery : Tsig.Forgery) (s : LeftWorld C) (w : StagedRun.World C),
    Rel d answers pk s w → w.r.alternative = none →
      RelTriple (leftCheck answers (dealerOf pk) forgery s) (rightCheck answers pk forgery w) fun a b =>
        (completionOf pk forgery w b).result = a

/-- The bottom tree of the operators of `D`, as a round 2 and a `tree` query build it. -/
def bottomMonitored (b : Fin (2 ^ LAYER_HEIGHT)) : MonitorM C (Option BottomTree) := do
  let (tree, signer) ← (Tsig.bottomOnce (hashD C) (← get).signer b : OracleComp (DistinguisherSpec C) _)
  modify fun st => { st with signer := signer }
  pure tree

/-- In the tree contract, `treeR` gives the full optional tree of `bottomOnce`, also for a failed
tree, for a second request and after the staged signer dropped the tree. The top seed is in
`Shared.topSeed`. -/
def BottomContract : Prop :=
  ∀ (answers : Answers) (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) (s : LeftWorld C) (w : StagedRun.World C),
    Rel d answers pk s w →
      RelTriple (leftRun answers (bottomMonitored b) s) (rightRun answers (treeR pk b) w) fun x y =>
        x.1 = y.1.map Prod.fst ∧ Rel d answers pk x.2 y.2

/-- What a read of `f` keeps, namely the operators, the log and the simulator of the left side, and
each field of the reduction but the kept `opening` and `sign`. -/
structure ReadFrame (s s' : LeftWorld C) (w w' : StagedRun.World C) : Prop where
  monitor : s'.monitor = s.monitor
  log : s'.log = s.log
  sim : s'.sim = s.sim
  right : w'.r = { w.r with openings := w'.r.openings, signs := w'.r.signs }

/-- In the shared row read at an exposed point under the log in force, the read of `f` from the key
and the pads is the read of `R` from the staged signer. The point is the randomizer point, or a
selected chain point with the chain value of `sign` and the saved row. -/
def ReadContract (C : Committee) : Prop :=
  ∀ (answers : Answers) (pk : PublicKeyA) (pending : Pending C) (next : Log C) (x : Point)
    (s : LeftWorld C) (w : StagedRun.World C),
    SharedAt answers pk s w → Inner answers pk pending next w → next.Exposed x →
      RelTriple (leftRun answers (liftM (askB (C := C) (.value x)) : MonitorM C Digest) s) (rightRun answers (readF x) w)
        fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ ReadFrame s a.2 w b.2

/-- A step of the simulator on the left side under a log, as `idealStepOver` runs it for a share,
for a corruption and for a tagged hash call. -/
def leftSim (answers : Answers) {α : Type} (next : Log C)
    (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) (s : LeftWorld C) : ProbComp (α × LeftWorld C) :=
  (fun z => (z.1.1.1, ⟨s.monitor, (next, z.1.2, z.1.1.2), z.2⟩)) <$>
    answersRun answers ((runSimulatorOver deferredSource next step s.sim).run s.table) s.cache

/-- In the step of the one simulator, a step under the log in force from one state of the
simulator gives the same result and the same state on the two sides. Each read of the step is a
`ReadContract`. -/
def SimulatorContract : Prop :=
  ∀ (answers : Answers) (pk : PublicKeyA) (pending : Pending C) (next : Log C) (α : Type)
    (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) (s : LeftWorld C) (w : StagedRun.World C),
    SharedAt answers pk s w → Inner answers pk pending next w →
    d.Inv pk pending next ⟨false, w.r, w.signer, w.log, w.cache⟩ → s.sim = w.r.sim →
      RelTriple (leftSim answers next step s) (rightRun answers (runSim next step) w) fun a b =>
        a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ a.2.sim = b.2.r.sim ∧ b.2.r.log = next ∧
          b.2.r = { w.r with sim := b.2.r.sim, log := next, openings := b.2.r.openings, signs := b.2.r.signs }

/-- The facts of the staged side hold after each query. The coupling of a query then needs only
`SharedAt` and `Synced`. -/
def InnerStep : Prop :=
  ∀ (answers : Answers) (pk : PublicKeyA) (t : (AdversarySpec C).Domain) (w : StagedRun.World C),
    Inner answers pk .idle w.r.log w → d.Inv pk .idle w.r.log ⟨false, w.r, w.signer, w.log, w.cache⟩ →
      ∀ z ∈ support (rightRun answers ((ownR (C := C) + operatorR (C := C) pk) t) w),
        Inner answers pk .idle z.2.r.log z.2 ∧ d.Inv pk .idle z.2.r.log ⟨false, z.2.r, z.2.signer, z.2.log, z.2.cache⟩

/-- The contracts of the staged hop. Each field is the statement of one file of the staged hop. -/
structure Contracts : Prop where
  lift : CompletionLift
  rows : RowsDeferred C
  shapes : Shapes C
  start : StartContract d
  own : ∀ t, QueryContract d (.inl t)
  corrupt : ∀ i, QueryContract d (.inr (.corrupt i))
  tree : ∀ b, QueryContract d (.inr (.tree b))
  round1 : ∀ i J leafIndex message, QueryContract d (.inr (.round1 i J leafIndex message))
  round2 : ∀ i J leafIndex message parts, QueryContract d (.inr (.round2 i J leafIndex message parts))
  terminal : TerminalContract d

end Contracts

/-! ## The contracts give the hop -/

/-- A coupling holds on the supports of its two sides. -/
theorem relTriple_and_support {α β : Type} {oa : ProbComp α} {ob : ProbComp β} {R : RelPost α β}
    (h : RelTriple oa ob R) : RelTriple oa ob fun a b => R a b ∧ a ∈ support oa ∧ b ∈ support ob := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  obtain ⟨c, hc⟩ := relTriple_iff_relWP.1 h
  exact relTriple_iff_relWP.2 ⟨c, (hc.and (ae_mem_support_prod c)).mono fun z hz => ⟨hz.1, hz.2⟩⟩

variable {d : PendingInduction C}

/-- A coupling of a query on `SharedAt` and `Synced` is a coupling on the relation, with
`InnerStep`. -/
theorem coupled_of_core (hinner : InnerStep d) {answers : Answers} {pk : PublicKeyA} (t : (AdversarySpec C).Domain)
    (hcore : ∀ s w, Rel d answers pk s w →
      RelTriple (leftRun answers ((ownMonitored (C := C) + operatorMonitored (C := C) pk.publicKey.publicParam) t) s)
        (rightRun answers ((ownR (C := C) + operatorR (C := C) pk) t) w)
        fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2) :
    Coupled d answers pk ((ownMonitored (C := C) + operatorMonitored (C := C) pk.publicKey.publicParam) t)
      ((ownR (C := C) + operatorR (C := C) pk) t) := by
  intro s w hrel
  refine relTriple_post_mono (relTriple_and_support (hcore s w hrel)) fun a b hab => ?_
  obtain ⟨⟨hreply, hshared, hsynced⟩, -, hb⟩ := hab
  obtain ⟨hin, hpending⟩ := hinner answers pk t w hrel.inner hrel.pending b hb
  exact ⟨hreply, hshared, hsynced, hin, hpending⟩

/-- Each query of the adversary keeps the relation. -/
theorem Contracts.query (h : Contracts d) (t : (AdversarySpec C).Domain) : QueryContract d t := by
  rcases t with t | (i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩)
  · exact h.own t
  · exact h.corrupt i
  · exact h.tree b
  · exact h.round1 i J leafIndex message
  · exact h.round2 i J leafIndex message parts

/-- The run of a program keeps the relation, by the relational rule of `simulateQ` of VCVio. -/
theorem Contracts.run (h : Contracts d) (answers : Answers) (pk : PublicKeyA) {α : Type}
    (oa : OracleComp (AdversarySpec C) α) (s : LeftWorld C) (w : StagedRun.World C) (hrel : Rel d answers pk s w) :
    RelTriple ((simulateQ (leftImpl answers pk.publicKey.publicParam) oa).run s)
      ((simulateQ (rightImpl answers pk) oa).run w) fun a b => a.1 = b.1 ∧ Rel d answers pk a.2 b.2 :=
  relTriple_simulateQ_run _ _ (Rel d answers pk) oa (fun t s w hrel => h.query t answers pk s w hrel) s w hrel

/-- The two sides show the same observation of each program. -/
theorem Contracts.observe (h : Contracts d) (answers : Answers) {α : Type} (program : Program C α) :
    RelTriple (leftObserve answers program) (rightObserve answers program) (EqRel (Observation C α)) := by
  unfold leftObserve rightObserve
  refine relTriple_bind (h.start answers) fun a b hrel => ?_
  have hdealer := hrel.shared.1.dealer
  simp only [hdealer]
  refine relTriple_bind (h.run answers b.1 _ a b.2 hrel) fun x y hxy => ?_
  obtain ⟨hresult, hrel'⟩ := hxy
  refine relTriple_pure_pure ?_
  show (⟨_, _, _, _⟩ : Observation C α) = ⟨_, _, _, _⟩
  rw [hresult, hrel'.synced.operatorLog, hrel'.synced.stop]
  rfl

/-- The two sides show the same stop. With no stop they show the same view and the same Boolean. The
run of the adversary is a premise, so the blind adversary needs no contract of a query. -/
theorem complete_coupled (hstart : StartContract d) (hterminal : TerminalContract d) (answers : Answers)
    (A : Tsig.Adversary HashSpec C)
    (hrun : ∀ pk s w, Rel d answers pk s w →
      RelTriple ((simulateQ (leftImpl answers pk.publicKey.publicParam) (A.main (publicOutput pk))).run s)
        ((simulateQ (rightImpl answers pk) (A.main (publicOutput pk))).run w)
        fun a b => a.1 = b.1 ∧ Rel d answers pk a.2 b.2) :
    RelTriple (leftComplete answers A) (rightComplete answers A) fun a b =>
      a.stop = b.stop ∧ (b.stop = none → a.view = b.view ∧ a.result = b.result) := by
  unfold leftComplete rightComplete
  refine relTriple_bind (hstart answers) fun a b hrel => ?_
  have hdealer := hrel.shared.1.dealer
  simp only [hdealer]
  refine relTriple_bind (hrun b.1 a b.2 hrel) fun x y hxy => ?_
  obtain ⟨forgery, s'⟩ := x
  obtain ⟨forgery', w'⟩ := y
  obtain ⟨hresult, hrel'⟩ := hxy
  dsimp only at hresult hrel' ⊢
  subst hresult
  have hview : ∀ check, (⟨dealerOut (dealerOf (C := C) b.1), forgery, s'.monitor.log⟩ : View C) =
      (completionOf b.1 forgery w' check).view := fun check => by
    show (⟨_, _, _⟩ : View C) = ⟨_, _, _⟩
    rw [hrel'.synced.operatorLog]
    rfl
  by_cases hstop : w'.r.alternative = none
  · refine relTriple_bind (hterminal answers b.1 forgery s' w' hrel' hstop) fun u v huv => relTriple_pure_pure ?_
    exact ⟨hrel'.synced.stop, fun _ => ⟨hview v, huv.symm⟩⟩
  · refine relTriple_bind (relTriple_true _ _) fun u v _ => relTriple_pure_pure ?_
    exact ⟨hrel'.synced.stop, fun hnone => absurd hnone hstop⟩

/-- The clause `complete` of the agreement, from the start, the terminal comparison and the run
of the adversary. -/
theorem complete_agrees (hlift : CompletionLift) (hrows : RowsDeferred C) (hshapes : Shapes C)
    (hstart : StartContract d) (hterminal : TerminalContract d) (A : Tsig.Adversary HashSpec C)
    (hrun : ∀ answers pk s w, Rel d answers pk s w →
      RelTriple ((simulateQ (leftImpl answers pk.publicKey.publicParam) (A.main (publicOutput pk))).run s)
        ((simulateQ (rightImpl answers pk) (A.main (publicOutput pk))).run w)
        fun a b => a.1 = b.1 ∧ Rel d answers pk a.2 b.2)
    (p : View C → Bool → Prop) :
    Pr{let z ← (monitorRunner C rowSource).complete A}[p z.view z.result ∧ z.stop = none] =
      Pr{let z ← (stagedRunner C).complete A}[p z.view z.result ∧ z.stop = none] := by
  refine (hrows.complete A p).trans ?_
  simp only [stagedRunner]
  rw [prEvent_map]
  refine hlift (Completion C) (StagedTrace C) _ (stagedShadow A) _ _ fun answers => ?_
  refine (hshapes.leftComplete answers A fun z => p z.view z.result ∧ z.stop = none).trans
    (Eq.trans ?_ (hshapes.rightComplete answers A fun z => p z.view z.result ∧ z.stop = none).symm)
  have hcoupled := complete_coupled hstart hterminal answers A (hrun answers)
  refine le_antisymm (prEvent_le_of_relTriple hcoupled fun a b hab ha => ?_)
    (prEvent_le_of_relTriple (relTriple_symm hcoupled) fun b a hab hb => ?_)
  · obtain ⟨hview, hresult⟩ := hab.2 (hab.1 ▸ ha.2)
    exact ⟨hview ▸ hresult ▸ ha.1, hab.1 ▸ ha.2⟩
  · obtain ⟨hview, hresult⟩ := hab.2 hb.2
    exact ⟨hview ▸ hresult ▸ hb.1, hab.1.trans hb.2⟩

/-- The contracts give the staged hop. -/
theorem stagedHop_of_contracts (h : Contracts d) : StagedHop C := by
  refine ⟨fun {α} program p => (h.rows.observe program p).trans ?_, fun A p =>
    complete_agrees h.lift h.rows h.shapes h.start h.terminal A (fun answers pk s w hrel => h.run answers pk _ s w hrel) p⟩
  refine h.lift (Observation C α) (Observation C α) _ (observeStaged program) p p fun answers => ?_
  rw [h.shapes.leftObserve, h.shapes.rightObserve]
  exact prEvent_eq_of_relTriple_eqRel (h.observe answers program) p

/-- The staged hop with the premise `ReadFDefined C`. The contracts take the invariant of the
pending-query induction, which gives `ReadFDefined C`. So the proof does not use the premise. -/
theorem stagedHop (h : Contracts d) : ReadFDefined C → StagedHop C :=
  fun _ => stagedHop_of_contracts h

end ThresholdLeanXmss.Reduction.StagedCoupling

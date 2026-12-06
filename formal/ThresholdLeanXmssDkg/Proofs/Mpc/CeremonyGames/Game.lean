module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.DealerReduction
public import ThresholdLeanXmssDkg.Proofs.Mpc.Relation

/-!
# Ceremony games for a family of programs

The real and emulated games run the seed generation and vote before serving requests. The ideal
process delivers the dealer output with unanimous abort as in Goldwasser and Lindell.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- **Vote hash query.** A vote can query the lanes or a vote hash without a key. -/
inductive VoteCall
  | lanes (x : Array UInt64)
  | voteTop (leaves : Vector Digest (2 ^ LAYER_HEIGHT)) (root : Digest)
  | voteBottom (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree)

/-- The oracles of the hash calls of a vote. -/
def voteCallSpec : OracleSpec VoteCall
  | .lanes _ => Lanes4
  | .voteTop _ _ => Seed
  | .voteBottom _ _ => Seed

/-- The answers of the hash calls of a vote from the hash calls `hash`. -/
def voteCallImpl {m : Type → Type} (hash : Hash C m) : QueryImpl voteCallSpec m
  | .lanes x => hash.lanes x
  | .voteTop leaves root => hash.voteTop leaves root
  | .voteBottom b tree => hash.voteBottom b tree

/-- The hash calls of a vote as hash calls of the DKG. Each call that is not a call of a vote has
the value zero. -/
def voteHash : Hash C (OracleComp voteCallSpec) where
  lanes x := (liftM (voteCallSpec.query (.lanes x)) : OracleComp voteCallSpec Lanes4)
  prf _ _ := pure default
  mask _ _ _ _ := pure default
  commit _ _ _ _ := pure default
  derive _ _ _ := pure default
  sharedKeys _ _ := pure default
  copy _ := pure default
  history _ := pure default
  digest _ _ := pure default
  coinKey _ _ _ := pure default
  expand _ _ := pure default
  voteSeed _ := pure default
  voteTop leaves root := (liftM (voteCallSpec.query (.voteTop leaves root)) : OracleComp voteCallSpec Seed)
  voteBottom b tree := (liftM (voteCallSpec.query (.voteBottom b tree)) : OracleComp voteCallSpec Seed)
  stream _ _ _ _ _ := pure default

/-- **Session vote.** An operator votes on its session output using only vote hash queries. Each
game supplies its hash through `MpcFamily.runVote`. -/
abbrev SessionVote (Request Out : Type) : Type :=
  PublicParam → Request → Out → OracleComp voteCallSpec Seed

/-- **Family of programs.** Each parameter and request specifies a program with initial registers,
an output and a vote. Each attempt has a session. The output determines what the simulator opens,
as in the output phase of Goyal and Song. -/
structure MpcFamily (C : Committee) : Type 1 where
  Request : Type
  [requestFintype : Fintype Request]
  Pub : Type
  Out : Type
  program : PublicParam → Request → Program Pub
  start : Pub
  output : Pub → Out
  session : Request → ℕ → ℕ
  vote : SessionVote Request Out
  leak : Out → List (List Bit)
  /-- Each program has one circuit menu at each block, is well formed, ends with its public step,
  and its round labels fit the window of one session. -/
  proper : ∀ publicParam request, (program publicParam request).static = true ∧
    (program publicParam request).wellFormed = true ∧
    (program publicParam request).publicLast = true ∧
    (program publicParam request).labels Sym.start < labelSpace
  /-- Two attempts with different requests or different counts have different sessions. -/
  session_injective : ∀ {request request' : Request} {attempt attempt' : ℕ},
    session request attempt = session request' attempt' → request = request' ∧ attempt = attempt'

attribute [instance] MpcFamily.requestFintype

namespace MpcFamily

variable (F : MpcFamily C)

/-- The rounds of one session on the network, at the worst parameter and request. -/
def fuel (mode : ReshareMode) : ℕ :=
  Finset.univ.sup fun x : PublicParam × F.Request => Program.rounds mode Sym.start (F.program x.1 x.2)

/-- The batches of one session, at the worst parameter and request. -/
def batches : ℕ :=
  Finset.univ.sup fun x : PublicParam × F.Request => (F.program x.1 x.2).batches

/-- The vote of the family with the hash calls `hash`. -/
def runVote {m : Type → Type} [Monad m] (hash : Hash C m) (publicParam : PublicParam)
    (request : F.Request) (out : F.Out) : m Seed :=
  simulateQ (voteCallImpl hash) (F.vote publicParam request out)

/-- **Clear output.** Evaluate the requested program on the given seeds and extract its output. -/
def evaluate (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (request : F.Request) : OracleComp (unifSpec + hs) F.Out :=
  (fun s => F.output s.pub) <$> (F.program publicParam request).clear hash seeds F.start

end MpcFamily

/-! ## The held state and the oracle `Aux` -/

/-- **Held state.** The operators keep the keys from the seed vote and the requests and outputs of
the sessions, most recent first. -/
structure SessionHeld (F : MpcFamily C) where
  keys : C.Party → Option (Tsig.Keys C)
  kept : List (F.Request × (C.Party → Option F.Out))

/-- **Auxiliary oracle.** Between sessions, an answer can use the held keys, its own state, coins
and the hash oracle. -/
structure MpcAux (hs : OracleSpec ι) (F : MpcFamily C) where
  Query : Type
  spec : OracleSpec Query
  State : Type
  init : State
  answer : SessionHeld F → State → (x : Query) → OracleComp (unifSpec + hs) (spec x × State)

variable {F : MpcFamily C}

/-- The oracle `Aux` in the world with the stream oracle. It never calls that oracle. -/
@[reducible] def MpcAux.liftStreams (X : MpcAux hs F) : MpcAux (StreamWorld hs C) F where
  Query := X.Query
  spec := X.spec
  State := X.State
  init := X.init
  answer held state x := Dkg.liftStreams (X.answer held state x)

/-! ## The adversary and its budget -/

/-- A session request returns the output that each operator keeps. -/
abbrev SessionSpec (F : MpcFamily C) : OracleSpec F.Request := fun _ => C.Party → Option F.Out

/-- **Game adversary.** The network adversary acts for the static coalition. Its state is shared
with `main`, which requests ceremonies, queries the auxiliary oracle and returns a guess. -/
structure MpcAdversary (hs : OracleSpec ι) (F : MpcFamily C) (E : Type) (X : MpcAux hs F) where
  net : NetAdversary hs C E
  main : OracleComp ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec net.State)) Bool

/-- The adversary in the world with the stream oracle. It never calls that oracle. -/
def MpcAdversary.liftStreams {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    MpcAdversary (StreamWorld hs C) F E X.liftStreams where
  net :=
    { State := A.net.State
      start := Dkg.liftStreams A.net.start
      round := fun state sent => Dkg.liftStreams (A.net.round state sent) }
  main := simulateQ (fun t => match t with
    | .inl (.inl n) => query
        (spec := (unifSpec + StreamWorld hs C) + ((SessionSpec F + X.spec) + StateSpec A.net.State))
          (.inl (.inl n))
    | .inl (.inr x) => query
        (spec := (unifSpec + StreamWorld hs C) + ((SessionSpec F + X.spec) + StateSpec A.net.State))
          (.inl (.inr (.inl x)))
    | .inr t => query
        (spec := (unifSpec + StreamWorld hs C) + ((SessionSpec F + X.spec) + StateSpec A.net.State))
          (.inr t)) A.main

/-- A hash call of `main`. -/
def IsMpcMainHash (hs : OracleSpec ι) (F : MpcFamily C) (X : MpcAux hs F) (σ : Type) :
    ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec σ)).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- A query of `main` to `Aux`. -/
def IsMpcAuxQuery (hs : OracleSpec ι) (F : MpcFamily C) (X : MpcAux hs F) (σ : Type) :
    ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec σ)).Domain → Prop
  | .inr (.inl (.inr _)) => True
  | _ => False

section Budgets

variable (F) (mode : ReshareMode) (sessions : ℕ)

/-- The round budget covers seed generation, the sessions and their votes. -/
def mpcRounds : ℕ := setupRounds + 1 + sessions * (F.fuel mode + 1)

variable {F}

/-- **Adversary hash budget.** Pathwise bounds cover the start, each network round, `main` and
each auxiliary answer. Their worst-case sum must fit the budget. -/
def MpcHashBounded {X : MpcAux hs F} (A : MpcAdversary hs F E X) (q : ℕ) : Prop :=
  ∃ start step main asked answer : ℕ,
    start + mpcRounds F mode sessions * step + main + asked * answer ≤ q ∧
    IsQueryBoundP A.net.start (IsNetHash hs) start ∧
    (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash hs) step) ∧
    IsQueryBoundP A.main (IsMpcMainHash hs F X A.net.State) main ∧
    IsQueryBoundP A.main (IsMpcAuxQuery hs F X A.net.State) asked ∧
    (∀ held state x, IsQueryBoundP (X.answer held state x) (IsNetHash hs) answer)

end Budgets

/-! ## Operators in a session -/

section Party

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode) (F)

/-- The program of operator `i` in a session of `request` with the label window `session`, on its
keys. An operator with no keys aborts. -/
def sessionParty (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C)) (request : F.Request) :
    PartyM hs C E RealSpec F.Out :=
  match keys with
  | none => failure
  | some keys =>
      Program.party hash K mode none (F.program keys.publicParam request) (some ∘ F.output)
        (contextOf i keys) F.start session

/-- The program of operator `i` in an emulated session of `request` with the shifts `shifts`. -/
def emulatedSessionParty (D : Coalition C) (shifts : List (List Bit)) (session : ℕ)
    (i : C.Party) (keys : Option (Tsig.Keys C)) (request : F.Request) :
    PartyM hs C E RealSpec F.Out :=
  match keys with
  | none => failure
  | some keys =>
      Program.party hash K mode (some ⟨D, shifts⟩) (F.program keys.publicParam request)
        (some ∘ F.output) (contextOf i keys) F.start session

/-- The programs of an emulated session of `request` on the keys `keys`. The shifts come one time
before the phase, from the clear evaluation on the seeds `dealer` and on the seeds `seeds` of the
emulation, at the parameter of the game. -/
def emulatedSessionParties (D : Coalition C) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (request : F.Request) :
    OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out) := do
  let shifts ← (F.program (gameParam D keys) request).shifts hash.toHash dealer seeds F.start
  pure fun i => emulatedSessionParty F hash K mode D shifts session i (keys i) request

/-- The simulator of a session of `request` from its output `out` (Goyal and Song, Theorem 2, the simulator
of the output phase). The shift of each batch is the sum of the opened values `F.leak out` and of
the clear values on the seeds `seeds` of the emulation. It reads no hidden seed of the dealer. -/
def simulatedSessionParties (D : Coalition C) (seeds : C.Term → Seed) (out : F.Out)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (request : F.Request) :
    OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out) := do
  let clear ← (F.program (gameParam D keys) request).clear hash.toHash seeds F.start
  let shifts := List.zipWith (List.zipWith (· + ·)) (F.leak out) (clear.openings.map (·.1))
  pure fun i => emulatedSessionParty F hash K mode D shifts session i (keys i) request

/-- The dealer evaluates the requested program on its seeds. The simulator runs from that output.
-/
def dealerSessionParties (D : Coalition C) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (request : F.Request) :
    OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out) := do
  let out ← F.evaluate hash.toHash (gameParam D keys) dealer request
  simulatedSessionParties F hash K mode D seeds out keys session request

end Party

/-- Programs with no step before the phase. -/
def localSessionParties (program : ℕ → C.Party → F.Request → PartyM hs C E RealSpec F.Out)
    (session : ℕ) (request : F.Request) :
    OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out) :=
  pure fun i => program session i request

/-! ## The game on the network -/

/-- The count of the earlier sessions of `request` in the kept list. -/
def sessionAttempts (request : F.Request) (kept : List (F.Request × (C.Party → Option F.Out))) :
    ℕ :=
  kept.countP fun r => decide (r.1 = request)

/-- A new session of `request` is one more attempt of that request. -/
theorem sessionAttempts_cons (request : F.Request) (kept : C.Party → Option F.Out)
    (rest : List (F.Request × (C.Party → Option F.Out))) :
    sessionAttempts request ((request, kept) :: rest) = sessionAttempts request rest + 1 := by
  simp [sessionAttempts]

/-- The state of the game after the seed generation. -/
structure SessionState (F : MpcFamily C) (σ α : Type) where
  adversary : σ
  held : SessionHeld F
  flag : Bool
  aux : α

/-- The state after the seed generation with the outputs `keys` and its vote `ok`. The flag holds
when the seeds differ before the vote or when the kept keys split. -/
def seedGenState {σ α : Type} (D : Coalition C) (state : σ)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (aux : α) : SessionState F σ α :=
  ⟨state, ⟨committed ok keys, []⟩, seedsDiffer D keys || split D (committed ok keys), aux⟩

section Game

variable {m : Type → Type} [Monad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- One session of `request` on the network in a new session, and its vote (Goldwasser and Lindell, Section 1.5).
The flag records the monitor on the outputs before the vote and a split after it. A request above
the limit `sessions` gets no output. -/
def sessionRequest {α : Type} (A : NetAdversary hs C E) (request : F.Request) :
    StateT (SessionState F A.State α) m (C.Party → Option F.Out) := do
  let s ← get
  if s.held.kept.length < sessions then
    let parties ← StateT.lift (Ro.honest
      (program (F.session request (sessionAttempts request s.held.kept)) request))
    let (state, outputs) ← StateT.lift (executePhase Ro D A (F.fuel mode) s.adversary parties)
    let bad ← StateT.lift (Ro.honest (monitor s.held.keys request outputs))
    let (state, ok) ← StateT.lift (voteRound Ro D A state fun i =>
      (outputs i).bind fun t => (s.held.keys i).map fun keys =>
        F.runVote hash keys.publicParam request t)
    let kept := committed ok outputs
    set { s with
      adversary := state
      held := ⟨s.held.keys, (request, kept) :: s.held.kept⟩
      flag := s.flag || bad || split D kept }
    pure kept
  else pure fun _ => none

/-- A query to `Aux` on the held state. Its hash calls are calls of the adversary. -/
def mpcAuxRequest {σ : Type} (X : MpcAux hs F) (x : X.Query) :
    StateT (SessionState F σ X.State) m (X.spec x) := do
  let s ← get
  let (answer, aux) ← StateT.lift (Ro.adversary (X.answer s.held s.aux x))
  set { s with aux := aux }
  pure answer

/-- The oracles of `main` provide coins, hash queries, sessions, the auxiliary oracle and its
state cell. -/
def mpcImpl {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    QueryImpl ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State))
        (StateT (SessionState F A.net.State X.State) m) := fun t =>
  match t with
  | .inl t => StateT.lift (Ro.adversary (liftM ((unifSpec + hs).query t)))
  | .inr (.inl (.inl request)) => sessionRequest Ro hash mode D sessions program monitor A.net request
  | .inr (.inl (.inr x)) => mpcAuxRequest Ro X x
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

/-- The kept outputs with the output `reference` at each honest operator that keeps an output. -/
def deliverOutput (reference : F.Out) (kept : C.Party → Option F.Out) : C.Party → Option F.Out :=
  fun i => if i ∈ D.1 then kept i else (kept i).map fun _ => reference

/-- One session of `request`, after which each honest operator that keeps an output keeps the
clear evaluation on the held seeds in its place. -/
def deliveredRequest {α : Type} (A : NetAdversary hs C E) (request : F.Request) :
    StateT (SessionState F A.State α) m (C.Party → Option F.Out) := do
  let s ← get
  let kept ← sessionRequest Ro hash mode D sessions program monitor A request
  if s.held.kept.length < sessions then
    let reference ← StateT.lift (Ro.honest
      (F.evaluate hash.toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys) request))
    let delivered := deliverOutput D reference kept
    modify fun s' => { s' with held := ⟨s'.held.keys, (request, delivered) :: s'.held.kept.tail⟩ }
    pure delivered
  else pure kept

/-- The oracles of `main` with the delivery of the clear evaluation after each session. -/
def deliveredImpl {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    QueryImpl ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State))
        (StateT (SessionState F A.net.State X.State) m) := fun t =>
  match t with
  | .inr (.inl (.inl request)) =>
      deliveredRequest Ro hash mode D sessions program monitor A.net request
  | t => mpcImpl Ro hash mode D sessions program monitor A t

end Game

/-- The monitor that never fails. -/
def noMonitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool := fun _ _ _ => pure false

/-- An honest operator has an output of a session that is not the clear evaluation on the seeds
and the parameter of the game. -/
def wrongOutput (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (keys : C.Party → Option (Tsig.Keys C)) (request : F.Request)
    (outputs : C.Party → Option F.Out) : OracleComp (unifSpec + hs) Bool := do
  let reference ← F.evaluate hash (gameParam D keys) (gameSeeds D keys) request
  pure (decide (∃ i, i ∉ D.1 ∧ (outputs i).isSome ∧ outputs i ≠ some reference))

/-- Uniform pair keys. -/
def samplePairKeys : ProbComp (C.Pair → Seed) :=
  (fun s p => Tsig.lanes4 (s p)) <$> ($ᵗ (C.Pair → BitVec 256))

/-- The keys of operator `i` with the seed `fresh T` at each held term that the coalition lacks and
the pair key `pairs p` at each pair `p` of two honest operators. The other values stay. -/
def hiddenKeys (D : Coalition C) (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (i : C.Party)
    (keys : Tsig.Keys C) : Tsig.Keys C :=
  { dealtKeys D fresh i keys with pairKey := fun j =>
      if h : j = i then keys.pairKey j
      else if i ∉ D.1 ∧ j ∉ D.1 then pairs (C.pairOf i j (Ne.symm h)) else keys.pairKey j }

/-- Two honest operators with the keys `hiddenKeys` have one pair key. -/
theorem hiddenKeys_pairKey (D : Coalition C) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    {i j : C.Party} (ki kj : Tsig.Keys C) (hi : i ∉ D.1) (hj : j ∉ D.1) (h : i ≠ j) :
    (hiddenKeys D fresh pairs i ki).pairKey j = (hiddenKeys D fresh pairs j kj).pairKey i := by
  have e : C.pairOf i j h = C.pairOf j i (Ne.symm h) := by
    unfold Committee.pairOf
    by_cases hij : i < j
    · have : ¬ j < i := lt_asymm hij
      simp [hij, this]
    · have : j < i := lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h)
      simp [hij, this]
  simp [hiddenKeys, Ne.symm h, h, hi, hj, e]

/-! ## The games -/

section Games

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode) (F) (D : Coalition C) (sessions : ℕ)

/-- The game runs seed generation and its vote before `main` uses the held keys and the auxiliary
oracle. It returns the guess and the final state with the monitor flag. -/
def mpcGameRun {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) := do
  let (state, keys, ok) ← seedPhase hash D A.net
  (simulateQ (mpcImpl publicRoles hash mode D sessions
    (localSessionParties fun session i => sessionParty F hash K mode session i (committed ok keys i))
    monitor A) A.main).run (seedGenState D state keys ok X.init)

/-- **The game with the real runs.** The coalition `D` is fixed before the seed generation for the
life of the keys. -/
def mpcGame {X : MpcAux hs F} (A : MpcAdversary hs F E X) : OracleComp (unifSpec + hs) Bool :=
  (·.1) <$> mpcGameRun F hash K mode D sessions A noMonitor

/-- **Fault game.** The monitor tests for inconsistent seeds, an output that differs from clear
evaluation on the game seeds and parameter, or disagreement after a vote. -/
def mpcFaultGame {X : MpcAux hs F} (A : MpcAdversary hs F E X) : OracleComp (unifSpec + hs) Bool :=
  (·.2.flag) <$> mpcGameRun F hash K mode D sessions A (wrongOutput hash.toHash D)

/-- The run of the game with the programs `program dealer seeds` of the sessions after the real
seed generation and its vote. The dealer takes a fresh seed for each term that the coalition
lacks and a fresh pair key for each pair of two honest operators. The sessions run on the keys of
the seed generation, and the held keys that `Aux` reads are the keys of the dealer. -/
def dealtMpcGameRun {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ →
      F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) := do
  let (state, keys, ok) ← seedPhase hash D A.net
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let dealt : C.Party → Option (Tsig.Keys C) := fun i =>
    (keys i).map (hiddenKeys D fresh pairs i)
  (simulateQ (mpcImpl publicRoles hash mode D sessions
    (program (gameSeeds D (committed ok dealt)) (gameSeeds D (committed ok keys))
      (committed ok keys))
    noMonitor A) A.main).run (seedGenState D state dealt ok X.init)

/-- **The game with the emulated runs.** Each session is the emulated run of its program, and it
opens the clear evaluation of the dealer. -/
def mpcEmulatedGame {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    OracleComp (unifSpec + hs) Bool :=
  (·.1) <$> dealtMpcGameRun F hash mode D sessions A (emulatedSessionParties F hash K mode D)

/-- The game with the real runs and the delivery of the clear evaluation on the held seeds. -/
def mpcDeliveredGame {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    OracleComp (unifSpec + hs) Bool := do
  let (state, keys, ok) ← seedPhase hash D A.net
  (·.1) <$> (simulateQ (deliveredImpl publicRoles hash mode D sessions
    (localSessionParties fun session i => sessionParty F hash K mode session i (committed ok keys i))
    noMonitor A) A.main).run (seedGenState D state keys ok X.init)

/-- **Ideal process with unanimous abort.** After seed generation the dealer samples fresh hidden
term seeds and honest pair keys. The simulator receives only the dealer output. Honest operators
keep it or abort together, and `Aux` reads the dealer keys (Goldwasser and Lindell, Definition 3).
-/
def mpcIdealGame {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    OracleComp (unifSpec + hs) Bool := do
  let (state, keys, ok) ← seedPhase hash D A.net
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let dealt : C.Party → Option (Tsig.Keys C) := fun i =>
    (keys i).map (hiddenKeys D fresh pairs i)
  (·.1) <$> (simulateQ (deliveredImpl publicRoles hash mode D sessions
    (dealerSessionParties F hash K mode D
      (gameSeeds D (committed ok dealt)) (gameSeeds D (committed ok keys)) (committed ok keys))
    noMonitor A) A.main).run (seedGenState D state dealt ok X.init)

/-! ## The honest run and the dealer of one session -/

/-- The keys and the output of one session, at each operator. -/
abbrev SessionOutputs (F : MpcFamily C) := C.Party → Option (Tsig.Keys C) × Option F.Out

/-- The honest run of the seed generation and of one session of `request`, with no corrupt
operator and the two votes. -/
def honestSession (request : F.Request) : OracleComp (unifSpec + hs) (SessionOutputs F) := do
  let net : NetAdversary hs C E := honestNet
  let (state, keys, ok) ← seedPhase hash noCoalition net
  let (kept, _) ← (sessionRequest (α := Unit) publicRoles hash mode noCoalition 1
    (localSessionParties fun session i => sessionParty F hash K mode session i (committed ok keys i))
    noMonitor net request).run (seedGenState noCoalition state keys ok ())
  pure fun i => (committed ok keys i, kept i)

end Games

/-- `KeyGen` of the dealer, and the clear evaluation of `request` on its seeds, at each
operator. -/
def dealerSession (F : MpcFamily C) (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (request : F.Request) : OracleComp (unifSpec + hs) (SessionOutputs F) := do
  let dealer ← Tsig.dealerKeyGen hash
  let out ← F.evaluate hash dealer.publicParam dealer.seeds request
  pure fun i => (some (dealer.keys i), some out)

end ThresholdLeanXmss.Mpc

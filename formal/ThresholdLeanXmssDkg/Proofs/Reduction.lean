module

public import ThresholdLeanXmssDkg.Proofs.Streams
public import ThresholdLeanXmssDkg.Proofs.Encoding

/-!
# Oracles of the signing reduction

The reduction follows Gurkan and others, Lemmas 3 to 5. It simulates hidden streams and extracts
the coalition's seed reveals from logged commitment queries.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (Lanes4 digestEquiv)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The state of the forger -/

/-- The oracles of the emulated setup, namely coins and the byte oracle of the signing game. -/
abbrev SetupSpec := unifSpec + HashSpec

/-- The oracles of a forger of the signing game. -/
abbrev ForgerSpec (C : Committee) := SetupSpec + Tsig.OperatorSpec C

/-- The state of the forger, namely its own tables of the setup hashes on bytes and on the typed
oracle, the ideal streams under the keys that the coalition lacks, and the logs of the setup
calls of the adversary. -/
structure TableState (C : Committee) where
  table : HashSpec.QueryCache
  typed : (TypedSetupSpec C).QueryCache
  streams : (StreamInput C →ₒ Bit).QueryCache
  log : List (HashInput × HashOutput)
  typedLog : List (SetupQuery C × HashOutput)

/-- The monad of the emulated setup.
It has no query to the operators. -/
abbrev SetupM (C : Committee) := StateT (TableState C) (OracleComp SetupSpec)

/-- The monad of the forger. -/
abbrev TableM (C : Committee) := StateT (TableState C) (OracleComp (ForgerSpec C))

/-- A query of coins or of the byte oracle to the signing game. -/
def forwardCall (t : SetupSpec.Domain) : SetupM C (SetupSpec.Range t) := StateT.lift (liftM
    (SetupSpec.query t))

/-- How the forger answers the oracles of the world of a claim.
`call logged` answers a call, and logs a setup call of the adversary.
`extract` reads a reveal from the log, and `writeDerived` programs the cell of a derived key if
it is empty. -/
structure ForgerWorld (hs : OracleSpec ι) (C : Committee) where
  hash : Hash C (OracleComp (unifSpec + hs))
  call : Bool → QueryImpl (unifSpec + hs) (SetupM C)
  extract : TableState C → Phase → List Seed → C.Party → C.Party → List Seed
  writeDerived : TableState C → Phase → KeyKind → List Seed → Seed → TableState C

/-- A call in the world of the forger with the stream oracle.
A stream under a key that the coalition lacks is uniform (CDI05, and Goyal and Song, Lemma 4, Hybrid 2). -/
def ForgerWorld.streamCall (w : ForgerWorld hs C) (logged : Bool) :
    QueryImpl (unifSpec + StreamWorld hs C) (SetupM C) := fun t =>
  match t with
  | .inl n => w.call logged (.inl n)
  | .inr (.inl x) => w.call logged (.inr x)
  | .inr (.inr x) => StateT.mk fun s => do
      let (y, streams) ← (liftM (((StreamInput C →ₒ Bit).randomOracle x).run s.streams : ProbComp
          _) :
        OracleComp SetupSpec _)
      pure (y, { s with streams := streams })

/-- The adversary and the emulated honest operators in the world of the forger. -/
def ForgerWorld.roles (w : ForgerWorld hs C) : Roles (StreamWorld hs C) (SetupM C) :=
  ⟨fun oa => simulateQ (w.streamCall true) oa, fun oa => simulateQ (w.streamCall false) oa⟩

/-- The hash calls of the emulated honest operators, with each stream under a hidden key from the
ideal streams of the forger. -/
def ForgerWorld.emulatedHash (w : ForgerWorld hs C) (D : Coalition C) :
    Hash C (OracleComp (unifSpec + StreamWorld hs C)) :=
  hiddenHash w.hash D

/-! ## The world on bytes -/

/-- A hash call on the own table, lazy on private coins. -/
def tableCall (input : HashInput) : SetupM C HashOutput :=
  StateT.mk fun s => do
    let (y, table) ← (liftM ((HashSpec.randomOracle input).run s.table : ProbComp _) : OracleComp
        SetupSpec _)
    pure (y, { s with table := table })

/-- A call of coins or of the byte oracle.
A hash call on a setup input goes to the own table, and to the log when the adversary makes it
(CDG+18, Section 3).
Each other call goes to the signing game. -/
def byteCall (logged : Bool) : QueryImpl SetupSpec (SetupM C) := fun t =>
  match t with
  | .inl n => forwardCall (.inl n)
  | .inr input =>
      if ∃ q : SetupQuery C, setupBytes q = input then do
        let y ← tableCall input
        if logged then modify fun s => { s with log := s.log ++ [(input, y)] }
        pure y
      else forwardCall (.inr input)

/-- Interpret a byte oracle answer as the scheme's seed. -/
def seedOfOutput (y : HashOutput) : Seed := Lanes4.read ⟨(digestEquiv y).toArray⟩ 0

/-- Encode a scheme seed as the corresponding byte oracle answer. -/
def outputOfSeed (seed : Seed) : HashOutput := digestEquiv.symm seed.bytes

/-- The reveal of corrupt operator `j` to `i`, from the first logged call that is a commit input of
`j` to `i` with the commitment that `j` sent (CDG+18, Theorem 6). -/
def extractReveal (s : TableState C) (phase : Phase) (commitment : List Seed)
    (j i : C.Party) : List Seed :=
  (s.log.findSome? fun entry => match decodeCommit phase j i entry.1 with
    | some reveal => if commitment = [seedOfOutput entry.2] then some reveal else none
    | none => none).getD []

/-- A write of `value` into the cell of a derived key on bytes, if the cell is empty. -/
def writeTable (s : TableState C) (phase : Phase) (kind : KeyKind) (parts : List Seed)
    (value : Seed) : TableState C :=
  let input := deriveBytes phase kind parts
  if (s.table input).isSome then s else
      { s with table := s.table.cacheQuery input (outputOfSeed value) }

/-- The world of the end theorems, the byte oracle of EthLib with each setup hash on its tagged
bytes. -/
def byteWorld (aes : Aes) : ForgerWorld HashSpec C := ⟨romHash C aes, byteCall, extractReveal,
    writeTable⟩

/-! ## The seed generation -/

/-- The nonempty committee supplies an operator index. -/
def firstParty (C : Committee) : C.Party := ⟨0, by have := C.one_le_t; unfold Committee.n; omega⟩

variable (w : ForgerWorld hs C) (D : Coalition C)

/-- The derived keys that the forger writes into its table after the commit round, namely `P` of the
dealer with fresh high bytes, each seed that the coalition holds and each pair key of the
coalition with an honest operator. -/
def programKeys (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed)
    (view : C.Party → C.Party → Parts C) (s : TableState C) : TableState C :=
  let firstHonest := fun (S : Finset C.Party) => (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD
      (firstParty C)
  let s := w.writeDerived s .seedGen .parameter
    (C.parties.map fun j => (view (firstHonest Finset.univ) j).parameter) ⟨publicParam.lo,
        publicParam.hi, high.w2, high.w3⟩
  let s := C.terms.foldl (fun s T => match C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T with
    | some j => w.writeDerived s .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k =>
        (view (firstHonest (C.holders T)) k).term T) (((corrupt j).map (·.seed T)).getD zeroSeed)
    | none => s) s
  C.parties.foldl (fun s j => C.parties.foldl (fun s i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 then
      let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
      w.writeDerived s .seedGen .pair [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]
        (((corrupt j).map (·.pairKey i)).getD zeroSeed)
    else s) s) s

/-- The seed generation with emulated honest operators.
After the commit round, the forger reads the reveals of the coalition from the log and writes
the derived keys of the dealer into its table.
Then the rounds go on as in `executePhase`. -/
def seedGenEmulation (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C))
    (A : NetAdversary (StreamWorld hs C) C E) (state : A.State) :
    SetupM C (A.State × (C.Party → Option (Tsig.Keys C))) := do
  let parts ← w.roles.honest (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) =>
    (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps w.roles D fun i =>
    (seedGenWith (w.emulatedHash D) i (parts i) : PartyM (StreamWorld hs C) C E RealSpec
        (Tsig.Keys C))
  let (state, steps, sent) ← stepRound w.roles D A state steps
  let s ← get
  let view := fun (i j : C.Party) =>
    if j ∈ D.1 then readReveal .seedGen (w.extract s .seedGen (Msg.hashesOf
        (sent j i)) j i) i j else parts j
  let high ← w.roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
  modify (programKeys w D publicParam corrupt (Tsig.lanes4 high) view)
  executeRounds w.roles D A (setupRounds - 1) state steps

/-! ## The oracles of the forger -/

/-- A step of the emulated setup as a step of the forger. -/
def toForger : QueryImpl SetupSpec (OracleComp (ForgerSpec C)) := fun t => liftM
    ((ForgerSpec C).query (.inl t))

/-- A computation of the emulated setup in the monad of the forger. -/
def liftSetup {α : Type} (x : SetupM C α) : TableM C α := StateT.mk fun s => simulateQ toForger
    (x.run s)

/-- A query to the operators of the signing game. -/
def operatorCall (request : Tsig.Request C) : TableM C (Tsig.OperatorSpec C request) :=
  StateT.lift (liftM ((ForgerSpec C).query (.inr request)))

end ThresholdLeanXmss.Dkg

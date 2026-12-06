module

public import ThresholdLeanXmssDkg.Hash

/-!
# The DKG: the network

An operator program with private sampling, the hash calls and one query `exchange` for each
synchronous round, and the executor of the honest programs with a rushing static coalition.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- Run the `n` computations in index order and collect their results. -/
def OverPermutation.sequenceFin {m : Type → Type} [Monad m] {α : Type} {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return Fin.cases head tail

/-- The zero value of 32 bytes. -/
def zeroSeed : Seed := ⟨0, 0, 0, 0⟩

/-! ## Messages -/

/-- A message of one round from one operator to another. -/
inductive Msg (E : Type) where
  | bits (values : List Bit)
  | elements (values : List E)
  | hashes (values : List Seed)
  | bundle (parts : List (Msg E))
  | abort

namespace Msg

/-- The hashes of a message, or nothing for another message. -/
def hashesOf : Option (Msg E) → List Seed
  | some (.hashes values) => values
  | _ => []

/-- A message is the abort frame. -/
def isAbort : Option (Msg E) → Bool
  | some .abort => true
  | _ => false

variable [Zero E]
def bitAt : Option (Msg E) → ℕ → Bit
  | some (.bits values), k => values.getD k 0
  | _, _ => 0

def elementAt : Option (Msg E) → ℕ → E
  | some (.elements values), k => values.getD k 0
  | _, _ => 0

def part : Option (Msg E) → ℕ → Option (Msg E)
  | some (.bundle parts), k => parts[k]?
  | _, _ => none

end Msg

/-- The messages that one operator sends to, or receives from, each operator. -/
abbrev Mail (C : Committee) (E : Type) := C.Party → Option (Msg E)

/-- One synchronous round sends the outbox and receives the inbox. -/
abbrev RoundSpec (C : Committee) (E : Type) := Mail C E →ₒ Mail C E

/-- A call to a functionality gives an output or an abort. -/
abbrev CallSpec (I O : Type) := I →ₒ Option O

/-- The real network has no functionality. -/
abbrev RealSpec := CallSpec PEmpty PEmpty

/-- The oracles of an operator in the `G`-hybrid model, namely coins, the hash oracles `hs`, the
round and `G`. -/
abbrev PartySpec (hs : OracleSpec ι) (C : Committee) (E : Type) {κ : Type} (G : OracleSpec κ) :=
  (unifSpec + hs) + RoundSpec C E + G

/-- The program of one operator.
`none` is an abort. -/
abbrev PartyM (hs : OracleSpec ι) (C : Committee) (E : Type) {κ : Type} (G : OracleSpec κ) :=
  OptionT (OracleComp (PartySpec hs C E G))

/-- A program stopped at its output, at its next round, or at its next call. -/
inductive Step (hs : OracleSpec ι) (C : Committee) (E : Type) {κ : Type} (G : OracleSpec κ)
    (α : Type) where
  | done (out : Option α)
  | wait (outbox : Mail C E) (resume : Mail C E → OracleComp (PartySpec hs C E G) (Option α))
  | call (input : κ) (resume : G input → OracleComp (PartySpec hs C E G) (Option α))

variable {κ : Type} {G : OracleSpec κ}

/-- Run the local steps of a program up to its output, its next round or its next call. -/
def advance {α : Type} : OracleComp (PartySpec hs C E G) (Option α) → OracleComp (unifSpec + hs)
    (Step hs C E G α)
  | .pure out => pure (.done out)
  | .liftBind (Sum.inl (Sum.inl q)) k => do
      let r ← OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) q)
      advance (k r)
  | .liftBind (Sum.inl (Sum.inr outbox)) k => pure (.wait outbox k)
  | .liftBind (Sum.inr input) k => pure (.call input k)

/-- Advancing past a local call supplies its answer before advancing the continuation. -/
theorem advance_local_bind {α : Type} (q : (unifSpec + hs).Domain)
    (g : (unifSpec + hs).Range q → OracleComp (PartySpec hs C E G) (Option α)) :
    advance (liftM ((PartySpec hs C E G).query (.inl (.inl q))) >>= g) =
      liftM ((unifSpec + hs).query q) >>= fun r => advance (g r) := rfl

/-- One round.
The operator aborts if it receives an abort frame from any operator.
A missing message from an operator that sends nothing by design reads as empty. -/
def exchange (outbox : Mail C E) : PartyM hs C E G (Mail C E) := do
  let inbox : Mail C E ← OptionT.lift (OracleComp.lift (OracleSpec.query
      (spec := PartySpec hs C E G) (Sum.inl (Sum.inr outbox))))
  if C.parties.any fun j => Msg.isAbort (inbox j) then failure else pure inbox

/-- A local step of coins and hash calls. -/
def localStep {α : Type} (oa : OracleComp (unifSpec + hs) α) : PartyM hs C E G α :=
  OptionT.lift (liftComp oa _)

def require (condition : Prop) : PartyM hs C E G Unit :=
  open Classical in if condition then pure () else failure

/-! ## The executor -/

/-- A rushing adversary on the network (GS20, Section 3.1).

Each round it reads the messages to the coalition and then sends the messages of the coalition. -/
structure NetAdversary (hs : OracleSpec ι) (C : Committee) (E : Type) where
  State : Type
  start : OracleComp (unifSpec + hs) State
  round : State → (C.Party → C.Party → Option (Msg E)) →
    OracleComp (unifSpec + hs) (State × (C.Party → C.Party → Option (Msg E)))

/-- Where the steps of the adversary and the local steps of the honest operators run. -/
structure Roles (hs : OracleSpec ι) (m : Type → Type) where
  adversary : ∀ {β : Type}, OracleComp (unifSpec + hs) β → m β
  honest : ∀ {β : Type}, OracleComp (unifSpec + hs) β → m β

/-- Both roles on the one copy of the oracles, as the public games have them. -/
def publicRoles : Roles hs (OracleComp (unifSpec + hs)) := ⟨fun oa => oa, fun oa => oa⟩

section Network

variable {α : Type}

def Step.outbox : Step hs C E G α → Mail C E
  | .wait outbox _ => outbox
  | _ => fun _ => none

/-- The message to `j` in a round, with the abort frame of an operator that aborted. -/
def Step.delivered : Step hs C E G α → Mail C E
  | .wait outbox _ => outbox
  | .done none => fun _ => some .abort
  | _ => fun _ => none

def Step.output : Step hs C E G α → Option α
  | .done out => out
  | _ => none

def Step.isDone : Step hs C E G α → Prop
  | .done _ => True
  | _ => False

end Network

section Execution

variable {m : Type → Type} [Monad m] {α : Type}

attribute [local instance] Classical.propDecidable

/-- One synchronous round.
The rushing adversary reads the messages to the coalition and sends the messages of the
coalition.
An honest operator that calls a functionality aborts. -/
def stepRound (Ro : Roles hs m) (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (steps : C.Party → Step hs C E G α) :
    m (A.State × (C.Party → Step hs C E G α) × (C.Party → C.Party → Option (Msg E))) := do
  let (state, sent) ← Ro.adversary (A.round state fun c i =>
    if c ∈ D.1 ∧ i ∉ D.1 then (steps i).outbox c else none)
  let steps' ← OverPermutation.sequenceFin fun j => match steps j with
    | .done out => pure (Step.done out)
    | .wait _ resume => if j ∈ D.1 then pure (Step.done none) else
        Ro.honest (advance (resume fun k => if k ∈ D.1 then sent k j else (steps k).delivered j))
    | .call _ _ => pure (Step.done none)
  pure (state, steps', sent)

/-- Run the honest programs for at most `fuel` rounds.
It stops when every honest program is done.
A program that is still running then aborts. -/
def executeRounds (Ro : Roles hs m) (D : Coalition C) (A : NetAdversary hs C E) :
    ℕ → A.State → (C.Party → Step hs C E G α) → m (A.State × (C.Party → Option α))
  | 0, state, steps => pure (state, fun i => (steps i).output)
  | fuel + 1, state, steps =>
    if ∀ i, i ∉ D.1 → (steps i).isDone then pure (state, fun i => (steps i).output) else do
    let (state, steps, _) ← stepRound Ro D A state steps
    executeRounds Ro D A fuel state steps

/-- The first steps of the honest programs. -/
def startSteps (Ro : Roles hs m) (D : Coalition C) (program : C.Party → PartyM hs C E G α) :
    m (C.Party → Step hs C E G α) :=
  OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure (Step.done none) else Ro.honest
      (advance (program i).run)

/-- One phase of at most `fuel` rounds. -/
def executePhase (Ro : Roles hs m) (D : Coalition C) (A : NetAdversary hs C E) (fuel : ℕ)
    (state : A.State)
    (program : C.Party → PartyM hs C E G α) : m (A.State × (C.Party → Option α)) := do
  executeRounds Ro D A fuel state (← startSteps Ro D program)

end Execution

end ThresholdLeanXmss.Dkg

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Game

/-!
# The ceremony game

The adversary starts ceremonies after seed generation and its vote. The output simulator follows
Goyal and Song, Theorem 2, and each ceremony uses the vote of Goldwasser and Lindell.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The held state and the oracle `Aux` -/

/-- **The held state** contains keys from seed generation and the honest outputs of each
ceremony, most recent first. -/
structure Held (C : Committee) where
  keys : C.Party → Option (Tsig.Keys C)
  kept : List (Tree × (C.Party → Option GenTree))

/-- **The auxiliary oracle** models other uses of the held state, including signing. Its answers
can use its own state, the seeds, coins and the hash oracle. -/
structure AuxOracle (hs : OracleSpec ι) (C : Committee) where
  Query : Type
  spec : OracleSpec Query
  State : Type
  init : State
  answer : Held C → State → (x : Query) → OracleComp (unifSpec + hs) (spec x × State)

/-- The oracle `Aux` in the world with the stream oracle. It never calls that oracle. -/
@[reducible] def AuxOracle.liftStreams (X : AuxOracle hs C) : AuxOracle (StreamWorld hs C) C where
  Query := X.Query
  spec := X.spec
  State := X.State
  init := X.init
  answer held state x := Dkg.liftStreams (X.answer held state x)

/-- The oracle with no query. -/
def noAux : AuxOracle hs C := ⟨Empty, fun x => x.elim, Unit, (), fun _ _ x => x.elim⟩

/-! ## The adversary and its budget -/

/-- A ceremony request returns the output that each operator keeps. -/
def CeremonySpec (C : Committee) : OracleSpec Tree := fun _ => C.Party → Option GenTree

/-- An adversary of the ceremony game. `net` plays the static coalition on the network. `main`
starts the ceremonies and asks `Aux`, and it gives a guess. Both share one state. -/
structure CeremonyAdversary (hs : OracleSpec ι) (C : Committee) (E : Type) (X : AuxOracle hs C)
    where
  net : NetAdversary hs C E
  main : OracleComp ((unifSpec + hs) + ((CeremonySpec C + X.spec) + StateSpec net.State)) Bool

/-- The adversary in the world with the stream oracle. It never calls that oracle. -/
def CeremonyAdversary.liftStreams {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X) :
    CeremonyAdversary (StreamWorld hs C) C E X.liftStreams where
  net :=
    { State := A.net.State
      start := Dkg.liftStreams A.net.start
      round := fun state sent => Dkg.liftStreams (A.net.round state sent) }
  main := simulateQ (fun t => match t with
    | .inl (.inl n) => query
        (spec := (unifSpec + StreamWorld hs C) + ((CeremonySpec C + X.spec) + StateSpec A.net.State))
          (.inl (.inl n))
    | .inl (.inr x) => query
        (spec := (unifSpec + StreamWorld hs C) + ((CeremonySpec C + X.spec) + StateSpec A.net.State))
          (.inl (.inr (.inl x)))
    | .inr t => query
        (spec := (unifSpec + StreamWorld hs C) + ((CeremonySpec C + X.spec) + StateSpec A.net.State))
          (.inr t)) A.main

/-- A hash call of `main`. -/
def IsMainHash (hs : OracleSpec ι) (C : Committee) (X : AuxOracle hs C) (σ : Type) :
    ((unifSpec + hs) + ((CeremonySpec C + X.spec) + StateSpec σ)).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- A query of `main` to `Aux`. -/
def IsAuxQuery (hs : OracleSpec ι) (C : Committee) (X : AuxOracle hs C) (σ : Type) :
    ((unifSpec + hs) + ((CeremonySpec C + X.spec) + StateSpec σ)).Domain → Prop
  | .inr (.inl (.inr _)) => True
  | _ => False

section Budgets

variable (C) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- The adversary's round limit includes seed generation and every admitted ceremony with their
votes. -/
def ceremonyRounds : ℕ :=
  setupRounds + 1 + ceremonies * (baseTreeFuel C circuits settings + 1)

variable {C}

/-- The hash budget `q` of an adversary with the oracle `Aux`. The bounds on the hash calls of its
start, of each round, of `main` and of each answer of `Aux` hold on every path, and their
worst-case sum is at most `q`. The hash calls of `Aux` are in the budget. -/
def CeremonyHashBounded {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X) (q : ℕ) : Prop :=
  ∃ start step main asked answer : ℕ,
    start + ceremonyRounds C circuits settings ceremonies * step + main + asked * answer ≤ q ∧
    IsQueryBoundP A.net.start (IsNetHash hs) start ∧
    (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash hs) step) ∧
    IsQueryBoundP A.main (IsMainHash hs C X A.net.State) main ∧
    IsQueryBoundP A.main (IsAuxQuery hs C X A.net.State) asked ∧
    (∀ held state x, IsQueryBoundP (X.answer held state x) (IsNetHash hs) answer)

end Budgets

/-! ## The operators of a ceremony -/

section Party

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings)

/-- Each operator runs the full tree generation on its held keys in the ceremony's session. An
operator without keys aborts. -/
def ceremonyParty (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : Tree) :
    PartyM hs C E RealSpec GenTree :=
  match keys with
  | none => failure
  | some keys =>
      Program.party hash K settings.mode none
        (treeGen (C := C) circuits settings.batchSize keys.publicParam tree (2 ^ LAYER_HEIGHT))
        (·.output) (contextOf i keys) ⟨[], none⟩ session

/-- The program of operator `i` in an emulated ceremony of `tree` with the shifts `shifts`. It runs
`treeGen` on its keys of the seed generation, with the shift at each opening. -/
def emulatedCeremonyParty (D : Coalition C) (shifts : List (List Bit)) (session : ℕ)
    (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : Tree) : PartyM hs C E RealSpec GenTree :=
  match keys with
  | none => failure
  | some keys =>
      Program.party hash K settings.mode (some ⟨D, shifts⟩)
        (treeGen (C := C) circuits settings.batchSize keys.publicParam tree (2 ^ LAYER_HEIGHT))
        (·.output) (contextOf i keys) ⟨[], none⟩ session

/-- The programs of an emulated ceremony of `tree` on the keys `keys`. The shifts come one time
before the phase, from the clear evaluation on the seeds `dealer` and on the seeds `seeds` of the
emulation, at the parameter of the game. So the run opens the tree of the dealer. -/
def emulatedCeremonyParties (D : Coalition C) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) :
    OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree) := do
  let shifts ← (treeGen (C := C) circuits settings.batchSize (gameParam D keys) tree
    (2 ^ LAYER_HEIGHT)).shifts hash.toHash dealer seeds ⟨[], none⟩
  pure fun i => emulatedCeremonyParty hash K circuits settings D shifts session i (keys i) tree

/-- The output simulator of Goyal and Song, Theorem 2, shifts each batch by the public opening
and its clear value on the emulated seeds. It uses no hidden dealer key. -/
def simulatedCeremonyParties (D : Coalition C) (seeds : C.Term → Seed) (publicTree : GenTree)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) :
    OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree) := do
  let clear ← (treeGen (C := C) circuits settings.batchSize (gameParam D keys) tree
    (2 ^ LAYER_HEIGHT)).clear hash.toHash seeds ⟨[], none⟩
  let shifts := List.zipWith (List.zipWith (· + ·)) (genLeak settings.batchSize publicTree)
    (clear.openings.map (·.1))
  pure fun i => emulatedCeremonyParty hash K circuits settings D shifts session i (keys i) tree

/-- The programs of a ceremony with the dealer of the tree. The dealer gives the tree `dealerTree`
on its seeds, and the simulator runs from that tree. -/
def dealerCeremonyParties (D : Coalition C) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) :
    OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree) := do
  let publicTree ← dealerTree hash.toHash (gameParam D keys) dealer tree
  simulatedCeremonyParties hash K circuits settings D seeds publicTree keys session tree

end Party

/-- Programs with no step before the phase. -/
def localParties (program : ℕ → C.Party → Tree → PartyM hs C E RealSpec GenTree) (session : ℕ)
    (tree : Tree) : OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree) :=
  pure fun i => program session i tree

/-! ## The game on the network -/

/-- The count of the earlier ceremonies of `tree` in the kept list. -/
def attemptsOf (tree : Tree) (kept : List (Tree × (C.Party → Option GenTree))) : ℕ :=
  kept.countP fun r => decide (r.1 = tree)

/-- Two ceremonies with different trees or different attempts have different sessions. -/
theorem sessionOf_injective {tree tree' : Tree} {attempt attempt' : ℕ}
    (h : sessionOf tree attempt = sessionOf tree' attempt') : tree = tree' ∧ attempt = attempt' := by
  cases tree <;> cases tree' <;> obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp h
  · exact ⟨rfl, h₂⟩
  · omega
  · omega
  · exact ⟨congrArg Tree.bottom (Fin.ext (by omega)), h₂⟩

/-- The state of the game after the seed generation. The session of a ceremony of a tree is
`sessionOf tree attempt`, with the count of the earlier ceremonies of that tree as the attempt. -/
structure CeremonyState (C : Committee) (σ α : Type) where
  adversary : σ
  held : Held C
  flag : Bool
  aux : α

/-- The state after the seed generation with the outputs `keys` and its vote `ok`. The flag holds
when the seeds differ before the vote or when the kept keys split. -/
def ceremonySeedState {σ α : Type} (D : Coalition C) (state : σ)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (aux : α) : CeremonyState C σ α :=
  ⟨state, ⟨committed ok keys, []⟩, seedsDiffer D keys || split D (committed ok keys), aux⟩

section Game

variable {m : Type → Type} [Monad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : RowCircuits) (settings : Settings)
  (D : Coalition C) (ceremonies : ℕ)
  (program : ℕ → Tree → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree))
  (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + hs) Bool)

/-- Each admitted ceremony runs in a distinct session and ends with the vote of Goldwasser and
Lindell, Section 1.5. The flag records the monitor before the vote and any split after it.
Requests beyond the ceremony limit receive no output. -/
def ceremonyRequest {α : Type} (A : NetAdversary hs C E) (tree : Tree) :
    StateT (CeremonyState C A.State α) m (C.Party → Option GenTree) := do
  let s ← get
  if s.held.kept.length < ceremonies then
    let parties ← StateT.lift (Ro.honest (program (sessionOf tree (attemptsOf tree s.held.kept)) tree))
    let (state, outputs) ← StateT.lift (executePhase Ro D A (baseTreeFuel C circuits settings)
      s.adversary parties)
    let bad ← StateT.lift (Ro.honest (monitor s.held.keys tree outputs))
    let (state, ok) ← StateT.lift (voteRound Ro D A state fun i =>
      (outputs i).bind fun t => (s.held.keys i).map fun keys =>
        genVote hash keys.publicParam tree t)
    let kept := committed ok outputs
    set { s with
      adversary := state
      held := ⟨s.held.keys, (tree, kept) :: s.held.kept⟩
      flag := s.flag || bad || split D kept }
    pure kept
  else pure fun _ => none

/-- A query to `Aux` on the held state. Its hash calls are calls of the adversary. -/
def auxRequest {σ : Type} (X : AuxOracle hs C) (x : X.Query) :
    StateT (CeremonyState C σ X.State) m (X.spec x) := do
  let s ← get
  let (answer, aux) ← StateT.lift (Ro.adversary (X.answer s.held s.aux x))
  set { s with aux := aux }
  pure answer

/-- The forger can use coins, hash calls, ceremonies, the auxiliary oracle and its own state
cell. -/
def ceremonyImpl {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X) :
    QueryImpl ((unifSpec + hs) + ((CeremonySpec C + X.spec) + StateSpec A.net.State))
        (StateT (CeremonyState C A.net.State X.State) m) := fun t =>
  match t with
  | .inl t => StateT.lift (Ro.adversary (liftM ((unifSpec + hs).query t)))
  | .inr (.inl (.inl tree)) =>
      ceremonyRequest Ro hash circuits settings D ceremonies program monitor A.net tree
  | .inr (.inl (.inr x)) => auxRequest Ro X x
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

end Game

/-! ## The games -/

section Games

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (D : Coalition C) (ceremonies : ℕ)

/-- The game runs seed generation and its vote before the adversary requests ceremonies and uses
the auxiliary oracle. It returns the guess, final state and monitor flag. -/
def ceremonyGameRun {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X)
    (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
      OracleComp (unifSpec + hs) Bool) :
    OracleComp (unifSpec + hs) (Bool × CeremonyState C A.net.State X.State) := do
  let (state, keys, ok) ← seedPhase hash D A.net
  (simulateQ (ceremonyImpl publicRoles hash circuits settings D ceremonies
    (localParties fun session i => ceremonyParty hash K circuits settings session i (committed ok keys i))
    monitor A) A.main).run (ceremonySeedState D state keys ok X.init)

/-- The ceremony game with the real runs. The coalition `D` is fixed before the seed generation
for the life of the keys. -/
def ceremonyGame {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X) :
    OracleComp (unifSpec + hs) Bool :=
  (·.1) <$> ceremonyGameRun hash K circuits settings D ceremonies A noBaseMonitor.tree

/-- The game of inconsistent seeds, of an output of a ceremony that is not the tree of the dealer
on the seeds and the parameter of the game, or of a split after one of the votes. -/
def ceremonyTreeGame {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X) :
    OracleComp (unifSpec + hs) Bool :=
  (·.2.flag) <$> ceremonyGameRun hash K circuits settings D ceremonies A
    (wrongTree hash.toHash D).tree

/-- The run of the game with the programs `program dealer seeds` of the ceremonies after the real
seed generation and its vote. The dealer takes a fresh seed for each term that the coalition
lacks and a fresh pair key for each pair of two honest operators. The ceremonies run on the keys
of the seed generation, and the held keys that `Aux` reads are the keys of the dealer. -/
def dealtGameRun {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X)
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → Tree →
      OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree)) :
    OracleComp (unifSpec + hs) (Bool × CeremonyState C A.net.State X.State) := do
  let (state, keys, ok) ← seedPhase hash D A.net
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let dealt : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)
  (simulateQ (ceremonyImpl publicRoles hash circuits settings D ceremonies
    (program (gameSeeds D (committed ok dealt)) (gameSeeds D (committed ok keys))
      (committed ok keys))
    noBaseMonitor.tree A) A.main).run (ceremonySeedState D state dealt ok X.init)

/-- The ceremony game with the emulated runs. Each ceremony is the emulated run of `treeGen`, and
it opens the tree of the dealer. -/
def emulatedCeremonyGame {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X) :
    OracleComp (unifSpec + hs) Bool :=
  (·.1) <$> dealtGameRun hash circuits settings D ceremonies A
    (emulatedCeremonyParties hash K circuits settings D)

/-! ## The honest run and the dealer of one tree -/

/-- The keys and the tree of one ceremony, at each operator. -/
abbrev CeremonyOutputs (C : Committee) := C.Party → Option (Tsig.Keys C) × Option GenTree

/-- The honest run of the seed generation and of one ceremony of `tree`, with no corrupt operator
and the two votes. -/
def honestCeremony (tree : Tree) : OracleComp (unifSpec + hs) (CeremonyOutputs C) := do
  let net : NetAdversary hs C E := honestNet
  let (state, keys, ok) ← seedPhase hash noCoalition net
  let (kept, _) ← (ceremonyRequest (α := Unit) publicRoles hash circuits settings noCoalition 1
    (localParties fun session i => ceremonyParty hash K circuits settings session i (committed ok keys i))
    noBaseMonitor.tree net tree).run (ceremonySeedState noCoalition state keys ok ())
  pure fun i => (committed ok keys i, kept i)

end Games

/-- `KeyGen` of the dealer, and its tree `tree` in the generated form, at each operator. -/
def dealerCeremony (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (tree : Tree) :
    OracleComp (unifSpec + hs) (CeremonyOutputs C) := do
  let dealer ← Tsig.dealerKeyGen hash
  let publicTree ← dealerTree hash dealer.publicParam dealer.seeds tree
  pure fun i => (some (dealer.keys i), some publicTree)

end ThresholdLeanXmss.Dkg.TreeGeneration

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Simulation

/-!
# The stopped experiment of the simulation claim and its five hops

The proof of `SimulationClaim` compares six worlds. Each world answers the queries of one
distinguisher.

- The experiment stops at the first bad event. After the stop each query has a fixed answer.
- A bad event is two terms with one seed, or a tagged hash call with the seed of a hidden term.
- Two worlds agree before the stop if each event on the output has the same probability
  together with "no stop". The output can hold the whole transcript.
- So the stop has the same probability in each world, and it is charged one time.

| World | Tagged hash inputs | `value x` |
| --- | --- | --- |
| `realWorld` | The random oracle on bytes | `F` on the random oracle |
| `splitWorld` | A private lazy table on bytes | `F` on the private table |
| `eagerWorld false` | The term slots are a table that is sampled at the start | The sum of the slots of `x` |
| `eagerWorld true` | The same table, with `f` sampled first | `f x` |
| `lazyWorld` | A term slot gets its value at its first read. An exposed point gets `f x` first | `f x`, sampled at the first read |
| `idealWorld` | The table of `simulator C` on bytes | `f x`, sampled at the first read |
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open EthLib.Cryptography.Hash.Keccak (Lanes2 digestEquiv)
open EthLib.Base (listEquivByteArray)
open Tsig (Point Hash prfInput)

variable {C : Committee}

instance : Fintype Layer := ⟨{.bottom, .top}, fun layer => by cases layer <;> simp⟩

/-- The points are a finite type, so a table on all points has a uniform law. -/
instance : Fintype Point :=
  Fintype.ofEquiv ((Layer × UInt32 × Fin V × Fin CHAIN_LENGTH) ⊕ (Layer × UInt32))
    { toFun := fun
        | .inl (layer, e, i, mu) => .chain layer e i mu
        | .inr (layer, e) => .randomizer layer e
      invFun := fun
        | .chain layer e i mu => .inl (layer, e, i, mu)
        | .randomizer layer e => .inr (layer, e)
      left_inv := by rintro (⟨_, _, _, _⟩ | ⟨_, _⟩) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

/-- The monad of a world, with coins and the random oracle on bytes. -/
abbrev RomComp := OracleComp (unifSpec + HashSpec)

/-! ## The stop -/

/-- The cause of a stop. -/
inductive Stop (C : Committee)
  | collision
  | hit (T : C.Term)

/-- A term that no corrupt operator holds. -/
def Hidden (corrupt : Finset C.Party) (T : C.Term) : Prop := corrupt ⊆ T.1

/-- The 32 bytes of a tagged hash input at the place of the key. -/
def keyBytes (input : HashInput) : List UInt8 := (input.drop 32).take 32

/-- A tagged hash call of the distinguisher with the seed of the hidden term `T` at the place of the
key. -/
def HitAt (seeds : C.Term → Seed) (corrupt : Finset C.Party) (T : C.Term) : (DistinguisherSpec C).Domain → Prop
  | .inl (.inr input) => Tagged input ∧ Hidden corrupt T ∧ keyBytes input = (seeds T).bytes.toList
  | _ => False

/-- The answer to each query after the stop. -/
def frozenAnswer : (t : (DistinguisherSpec C).Domain) → (DistinguisherSpec C).Range t
  | .inl (.inl _) => (0 : Fin _)
  | .inl (.inr _) => (0 : HashOutput)
  | .inr (.corrupt _) => (none : Option (OperatorKeys C))
  | .inr (.eval ..) => (none : Option Digest)
  | .inr (.value _) => (⟨0, 0⟩ : Digest)

/-- A world answers each query of a distinguisher from a private state. The stop reads the seeds of
the terms and the corrupt operators. -/
structure World (C : Committee) where
  State : Type
  init : RomComp State
  step : State → (t : (DistinguisherSpec C).Domain) → RomComp ((DistinguisherSpec C).Range t × State)
  seeds : State → C.Term → Seed
  corrupt : State → Finset C.Party

open Classical in
/-- One step of the stopped experiment. A hit stops the experiment before the answer. -/
def World.stoppedStep (world : World C) (st : world.State × Option (Stop C)) (t : (DistinguisherSpec C).Domain) :
    RomComp ((DistinguisherSpec C).Range t × (world.State × Option (Stop C))) :=
  if st.2.isSome then pure (frozenAnswer t, st)
  else if h : ∃ T, HitAt (world.seeds st.1) (world.corrupt st.1) T t then
    pure (frozenAnswer t, st.1, some (.hit h.choose))
  else (fun r => (r.1, r.2, none)) <$> world.step st.1 t

open Classical in
/-- The stopped experiment from a start state. Two terms with one seed stop it at the start. -/
def World.stoppedFrom (world : World C) {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α)
    (state : world.State) : RomComp (α × Option (Stop C)) :=
  let oracle : QueryImpl (DistinguisherSpec C) (StateT (world.State × Option (Stop C)) RomComp) :=
    fun t => StateT.mk fun st => world.stoppedStep st t
  (fun r => (r.1, r.2.2)) <$> (simulateQ oracle distinguisher).run
    (state, if Function.Injective (world.seeds state) then none else some .collision)

/-- The stopped experiment in the random-oracle model. It gives the output of the distinguisher
and the cause of the stop. -/
def World.run (world : World C) {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) :
    ProbComp (α × Option (Stop C)) :=
  runIn (randomOracleModel HashSpec) (world.init >>= world.stoppedFrom distinguisher)

/-- Two worlds agree before the stop. Each event on the output has the same probability
together with "no stop". -/
def World.AgreesBeforeStop (world world' : World C) : Prop :=
  ∀ {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) (p : α → Prop),
    Pr{let r ← world.run distinguisher}[p r.1 ∧ r.2 = none] =
      Pr{let r ← world'.run distinguisher}[p r.1 ∧ r.2 = none]

/-- The agreement before the stop is transitive. -/
theorem World.AgreesBeforeStop.trans {world₁ world₂ world₃ : World C} (h : world₁.AgreesBeforeStop world₂)
    (h' : world₂.AgreesBeforeStop world₃) : world₁.AgreesBeforeStop world₃ :=
  fun distinguisher p => (h distinguisher p).trans (h' distinguisher p)

/-- Worlds that agree before the stop have one probability of the stop. -/
theorem World.AgreesBeforeStop.stop_eq {world world' : World C} (h : world.AgreesBeforeStop world')
    {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) :
    Pr{let r ← world.run distinguisher}[r.2.isSome] = Pr{let r ← world'.run distinguisher}[r.2.isSome] := by
  have key : ∀ w : World C, Pr{let r ← w.run distinguisher}[r.2.isSome] =
      1 - Pr{let r ← w.run distinguisher}[True ∧ r.2 = none] := fun w => by
    rw [← prEvent_not_eq_one_sub]
    exact le_antisymm (prEvent_mono _ _ _ fun r hr => by simpa using Option.ne_none_iff_isSome.mpr hr)
      (prEvent_mono _ _ _ fun r hr => by simpa [Option.isSome_iff_ne_none] using hr)
  rw [key, key, h distinguisher fun _ => True]

/-! ## The two end worlds -/

/-- The world of `realExperiment true`. -/
def realWorld (C : Committee) : World C where
  State := MasterKey C × Log C
  init := do
    let master ← (liftM (sampleMasterKey (C := C)) : RomComp _)
    pure (master, Log.empty)
  step st
    | .inl t => (fun u => (u, st)) <$> liftM ((unifSpec + HashSpec).query t)
    | .inr request => (fun r => (r.1, st.1, r.2)) <$> realStep true st.1 st.2 request
  seeds st := st.1.seeds
  corrupt st := st.2.corrupt

/-- The world of `idealExperiment true (simulator C)`. The stop reads the seeds of the simulator. -/
def idealWorld (C : Committee) : World C where
  State := Log C × Table × SimulatorState C
  init := do
    let state ← (liftM (simulator C).init : RomComp _)
    pure (Log.empty, fun _ => none, state)
  step st t := idealStep true (simulator C) st t
  seeds st := st.2.2.master.seeds
  corrupt st := st.1.corrupt

/-! ## Worlds with a private table -/

/-- A world with a private table for the tagged hash inputs.

- `read` is one tagged hash call, of the distinguisher or of a share.
- `value` gets the hash calls of the world.
- `expose` runs before the answer to an accepted share (with its point) or to an accepted
  corruption (with no point), under the log after the query. -/
structure TableWorld (C : Committee) where
  State : Type
  init : RomComp State
  master : State → MasterKey C
  read : HashInput → StateT State RomComp HashOutput
  value : Hash C (StateT State RomComp) → Point → StateT State RomComp Digest
  expose : Log C → Option Point → StateT State RomComp Unit

/-- The hash calls of `F` and of `Eval'` on the private table. -/
def TableWorld.hash (world : TableWorld C) : Hash C (StateT world.State RomComp) :=
  Hash.ofBytes (fun _ => pure ⟨0, 0, 0, 0⟩) fun input => digestEquiv <$> world.read (listEquivByteArray.symm input)

/-- The answers of a world with a private table. A hash call with no tag goes to the random
oracle. -/
def TableWorld.step (world : TableWorld C) (st : world.State × Log C) :
    (t : (DistinguisherSpec C).Domain) → RomComp ((DistinguisherSpec C).Range t × (world.State × Log C))
  | .inl (.inl n) => (fun u => (u, st)) <$> liftM ((unifSpec + HashSpec).query (.inl n))
  | .inl (.inr input) =>
      if Tagged input then (fun r => (r.1, r.2, st.2)) <$> (world.read input).run st.1
      else (fun u => (u, st)) <$> liftM ((unifSpec + HashSpec).query (.inr input))
  | .inr (.corrupt i) =>
      match st.2.step true (.corrupt i) with
      | none => pure (none, st)
      | some next => do
          let (_, state) ← (world.expose next none).run st.1
          pure (some ((world.master state).keys i), state, next)
  | .inr (.eval i J x ec) =>
      match st.2.step true (.eval i J x ec) with
      | none => pure (none, st)
      | some next => do
          let (_, state) ← (world.expose next (some x)).run st.1
          let (share, state) ← (evalShare world.hash ((world.master state).keys i) i J x ec).run state
          pure (some share, state, next)
  | .inr (.value x) => (fun r => (r.1, r.2, st.2)) <$> (world.value world.hash x).run st.1

/-- A world with a private table as a world. -/
def TableWorld.world (world : TableWorld C) : World C where
  State := world.State × Log C
  init := (fun state => (state, Log.empty)) <$> world.init
  step := world.step
  seeds st := (world.master st.1).seeds
  corrupt st := st.2.corrupt

/-- A value of a lazy table, sampled at the first read. -/
def sampleAt {κ : Type} [DecidableEq κ] (table : κ → Option HashOutput) (k : κ) :
    RomComp (HashOutput × (κ → Option HashOutput)) :=
  match table k with
  | some output => pure (output, table)
  | none => do
      let output ← (liftM ($ᵗ HashOutput : ProbComp _) : RomComp _)
      pure (output, Function.update table k (some output))

/-- The digest that `F` and `Eval'` read in a hash output, namely its first 16 bytes. -/
def lowHalf (output : HashOutput) : Digest := Lanes2.read ⟨(digestEquiv output).toArray⟩ 0

/-- The sum of one digest for each term, in the order of `F`. -/
def termSum (low : C.Term → Digest) : Digest := (C.terms.map low).foldl Tsig.xor ⟨0, 0⟩

open Classical in
/-- The term slot with the bytes of a hash input, if there is one. -/
def slotOf (seeds : C.Term → Seed) (input : HashInput) : Option (C.Term × Point) :=
  if h : ∃ slot : C.Term × Point, listEquivByteArray.symm (prfInput (seeds slot.1) slot.2) = input then
    some h.choose
  else none

/-! ## Hop 1: the split of the random oracle -/

/-- The split world. Each tagged hash input, also a malformed one, is in one private lazy table.
`value x` is `F` on that table. -/
def splitWorld (C : Committee) : TableWorld C where
  State := MasterKey C × (HashInput → Option HashOutput)
  init := do
    let master ← (liftM (sampleMasterKey (C := C)) : RomComp _)
    pure (master, fun _ => none)
  master st := st.1
  read input := StateT.mk fun st => (fun r => (r.1, st.1, r.2)) <$> sampleAt st.2 input
  value hash x := do Tsig.F hash (← get).1.seeds x
  expose _ _ := pure ()

/-! ## Hop 2 and hop 3: the eager term slots, and `f` first -/

/-- The state of an eager world, namely the master key, `f`, the table of the term slots, and the
lazy table of each other tagged hash input. -/
structure EagerState (C : Committee) where
  master : MasterKey C
  f : Point → Digest
  slots : C.Term × Point → HashOutput
  table : HashInput → Option HashOutput

/-- The table of the term slots with `F = f`. At each point the slot of the first term gets the low
half that makes the sum of the low halves equal to `f x`. Each high half stays. -/
def fiberSlots (f : Point → Digest) (u : C.Term × Point → HashOutput) : C.Term × Point → HashOutput :=
  fun slot =>
    if C.terms.head? = some slot.1 then
      programmed (((C.terms.filter (· ≠ slot.1)).map fun T => lowHalf (u (T, slot.2))).foldl Tsig.xor (f slot.2))
        (u slot)
    else u slot

/-- The start state of an eager world. With `fiber`, the table of the term slots has `F = f`. -/
def eagerState (fiber : Bool) (master : MasterKey C) (f : Point → BitVec 128) (u : C.Term × Point → HashOutput) :
    EagerState C :=
  ⟨master, fun x => Tsig.lanes2 (f x), if fiber then fiberSlots (fun x => Tsig.lanes2 (f x)) u else u, fun _ => none⟩

/-- The eager worlds. The term slots of all points are sampled at the start. A tagged hash
input with the bytes of a term slot reads the table of the slots.

- Without `fiber`, `value x` is the sum of the slots of `x`. It writes nothing that a later query reads.
- With `fiber`, `f` is sampled first and `value x` is `f x`. -/
def eagerWorld (C : Committee) (fiber : Bool) : TableWorld C where
  State := EagerState C
  init := do
    let master ← (liftM (sampleMasterKey (C := C)) : RomComp _)
    let f ← (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _)
    let u ← (liftM ($ᵗ (C.Term × Point → HashOutput) : ProbComp _) : RomComp _)
    pure (eagerState fiber master f u)
  master st := st.master
  read input := StateT.mk fun st =>
    match slotOf st.master.seeds input with
    | some slot => pure (st.slots slot, st)
    | none => (fun r => (r.1, { st with table := r.2 })) <$> sampleAt st.table input
  value _ x := do
    let st ← get
    pure (if fiber then st.f x else termSum fun T => lowHalf (st.slots (T, x)))
  expose _ _ := pure ()

/-! ## Hop 4: the lazy completion -/

/-- The state of the lazy world. `cache` holds the term slots that a share, a tagged hash call of
the distinguisher or a completion gave a value. `value` never writes it. -/
structure LazyState (C : Committee) where
  master : MasterKey C
  f : Table
  cache : C.Term × Point → Option HashOutput
  table : HashInput → Option HashOutput
  points : List Point
  completed : List Point

/-- A term slot, sampled at the first read. -/
def lazySlot (slot : C.Term × Point) : StateT (LazyState C) RomComp HashOutput := StateT.mk fun st =>
  (fun r => (r.1, { st with cache := r.2 })) <$> sampleAt st.cache slot

/-- `f x`, sampled at the first read. -/
def lazyValue (x : Point) : StateT (LazyState C) RomComp Digest := StateT.mk fun st =>
  (fun r => (r.1, { st with f := r.2 })) <$> (readTable x).run st.f

/-- The cache gets `F(x) = f x`, as `complete` of the simulator. The first term of `x` with no value
in the cache gets the value that makes the sum equal to `f x`. -/
def lazyComplete (x : Point) : StateT (LazyState C) RomComp Unit := do
  let value ← lazyValue x
  let st ← get
  if x ∈ st.completed then return
  match C.terms.find? fun T => (st.cache (T, x)).isNone with
  | none => pure ()
  | some slack => do
      let others ← (C.terms.filter (· ≠ slack)).mapM fun T => lowHalf <$> lazySlot (T, x)
      let rest ← (liftM ($ᵗ HashOutput : ProbComp _) : RomComp _)
      modify fun st => { st with
        cache := Function.update st.cache (slack, x) (some (programmed (others.foldl Tsig.xor value) rest)) }
  modify fun st => { st with completed := x :: st.completed }

open Classical in
/-- The completion before a share, and the sweep before the keys of a corruption. -/
def lazyExpose (log : Log C) : Option Point → StateT (LazyState C) RomComp Unit
  | some x => if log.Exposed x then lazyComplete x else modify fun st => { st with points := x :: st.points }
  | none => do (← get).points.forM fun x => if log.Exposed x then lazyComplete x else pure ()

/-- The lazy world. A term slot gets its value at its first read, and `f` is sampled at the first
read. An exposing share completes its point before the share. An exposing corruption completes each
point with a share before the keys. -/
def lazyWorld (C : Committee) : TableWorld C where
  State := LazyState C
  init := do
    let master ← (liftM (sampleMasterKey (C := C)) : RomComp _)
    pure ⟨master, fun _ => none, fun _ => none, fun _ => none, [], []⟩
  master st := st.master
  read input := StateT.mk fun st =>
    match slotOf st.master.seeds input with
    | some slot => (lazySlot slot).run st
    | none => (fun r => (r.1, { st with table := r.2 })) <$> sampleAt st.table input
  value _ := lazyValue
  expose := lazyExpose

end ThresholdLeanXmss.Tprf

module

public import ThresholdLeanXmssDkg.Ceremony
public import ThresholdLeanXmssDkg.Mpc.Coalition

/-!
# The instruction set, the symbolic state and the executor
The executor runs a list of instructions at one operator in a real or emulated run.
The symbolic state of each prefix determines whether the program is well formed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open OracleComp OracleSpec ENNReal

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-! ## The instructions -/

/-- The oracle of a public step, `H` of leanXMSS on lanes. A public step has no coin, no PRF call
and no mask call. -/
abbrev PublicSpec := Array UInt64 →ₒ Lanes4

/-- The hash calls of the signing side in a public step. Only `lanes` is a query. -/
def publicHash : Tsig.Hash C (OracleComp PublicSpec) where
  lanes input := (query (spec := PublicSpec) input : OracleComp PublicSpec Lanes4)
  prf _ _ := pure ⟨0, 0⟩
  mask _ _ _ _ := pure ⟨0, 0⟩

/-- The queries of a public step as hash calls. -/
def publicImpl (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) :
    QueryImpl PublicSpec (OracleComp (unifSpec + hs)) := fun input => hash.lanes input

/-- The birth record of a block: its points, and the circuits that the registers can select for
it. -/
structure Block where
  points : List Tsig.Point
  menu : List Circuit

/-- The circuit `k` of the menu of a block. An index above the menu gives the last circuit. -/
def Block.circuit (b : Block) (k : ℕ) : Circuit :=
  (b.menu[min k (b.menu.length - 1)]?).getD ⟨[], []⟩

/-- A block has a circuit, and each circuit of its menu has an output. So each batch has a tuple,
and no check runs on zero tuples. -/
def Block.wellFormed (b : Block) : Bool :=
  !b.menu.isEmpty && b.menu.all fun c => decide (0 < c.outputs.length)

/-- **An instruction** of a program, on the public registers `P`.

The registers select one circuit of the menu of each block at the birth of the block. So an
opened value can select the gates of a later instruction, and never an instruction. -/
inductive Instr (P : Type) where
  /-- A new block: the sharing of the PRF values of its points under the shared seeds, a `Rand`
  with chosen input (`doc/dkg.md` 3.1). `select` reads the circuit of the block. -/
  | input (block : Block) (select : P → ℕ)
  /-- The next AND layer of the selected circuits by `F_mult` (GS20, Protocol 19, step 3). -/
  | and
  /-- The output sharing, the outputs of the selected circuits. -/
  | out
  /-- `Rerand` of the output sharing (BBY23, Section 4.3). -/
  | rerand
  /-- The check of the tuples by `F_multVerify` (GS20, Protocols 13 to 15), with the comparison of
  the views of each term (CGH+18, Protocol 3.3). -/
  | check
  /-- `OpenRep` of the output sharing (MPClan, App. B). The opened bits of each block go to the
  registers. It ends the batch. -/
  | «open» (store : List (List Bit) → P → P)
  /-- A public step on the registers, with calls of `H` and with no coin. `none` aborts. -/
  | «public» (step : P → OracleComp PublicSpec (Option P))

/-- **A program** of the MPC, a list of instructions. -/
abbrev Program (P : Type) := List (Instr P)

/-! ## The symbolic state and the well-formed programs -/

/-- Where a batch is. -/
inductive Stage
  | idle
  | inputs
  | layers
  | selected
  | rerandomized
  | checked
deriving DecidableEq

/-- The symbolic state of an executed prefix. It comes from the list alone. -/
structure Sym where
  stage : Stage
  /-- The birth of each block of the open batch, in order. -/
  blocks : List Block
  /-- The AND layers of the open batch so far. -/
  layers : ℕ
  /-- The opened batches of the prefix. It is the tag of the open batch. -/
  batches : ℕ

/-- The symbolic state at the start of a run. -/
def Sym.start : Sym := ⟨.idle, [], 0, 0⟩

/-- The symbolic state after an instruction, or nothing when the instruction is not allowed.
The blocks of a batch come before its layers, and each block is well formed. An opening needs
`out`, `rerand` and `check` before it, in this order. A public step is between two batches. -/
def Instr.next (s : Sym) : Instr P → Option Sym
  | .input block _ =>
      if (s.stage = .idle ∨ s.stage = .inputs) ∧ block.wellFormed = true then
        some { s with stage := .inputs, blocks := s.blocks ++ [block] }
      else none
  | .and =>
      if s.stage = .inputs ∨ s.stage = .layers then
        some { s with stage := .layers, layers := s.layers + 1 }
      else none
  | .out => if s.stage = .inputs ∨ s.stage = .layers then some { s with stage := .selected } else none
  | .rerand =>
      if s.stage = .selected then some { s with stage := .rerandomized } else none
  | .check =>
      if s.stage = .rerandomized then some { s with stage := .checked } else none
  | .open _ =>
      if s.stage = .checked then
        some { s with stage := .idle, blocks := [], layers := 0, batches := s.batches + 1 }
      else none
  | .public _ => if s.stage = .idle then some s else none

/-- The symbolic state after a program. -/
def Program.symFrom (s : Sym) : Program P → Option Sym
  | [] => some s
  | i :: p => (i.next s).bind fun s' => Program.symFrom s' p

/-- A program is well formed from a symbolic state. It ends between two batches. -/
def Program.wellFormedFrom (s : Sym) (p : Program P) : Bool :=
  match p.symFrom s with
  | some s' => decide (s'.stage = .idle)
  | none => false

/-- **A well-formed program** is allowed from the start and ends between two batches. -/
def Program.wellFormed (p : Program P) : Bool := p.wellFormedFrom Sym.start

/-! ## The counts of a symbolic state -/

/-- The most gates of layer `l` of a block, over its menu. -/
def Block.gatesAt (b : Block) (l : ℕ) : ℕ :=
  (b.menu.map fun c => (c.layers.getD l []).length).foldl max 0

/-- The most outputs of a block, over its menu. -/
def Block.outputs (b : Block) : ℕ := (b.menu.map (·.outputs.length)).foldl max 0

/-- The most AND layers of the open batch. -/
def Sym.depth (s : Sym) : ℕ := (s.blocks.map fun b => Dkg.depth b.menu).foldl max 0

/-- A bound on the tuple bits that the check of the open batch covers: the gates of its layers so
far and its outputs. -/
def Sym.tupleBits (s : Sym) : ℕ :=
  ((List.range s.layers).map fun l => (s.blocks.map (·.gatesAt l)).sum).sum +
    (s.blocks.map Block.outputs).sum

/-! ## The static programs -/

/-- A block with one circuit. No register selects a gate of it. -/
def Block.static (b : Block) : Bool := b.menu.length == 1

/-- A program with a static shape: each block has one circuit. Its schedule comes from the list
alone. -/
def Program.static (p : Program P) : Bool :=
  p.all fun | .input block _ => block.static | _ => true

/-- The circuits of the open batch of a static program. -/
def Sym.circuits (s : Sym) : List Circuit := s.blocks.map (·.circuit 0)

/-- The bits of the view `h_T` of a filled term at the comparison of the views of a check of
`count` tuple bits: the tuple bits, and the two elements of each reshare of the check. -/
@[irreducible] def viewBitsOf (count : ℕ) : ℕ := count + elementBits * (2 * (halvings count + 1))

/-- The bits of the view `h_T` of a filled term at the comparison of the views. -/
def Sym.viewBits (s : Sym) : ℕ := viewBitsOf s.tupleBits

/-- The round labels that an instruction of a static program takes. `and` and `rerand` take one.
The check takes one for each coin, each reshare and the masks. -/
def Instr.labels (s : Sym) : Instr P → ℕ
  | .and => if s.layers < depth s.circuits then 1 else 0
  | .rerand => 1
  | .check => 2 * halvings s.tupleBits + 4
  | _ => 0

/-- A bound on the rounds of an instruction at a symbolic state. -/
def Instr.rounds (mode : ReshareMode) (s : Sym) : Instr P → ℕ
  | .and => if s.layers < s.depth then mode.rounds else 0
  | .rerand => 1
  | .check => 2 * halvings s.tupleBits + 4
  | .open _ => 1
  | _ => 0

/-- The sum of a measure `f` of each instruction of a program, at the symbolic state before the
instruction. -/
def Program.sumFrom {M : Type} [AddMonoid M] (f : Sym → Instr P → M) : Sym → Program P → M
  | _, [] => 0
  | s, i :: p => f s i + match i.next s with
      | some s' => Program.sumFrom f s' p
      | none => 0

/-- A bound on the rounds of a program from a symbolic state. -/
def Program.rounds (mode : ReshareMode) (s : Sym) (p : Program P) : ℕ :=
  p.sumFrom (fun s i => i.rounds mode s) s

/-- The round labels that a static program takes from a symbolic state. -/
def Program.labels (s : Sym) (p : Program P) : ℕ := p.sumFrom (fun s i => i.labels s) s

/-! ## The state of an operator -/

/-- The state of one operator between two instructions. -/
structure ExecState (C : Committee) (P : Type) where
  ctx : Context C
  /-- The wires of each block. -/
  blocks : List (C.Term → List Bit)
  /-- The points and the selected circuit of each block of the open batch. The points are ghost
  state. -/
  births : List (List Tsig.Point × Circuit)
  /-- The AND layers of the open batch so far. -/
  layer : ℕ
  /-- The tuples that the next check covers. -/
  tuples : List (Tuple C)
  /-- The output sharing and its length. -/
  pending : Shares C Bit × ℕ
  /-- The histories, the next round label and the tag of the batch. -/
  run : RunState C
  /-- The public registers. -/
  pub : P

/-- The selected circuits of the open batch. -/
def ExecState.circuits (s : ExecState C P) : List Circuit := s.births.map (·.2)

/-- The labels of one session. A run draws fewer labels. -/
def labelSpace : ℕ := 2 ^ 64

/-- The PRSS keys of an operator: the seeds of its terms and its pair keys, from the one setup of
the keys (CDI05, Section 2: one key for each term, used at each new public input). -/
def prssOf (keys : Tsig.Keys C) : PrssKeys C := ⟨keys.seed, keys.pairKey⟩

/-- The context of operator `i` with the keys `keys`. -/
def contextOf (i : C.Party) (keys : Tsig.Keys C) : Context C := ⟨i, keys, prssOf keys⟩

/-- The state at the start of a program in the session `session`. The round labels of the session
start at `session * labelSpace`, so each stream input and each coin key of a new session is
new. -/
def ExecState.start (ctx : Context C) (pub : P) (session : ℕ) : ExecState C P :=
  ⟨ctx, [], [], 0, [], (fun _ _ => 0, 0), ⟨fun _ => [], session * labelSpace, 0⟩, pub⟩

/-- The executor monad, on the state of one operator. An operator that aborts has no state. -/
abbrev ExecM (hs : OracleSpec ι) (C : Committee) (E P : Type) :=
  StateT (ExecState C P) (PartyM hs C E RealSpec)

/-- A step of the protocol in the executor. -/
def party {α : Type} (p : PartyM hs C E RealSpec α) : ExecM hs C E P α := StateT.lift p

/-! ## The clear values -/

/-- The gates of one layer of the circuits of a batch, in the order of `runJobs`. -/
def layerGates (cs : List Circuit) (layer : ℕ) : List (ℕ × Affine × Affine) :=
  cs.zipIdx.flatMap fun (c, k) => (c.layers.getD layer []).map fun ab => (k, ab)

/-- The outputs of the circuits of a batch, in the order of `runJobs`. -/
def circuitOutputs (cs : List Circuit) : List (ℕ × Affine) :=
  cs.zipIdx.flatMap fun (c, k) => c.outputs.map fun a => (k, a)

/-- The wires after one AND layer in the clear. -/
def layerEval (gates : List (ℕ × Affine × Affine)) (blocks : List (List Bit)) : List (List Bit) :=
  blocks.zipIdx.map fun (w, k) =>
    w ++ ((gates.filter (·.1 = k)).map fun g => g.2.1.eval w * g.2.2.eval w)

/-- An opened vector in parts of `widths`. -/
def parts (widths : List ℕ) (opened : ℕ → Bit) : List (List Bit) :=
  widths.zipIdx.map fun (width, k) => vector width fun g => opened ((widths.take k).sum + g)

/-! ## The executor -/

section Executor

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode)

/-- The shares of the affine sums `operands` of the wires. -/
def operandShares (blocks : List (C.Term → List Bit)) (operands : List (ℕ × Affine)) :
    Shares C Bit := fun T g =>
  match operands[g]? with
  | some (k, a) => a.share (blocks.getD k fun _ => []) K.publicTerm T
  | none => 0

/-- `OpenRep` of a replicated bit vector (MPClan, App. B; `src/dkg/mpc/open.rs`). For each term,
the owner sends its copy and every other holder sends the hash of its copy to each operator that
lacks the term. A sender hashes only a copy that it holds and does not own. A receiver hashes only
the copy of a term that it lacks. -/
def openRepHeld (ctx : Context C) (v : Shares C Bit) (count : ℕ) :
    PartyM hs C E RealSpec (ℕ → Bit) := do
  let i := ctx.self
  let digests ← localStep (C.terms.mapM fun T =>
    if i ∈ C.holders T ∧ K.owner T ≠ i then hash.copy (vector count (v T)) else pure zeroSeed)
  let inbox ← exchange fun j => if j = i then none else some (.bundle [
    .bits ((C.terms.filter fun T => j ∉ C.holders T ∧ K.owner T = i).flatMap fun T => vector count
        (v T)),
    .hashes ((C.terms.zip digests).filterMap fun (T, d) =>
      if j ∉ C.holders T ∧ i ∈ C.holders T ∧ K.owner T ≠ i then some d else none)])
  let copies := fun j => Msg.part (inbox j) 0
  let hashes := fun j => Msg.part (inbox j) 1
  let copy : Shares C Bit := fun T g =>
    if i ∈ C.holders T then v T g else
      let owned := C.terms.filter fun T' => i ∉ C.holders T' ∧ K.owner T' = K.owner T
      Msg.bitAt (copies (K.owner T)) (count * owned.idxOf T + g)
  let copyDigests ← localStep (C.terms.mapM fun T =>
    if i ∈ C.holders T then pure zeroSeed else hash.copy (vector count (copy T)))
  require (∀ T : C.Term, i ∉ C.holders T → ∀ h ∈ C.holders T, h ≠ K.owner T →
    let sent := C.terms.filter fun T' => i ∉ C.holders T' ∧ h ∈ C.holders T' ∧ K.owner T' ≠ h
    (Msg.hashesOf (hashes h))[sent.idxOf T]? = (C.terms.zip copyDigests).lookup T)
  pure fun g => ∑ T, copy T g

/-- The value of a view under the `d` weights `r`, the multilinear combination
`Σ_{k < length} h[k] · Π_{b < d} (r b if bit b of k is 1 else 1)`. Two different views of one
length `L ≤ 2 ^ d` have the same value for at most `d / |E|` of the weights. -/
def viewValue {d : ℕ} (r : Fin d → E) (h : List Bit) : E :=
  ∑ k ∈ Finset.range h.length,
    algebraMap Bit E (h.getD k 0) * ∏ b : Fin d, if k.testBit b then r b else 1

/-- The messages of the comparison of the views `h` under the weights `r`: to each other operator,
the values of the views of the terms that both hold. -/
def compareOut {d : ℕ} (ctx : Context C) (r : Fin d → E) (h : C.Term → List Bit) : Mail C E := fun j =>
  if j = ctx.self then none else
    some (.elements ((C.terms.filter fun T => ctx.self ∈ C.holders T ∧ j ∈ C.holders T).map
      fun T => viewValue r (h T)))

/-- The test of the comparison of the views. -/
def compareOk {d : ℕ} (ctx : Context C) (r : Fin d → E) (h : C.Term → List Bit) (inbox : Mail C E) :
    Prop :=
  ∀ T : C.Term, ctx.self ∈ C.holders T → ∀ j ∈ C.holders T, j ≠ ctx.self →
    Msg.elementAt (inbox j)
      ((C.terms.filter fun T' => ctx.self ∈ C.holders T' ∧ j ∈ C.holders T').idxOf T) =
      viewValue r (h T)

/-- The reshare of `products` with the comparison of the views under the weights `r` in its
frame (BGIN20, Section 2.3.1). Each operator aborts unless each other holder of a term sent the
value of its own view of the term. -/
def compareMult (ctx : Context C) {d : ℕ} (r : Fin d → E) (products : List (Product C E)) :
    RunM hs C E RealSpec (Shares C E) := do
  let h := (← get).history
  let randomness ← prssRandomness ctx (elementCodec hash K) 0 products.length
  let (t, inbox) ← reshareExtra K ctx (elementCodec hash K) randomness
    (fun g => match products[g]? with | some p => productShare K ctx p | none => 0)
    products.length (compareOut ctx r h)
  StateT.lift (require (compareOk ctx r h inbox))
  pure t

-- Each coin is an opened value of `F_coin`.
-- `compareMult` takes the place of the salted digests.
/-- The check of the tuples (GS20, Protocols 13 to 15). Each coin is an opened value of `F_coin`
(GS20, Protocol 6), with no hash. The first coin has `d + d'` values: the coins `τ` and the
`d' = Nat.clog 2 (viewBitsOf count)` weights of the comparison of the views. The comparison goes
in the frame of the reshare of slice step 0 and reads the views before the check (BGIN20,
Section 4.2, for the order). The rounds of the steps carry its abort frames, so the last `OpenSh`
comes at least two rounds after it. Each operator aborts when the last coin `r` is `0` or `1`, the
points of the random tuple and of the checked tuple of the last `Compress` (GS20, Protocols 11
and 12, step 5, and Protocol 15, step 6). -/
def checkViews (ctx : Context C) (buildingBlocks : CheckBuildingBlocks hs C E RealSpec)
    (tuples : List (Tuple C)) : RunM hs C E RealSpec Unit := do
  let lift := fun (part : Tuple C → Shares C Bit) (T : C.Term) =>
    tuples.flatMap fun τ => vector τ.count fun g => algebraMap Bit E (part τ T g)
  let X : Shares C E := fun T k => (lift (·.x) T).getD k 0
  let Y : Shares C E := fun T k => (lift (·.y) T).getD k 0
  let Z : Shares C E := fun T k => (lift (·.z) T).getD k 0
  let count := (tuples.map (·.count)).sum
  if count = 0 then return
  let m := halvings count
  let d := coins count
  let s := sliceBits
  let width := sliceWidth count
  let τ ← buildingBlocks.coin (d + Nat.clog 2 (viewBitsOf count))
  StateT.lift (require (∀ b < s, τ.getD b 0 ≠ 0))
  let wordWeight := fun k => coinProduct τ s (d - s) (wordOf count k) * K.weight (bitOf k)
  let claim : Shares C E := fun T _ => ∑ k ∈ Finset.range (2 ^ s * width),
    coinProduct τ 0 s (sliceOf count k) * wordWeight k * Z T k
  let (xs, ys, D) ← (List.range s).foldlM (init := ((fun T k => wordWeight k * X T k : Shares C E),
      Y,
      conv K ctx claim 0)) fun (xs, ys, D) j => do
    let half := width * 2 ^ (s - 1 - j)
    let rest := fun k => coinProduct τ 0 (s - 1 - j) (k / width)
    let products := [.replicated (fun T k => rest k * xs T k) ys half,
      .replicated (fun T k => rest k * (xs T k + xs T (k + half))) (fun T k => ys T k + ys T
          (k + half)) half]
    let t ← (if j = 0 then
        compareMult hash K ctx (fun b : Fin (Nat.clog 2 (viewBitsOf count)) => τ.getD (d + b) 0)
          products
      else buildingBlocks.extendMult products)
    let r := (← buildingBlocks.coin 1).getD 0 0
    let t₀ := conv K ctx t 0
    let tInf := conv K ctx t 1
    let t₁ := (D + t₀) / τ.getD (s - 1 - j) 0
    let fold := fun (v : Shares C E) T k => v T k + r * (v T k + v T (k + half))
    pure (fold xs, fold ys, (1 + r) * t₀ + r * t₁ + r * (1 + r) * tInf)
  let (A, B, D) ← (List.range (m - s)).foldlM (init := (conv K ctx xs, conv K ctx ys, D))
    fun (A, B, D) j => do
      let length := halvedLength^[j] width
      let half := halvedLength length
      let hi := fun (v : ℕ → E) k => if k + half < length then v (k + half) else 0
      let sum := fun (v : ℕ → E) k => v k + hi v k
      let p ← buildingBlocks.extendMult [.shamir A B half, .shamir (sum A) (sum B) half]
      let r := (← buildingBlocks.coin 1).getD 0 0
      let fold := fun (v : ℕ → E) k => v k + r * (v k + hi v k)
      pure (fold A, fold B, conv K ctx p 0 + (D + conv K ctx p 1) * r + conv K ctx p 1 * r ^ 2)
  let w ← buildingBlocks.randElements 2
  let wa := conv K ctx w.1 0
  let wb := conv K ctx w.1 1
  let q ← buildingBlocks.extendMult [.shamir (fun _ => wa) (fun _ => wb) 1,
    .shamir (fun _ => wa + A 0) (fun _ => wb + B 0) 1]
  let q₀ := conv K ctx q 0
  let q₂ := conv K ctx q 1
  let r := (← buildingBlocks.coin 1).getD 0 0
  StateT.lift (require (r ≠ 0 ∧ r ≠ 1))
  let opened ← StateT.lift (openSh K ctx (fun k => match k with
    | 0 => wa + r * (wa + A 0)
    | 1 => wb + r * (wb + B 0)
    | _ => q₀ + (D + q₀ + q₂) * r + q₂ * r ^ 2) 3)
  StateT.lift (require (opened 0 * opened 1 = opened 2))

/-- **The emulation** of a run, with the coalition and the shift of each batch.
The shift of a batch is the sum of its clear outputs on the seeds of the dealer and on the seeds
of the emulation. -/
structure Emulation (C : Committee) where
  D : Coalition C
  shifts : List (List Bit)

/-- The sharing that `open` opens. A real run opens the output sharing after `Rerand`. An emulated
run moves the term that the coalition lacks by the shift of the batch (GS20, Theorem 2, the
simulator of the output phase). It is the one place where the two runs differ. -/
def openedShares (em : Option (Emulation C)) (s : ExecState C P) : Shares C Bit :=
  match em with
  | none => s.pending.1
  | some em => fun T g =>
      if lackedTerm em.D.1 = some T then s.pending.1 T g + ((em.shifts.getD s.run.tag []).getD g 0)
      else s.pending.1 T g

/-- One instruction at one operator. `em` is the emulation of an emulated run. -/
def Instr.exec (em : Option (Emulation C)) : Instr P → ExecM hs C E P Unit
  | .input block select => do
      let s ← get
      let wires ← party (inputShares hash s.ctx ⟨.randomizer, block.points⟩)
      set { s with
        blocks := s.blocks ++ [wires]
        births := s.births ++ [(block.points, block.circuit (select s.pub))] }
  | .and => do
      let s ← get
      if s.layer < depth s.circuits then
        let gates := layerGates s.circuits s.layer
        let x := operandShares K s.blocks (gates.map fun g => (g.1, g.2.1))
        let y := operandShares K s.blocks (gates.map fun g => (g.1, g.2.2))
        let (z, run) ← party (((realRunBuildingBlocks (G := RealSpec) hash K s.ctx mode).mult x y
          gates.length).run s.run)
        let blocks : List (C.Term → List Bit) := s.blocks.zipIdx.map fun (w, k) T =>
          w T ++ ((gates.zipIdx.filter (·.1.1 = k)).map fun (_, g) => z T g)
        set { s with
          blocks := blocks
          layer := s.layer + 1
          tuples := s.tuples ++ [(⟨x, y, z, gates.length, mode⟩ : Tuple C)]
          run := run }
      else set { s with layer := s.layer + 1 }
  | .out => do
      let s ← get
      let outputs := circuitOutputs s.circuits
      set { s with pending := (operandShares K s.blocks outputs, outputs.length) }
  | .rerand => do
      let s ← get
      let (v', run) ← party (((realRunBuildingBlocks (G := RealSpec) hash K s.ctx mode).rerand
        s.pending.1 s.pending.2).run s.run)
      set { s with
        tuples := s.tuples ++ [(⟨s.pending.1, one K, v', s.pending.2, .peer⟩ : Tuple C)]
        pending := (v', s.pending.2)
        run := run }
  | .check => do
      let s ← get
      let (_, run) ← party ((checkViews hash K s.ctx (realCheckBuildingBlocks hash K s.ctx)
        s.tuples).run s.run)
      set { s with run := run }
  | .open store => do
      let s ← get
      let o ← party (openRepHeld hash K s.ctx (openedShares em s) s.pending.2)
      let values := parts (s.circuits.map (·.outputs.length)) o
      set (⟨s.ctx, [], [], 0, [], (fun _ _ => 0, 0), ⟨fun _ => [], s.run.label, s.run.tag + 1⟩,
        store values s.pub⟩ : ExecState C P)
  | .public step => do
      let s ← get
      let some pub ← party (localStep (simulateQ (publicImpl hash.toHash) (step s.pub))) | failure
      set { s with pub := pub }

/-- **The executor** runs a program at one operator, by recursion on the list. -/
def Program.exec (em : Option (Emulation C)) : Program P → ExecM hs C E P Unit
  | [] => pure ()
  | i :: p => do
      i.exec hash K mode em
      Program.exec em p

/-- **The real run** of a program at one operator. -/
def Program.run (p : Program P) : ExecM hs C E P Unit := p.exec hash K mode none

/-- **The emulated run** of a program at one operator.
It is the same instructions on the keys of the emulation, with the shift at each opening. -/
def Program.emulate (em : Emulation C) (p : Program P) : ExecM hs C E P Unit :=
  p.exec hash K mode (some em)

/-- The program of an operator from a state, with its last state. -/
def ExecM.runFrom (x : ExecM hs C E P Unit) (s : ExecState C P) :
    PartyM hs C E RealSpec (ExecState C P) := Prod.snd <$> x.run s

end Executor

/-! ## The clear evaluation -/

/-- The state of the clear evaluation. `shadow` has the wires on a second list of seeds, with the
circuits that the registers of the first list select. -/
structure ClearState (P : Type) where
  wires : List (List Bit)
  shadow : List (List Bit)
  circuits : List Circuit
  layer : ℕ
  pending : List Bit × List Bit
  pub : P
  /-- The opened values of each batch, on the seeds and on the second seeds. -/
  openings : List (List Bit × List Bit)
  /-- A public step aborted. The openings before it stay. -/
  failed : Bool

/-- The state at the start of the clear evaluation. -/
def ClearState.start (pub : P) : ClearState P := ⟨[], [], [], 0, ([], []), pub, [], false⟩

section Clear

variable (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
  (second : Option (C.Term → Seed))

/-- One instruction in the clear on all seeds, as the dealer computes it. With `second`, the
shadow wires take the PRF values on the second seeds. -/
def Instr.clear (s : ClearState P) : Instr P → OracleComp (unifSpec + hs) (Option (ClearState P))
  | .input block select => do
      let values ← block.points.mapM (Tsig.F hash seeds)
      let others ← match second with
        | some seeds' => block.points.mapM (Tsig.F hash seeds')
        | none => pure []
      pure (some { s with
        wires := s.wires ++ [values.flatMap bitsOfDigest]
        shadow := s.shadow ++ [others.flatMap bitsOfDigest]
        circuits := s.circuits ++ [block.circuit (select s.pub)] })
  | .and => pure (some (
      if s.layer < depth s.circuits then
        { s with
          wires := layerEval (layerGates s.circuits s.layer) s.wires
          shadow := layerEval (layerGates s.circuits s.layer) s.shadow
          layer := s.layer + 1 }
      else { s with layer := s.layer + 1 }))
  | .out => pure (some { s with pending :=
      ((circuitOutputs s.circuits).map fun (k, a) => a.eval (s.wires.getD k []),
        (circuitOutputs s.circuits).map fun (k, a) => a.eval (s.shadow.getD k [])) })
  | .rerand => pure (some s)
  | .check => pure (some s)
  | .open store => pure (some ⟨[], [], [], 0, ([], []),
      store (parts (s.circuits.map (·.outputs.length)) fun g => s.pending.1.getD g 0) s.pub,
      s.openings ++ [s.pending], false⟩)
  | .public step => do
      let r ← simulateQ (publicImpl hash) (step s.pub)
      pure (r.map fun pub => { s with pub := pub })

/-- One step of the clear evaluation. After an abort of a public step, each later step keeps the
state, with the openings before the abort. -/
def Instr.clearStep (s : ClearState P) (i : Instr P) :
    OracleComp (unifSpec + hs) (ClearState P) :=
  if s.failed then pure s else do
    match ← i.clear hash seeds second s with
    | some s' => pure s'
    | none => pure { s with failed := true }

/-- The clear evaluation of a program, a fold of the list. So the evaluation of `p ++ q` is the
evaluation of `p` and then of `q`. -/
def Program.clearFrom (p : Program P) (s : ClearState P) :
    OracleComp (unifSpec + hs) (ClearState P) :=
  p.foldlM (Instr.clearStep hash seeds second) s

end Clear

/-- **The clear evaluation** of a program from the registers `pub` on the seeds `seeds`. -/
def Program.clear (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (p : Program P) (pub : P) : OracleComp (unifSpec + hs) (ClearState P) :=
  p.clearFrom hash seeds none (ClearState.start pub)

/-- The shift of each batch of an emulated run of `p`: the sum of the clear outputs on the seeds
`dealer` and on the seeds `seeds` of the emulation. The registers follow the dealer. -/
def Program.shifts (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (dealer seeds : C.Term → Seed)
    (p : Program P) (pub : P) : OracleComp (unifSpec + hs) (List (List Bit)) := do
  let s ← p.clearFrom hash dealer (some seeds) (ClearState.start pub)
  pure (s.openings.map fun o => List.zipWith (· + ·) o.1 o.2)

end ThresholdLeanXmss.Mpc

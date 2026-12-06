module

public import ThresholdLeanXmssDkg.Proofs.Mpc.TreeFacts
public import ThresholdLeanXmssDkg.Proofs.Dealer

/-!
# One program for top and bottom tree generation

The program computes chain rows and randomizer commitments in batches and builds the Merkle root
from the public chain ends.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {m : Type → Type} [Monad m] {P : Type}

/-! ## The trees in one form -/

/-- The layer of a tree. -/
def treeLayer : Tree → Layer
  | .top => .top
  | .bottom _ => .bottom

/-- Key `k` of a tree as a key index of its layer. -/
def treeKey : Tree → ℕ → UInt32
  | .top, k => UInt32.ofNat k
  | .bottom b, k => UInt32.ofNat (2 ^ LAYER_HEIGHT * b.val + k)

/-- The node of the root of a tree at the height `LAYER_HEIGHT`. -/
def treeNode : Tree → ℕ
  | .top => 0
  | .bottom b => b.val

/-- **A generated tree** contains the chain rows, randomizer commitments and Merkle root. -/
structure GenTree where
  cpk : Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT)
  commitments : Vector Digest (2 ^ LAYER_HEIGHT)
  root : Digest

/-- The chain ends of key `e`, from its row of `cpk`. -/
def GenTree.ends (t : GenTree) (e : ℕ) : Vector Digest V :=
  (t.cpk[e % 2 ^ LAYER_HEIGHT]?.getD (Vector.replicate V (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩))).map (·.2.2)

/-- The signing library reads the chain ends and root of the generated top tree. -/
def GenTree.toTop (t : GenTree) : Tsig.TopTree := ⟨t.cpk.map (·.map (·.2.2)), t.root⟩

/-- A bottom tree of the signing library, with its top signature. -/
def GenTree.toBottom (t : GenTree) (signature : LayerSignature) : Tsig.BottomTree :=
  ⟨t.cpk, t.commitments, t.root, signature⟩

section Dealer

variable (hash : Tsig.Hash C m)

/-- The row of `cpk` of chain `i` of key `e` on a layer. At the bottom layer it is
`Tsig.chainRow`. -/
def chainRowAt (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer) (e : UInt32)
    (i : Fin V) : m (Digest × Digest × Digest) := do
  let f₀ ← Tsig.F hash seeds (.chain layer e i ⟨0, by decide⟩)
  let f₁ ← Tsig.F hash seeds (.chain layer e i ⟨1, by decide⟩)
  let f₂ ← Tsig.F hash seeds (.chain layer e i ⟨2, by decide⟩)
  let y₁ ← chainStep hash.lanes publicParam layer e i ⟨0, by decide⟩ f₀
  let y₂ ← chainStep hash.lanes publicParam layer e i ⟨1, by decide⟩ y₁
  let y₃ ← chainStep hash.lanes publicParam layer e i ⟨2, by decide⟩ y₂
  return (Tsig.xor y₁ f₁, Tsig.xor y₂ f₂, y₃)

/-- The commitment to the randomizer value `ρ` of key `e` on a layer. At the bottom layer it is
`Tsig.commitment`. -/
def commitmentAt (publicParam : PublicParam) (layer : Layer) (e : UInt32) (ρ : Digest) :
    m Digest := do
  let address := Tsig.tweak 7 1 (layerHi layer 0) e
  return halfOf 0 (← hash.lanes #[publicParam.lo, publicParam.hi, address.lo, address.hi, ρ.lo, ρ.hi,
    0, 0])

/-- **The dealer tree** computes the same public data for a top tree or a bottom tree from the
dealer seeds. -/
def dealerTree (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : Tree) : m GenTree := do
  let layer := treeLayer tree
  let cpk ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun k =>
    ofFnInOrder V fun i => chainRowAt hash publicParam seeds layer (treeKey tree k.val) i
  let commitments ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun k => do
    commitmentAt hash publicParam layer (treeKey tree k.val)
      (← Tsig.F hash seeds (.randomizer layer (treeKey tree k.val)))
  let unrooted : GenTree := ⟨cpk, commitments, ⟨0, 0⟩⟩
  let root ← Tsig.treeRoot hash publicParam layer unrooted.ends (treeNode tree)
  return { unrooted with root := root }

/-- Threshold signing opens the randomizer value and the chain parts for the bottom root. It
returns no signature if the commitment check or codeword search fails. -/
def topLayerSign (publicParam : PublicParam) (seeds : C.Term → Seed) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (root : Digest) :
    m (Option (Randomizer × Vector Digest V)) := do
  let e := topKey b
  let ρ ← Tsig.F hash seeds (.randomizer .top e)
  if (← commitmentAt hash publicParam .top e ρ) ≠ top.commitments[b] then return none
  let base := halfOf 0 (← hash.lanes (thInput publicParam (.rnd .top e) (ρ.toArray ++ root.toArray)))
  let some (randomizer, x) ← Internal.findCodeword hash.lanes publicParam .top e root.toArray base 0
      MAX_RANDOMIZER_TRIALS | return none
  let opened ← ofFnInOrder V fun l => Tsig.F hash seeds (.chain .top e l x[l])
  return some (randomizer, Vector.ofFn fun l => Tsig.unmask top.cpk[b][l] x[l] opened[l])

end Dealer

/-! ## Facts of the trees of the dealer with a fixed hash -/

/-- Applying the same XOR mask twice recovers the digest. -/
theorem xor_xor_self (a b : Digest) : Tsig.xor (Tsig.xor a b) b = a := by
  simp [Tsig.xor]

/-- Unmasking a dealer row with the threshold value recovers the chain value at the selected
position. -/
theorem unmask_chainRowAt (hash : Tsig.Hash C Id) (seeds : C.Term → Seed)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (l : Fin V) (mu : Fin CHAIN_LENGTH) :
    Tsig.unmask (chainRowAt hash publicParam seeds layer e l).run mu
        (Tsig.F hash seeds (.chain layer e l mu)).run =
      (chain hash.lanes publicParam layer e l 0 mu
        (by have := mu.isLt; simp only [CHAIN_LENGTH] at *; omega)
        (Tsig.F hash seeds (.chain layer e l ⟨0, by decide⟩)).run).run := by
  match mu with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    show Tsig.xor (Tsig.xor _ _) _ = _
    exact xor_xor_self _ _
  | ⟨2, _⟩ =>
    show Tsig.xor (Tsig.xor _ _) _ = _
    exact xor_xor_self _ _
  | ⟨3, _⟩ =>
    show (chainRowAt hash publicParam seeds layer e l).run.2.2 = _
    simp only [chainRowAt, Id.run_bind, Id.run_pure]
    rfl
  | ⟨n + 4, h⟩ => exact absurd h (by simp only [CHAIN_LENGTH]; omega)

/-- Each row of the dealer's top tree is the chain row at the corresponding top key. -/
theorem dealerTree_top_cpk (hash : Tsig.Hash C Id) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (b : Fin (2 ^ LAYER_HEIGHT)) (l : Fin V) :
    (dealerTree hash publicParam seeds .top).run.cpk[b][l] =
      (chainRowAt hash publicParam seeds .top (topKey b) l).run := by
  simp only [dealerTree, Id.run_bind, Id.run_pure, HashSig.ofFnInOrder_run, Vector.getElem_ofFn,
    Fin.getElem_fin]
  rfl

/-! ## The program -/

/-- What a block of `treeGen` computes from the PRF values of its points. -/
inductive RowKind
  | chainRow (layer : Layer) (e : UInt32) (i : Fin V)
  | commitment (layer : Layer) (e : UInt32)

/-- The points of a block. -/
def RowKind.points : RowKind → List Tsig.Point
  | .chainRow layer e i =>
      [.chain layer e i ⟨0, by decide⟩, .chain layer e i ⟨1, by decide⟩,
        .chain layer e i ⟨2, by decide⟩]
  | .commitment layer e => [.randomizer layer e]

/-- The value of a block in the clear, from the PRF values `F`. -/
def RowKind.reference (hash : Tsig.Hash C m) (publicParam : PublicParam) (F : Tsig.Point → Digest) :
    RowKind → m (List Bit)
  | .chainRow layer e i => do
      let y₁ ← chainStep hash.lanes publicParam layer e i ⟨0, by decide⟩
        (F (.chain layer e i ⟨0, by decide⟩))
      let y₂ ← chainStep hash.lanes publicParam layer e i ⟨1, by decide⟩ y₁
      let y₃ ← chainStep hash.lanes publicParam layer e i ⟨2, by decide⟩ y₂
      pure (bitsOfDigest (Tsig.xor y₁ (F (.chain layer e i ⟨1, by decide⟩))) ++
        bitsOfDigest (Tsig.xor y₂ (F (.chain layer e i ⟨2, by decide⟩))) ++ bitsOfDigest y₃)
  | .commitment layer e =>
      bitsOfDigest <$> commitmentAt hash publicParam layer e (F (.randomizer layer e))

/-- The Boolean circuit of each block under each public parameter. -/
abbrev RowCircuits := PublicParam → RowKind → Circuit

/-- The circuits compute the blocks with the fixed hash `hash`. -/
def RowCircuitsCompute (circuits : RowCircuits) (hash : Tsig.Hash C Id) : Prop :=
  ∀ (publicParam : PublicParam) (kind : RowKind) (F : Tsig.Point → Digest),
    (circuits publicParam kind).eval ((kind.points.map F).flatMap bitsOfDigest) =
      (kind.reference hash publicParam F).run

/-- Each key contributes a block for each chain row and one for its commitment. -/
def genKinds (tree : Tree) (count : ℕ) : List RowKind :=
  ((List.range count).flatMap fun k =>
    (List.finRange V).map fun i => .chainRow (treeLayer tree) (treeKey tree k) i) ++
  (List.range count).map fun k => .commitment (treeLayer tree) (treeKey tree k)

/-- The block of a kind. Its menu has one circuit, so no opened value selects a circuit. -/
def genBlock (circuits : RowCircuits) (publicParam : PublicParam) (kind : RowKind) :
    Block × (P → ℕ) :=
  (⟨kind.points, [circuits publicParam kind]⟩, fun _ => 0)

/-- The registers of `treeGen`. -/
structure GenPub where
  opened : List (List Bit)
  output : Option GenTree

/-- The rows and the commitments from the opened values, in the order of `genKinds`. -/
def genOpened (count : ℕ) (outputs : List (List Bit)) : GenTree :=
  ⟨Vector.ofFn fun k => Vector.ofFn fun i =>
      if k.val < count then
        let bits := outputs.getD (V * k.val + i.val) []
        (digestAt bits 0, digestAt bits 1, digestAt bits 2)
      else (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩),
    Vector.ofFn fun k =>
      if k.val < count then digestAt (outputs.getD (V * count + k.val) []) 0 else ⟨0, 0⟩,
    ⟨0, 0⟩⟩

/-- **Tree generation** evaluates the tree's blocks in batches and computes the root in the
clear. -/
def treeGen (circuits : RowCircuits) (size : ℕ) (publicParam : PublicParam) (tree : Tree)
    (count : ℕ) : Program GenPub :=
  ceremonyProgram size ((genKinds tree count).map (genBlock circuits publicParam))
    (fun values pub => { pub with opened := pub.opened ++ values }) ++
  [.public fun pub => do
    let t := genOpened count pub.opened
    let root ← Tsig.treeRoot (publicHash (C := C)) publicParam (treeLayer tree) t.ends
      (treeNode tree)
    pure (some { pub with output := some { t with root := root } })]

/-! ## Facts of the program -/

/-- A generated block is well formed when its circuit has at least one output. -/
theorem genBlock_wellFormed (circuits : RowCircuits)
    (hout : ∀ publicParam kind, 0 < (circuits publicParam kind).outputs.length)
    (publicParam : PublicParam) (kind : RowKind) :
    (genBlock (P := P) circuits publicParam kind).1.wellFormed = true := by
  simp [genBlock, Block.wellFormed, hout]

/-- Nonempty batches of well-formed blocks return the symbolic executor to idle and advance the
batch counter once per batch. -/
theorem symFrom_batches (store : List (List Bit) → P → P)
    (batches : List (List (Block × (P → ℕ)))) (k : ℕ)
    (h : ∀ c ∈ batches, c ≠ [] ∧ ∀ b ∈ c, b.1.wellFormed = true) :
    Program.symFrom ⟨.idle, [], 0, k⟩ (batches.flatMap fun c => batchProgram c store) =
      some ⟨.idle, [], 0, k + batches.length⟩ := by
  induction batches generalizing k with
  | nil => simp [Program.symFrom]
  | cons c cs ih =>
    obtain ⟨hne, hwf⟩ := h c List.mem_cons_self
    obtain ⟨_, _, _, _, _, hsym, _⟩ := batch_facts ReshareMode.peer k c store hne hwf
    rw [List.flatMap_cons, Program.symFrom_append, hsym, Option.bind_some,
      ih (k + 1) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')), List.length_cons,
      show k + 1 + cs.length = k + (cs.length + 1) by omega]

/-- `treeGen` is well formed for each batch size and each count of keys. -/
theorem treeGen_wellFormed (circuits : RowCircuits)
    (hout : ∀ publicParam kind, 0 < (circuits publicParam kind).outputs.length) (size : ℕ)
    (publicParam : PublicParam) (tree : Tree) (count : ℕ) :
    (treeGen (C := C) circuits size publicParam tree count).wellFormed = true := by
  unfold treeGen Program.wellFormed Program.wellFormedFrom ceremonyProgram
  rw [show (Sym.start : Sym) = ⟨.idle, [], 0, 0⟩ from rfl, Program.symFrom_append,
    symFrom_batches]
  · simp [Program.symFrom, Instr.next]
  · intro c hc
    obtain ⟨hne, hmem⟩ := chunks_mem hc
    refine ⟨hne, fun b hb => ?_⟩
    obtain ⟨kind, -, rfl⟩ := List.mem_map.1 (hmem b hb)
    exact genBlock_wellFormed circuits hout publicParam kind

/-! ## The statements on the clear values -/

/-- The fixed hash `hash` in the monad of a game. -/
def pureHash (hash : Tsig.Hash C Id) : Tsig.Hash C (OracleComp (unifSpec + hs)) :=
  ⟨fun x => pure (hash.lanes x).run, fun seed x => pure (hash.prf seed x).run,
    fun key x message J => pure (hash.mask key x message J).run⟩

/-- **Dealer agreement in the clear** requires full tree generation to return the dealer's tree
when the circuits compute the fixed hash. -/
def TreeGenComputesDealer (circuits : RowCircuits) : Prop :=
  ∀ (hash : Tsig.Hash C Id), RowCircuitsCompute circuits hash → ∀ (size : ℕ), 0 < size →
    ∀ (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : Tree),
      (fun s => (s.failed, s.pub.output)) <$>
          Program.clear (hs := hs) (pureHash hash) seeds
            (treeGen (C := C) circuits size publicParam tree (2 ^ LAYER_HEIGHT)) ⟨[], none⟩ =
        pure (false, some (dealerTree hash publicParam seeds tree).run)

/-- **Top tree agreement** requires the generated tree to give the signing dealer's chain ends
and root. -/
def TopTreeAgrees : Prop :=
  ∀ (hash : Tsig.Hash C Id) (publicParam : PublicParam) (seeds : C.Term → Seed),
    (dealerTree hash publicParam seeds .top).run.toTop = (Tsig.topTree hash publicParam seeds).run

end ThresholdLeanXmss.Dkg.TreeGeneration

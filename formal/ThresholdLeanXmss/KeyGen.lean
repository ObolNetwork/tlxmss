module

public import ThresholdLeanXmss.Tprf

/-!
# Threshold leanXMSS: the trusted dealer

The full trees of the key, and `KeyGen` of the trusted dealer.

The sources are PRAWNS, Section 5.1, and the note, Sections 2.1 and 2.2.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4)
open OracleComp

variable {C : Committee} {m : Type → Type} [Monad m]

variable (hash : Hash C m)

/-- The ends of the 58 chains of a key, from the starts that `thresholdPrf` gives. -/
def chainEnds (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer) (e : UInt32) :
    m (Vector Digest V) := do
  let starts ← chainStarts publicParam (thresholdPrf hash seeds) layer e
  ofFnInOrder V fun i => chain hash.lanes publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide) starts[i]

/-- Node `j` at the height of a tree, over the keys with the chain ends `ends`. -/
def treeRoot (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (j : ℕ) : m Digest :=
  Merkle.node (nodeHash hash.lanes publicParam layer)
    (fun e => otsLeafHash hash.lanes publicParam layer (UInt32.ofNat e) (ends e)) ⟨LAYER_HEIGHT, j⟩

/-- The path of key `e`, over the keys with the chain ends `ends`. -/
def treePath (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (e : ℕ) :
    m (Vector Digest LAYER_HEIGHT) :=
  Merkle.path (nodeHash hash.lanes publicParam layer)
    (fun e => otsLeafHash hash.lanes publicParam layer (UInt32.ofNat e) (ends e)) LAYER_HEIGHT e

/-- The chain ends of top key `e` in a top tree. -/
def TopTree.ends (top : TopTree) (e : ℕ) : Vector Digest V :=
  top.chainEnds[e]?.getD (Vector.replicate V ⟨0, 0⟩)

/-- The chain ends of bottom key `e` in its bottom tree. -/
def BottomTree.ends (tree : BottomTree) (e : ℕ) : Vector Digest V :=
  (tree.cpk[e % 2 ^ LAYER_HEIGHT]?.getD (Vector.replicate V (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩))).map (·.2.2)

/-- The top tree of `KeyGen` of PRAWNS, Section 3.1, for leanXMSS. -/
def topTree (publicParam : PublicParam) (seeds : C.Term → Seed) : m TopTree := do
  let ends ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun b => chainEnds hash publicParam seeds .top (UInt32.ofNat b.val)
  let root ← treeRoot hash publicParam .top (fun e => ends[e]?.getD (Vector.replicate V ⟨0, 0⟩)) 0
  return ⟨ends, root⟩

/-- The row of `cpk` of chain `i` of bottom key `e`. -/
def chainRow (publicParam : PublicParam) (seeds : C.Term → Seed) (e : UInt32) (i : Fin V) :
    m (Digest × Digest × Digest) := do
  let f₀ ← F hash seeds (.chain .bottom e i ⟨0, by decide⟩)
  let f₁ ← F hash seeds (.chain .bottom e i ⟨1, by decide⟩)
  let f₂ ← F hash seeds (.chain .bottom e i ⟨2, by decide⟩)
  let y₁ ← chainStep hash.lanes publicParam .bottom e i ⟨0, by decide⟩ f₀
  let y₂ ← chainStep hash.lanes publicParam .bottom e i ⟨1, by decide⟩ y₁
  let y₃ ← chainStep hash.lanes publicParam .bottom e i ⟨2, by decide⟩ y₂
  return (xor y₁ f₁, xor y₂ f₂, y₃)

/-- The commitment `c_e = Th(P, A_rnd(e, 1), rho | 0)` to the randomizer value `rho` of key `e`.

PRAWNS, Figure 3, and the note do not give it, so the construction has no source.

`doc/sign.md`, Sections 3.2 and 3.3, and `doc/dkg.md` define it. -/
def commitment (publicParam : PublicParam) (e : UInt32) (ρ : Digest) : m Digest := do
  let address := tweak 7 1 (layerHi .bottom 0) e
  return halfOf 0 (← hash.lanes #[publicParam.lo, publicParam.hi, address.lo, address.hi, ρ.lo, ρ.hi, 0, 0])

/-- Bottom tree `b` of `KeyGen`, or nothing if the randomizer search of its top signature fails. -/
def bottomTree (publicParam : PublicParam) (seeds : C.Term → Seed) (top : TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) : m (Option BottomTree) := do
  let cpk ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun k =>
    ofFnInOrder V fun i => chainRow hash publicParam seeds (bottomKey b k) i
  let commitments ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun k => do
    commitment hash publicParam (bottomKey b k) (← F hash seeds (.randomizer .bottom (bottomKey b k)))
  let tree : BottomTree := ⟨cpk, commitments, ⟨0, 0⟩, ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate LAYER_HEIGHT ⟨0, 0⟩⟩⟩
  let root ← treeRoot hash publicParam .bottom tree.ends b.val
  let some (randomizer, chainValues) ← otsSign hash.lanes publicParam (thresholdPrf hash seeds) .top
      (UInt32.ofNat b.val) root.toArray | return none
  let path ← treePath hash publicParam .top top.ends b.val
  let signature : LayerSignature := ⟨randomizer, chainValues, path⟩
  let topRoot ← layerRoot hash.lanes publicParam .top b.val root.toArray signature
  if topRoot ≠ some top.root then return none
  return some ⟨cpk, commitments, root, signature⟩

/-! ## The dealer -/

/-- The outputs of `KeyGen` of PRAWNS, Section 5.1.

They are `P`, the seeds, the pair keys and the top tree. -/
structure Dealer (C : Committee) where
  publicParam : PublicParam
  seeds : C.Term → Seed
  pairKeys : C.Pair → Seed
  top : TopTree

/-- The keys of operator `i`, namely the seeds of its held terms and its pair keys. -/
def Dealer.keys (dealer : Dealer C) (i : C.Party) : Keys C :=
  ⟨dealer.publicParam, fun T => if i ∈ C.holders T then dealer.seeds T else ⟨0, 0, 0, 0⟩,
    fun j => if h : j = i then ⟨0, 0, 0, 0⟩ else dealer.pairKeys (C.pairOf i j (Ne.symm h))⟩

/-- `KeyGen` of the trusted dealer.

It samples a uniform `P`, uniform seeds and uniform pair keys, and it builds the top tree. -/
def dealerKeyGen [MonadLiftT ProbComp m] : m (Dealer C) := do
  let publicParam ← (liftM ($ᵗ BitVec 128 : ProbComp _) : m _)
  let seeds ← (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : m _)
  let pairKeys ← (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : m _)
  let top ← topTree hash (lanes2 publicParam) fun T => lanes4 (seeds T)
  return ⟨lanes2 publicParam, fun T => lanes4 (seeds T), fun p => lanes4 (pairKeys p), top⟩

end ThresholdLeanXmss.Tsig

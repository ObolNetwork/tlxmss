module

public import ThresholdLeanXmssDkg.Circuit

/-!
# The DKG: the jobs of the trees

The public outputs of a tree, the jobs of its ceremonies, the rounds of a setup, and a job in the
clear.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {C : Committee}

/-- **A tree**, namely the top tree or bottom tree `b`. -/
inductive Tree
  | top
  | bottom (b : Fin (2 ^ LAYER_HEIGHT))

/-- The public output of a tree, on the types of the signing scheme.

The top ceremony opens the chain ends, and each operator computes the leaves and the root. -/
inductive TreeOutput
  | top (tree : Tsig.TopTree) (leaves : Vector Digest (2 ^ LAYER_HEIGHT))
  | bottom (tree : Tsig.BottomTree)

/-- What an operator keeps of the top tree, namely the leaves and the root.

A leaf is the hash of the chain ends of one top key. -/
structure HeldTop where
  leaves : Vector Digest (2 ^ LAYER_HEIGHT)
  root : Digest

/-- Top key `b` as a key index. -/
def topKey (b : Fin (2 ^ LAYER_HEIGHT)) : UInt32 := UInt32.ofNat b.val

/-- Position `p < 4` of a chain. -/
def digit (p : ℕ) (h : p < CHAIN_LENGTH := by decide) : Fin CHAIN_LENGTH := ⟨p, h⟩

/-- The jobs of the ceremony of the top tree, the chain ends of all top keys. -/
def topJobs : List Job :=
  (List.finRange (2 ^ LAYER_HEIGHT)).flatMap fun b => (List.finRange V).map fun l =>
    ⟨.chainEnd (topKey b) l, [.chain .top (topKey b) l (digit 0)]⟩

/-- The jobs of the ceremony of bottom tree `b`.

They are the row of `cpk` of each chain, each commitment `c_e`, and the randomizer value of top
key `b`. -/
def bottomJobs (b : Fin (2 ^ LAYER_HEIGHT)) : List Job :=
  ((List.finRange (2 ^ LAYER_HEIGHT)).flatMap fun k => (List.finRange V).map fun l =>
    let e := Tsig.bottomKey b k
    ⟨.chainRow e l,
      [.chain .bottom e l (digit 0), .chain .bottom e l (digit 1), .chain .bottom e l
          (digit 2)]⟩) ++
  ((List.finRange (2 ^ LAYER_HEIGHT)).map fun k =>
    ⟨.commitment (Tsig.bottomKey b k), [.randomizer .bottom (Tsig.bottomKey b k)]⟩) ++
  [⟨.randomizer, [.randomizer .top (topKey b)]⟩]

/-- The jobs of the signature ceremony of bottom tree `b`, at the positions of the codeword `x`. -/
def signJobs (b : Fin (2 ^ LAYER_HEIGHT)) (x : Vector (Fin CHAIN_LENGTH) V) : List Job :=
  (List.finRange V).map fun l => ⟨.chainValue (topKey b) l x[l], [.chain .top (topKey b) l
      (digit 0)]⟩

/-- Split a list in chunks of `size`. -/
def chunks {α : Type} (size : ℕ) (items : List α) : List (List α) :=
  (List.range ((items.length + size - 1) / size)).map fun k => (items.drop (size * k)).take size

/-- The circuits of the jobs of a run. -/
def runCircuits (circuits : Circuits) (publicParam : PublicParam)
    (jobs : List Job) : List Circuit :=
  jobs.map (circuits publicParam ·.kind)

/-- The rounds of a setup with commit, reveal and echo. -/
def setupRounds : ℕ := 3

/-- The leaves of a top tree, each the hash of the chain ends of one top key. -/
def topLeaves {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) : m (Vector Digest
        (2 ^ LAYER_HEIGHT)) :=
  ofFnInOrder (2 ^ LAYER_HEIGHT) fun b =>
    otsLeafHash hash.lanes publicParam .top (UInt32.ofNat b.val) chainEnds[b]

end ThresholdLeanXmss.Dkg

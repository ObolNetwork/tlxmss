module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Law

/-!
# Mapping the dealer's tree computation

Mapping the hash operations commutes with computing the dealer's chain rows, commitments and
Merkle root.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

section Natural

variable {m n : Type → Type} [Monad m] [Monad n]
  {F : ∀ {α}, m α → n α}

/-- A monad map commutes with a tweakable hash call on the encoded input. -/
theorem map_th (hF : Cslib.IsMonadHom m n F) (H : Array UInt64 → m Lanes4)
    (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    F (th H publicParam address payload) = th (fun x => F (H x)) publicParam address payload := by
  simp only [th, hF.map_bind, hF.map_pure]

private theorem map_chainRowAt (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer) (e : UInt32) (i : Fin V) :
    F (chainRowAt hash publicParam seeds layer e i) =
      chainRowAt (mapHash F hash) publicParam seeds layer e i := by
  simp only [chainRowAt, chainStep, hF.map_bind, hF.map_pure, map_F hF, map_th hF]
  rfl

/-- A monad map commutes with computing a key's randomizer commitment. -/
theorem map_commitmentAt (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (ρ : Digest) :
    F (commitmentAt hash publicParam layer e ρ) = commitmentAt (mapHash F hash) publicParam layer e ρ := by
  simp only [commitmentAt, hF.map_bind, hF.map_pure]
  rfl

private theorem map_ofFnInOrder_go (hF : Cslib.IsMonadHom m n F) {α : Type} (k₀ : ℕ) (f : Fin k₀ → m α) :
    ∀ (k : ℕ) (acc : Array α) (h : acc.size + k = k₀),
      F (HashSig.ofFnInOrder.go k₀ f k acc h) =
        HashSig.ofFnInOrder.go k₀ (fun i => F (f i)) k acc h
  | 0, acc, h => by simp only [HashSig.ofFnInOrder.go, hF.map_pure]
  | k + 1, acc, h => by
    simp only [HashSig.ofFnInOrder.go, hF.map_bind, map_ofFnInOrder_go hF k₀ f k]

/-- Mapping the result of an ordered vector traversal maps each indexed computation in order. -/
theorem map_ofFnInOrder (hF : Cslib.IsMonadHom m n F) {α : Type} (k₀ : ℕ) (f : Fin k₀ → m α) :
    F (HashSig.ofFnInOrder k₀ f) = HashSig.ofFnInOrder k₀ fun i => F (f i) :=
  map_ofFnInOrder_go hF k₀ f k₀ _ _

/-- A monad map commutes with computing a Merkle node from the mapped leaf and hash operations.
-/
theorem map_nodeGo (hF : Cslib.IsMonadHom m n F) {α : Type}
    (hash : Merkle.Position → α → α → m α) (leaves : ℕ → m α) :
    ∀ level j, F (Merkle.node.go hash leaves level j) =
      Merkle.node.go (fun p l r => F (hash p l r)) (fun j => F (leaves j)) level j
  | 0, j => rfl
  | level + 1, j => by
    simp only [Merkle.node.go, hF.map_bind, map_nodeGo hF hash leaves level]

/-- A monad map commutes with computing the tree root from its chain ends. -/
theorem map_treeRoot (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (j : ℕ) :
    F (Tsig.treeRoot hash publicParam layer ends j) =
      Tsig.treeRoot (mapHash F hash) publicParam layer ends j := by
  unfold Tsig.treeRoot Merkle.node
  rw [map_nodeGo hF]
  simp only [nodeHash, otsLeafHash, map_th hF]
  rfl

/-- The tree of the dealer commutes with a map of monads. -/
theorem map_dealerTree (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : Tree) :
    F (dealerTree hash publicParam seeds tree) = dealerTree (mapHash F hash) publicParam seeds tree := by
  simp only [dealerTree, hF.map_bind, hF.map_pure, map_ofFnInOrder hF, map_chainRowAt hF,
    map_commitmentAt hF, map_F hF, map_treeRoot hF]

end Natural

end ThresholdLeanXmss.Dkg.TreeGeneration

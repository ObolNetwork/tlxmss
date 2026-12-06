module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Program

/-!
# Agreement of generated top trees with the dealer

At a fixed hash the generated rows end at the dealer's chain ends and give the dealer's Merkle
root.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-- The last entry of a row of `cpk` is the end of its chain. -/
private theorem chainRowAt_end (hash : Tsig.Hash C Id) (seeds : C.Term → Seed) (publicParam : PublicParam)
    (layer : Layer) (e : UInt32) (l : Fin V) :
    (chainRowAt hash publicParam seeds layer e l).run.2.2 =
      (chain hash.lanes publicParam layer e l 0 (CHAIN_LENGTH - 1) (by decide)
        (Tsig.F hash seeds (.chain layer e l ⟨0, by decide⟩)).run).run :=
  unmask_chainRowAt hash seeds publicParam layer e l ⟨3, by decide⟩

/-- The chain ends of a generated tree read only its rows of `cpk`. -/
private theorem GenTree.ends_mk (cpk : Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT))
    (commitments : Vector Digest (2 ^ LAYER_HEIGHT)) (root root' : Digest) :
    GenTree.ends ⟨cpk, commitments, root⟩ = GenTree.ends ⟨cpk, commitments, root'⟩ := rfl

/-- A generated tree with a fixed hash, with the root over its chain ends. -/
theorem dealerTree_run (hash : Tsig.Hash C Id) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tree) :
    (dealerTree hash publicParam seeds tree).run =
      let cpk := Vector.ofFn fun k => (ofFnInOrder V fun i =>
        chainRowAt hash publicParam seeds (treeLayer tree) (treeKey tree k.val) i).run
      let commitments := Vector.ofFn fun k => (do
        commitmentAt hash publicParam (treeLayer tree) (treeKey tree k.val)
          (← Tsig.F hash seeds (.randomizer (treeLayer tree) (treeKey tree k.val))) : Id Digest).run
      ⟨cpk, commitments, (Tsig.treeRoot hash publicParam (treeLayer tree)
        (GenTree.ends ⟨cpk, commitments, ⟨0, 0⟩⟩) (treeNode tree)).run⟩ := by
  unfold dealerTree
  rw [Id.run_bind, Id.run_bind, Id.run_bind, Id.run_pure, HashSig.ofFnInOrder_run,
    HashSig.ofFnInOrder_run]

/-- The root of a generated tree is the root over its chain ends. -/
private theorem dealerTree_root (hash : Tsig.Hash C Id) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tree) :
    (dealerTree hash publicParam seeds tree).run.root =
      (Tsig.treeRoot hash publicParam (treeLayer tree) (dealerTree hash publicParam seeds tree).run.ends
        (treeNode tree)).run := by
  rw [dealerTree_run]
  exact congrArg (fun ends => (Tsig.treeRoot hash publicParam (treeLayer tree) ends (treeNode tree)).run)
    (GenTree.ends_mk _ _ _ _)

/-- The chain ends of the generated top tree are those of `Tsig.chainEnds`. -/
private theorem dealerTree_top_ends (hash : Tsig.Hash C Id) (publicParam : PublicParam)
    (seeds : C.Term → Seed) :
    (dealerTree hash publicParam seeds .top).run.cpk.map (·.map (·.2.2)) =
      Vector.ofFn fun b => (Tsig.chainEnds hash publicParam seeds .top (topKey b)).run := by
  apply Vector.ext
  intro b hb
  apply Vector.ext
  intro l hl
  rw [Vector.getElem_map, Vector.getElem_map, Vector.getElem_ofFn, chainEnds_run, Vector.getElem_ofFn]
  rw [show (dealerTree hash publicParam seeds .top).run.cpk[b][l] =
    (dealerTree hash publicParam seeds .top).run.cpk[(⟨b, hb⟩ : Fin _)][(⟨l, hl⟩ : Fin V)] from rfl,
    dealerTree_top_cpk, chainRowAt_end]

/-- Converting the generated top tree to signing data gives the signing dealer's top tree at a
fixed hash. -/
theorem topTreeAgrees : TopTreeAgrees (C := C) := by
  intro hash publicParam seeds
  rw [topTree_run, GenTree.toTop, dealerTree_top_ends, dealerTree_root]
  congr 1
  unfold Tsig.treeRoot
  refine congrArg Id.run (ThresholdLeanXmss.Dkg.node_congr_leaves _ _ _ LAYER_HEIGHT 0
    fun k _ hk => ?_)
  have hk' : k < 2 ^ LAYER_HEIGHT := by simpa using hk
  beta_reduce
  rw [GenTree.ends, Nat.mod_eq_of_lt hk', Vector.getElem?_eq_getElem hk', Option.getD_some,
    Vector.getElem?_eq_getElem hk', Option.getD_some, ← dealerTree_top_ends, Vector.getElem_map]
  rfl

end ThresholdLeanXmss.Dkg.TreeGeneration

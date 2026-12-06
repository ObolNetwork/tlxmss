module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.DealerRows
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Dealer

/-!
# The root of the dealer top tree after the signing top tree

A Merkle node reads only the leaves below it (`node_go_congr`), so the root of a tree depends only
on the chain ends of its keys (`treeRoot_congr`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

/-- A Merkle node reads only the leaves below it. -/
private theorem node_go_congr {m : Type → Type} [Monad m] {α : Type} (hash : Merkle.Position → α → α → m α)
    (leaves leaves' : ℕ → m α) :
    ∀ (level j : ℕ), (∀ k, k < (j + 1) * 2 ^ level → leaves k = leaves' k) →
      Merkle.node.go hash leaves level j = Merkle.node.go hash leaves' level j
  | 0, j, h => by
    simp only [Merkle.node.go]
    exact h j (by simp)
  | level + 1, j, h => by
    have hle : ∀ k, k < (2 * j + 1 + 1) * 2 ^ level → k < (j + 1) * 2 ^ (level + 1) := fun k hk =>
      lt_of_lt_of_le hk (le_of_eq (by ring))
    have hle' : ∀ k, k < (2 * j + 1) * 2 ^ level → k < (j + 1) * 2 ^ (level + 1) := fun k hk =>
      hle k (lt_of_lt_of_le hk (Nat.mul_le_mul_right _ (by omega)))
    simp only [Merkle.node.go]
    rw [node_go_congr hash leaves leaves' level (2 * j) (fun k hk => h k (hle' k hk)),
      node_go_congr hash leaves leaves' level (2 * j + 1) (fun k hk => h k (hle k hk))]

/-- The chain ends of a generated tree with the chain ends `E` in its rows are `E`. -/
private theorem genTree_ends_rows (first second : Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128)
    (E : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) (commitments : Vector Digest (2 ^ LAYER_HEIGHT))
    (root : Digest) (e : ℕ) (he : e < 2 ^ LAYER_HEIGHT) :
    GenTree.ends ⟨Vector.ofFn fun j => Vector.ofFn fun i =>
        (Tsig.lanes2 (first (j, i)), Tsig.lanes2 (second (j, i)), E[j][i]), commitments, root⟩ e =
      E[e]?.getD (Vector.replicate V ⟨0, 0⟩) := by
  unfold GenTree.ends
  simp only [Nat.mod_eq_of_lt he, he, Vector.getElem?_eq_getElem, Option.getD_some, Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  simp

variable {C : Committee} {m : Type → Type} [Monad m]

/-- The root of a tree depends only on the chain ends of its keys. -/
private theorem treeRoot_congr (hash : Tsig.Hash C m) (publicParam : PublicParam) (layer : Layer)
    (ends ends' : ℕ → Vector Digest V) (h : ∀ e, e < 2 ^ LAYER_HEIGHT → ends e = ends' e) :
    Tsig.treeRoot hash publicParam layer ends 0 = Tsig.treeRoot hash publicParam layer ends' 0 := by
  unfold Tsig.treeRoot Merkle.node
  exact node_go_congr _ _ _ _ _ fun k hk => by rw [h k (by simpa using hk)]

variable {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed}

/-- **The root of the dealer top tree is read-only after the signing top tree**, with its root,
over rows with its chain ends. -/
theorem dealerRoot_readOnly (enc : TopX C D → HashInput) (Dset : Set HashInput) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (s : DeriveState {x : TopX C D // TopMatched D x})
    (z : Tsig.TopTree × DeriveState {x : TopX C D // TopMatched D x})
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc (TopMatched D))
      (simulateQ deriveOverImpl (Tsig.topTree (namedOver D u) publicParam seeds)))).run s))
    (first second : Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) (commitments : Vector Digest (2 ^ LAYER_HEIGHT))
    (root : Digest) :
    ReadOnlyAt enc (TopMatched D) Dset z.2
      (Tsig.treeRoot (namedOver D u) publicParam .top
        (GenTree.ends ⟨Vector.ofFn fun j => Vector.ofFn fun i =>
          (Tsig.lanes2 (first (j, i)), Tsig.lanes2 (second (j, i)), z.1.chainEnds[j][i]), commitments, root⟩) 0)
      z.1.root := by
  rw [treeRoot_congr (namedOver D u) publicParam .top _ _ fun e he => genTree_ends_rows first second z.1.chainEnds commitments root e he]
  exact (topTree_readOnly_parts enc Dset publicParam seeds s z hz).2

/-- **The root of a tree makes no logged call** on the matched cells. -/
theorem treeRoot_noLogged (w : SeedPriv C) (enc : TopX C D → HashInput) (publicParam : PublicParam) (layer : Layer)
    (ends : ℕ → Vector Digest V) (j : ℕ) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (Tsig.treeRoot (namedOver D u) publicParam layer ends j))) (IsLoggedCall (topDset D w)) 0 := by
  have hth : ∀ address payload, IsQueryBoundP (th (namedOver D u).lanes publicParam address payload)
      (fun t => ¬ IsFreeByte D w t) 0 := fun address payload =>
    isQueryBoundP_bind_zero _ _ (namedOver_lanes_freeByte D u w _ (lanesBytes_thInput_byte _ _ _))
      fun _ => isQueryBoundP_pure _ _ _
  have hfree : IsQueryBoundP (Tsig.treeRoot (namedOver D u) publicParam layer ends j)
      (fun t => ¬ IsFreeByte D w t) 0 :=
    merkleNode_isQueryBoundP_zero _ _ (fun _ => hth _ _) (fun _ _ _ => hth _ _) _
  have h := freeCalls_restrict D w enc _ hfree
  refine OracleComp.IsQueryBoundP.of_imp (p' := fun t => ¬ IsFreeCall (topDset D w) t) (fun t ht => ?_) (by convert h)
  rcases t with (n | b) | x
  · exact (ht : False).elim
  · exact fun hfree => hfree ht
  · exact (ht : False).elim

end ThresholdLeanXmss.Dkg.TreeGeneration

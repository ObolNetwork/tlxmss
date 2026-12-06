module

public import ThresholdLeanXmssDkg.Proofs.IdealProcess.Cells

/-!
# Authentication paths in a settled Merkle tree

Every descendant and the path from it to a settled ancestor are settled. Following that path
recovers the ancestor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Merkle
open OracleComp OracleSpec

variable {C : Committee} {ι : Type} [DecidableEq ι] {hs : OracleSpec ι}
  [∀ t, SampleableType (hs.Range t)] {α : Type}
  (hash : Position → α → α → OracleComp (unifSpec + StreamWorld hs C) α)
  (leaves : ℕ → OracleComp (unifSpec + StreamWorld hs C) α)

/-- Each node under a settled node is a settled node. -/
private theorem Settled.node_go_below {w : World hs C} :
    ∀ (n level j : ℕ) {v : α}, Settled w (node.go hash leaves (level + n) j) v →
      ∀ j', j' / 2 ^ n = j → ∃ v', Settled w (node.go hash leaves level j') v'
  | 0, level, j, v, h, j', hj => by
    simp only [pow_zero, Nat.div_one] at hj
    subst hj
    exact ⟨v, h⟩
  | n + 1, level, j, v, h, j', hj => by
    rw [show level + (n + 1) = (level + n) + 1 from rfl, node.go] at h
    obtain ⟨a, ha, h⟩ := h.bind_inv
    obtain ⟨b, hb, -⟩ := h.bind_inv
    have hhalf : j' / 2 ^ n / 2 = j := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hj
    rcases Nat.mod_two_eq_zero_or_one (j' / 2 ^ n) with even | odd
    · exact Settled.node_go_below n level (2 * j) ha j' (by omega)
    · exact Settled.node_go_below n level (2 * j + 1) hb j' (by omega)

/-- The path of a node under a settled node `root` and the climb from that node with its path are
settled, and the climb gives `root`. -/
private theorem Settled.climb_of_node {w : World hs C} (L J : ℕ) {root : α}
    (hroot : Settled w (node.go hash leaves L J) root) :
    ∀ (n level j : ℕ), level + n = L → j / 2 ^ n = J → ∀ {c : α},
      Settled w (node.go hash leaves level j) c →
        ∃ pi : Vector α n, Settled w (siblings hash leaves ⟨level, j⟩ n) pi ∧
          Settled w (climb hash ⟨level, j⟩ c pi.toList) root
  | 0, level, j, hl, hj, c, hc => by
    simp only [Nat.add_zero, pow_zero, Nat.div_one] at hl hj
    subst hl hj
    obtain rfl := Settled.unique hc hroot
    refine ⟨#v[], ?_, ?_⟩
    · rw [siblings]
      exact Settled.of_pure _ _
    · rw [Vector.toList_empty, climb]
      exact Settled.of_pure _ _
  | n + 1, level, j, hl, hj, c, hc => by
    have hparent : (j / 2) / 2 ^ n = J := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hj
    obtain ⟨v', hv'⟩ := Settled.node_go_below hash leaves n (level + 1) J
      (by rw [show level + 1 + n = L by omega]; exact hroot) (j / 2) hparent
    have hv'' := hv'
    rw [node.go] at hv''
    obtain ⟨a, ha, h⟩ := hv''.bind_inv
    obtain ⟨b, hb, hab⟩ := h.bind_inv
    obtain ⟨pi, hpi, hclimb⟩ := Settled.climb_of_node L J hroot n (level + 1) (j / 2) (by omega)
      hparent hv'
    -- The node at `j` is one child of its parent and its sibling is the other.
    obtain ⟨s, hs, hordered⟩ : ∃ s, Settled w (node.go hash leaves level (j ^^^ 1)) s ∧
        ordered ⟨level, j⟩ c s = (a, b) := by
      rcases Nat.mod_two_eq_zero_or_one j with even | odd
      · have hj2 : j = 2 * (j / 2) := by omega
        refine ⟨b, ?_, ?_⟩
        · rw [xor_one_of_even even, show j + 1 = 2 * (j / 2) + 1 by omega]
          exact hb
        · have hc' : c = a := Settled.unique hc (hj2 ▸ ha)
          simp [ordered, Position.isLeft, even, hc']
      · have hj2 : j = 2 * (j / 2) + 1 := by omega
        refine ⟨a, ?_, ?_⟩
        · rw [xor_one_of_odd odd, show j - 1 = 2 * (j / 2) by omega]
          exact ha
        · have hc' : c = b := Settled.unique hc (hj2 ▸ hb)
          simp [ordered, Position.isLeft, odd, hc']
    refine ⟨(#v[s] ++ pi).cast (Nat.add_comm 1 n), ?_, ?_⟩
    · rw [siblings]
      exact hs.bind (hpi.bind (Settled.of_pure _ _))
    · rw [Vector.toList_cast, Vector.toList_append]
      show Settled w (climb hash ⟨level, j⟩ c (s :: pi.toList)) root
      rw [climb]
      refine Settled.bind (a := v') ?_ hclimb
      rw [hordered]
      exact hab

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The siblings of a node read only the leaves under the ancestor `n` levels up. -/
private theorem siblings_congr_leaves (leaves' : ℕ → OracleComp (unifSpec + StreamWorld hs C) α) :
    ∀ (n level j : ℕ), (∀ k, k / 2 ^ (level + n) = j / 2 ^ n → leaves k = leaves' k) →
      siblings hash leaves ⟨level, j⟩ n = siblings hash leaves' ⟨level, j⟩ n
  | 0, level, j, _ => by rw [siblings, siblings]
  | n + 1, level, j, agree => by
    have hhalf : (j ^^^ 1) / 2 = j / 2 := by
      rcases Nat.mod_two_eq_zero_or_one j with even | odd
      · rw [xor_one_of_even even]; omega
      · rw [xor_one_of_odd odd]; omega
    have hnode : node hash leaves (⟨level, j⟩ : Position).sibling =
        node hash leaves' (⟨level, j⟩ : Position).sibling :=
      ThresholdLeanXmss.Dkg.node_congr_leaves hash leaves leaves' level (j ^^^ 1) fun k lo hi => by
        have hk : k / 2 ^ level = j ^^^ 1 :=
          Nat.div_eq_of_lt_le lo (by rw [Nat.add_mul, one_mul] at hi ⊢; omega)
        refine agree k ?_
        rw [show level + (n + 1) = level + 1 + n by omega, pow_add, pow_add, ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul, hk, pow_one, hhalf, Nat.div_div_eq_div_mul, ← pow_succ']
    have hrest := siblings_congr_leaves leaves' n (level + 1) (j / 2) fun k hk => agree k (by
      rw [show level + (n + 1) = level + 1 + n by omega, hk, Nat.div_div_eq_div_mul, ← pow_succ'])
    rw [siblings, siblings, hnode]
    simp only [Position.parent] at hrest ⊢
    rw [hrest]

section Top

open ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

attribute [local irreducible] LAYER_HEIGHT

variable (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (publicParam : PublicParam)
  (seeds : C.Term → Seed)

/-- Conversion to the top tree preserves every chain end at a valid leaf index. -/
private theorem toTop_ends (top : GenTree) {k : ℕ} (hk : k < 2 ^ LAYER_HEIGHT) :
    top.toTop.ends k = top.ends k := by
  simp [Tsig.TopTree.ends, GenTree.ends, GenTree.toTop, Nat.mod_eq_of_lt hk, hk]

/-- In a world in which the top tree `top` is a settled value of `dealerTree`, the leaf of top key
`b`, its path (on the chain ends of `top` and of `top.toTop`) and the climb with that path are
settled, and the climb gives the root of `top`. -/
theorem Settled.fold_treePath_top {w : World hs C} {top : GenTree}
    (h : Settled w (dealerTree H publicParam seeds .top) top) (b : Fin (2 ^ LAYER_HEIGHT)) :
    ∃ leaf pi,
      Settled w (otsLeafHash H.lanes publicParam .top (UInt32.ofNat b.val) (top.ends b.val)) leaf ∧
      Settled w (Tsig.treePath H publicParam .top top.ends b.val) pi ∧
      Settled w (Tsig.treePath H publicParam .top top.toTop.ends b.val) pi ∧
      Settled w (fold H.lanes publicParam .top b.val leaf pi) top.root := by
  have hroot := (Settled.dealerTree_inv H publicParam seeds h).2.2
  have hb : b.val / 2 ^ LAYER_HEIGHT = 0 := Nat.div_eq_of_lt b.isLt
  let leaves : ℕ → OracleComp (unifSpec + StreamWorld hs C) Digest := fun e =>
    otsLeafHash H.lanes publicParam .top (UInt32.ofNat e) (top.ends e)
  let leaves' : ℕ → OracleComp (unifSpec + StreamWorld hs C) Digest := fun e =>
    otsLeafHash H.lanes publicParam .top (UInt32.ofNat e) (top.toTop.ends e)
  have hroot₁ : Settled w (node.go (nodeHash H.lanes publicParam .top) leaves LAYER_HEIGHT 0)
      top.root := hroot
  have hagree : Merkle.node (nodeHash H.lanes publicParam .top) leaves ⟨LAYER_HEIGHT, 0⟩ =
      Merkle.node (nodeHash H.lanes publicParam .top) leaves' ⟨LAYER_HEIGHT, 0⟩ :=
    ThresholdLeanXmss.Dkg.node_congr_leaves _ _ _ LAYER_HEIGHT 0 fun k _ hk => by
      have hk' : k < 2 ^ LAYER_HEIGHT := by simpa using hk
      simp only [leaves, leaves', toTop_ends top hk']
  obtain ⟨leaf, hleaf⟩ := Settled.node_go_below _ leaves LAYER_HEIGHT 0 0
    (by simpa using hroot₁) b.val hb
  obtain ⟨pi, hpi, hclimb⟩ := Settled.climb_of_node _ leaves LAYER_HEIGHT 0 hroot₁ LAYER_HEIGHT 0
    b.val (by simp) hb hleaf
  have hpath : siblings (nodeHash H.lanes publicParam .top) leaves ⟨0, b.val⟩ LAYER_HEIGHT =
      siblings (nodeHash H.lanes publicParam .top) leaves' ⟨0, b.val⟩ LAYER_HEIGHT :=
    siblings_congr_leaves _ leaves leaves' LAYER_HEIGHT 0 b.val fun k hk => by
      have hk' : k < 2 ^ LAYER_HEIGHT := by
        rw [Nat.zero_add, hb] at hk
        exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 hk
      simp only [leaves, leaves', toTop_ends top hk']
  refine ⟨leaf, pi, hleaf, hpi, ?_, hclimb⟩
  show Settled w (siblings (nodeHash H.lanes publicParam .top) leaves' ⟨0, b.val⟩ LAYER_HEIGHT) pi
  rw [← hpath]
  exact hpi

end Top

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

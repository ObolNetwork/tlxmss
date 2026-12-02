module

public import ThresholdLeanXmss.Proofs.Bytes.Refinement
public import EthLib.Cryptography.Proofs.Xmss.Correctness

/-!
# The tree part of the output refinement

The trees, the paths, the top signature and the failure cases of the threshold scheme are those of
`Internal.signWithTrials` of the single signer. This holds for a fixed hash, the top tree of the
dealer and a related key. So an honest quorum outputs the signature of `Internal.signWithTrials`
under `dealerPrf`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Xmss.Internal (signRootWith cacheTreeWith fetchTreeWith signWithTrials)

variable {C : Committee}

/-! ## Leaves in a range -/

/-- A node reads only the leaves below it. -/
theorem node_congr_leaves {m : Type → Type} [Monad m] {α : Type}
    (hash : Merkle.Position → α → α → m α) (leaves leaves' : ℕ → m α) :
    ∀ (level j : ℕ), (∀ k, k / 2 ^ level = j → leaves k = leaves' k) →
      Merkle.node hash leaves ⟨level, j⟩ = Merkle.node hash leaves' ⟨level, j⟩
  | 0, j, agree => by
    rw [Merkle.node_zero, Merkle.node_zero]
    exact agree j (by simp)
  | level + 1, j, agree => by
    have below : ∀ i, i / 2 = j → ∀ k, k / 2 ^ level = i → leaves k = leaves' k := fun i hi k hk =>
      agree k (by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hk, hi])
    rw [Merkle.node_succ, Merkle.node_succ,
      node_congr_leaves hash leaves leaves' level (2 * j) (below _ (by omega)),
      node_congr_leaves hash leaves leaves' level (2 * j + 1) (below _ (by omega))]

/-- A build reads only the leaves below it. -/
theorem build_congr_leaves {m : Type → Type} [Monad m] {α : Type}
    (hash : Merkle.Position → α → α → m α) (leaves leaves' : ℕ → m α) (level j : ℕ)
    (agree : ∀ k, k / 2 ^ level = j → leaves k = leaves' k) :
    Merkle.build hash leaves ⟨level, j⟩ = Merkle.build hash leaves' ⟨level, j⟩ :=
  node_congr_leaves _ _ _ level j fun k hk => by rw [agree k hk]

/-! ## The related key -/

/-- `thresholdPrf` with `P` of the dealer at `A_param`, as `IdealKey.prf` of the staged signer
gives it. `thresholdPrf` gives zero there. -/
def dealerPrf {m : Type → Type} [Monad m] (hash : Hash C m) (dealer : Dealer C) : SeedPrf m
  | _, .param, _ => pure ⟨dealer.publicParam.lo, dealer.publicParam.hi, 0, 0⟩
  | publicParam, address, suffix => thresholdPrf hash dealer.seeds publicParam address suffix

variable (hash : Hash C Id) (dealer : Dealer C)

/-- A single-signer key related to the dealer. It holds `P` of the dealer and the top tree under
`dealerPrf`, and each kept tree is the tree that signing builds. The dealer holds its honest top
tree. -/
structure RelatedKey (sk : SecretKey) : Prop where
  top_eq : dealer.top = (topTree hash dealer.publicParam dealer.seeds).run
  publicParam_eq : sk.publicParam = dealer.publicParam
  build_eq : sk.top = (build hash.lanes dealer.publicParam (dealerPrf hash dealer) .top LAYER_HEIGHT 0).run
  cache_eq : ∀ t ∈ sk.cache, t = (cacheTreeWith hash.lanes (dealerPrf hash dealer) sk t.index).run

/-- The single-signer key generation under `dealerPrf` gives a related key, with an empty cache. -/
theorem relatedKey_keyGenFrom (htop : dealer.top = (topTree hash dealer.publicParam dealer.seeds).run)
    (schemeSeed : Seed) :
    RelatedKey hash dealer (Internal.keyGenFrom hash.lanes (dealerPrf hash dealer) schemeSeed).run.2 :=
  ⟨htop, rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩

/-! ## Leaves -/

/-- The chain ends of top key `k` in the top tree of the dealer. -/
theorem ends_topTree {k : ℕ} (hk : k < 2 ^ LAYER_HEIGHT) :
    (topTree hash dealer.publicParam dealer.seeds).run.ends k =
      (chainEnds hash dealer.publicParam dealer.seeds .top (UInt32.ofNat k)).run := by
  simp [topTree, TopTree.ends, HashSig.ofFnInOrder_run, hk]

/-- The chain ends of a bottom key in its bottom tree. -/
theorem ends_bottomTree (b : Fin (2 ^ LAYER_HEIGHT)) (tree : BottomTree)
    (hcpk : tree.cpk = Vector.ofFn fun k => Vector.ofFn fun i =>
      (chainRow hash dealer.publicParam dealer.seeds (bottomKey b k) i).run)
    {k : ℕ} (hk : k / 2 ^ LAYER_HEIGHT = b.val) :
    tree.ends k = (chainEnds hash dealer.publicParam dealer.seeds .bottom (UInt32.ofNat k)).run := by
  have hmod : k % 2 ^ LAYER_HEIGHT < 2 ^ LAYER_HEIGHT := Nat.mod_lt _ (by decide)
  have hkey : bottomKey b ⟨k % 2 ^ LAYER_HEIGHT, hmod⟩ = UInt32.ofNat k := by
    simp only [bottomKey, ← hk, Nat.div_add_mod]
  refine Vector.ext fun i hi => ?_
  simp only [BottomTree.ends, hcpk, Vector.getElem?_ofFn, hmod, dite_true, Option.getD_some,
    Vector.getElem_map, Vector.getElem_ofFn, hkey, chainEnds, Id.run_bind, HashSig.ofFnInOrder_run]
  rw [chainStarts_thresholdPrf]
  exact unmask_chainRow hash dealer.seeds dealer.publicParam (UInt32.ofNat k) ⟨i, hi⟩ ⟨3, by decide⟩

/-! ## Roots and paths -/

/-- A leaf below the root of the top tree has an index below `2^16`. -/
theorem lt_of_div_eq_zero {k : ℕ} (hk : k / 2 ^ LAYER_HEIGHT = 0) : k < 2 ^ LAYER_HEIGHT := by
  rcases Nat.lt_or_ge k (2 ^ LAYER_HEIGHT) with h | h
  · exact h
  · exact absurd hk (Nat.pos_iff_ne_zero.mp (Nat.div_pos h (by decide)))

/-- The root of the top tree of the dealer is the single-signer root. -/
theorem root_topTree :
    (topTree hash dealer.publicParam dealer.seeds).run.root =
      (node hash.lanes dealer.publicParam (dealerPrf hash dealer) .top LAYER_HEIGHT 0).run := by
  have hleaf : ∀ k, k / 2 ^ LAYER_HEIGHT = 0 →
      otsLeafHash hash.lanes dealer.publicParam .top (UInt32.ofNat k)
        ((topTree hash dealer.publicParam dealer.seeds).run.ends k) =
      leaves hash.lanes dealer.publicParam (dealerPrf hash dealer) .top k := fun k hk => by
    rw [ends_topTree hash dealer (lt_of_div_eq_zero hk)]
    rfl
  simp only [topTree, Id.run_bind, Id.run_pure, TopTree.ends] at hleaf ⊢
  rw [treeRoot, node]
  exact congrArg Id.run (node_congr_leaves _ _ _ LAYER_HEIGHT 0 hleaf)

/-- The path of top key `b` in the threshold scheme is the path that the single signer reads from
its top tree. -/
theorem treePath_top {b : ℕ} (hb : b < 2 ^ LAYER_HEIGHT) :
    (treePath hash dealer.publicParam .top (topTree hash dealer.publicParam dealer.seeds).run.ends b).run =
      (build hash.lanes dealer.publicParam (dealerPrf hash dealer) .top LAYER_HEIGHT 0).run.path
        LAYER_HEIGHT b := by
  rw [treePath, ← Merkle.path_build_run, Nat.div_eq_of_lt hb, build]
  refine congrArg (fun t : Id (Merkle.Built Digest) => (Id.run t).path LAYER_HEIGHT b)
    (build_congr_leaves _ _ _ LAYER_HEIGHT 0 fun k hk => ?_)
  show otsLeafHash _ _ _ _ ((topTree hash dealer.publicParam dealer.seeds).run.ends k) = _
  rw [ends_topTree hash dealer (lt_of_div_eq_zero hk)]
  rfl

/-- The root of a bottom tree of the threshold scheme is the single-signer root. -/
theorem treeRoot_bottom (b : Fin (2 ^ LAYER_HEIGHT)) (tree : BottomTree)
    (hcpk : tree.cpk = Vector.ofFn fun k => Vector.ofFn fun i =>
      (chainRow hash dealer.publicParam dealer.seeds (bottomKey b k) i).run) :
    (treeRoot hash dealer.publicParam .bottom tree.ends b.val).run =
      (build hash.lanes dealer.publicParam (dealerPrf hash dealer) .bottom LAYER_HEIGHT b.val).run.value := by
  rw [value_build_run, treeRoot, node]
  refine congrArg Id.run (node_congr_leaves _ _ _ LAYER_HEIGHT b.val fun k hk => ?_)
  show otsLeafHash _ _ _ _ (tree.ends k) = _
  rw [ends_bottomTree hash dealer b tree hcpk hk]
  rfl

/-- The path of bottom key `e` in the threshold scheme is the path that the single signer reads from
its bottom tree. -/
theorem treePath_bottom (e : ℕ) (b : Fin (2 ^ LAYER_HEIGHT)) (hb : e / 2 ^ LAYER_HEIGHT = b.val)
    (tree : BottomTree)
    (hcpk : tree.cpk = Vector.ofFn fun k => Vector.ofFn fun i =>
      (chainRow hash dealer.publicParam dealer.seeds (bottomKey b k) i).run) :
    (treePath hash dealer.publicParam .bottom tree.ends e).run =
      (build hash.lanes dealer.publicParam (dealerPrf hash dealer) .bottom LAYER_HEIGHT b.val).run.path
        LAYER_HEIGHT e := by
  rw [treePath, ← Merkle.path_build_run, hb, build]
  refine congrArg (fun t : Id (Merkle.Built Digest) => (Id.run t).path LAYER_HEIGHT e)
    (build_congr_leaves _ _ _ LAYER_HEIGHT b.val fun k hk => ?_)
  show otsLeafHash _ _ _ _ (tree.ends k) = _
  rw [ends_bottomTree hash dealer b tree hcpk hk]
  rfl

/-! ## The top signature and the failure cases -/

variable {hash dealer} {sk : SecretKey}

theorem otsSign_dealerPrf (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64) :
    Internal.otsSignTrials hash.lanes publicParam (dealerPrf hash dealer) layer e msg (hashTrials hash.lanes) =
      otsSign hash.lanes publicParam (thresholdPrf hash dealer.seeds) layer e msg :=
  rfl

/-- The path of top key `b` that the related key reads is the single-signer path. -/
theorem RelatedKey.path_top (h : RelatedKey hash dealer sk) {b : ℕ} (hb : b < 2 ^ LAYER_HEIGHT) :
    sk.top.path LAYER_HEIGHT b = (path hash.lanes dealer.publicParam (dealerPrf hash dealer) .top b).run := by
  have := path_build_run (H := hash.lanes) (publicParam := dealer.publicParam)
    (prf := dealerPrf hash dealer) (layer := .top) b
  rwa [Nat.div_eq_of_lt hb, ← h.build_eq] at this

/-- Bottom tree `b` of the threshold scheme agrees with the kept tree of the single signer. The
roots and the top signatures agree, and `bottomTree` fails exactly when the top signature of the
single signer is an error. -/
theorem bottomTree_run (h : RelatedKey hash dealer sk) (b : Fin (2 ^ LAYER_HEIGHT)) :
    (bottomTree hash dealer.publicParam dealer.seeds dealer.top b).run.map
        (fun tree => (tree.root, tree.topSignature)) =
      (cacheTreeWith hash.lanes (dealerPrf hash dealer) sk b.val).run.top.toOption.map
        fun s => ((cacheTreeWith hash.lanes (dealerPrf hash dealer) sk b.val).run.tree.value, s) := by
  unfold bottomTree cacheTreeWith signRootWith
  simp only [Id.run_bind, Id.run_pure, HashSig.ofFnInOrder_run, h.publicParam_eq]
  rw [treeRoot_bottom hash dealer b, otsSign_dealerPrf]
  · cases hs : (otsSign hash.lanes dealer.publicParam (thresholdPrf hash dealer.seeds) .top (UInt32.ofNat b.val)
        (build hash.lanes dealer.publicParam (dealerPrf hash dealer) .bottom LAYER_HEIGHT b.val).run.value.toArray).run with
    | none => rfl
    | some found =>
      obtain ⟨randomizer, chainValues⟩ := found
      have hcheck : (layerRoot hash.lanes dealer.publicParam .top b.val
          (build hash.lanes dealer.publicParam (dealerPrf hash dealer) .bottom LAYER_HEIGHT b.val).run.value.toArray
          ⟨randomizer, chainValues, sk.top.path LAYER_HEIGHT b.val⟩).run =
          some (topTree hash dealer.publicParam dealer.seeds).run.root := by
        refine (layerRoot_of_otsSign (f := hash.lanes) (prf := dealerPrf hash dealer) (layer := .top) (e := b.val)
          (sig := ⟨randomizer, chainValues, sk.top.path LAYER_HEIGHT b.val⟩) (by exact hs)).trans
          (congrArg some ?_)
        rw [root_topTree, h.path_top b.isLt]
        exact fold_path_top (f := hash.lanes) (prf := dealerPrf hash dealer) b.isLt
      simp only [Id.run_bind, Id.run_pure]
      rw [h.top_eq, treePath_top hash dealer b.isLt, ← h.build_eq, hcheck]
      simp only [ne_eq, not_true_eq_false, ite_false]
      rfl
  · rfl

/-- A related key keeps only the trees that signing builds. -/
theorem RelatedKey.fetchTreeWith_run (h : RelatedKey hash dealer sk) (b : ℕ) :
    (fetchTreeWith hash.lanes (dealerPrf hash dealer) sk b).run.1 =
      (cacheTreeWith hash.lanes (dealerPrf hash dealer) sk b).run := by
  unfold fetchTreeWith
  split
  next t ht =>
    have hidx : t.index = b := by simpa using List.find?_some ht
    show t = _
    rw [← hidx]
    exact h.cache_eq t (List.mem_of_find?_eq_some ht)
  next => rfl

/-- The kept tree of a related key is the single-signer bottom tree under `P` of the dealer. -/
theorem RelatedKey.cacheTreeWith_tree (h : RelatedKey hash dealer sk) (b : ℕ) :
    (cacheTreeWith hash.lanes (dealerPrf hash dealer) sk b).run.tree =
      (build hash.lanes dealer.publicParam (dealerPrf hash dealer) .bottom LAYER_HEIGHT b).run := by
  show (build hash.lanes sk.publicParam _ _ _ _).run = _
  rw [h.publicParam_eq]

/-! ## The signature -/

/-- With a fixed hash and a
related key, `honestSignature` is the result of `Internal.signWithTrials` under `dealerPrf`, with
each randomizer trial hashed by `H`. -/
theorem honestSignature_eq_signWithTrials (h : RelatedKey hash dealer sk) (leafIndex : LeafIndex)
    (message : Message) :
    (honestSignature hash dealer leafIndex message).run =
      (signWithTrials hash.lanes (dealerPrf hash dealer) sk leafIndex message
        (hashTrials hash.lanes)).run.1.toOption := by
  have hfetch : (fetchTreeWith hash.lanes (dealerPrf hash dealer) sk (Xmss.bottomTree leafIndex)).run.1 =
      (cacheTreeWith hash.lanes (dealerPrf hash dealer) sk (treeOf leafIndex).val).run :=
    h.fetchTreeWith_run _
  have hB := bottomTree_run h (treeOf leafIndex)
  unfold honestSignature signWithTrials
  rw [h.publicParam_eq, UInt32.ofNat_toNat, otsSign_dealerPrf]
  simp only [Id.run_bind]
  cases hT : (bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex)).run with
  | none =>
    rw [hT] at hB
    cases (otsSign hash.lanes dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex
        message.toArray).run with
    | none => rfl
    | some found =>
      simp only [Id.run_bind, hfetch]
      cases hc : (cacheTreeWith hash.lanes (dealerPrf hash dealer) sk (treeOf leafIndex).val).run.top with
      | ok s => simp [hc, Except.toOption] at hB
      | error err => rfl
  | some tree =>
    obtain ⟨hcpk, -⟩ := bottomTree_some hash hT
    rw [hT] at hB
    simp only [Id.run_bind]
    cases (otsSign hash.lanes dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex
        message.toArray).run with
    | none => rfl
    | some found =>
      simp only [Id.run_bind, hfetch]
      cases hc : (cacheTreeWith hash.lanes (dealerPrf hash dealer) sk (treeOf leafIndex).val).run.top with
      | error err => simp [hc, Except.toOption] at hB
      | ok s =>
        simp only [hc, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hB
        rw [treePath_bottom hash dealer leafIndex.toNat (treeOf leafIndex) rfl tree hcpk, hB.2,
          h.cacheTreeWith_tree]
        rfl

/-- An honest quorum outputs the result of `Internal.signWithTrials` under `dealerPrf`, which can
be no signature. -/
theorem quorumSign_eq_signWithTrials (h : RelatedKey hash dealer sk) (J : C.Quorum) (leafIndex : LeafIndex)
    (message : Message) :
    quorumSign hash dealer J leafIndex message =
      (signWithTrials hash.lanes (dealerPrf hash dealer) sk leafIndex message
        (hashTrials hash.lanes)).run.1.toOption := by
  rw [quorumSign_eq, honestSignature_eq_signWithTrials h]

/-- The single-signer key generation under `dealerPrf` gives the root of the top tree of the dealer
and `P` of the dealer. -/
theorem keyGenFrom_fst (schemeSeed : Seed) :
    (Internal.keyGenFrom hash.lanes (dealerPrf hash dealer) schemeSeed).run.1 =
      { root := (topTree hash dealer.publicParam dealer.seeds).run.root, publicParam := dealer.publicParam } := by
  rw [root_topTree, ← value_build_run]
  rfl

end ThresholdLeanXmss.Tsig

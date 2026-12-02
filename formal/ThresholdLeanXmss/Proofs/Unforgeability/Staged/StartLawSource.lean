module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawModel

/-!
# Proofs: the canonical start law of the staged signer

The start law runs `WarmKeys` and reads from its result a view of the model key generation.
Each result has the source relation with its view.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.Res Bridge.Res.of_bind Bridge.chainWalk_split
    Bridge.merkleNodeOfNat_child Bridge.topChainWalk_split Bridge.topNodeOfNat_child
    Bridge.topTreeNode_children Bridge.treeNode_children ChainIndex
    Concrete.CacheReplay.eval_replayHash_chainWalk
    Concrete.CacheReplay.eval_replayHash_topChainWalk
    Concrete.CacheReplay.eval_replayHash_treeNode Concrete.bottomRoot Concrete.bottomRootNode
    Concrete.chainWalk Concrete.honestKeygen Concrete.merkleNodeOfNat Concrete.replayHash
    Concrete.rootNode Concrete.sequenceFin Concrete.topChainWalk Concrete.topNodeOfNat
    Concrete.topPart Concrete.topPathNode Concrete.topSignFrom Concrete.topTreeNode
    Concrete.topTreeNode_zero_eq Concrete.treeNode Concrete.treeNode_zero_eq Digest Digit Encoding
    HashSpec LeafIndex PublicParameter Randomness SecretKey.withoutPrecomputation TopIndex
    chainEndpointDigit chainLength lifetime signingAttemptLimit topLifetime treeHeight
    winternitzBits)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## A cache that replays the model key generation

These are the facts of `Bridge/Resolution.lean`, from a replay of key generation with fixed top
bases.
-/

section KeygenReplay

variable {cache : QueryCache HashSpec} {P : PublicParameter}
  {secret : LeafIndex → ChainIndex → Digest} {topSecret : TopIndex → ChainIndex → Digest}
  {base : TopIndex → Randomness} {r : Digest × (TopIndex → Option (Randomness × Encoding))}

/-- The cache replays each step of key generation. -/
theorem keygen_steps
    (h : Resolves cache (Concrete.honestKeygen P secret topSecret fun b _ => pure (base b) :
      OracleComp HashSpec _) r) :
    Resolves cache (Concrete.sequenceFin fun key => do
        let bottomRoot ← Concrete.treeNode P secret treeHeight (Concrete.bottomRootNode key)
        let b ← (pure (base key) : OracleComp HashSpec Randomness)
        Concrete.topSignFrom P key bottomRoot b signingAttemptLimit 0) r.2 ∧
      Resolves cache (Concrete.topTreeNode P topSecret treeHeight Concrete.rootNode) r.1 := by
  unfold Concrete.honestKeygen at h
  obtain ⟨ts, hts, hrest⟩ := h.of_bind
  obtain ⟨root, hroot, hpure⟩ := hrest.of_bind
  rw [← hpure.pure_inv]
  exact ⟨hts, hroot⟩

theorem keygen_tree_res
    (h : Resolves cache (Concrete.honestKeygen P secret topSecret fun b _ => pure (base b) :
      OracleComp HashSpec _) r) (m : Nat) (hm : m ≤ 16) (j : Nat) (hj : j < 2 ^ (16 + m)) :
    Bridge.Res cache (Concrete.treeNode P secret (16 - m) (Concrete.merkleNodeOfNat j) :
      OracleComp HashSpec Digest) := by
  induction m generalizing j with
  | zero =>
      have hj' : j < topLifetime := by simp only [topLifetime, treeHeight]; simpa using hj
      have hnode : Concrete.merkleNodeOfNat j = Concrete.bottomRootNode ⟨j, hj'⟩ := by
        apply Fin.ext
        simp only [Concrete.merkleNodeOfNat, Concrete.bottomRootNode, lifetime, treeHeight]
        omega
      rw [hnode]
      exact Bridge.Res.of_bind ⟨_, (keygen_steps h).1.of_sequenceFin ⟨j, hj'⟩⟩
  | succ m ih =>
      have hparent := ih (by omega) (j / 2) (Nat.div_lt_of_lt_mul (by
        rw [show 16 + (m + 1) = 16 + m + 1 by omega, pow_succ] at hj
        omega))
      rw [show 16 - m = 16 - (m + 1) + 1 by omega] at hparent
      rw [Bridge.merkleNodeOfNat_child j]
      exact Bridge.treeNode_children hparent _

theorem keygen_top_res
    (h : Resolves cache (Concrete.honestKeygen P secret topSecret fun b _ => pure (base b) :
      OracleComp HashSpec _) r) (m : Nat) (hm : m ≤ 16) (j : Nat) (hj : j < 2 ^ m) :
    Bridge.Res cache (Concrete.topTreeNode P topSecret (16 - m) (Concrete.topNodeOfNat j) :
      OracleComp HashSpec Digest) := by
  induction m generalizing j with
  | zero =>
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      exact ⟨_, (keygen_steps h).2⟩
  | succ m ih =>
      have hparent := ih (by omega) (j / 2) (Nat.div_lt_of_lt_mul (by
        rw [pow_succ] at hj
        omega))
      rw [show 16 - m = 16 - (m + 1) + 1 by omega] at hparent
      rw [Bridge.topNodeOfNat_child j]
      exact Bridge.topTreeNode_children hparent _

/-- The cache replays each top node of key generation. -/
theorem keygen_topTree
    (h : Resolves cache (Concrete.honestKeygen P secret topSecret fun b _ => pure (base b) :
      OracleComp HashSpec _) r) (level : Nat) (hlevel : level ≤ 16) (j : Nat)
    (hj : j < 2 ^ (16 - level)) :
    Bridge.Res cache (Concrete.topTreeNode P topSecret level (Concrete.topNodeOfNat j) :
      OracleComp HashSpec Digest) := by
  have hres := keygen_top_res h (16 - level) (by omega) j hj
  rwa [show 16 - (16 - level) = level by omega] at hres

/-- The cache replays each walk of a bottom chain from its start. -/
theorem keygen_chain
    (h : Resolves cache (Concrete.honestKeygen P secret topSecret fun b _ => pure (base b) :
      OracleComp HashSpec _) r) (index : LeafIndex) (chain : ChainIndex) (digit : Digit) :
    Bridge.Res cache (Concrete.chainWalk P index chain 0 digit.val (secret index chain) :
      OracleComp HashSpec Digest) := by
  have hleaf := keygen_tree_res h 16 le_rfl index.val
    (lt_of_lt_of_eq index.isLt (by norm_num [lifetime, treeHeight]))
  have hnode : Concrete.merkleNodeOfNat index.val = index := by
    apply Fin.ext
    simp [Concrete.merkleNodeOfNat, Nat.mod_eq_of_lt index.isLt]
  rw [hnode, show 16 - 16 = 0 from rfl] at hleaf
  obtain ⟨v, hv⟩ := hleaf
  rw [Concrete.treeNode_zero_eq] at hv
  obtain ⟨endpoints, hendpoints, -⟩ := hv.of_bind
  have hfull := hendpoints.of_sequenceFin chain
  have hsplit := Bridge.chainWalk_split P index chain 0 digit.val (chainLength - 1 - digit.val)
    (secret index chain)
  have hd : digit.val + (chainLength - 1 - digit.val) = chainLength - 1 := by
    have := digit.isLt
    simp only [chainLength, winternitzBits] at this ⊢
    omega
  rw [hd] at hsplit
  rw [hsplit] at hfull
  obtain ⟨w, hw, -⟩ := hfull.of_bind
  exact ⟨w, hw⟩

/-- The cache replays each walk of a top chain from its start. -/
theorem keygen_topChain
    (h : Resolves cache (Concrete.honestKeygen P secret topSecret fun b _ => pure (base b) :
      OracleComp HashSpec _) r) (key : TopIndex) (chain : ChainIndex) (digit : Digit) :
    Bridge.Res cache (Concrete.topChainWalk P key chain 0 digit.val (topSecret key chain) :
      OracleComp HashSpec Digest) := by
  have hleaf := keygen_topTree h 0 (by omega) key.val
    (lt_of_lt_of_eq key.isLt (by norm_num [topLifetime, treeHeight]))
  have hnode : Concrete.topNodeOfNat key.val = key := by
    apply Fin.ext
    simp [Concrete.topNodeOfNat, Nat.mod_eq_of_lt key.isLt]
  rw [hnode] at hleaf
  obtain ⟨v, hv⟩ := hleaf
  rw [Concrete.topTreeNode_zero_eq] at hv
  obtain ⟨endpoints, hendpoints, -⟩ := hv.of_bind
  have hfull := hendpoints.of_sequenceFin chain
  have hsplit := Bridge.topChainWalk_split P key chain 0 digit.val (chainLength - 1 - digit.val)
    (topSecret key chain)
  have hd : digit.val + (chainLength - 1 - digit.val) = chainLength - 1 := by
    have := digit.isLt
    simp only [chainLength, winternitzBits] at this ⊢
    omega
  rw [hd] at hsplit
  rw [hsplit] at hfull
  obtain ⟨w, hw, -⟩ := hfull.of_bind
  exact ⟨w, hw⟩

end KeygenReplay

/-- A computation that a smaller cache replays evaluates there to its value in the larger cache. -/
theorem eval_replay_of_res {α : Type} {small c : QueryCache HashSpec}
    {comp : OracleComp HashSpec α} {w : α} (hres : Bridge.Res small comp) (hle : small ≤ c)
    (hc : Resolves c comp w) : evalWithAnswerFn (Concrete.replayHash small) comp = w := by
  obtain ⟨w', hw'⟩ := hres
  rw [resolves_eval_replay hw']
  exact (hw'.mono hle).unique hc

/-- A node of a replayed build, read in the identity monad, is the replayed node. -/
theorem node_run_of_build (c : QueryCache HashSpec) {α : Type}
    (hash : EthLib.Cryptography.Merkle.Position → α → α → OracleComp HashSpec α)
    (leaves : Nat → OracleComp HashSpec α) (p : EthLib.Cryptography.Merkle.Position) :
    (EthLib.Cryptography.Merkle.node
      (fun p left right => (simulateQ (Concrete.replayHash c) (hash p left right) : Id α))
      (fun j => (simulateQ (Concrete.replayHash c) (leaves j) : Id α)) p).run =
      evalWithAnswerFn (Concrete.replayHash c) (EthLib.Cryptography.Merkle.node hash leaves p) := by
  rw [← EthLib.Cryptography.Merkle.value_build_run, ← EthLib.Cryptography.Merkle.build_map hash
    (fun x => (simulateQ (Concrete.replayHash c) x : Id _)) (fun _ => simulateQ_pure _ _)
    (fun _ _ => simulateQ_bind _ _ _), ← EthLib.Cryptography.Merkle.value_build]
  change _ = (simulateQ (Concrete.replayHash c) _ : Id _).run
  rw [simulateQ_map]
  rfl

/-- The top path of a replayed top build is the replayed path of the model. -/
theorem path_top_model (key : IdealKey) {small c : QueryCache HashSpec} (hle : small ≤ c)
    (top : EthLib.Cryptography.Merkle.Built Xmss.Digest)
    (htop : Resolves c (Xmss.build Xmss.Unforgeability.H key.publicParam
      (key.prf Xmss.Unforgeability.H) .top Xmss.Constants.LAYER_HEIGHT 0) top)
    (hres : ∀ level j, level ≤ 16 → j < 2 ^ (16 - level) →
      Bridge.Res small (Concrete.topTreeNode (idealParameter key) (idealTopSecret key) level
        (Concrete.topNodeOfNat j) : OracleComp HashSpec Digest))
    (b : TopIndex) (l : Fin treeHeight) :
    toDigest (top.path Xmss.Constants.LAYER_HEIGHT b.val)[l.val] =
      evalWithAnswerFn (Concrete.replayHash small)
        (Concrete.topTreeNode (idealParameter key) (idealTopSecret key) l.val
          (Concrete.topPathNode b l) : OracleComp HashSpec Digest) := by
  have hl : l.val < 16 := l.isLt
  have hb : b.val / 2 ^ l.val < 2 ^ (16 - l.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show 16 - l.val + l.val = 16 by omega]
    exact lt_of_lt_of_eq b.isLt (by norm_num [topLifetime, treeHeight])
  have hj : Nat.xor (b.val / 2 ^ l.val) 1 < 2 ^ (16 - l.val) :=
    Nat.xor_lt_two_pow hb (Nat.one_lt_two_pow (by omega))
  have hzero : b.val / 2 ^ Xmss.Constants.LAYER_HEIGHT = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_eq b.isLt (by norm_num [topLifetime, treeHeight,
      Xmss.Constants.LAYER_HEIGHT]))
  have hφ := resolves_eval_replay htop
  rw [Xmss.build, ← hzero] at hφ
  change (simulateQ (Concrete.replayHash c) _ : Id _) = top at hφ
  rw [EthLib.Cryptography.Merkle.build_map _ (fun x => (simulateQ (Concrete.replayHash c) x : Id _))
    (fun _ => simulateQ_pure _ _) (fun _ _ => simulateQ_bind _ _ _)] at hφ
  rw [← hφ]
  erw [EthLib.Cryptography.Merkle.getElem_path_build_run _ _ _ _ _ hl]
  rw [node_run_of_build, ← Xmss.node]
  rw [show Xmss.node Xmss.Unforgeability.H key.publicParam (key.prf
      Xmss.Unforgeability.H) .top l.val
      ((b.val / 2 ^ l.val) ^^^ 1) = _ from
        node_top key l.val (by simp only [Xmss.Constants.LAYER_HEIGHT]; omega) _ hj]
  rw [evalWithAnswerFn_map, toDigest_ofDigest]
  obtain ⟨w, hw⟩ := hres l.val _ (by omega) hj
  exact (resolves_eval_replay (hw.mono hle)).trans (resolves_eval_replay hw).symm
/-! ## The view -/

/-- The view of a replay of the model key generation of an ideal key. -/
noncomputable def viewOfRun (key : IdealKey)
    (r : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec) : View :=
  { publicKey := ⟨r.1.1, idealParameter key⟩
    secretKey := SecretKey.withoutPrecomputation (idealParameter key) (idealSecret key)
      (idealTopSecret key) r.1.2
    cache := r.2
    table := globalKeygenChainValueTable r.2 (SecretKey.withoutPrecomputation (idealParameter key)
      (idealSecret key) (idealTopSecret key) r.1.2) }

-- The view replays the model key generation in the warm cache and keeps the cache of the replay.
-- Its chain starts and its parameter are those of the ideal key.
-- The top base of key `b` is the answer of the warm cache at the top base input of the source.
/-- The view of a start: the model key generation replayed in the warm cache. -/
noncomputable def viewOf (x : Input) : View :=
  viewOfRun x.1.2.key (replayRun x.2 (replayKeygen x.1.2.key x.2))

/-- The canonical start law: the run of `WarmKeys` with its view. -/
noncomputable def startLaw : StartLaw :=
  (fun x => (x, viewOf x)) <$> (simulateQ HashSpec.romImpl WarmKeys).run ∅

/-- The left marginal of the start law is the run of `WarmKeys`. -/
theorem startLaw_left :
    (Prod.fst <$> startLaw) =ᵈ ((simulateQ HashSpec.romImpl WarmKeys).run ∅) := by
  unfold startLaw
  rw [Functor.map_map]
  exact .of_eq (id_map _)

/-! ## The source relation at each start -/

/-- A top entry of the table of the view is a replayed top walk. -/
theorem viewOfRun_table_inr (key : IdealKey)
    (r : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec)
    (b : TopIndex) (i : ChainIndex) (d : Digit) :
    (viewOfRun key r).table (i, .inr b, d) = evalWithAnswerFn (Concrete.replayHash r.2)
      (Concrete.topChainWalk (idealParameter key) b i 0 d.val
        (idealTopSecret key b i) : OracleComp HashSpec Digest) := by
  rw [Concrete.CacheReplay.eval_replayHash_topChainWalk]
  rfl

/-- A bottom entry of the table of the view is a replayed bottom walk. -/
theorem viewOfRun_table_inl (key : IdealKey)
    (r : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec)
    (e : LeafIndex) (i : ChainIndex) (d : Digit) :
    (viewOfRun key r).table (i, .inl e, d) = evalWithAnswerFn (Concrete.replayHash r.2)
      (Concrete.chainWalk (idealParameter key) e i 0 d.val
        (idealSecret key e i) : OracleComp HashSpec Digest) := by
  rw [Concrete.CacheReplay.eval_replayHash_chainWalk]
  rfl

/-- Each result of `WarmKeys` has the source relation with its view. -/
theorem sourceAt_viewOf (x : Input)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) :
    SourceAt (viewOf x) x.1.1 x.1.2 x.1.2 x.2 [] := by
  obtain ⟨-, hparam, hgen, hprefix, hbound, htree⟩ := warmKeys_replays x hx
  obtain ⟨-, hparamKey, -, hcache⟩ := keyGenFromIdeal_resolves _ _ _ hgen
  have hkept : KeptResolve x.2 x.1.2.key x.1.2.secretKey := fun t ht => by
    rw [hcache] at ht
    cases ht
  have hb : ∀ b : TopIndex, ∃ tree a t,
      Resolves x.2 (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
        (x.1.2.key.prf Xmss.Unforgeability.H) x.1.2.secretKey b.val) tree ∧
      Resolves x.2 (treeReply x.1.2.key b tree) a ∧
      Resolves x.2 (answerA Xmss.Unforgeability.H x.1.2.toStateA (.tree b)) (a, t) := by
    intro b
    obtain ⟨⟨a, t⟩, h⟩ := htree b
    obtain ⟨tree, hbuild, hreply⟩ := tree_resolves_build hkept b a t h
    exact ⟨tree, a, t, hbuild, hreply, h⟩
  choose tree a t hbuild hreply hans using hb
  have hm := fun b => cacheTree_model x.1.2.key x.1.2.secretKey hparamKey x.2 b (tree b) (hbuild b)
  choose root res hroot hval hres _hbaseQ hnone hsome using hm
  obtain ⟨rootM, htopbuild, htoproot, hpk, hends⟩ :=
    keyGenFromIdeal_model x.1.2.key x.2 x.1.1 x.1.2.toStateA hgen
  have hM : Resolves x.2 (replayKeygen x.1.2.key x.2) (rootM, res) := by
    unfold replayKeygen Concrete.honestKeygen
    exact (Resolves.sequenceFin fun b => (hroot b).bind ((Resolves.pure _).bind (hres b))).bind
      (htoproot.bind (.pure _))
  obtain ⟨hR1, hRle, hRres⟩ := replayRun_resolves hM
  unfold viewOf
  generalize replayRun x.2 (replayKeygen x.1.2.key x.2) = r at hR1 hRle hRres
  obtain ⟨⟨rootR, resR⟩, cacheR⟩ := r
  obtain ⟨h1, h2⟩ := Prod.mk.inj hR1
  have h1' := h1.symm
  have h2' := h2.symm
  subst h1' h2'
  refine ⟨⟨?_, fun b i => ?_⟩, hRle, rfl, hparam, rfl, hgen, fun key i => ?_, hprefix, hbound,
    fun b => ⟨a b, t b, hans b, ?_⟩⟩
  · exact hpk
  · rw [viewOfRun_table_inr]
    exact (eval_replay_of_res (keygen_topChain hRres b i chainEndpointDigit) hRle (hends b i)).symm
  · cases key with
    | inl e =>
      show toDigest ((Xmss.chainStarts (m := Id) _ _ _ _).run[i.val]) = idealSecret x.1.2.key e i
      rw [chainStarts_ideal]
      rfl
    | inr b =>
      show toDigest ((Xmss.chainStarts (m := Id) _ _ _ _).run[i.val]) = idealTopSecret x.1.2.key b i
      rw [chainStarts_ideal]
      rfl
  · unfold TreeReplyMatches
    change match res b with
      | none => a b = none
      | some _ => _
    cases hrb : res b with
    | none =>
      obtain ⟨err, herr⟩ := hnone b hrb
      have hr := hreply b
      unfold treeReply at hr
      rw [herr] at hr
      exact hr.pure_inv.symm
    | some p =>
      obtain ⟨rho, enc⟩ := p
      obtain ⟨top, htopeq, hrho, hpath, hchains⟩ := hsome b rho enc hrb
      have hr := hreply b
      unfold treeReply at hr
      rw [htopeq] at hr
      obtain ⟨ends, hendsR, hr⟩ := hr.of_bind
      refine ⟨_, hr.pure_inv.symm, ?_, ?_, ?_, fun k i => ?_⟩
      · exact congrArg (x.1.2.key.seed .top) (ofNat_val_topIndex b)
      · rw [hval b, toDigest_ofDigest]
        unfold Concrete.bottomRoot
        rw [← Concrete.CacheReplay.eval_replayHash_treeNode]
        exact (eval_replay_of_res (Bridge.Res.of_bind ⟨_, (keygen_steps hRres).1.of_sequenceFin b⟩)
          hRle (hroot b)).symm
      · unfold Concrete.topPart
        change _ = match res b with
          | some (randomness, encoding) => _
          | none => _
        rw [hrb]
        simp only [toLayerSig]
        congr 1
        · rw [hrho, toRandomness_ofRandomizer]
        · funext chain
          show _ = evalWithAnswerFn (Concrete.replayHash cacheR)
            (Concrete.topChainWalk (idealParameter x.1.2.key) b chain 0 (enc chain).val
              (idealTopSecret x.1.2.key b chain) : OracleComp HashSpec Digest)
          exact (eval_replay_of_res (keygen_topChain hRres b chain (enc chain)) hRle
            (hchains (chainIndexEquiv.symm chain))).symm
        · funext l
          show _ = evalWithAnswerFn (Concrete.replayHash cacheR)
            (Concrete.topTreeNode (idealParameter x.1.2.key) (idealTopSecret x.1.2.key) l.val
              (Concrete.topPathNode b l) : OracleComp HashSpec Digest)
          rw [hpath]
          exact path_top_model x.1.2.key hRle _ htopbuild
            (fun level j hlevel hj => keygen_topTree hRres level hlevel j hj) b l
      · rw [HashSig.ofFnInOrder_eq_map_sequenceFin] at hendsR
        obtain ⟨g, hg, rfl⟩ := resolves_of_map hendsR
        have hgk := Resolves.of_sequenceFin hg k
        rw [show bottomKey b k = _ from bottomKey_eq b k] at hgk
        have hwalk := chainEnds_bottom_model x.1.2.key x.2 _ _ hgk i
        rw [viewOfRun_table_inl]
        simp only [Vector.getElem_ofFn]
        exact (eval_replay_of_res (keygen_chain hRres _ i chainEndpointDigit) hRle hwalk).symm

/-- Each start of the start law has the source relation, with the empty log. -/
theorem startLaw_source :
    ∀ z ∈ support startLaw, SourceAt z.2 z.1.1.1 z.1.1.2 z.1.1.2 z.1.2 [] := by
  intro z hz
  unfold startLaw at hz
  rw [support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact sourceAt_viewOf x hx

/-! ## The right marginal -/

/-- The right marginal of the start law is the law of the view of a run of `WarmKeys`. -/
theorem startLaw_right_eq :
    (Prod.snd <$> startLaw) = (viewOf <$> (simulateQ HashSpec.romImpl WarmKeys).run ∅) := by
  unfold startLaw
  rw [Functor.map_map]

/-- The view of a run of `WarmKeys` has the law of the model key generation. -/
def ViewLaw : Prop :=
  (viewOf <$> (simulateQ HashSpec.romImpl WarmKeys).run ∅) =ᵈ actualGlobalChainKeygen

/-- `ViewLaw` gives the right marginal of the start law. -/
theorem startLaw_right (h : ViewLaw) :
    (Prod.snd <$> startLaw) =ᵈ trajectoryProgrammedGlobalChainKeygen := by
  rw [startLaw_right_eq]
  exact h.trans evalDist_actualGlobalChainKeygen_eq_trajectoryProgrammed

/-- The start law gives `Starts`, with `ViewLaw`. -/
theorem starts_startLaw (h : ViewLaw) : Starts startLaw :=
  starts_of_source startLaw startLaw_left (startLaw_right h) startLaw_source

end LeanXmssStaged.CappedChain

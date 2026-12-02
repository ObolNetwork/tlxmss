module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointStart
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SourceReplay
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLane
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSearch
public import EthLib.Cryptography.Proofs.HashSig.Commute
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Bridge.Keygen
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Bridge.Real

/-!
# Proofs: the model computations of a replayed start

A replay keeps the cache that it reads.
The source key generation of an ideal key replays as the model key generation.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.Prepared.bottomRootNode_eq Bridge.leaf_bottom Bridge.leaf_top
    Bridge.ofNat_merkleNodeOfNat Bridge.ofNat_topNodeOfNat ChainIndex Concrete.bottomRootNode
    Concrete.chainWalk Concrete.honestKeygen Concrete.layerLeaves Concrete.leafAt
    Concrete.merkleNodeOfNat Concrete.nodeAt Concrete.replayHash Concrete.rootNode
    Concrete.topChainWalk Concrete.topLeafAt Concrete.topNodeOfNat Concrete.topSignFrom
    Concrete.topTreeNode Concrete.treeNode Digest Encoding HashInput HashOutput HashSpec LeafIndex
    PublicParameter Randomness TargetSum.decodeDigest TopIndex chainLength lifetime
    signingAttemptLimit topLifetime treeHeight)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## A replay that keeps its cache -/

/-- Each hash call reads the given cache, and the replay keeps each read entry. -/
def replayImpl (c : QueryCache HashSpec) : QueryImpl HashSpec (StateM (QueryCache HashSpec)) :=
  fun x => modifyGet fun s => ((c x).getD 0, s.cacheQuery x ((c x).getD 0))

/-- The replay of a hash computation in a cache, from the empty cache of reads. -/
def replayRun {α : Type} (c : QueryCache HashSpec) (comp : OracleComp HashSpec α) :
    α × QueryCache HashSpec :=
  (simulateQ (replayImpl c) comp).run ∅

/-- An entry of a smaller cache stays when the larger cache writes its own answer. -/
theorem le_cacheQuery_of_le {s c : QueryCache HashSpec} (hle : s ≤ c) {x : HashInput}
    {a : HashOutput} (ha : c x = some a) : s ≤ s.cacheQuery x a := by
  intro t u ht
  by_cases htx : t = x
  · subst htx
    rw [QueryCache.cacheQuery_self]
    rw [hle ht] at ha
    exact ha.symm
  · rw [QueryCache.cacheQuery_of_ne _ _ htx]
    exact ht

/-- The cache of reads keeps its entries, stays in the read cache and replays the computation. -/
theorem replay_run_resolves {α : Type} {c : QueryCache HashSpec} {comp : OracleComp HashSpec α}
    {r : α} (h : Resolves c comp r) (s : QueryCache HashSpec) (hs : s ≤ c) :
    ((simulateQ (replayImpl c) comp).run s).1 = r ∧ s ≤ ((simulateQ (replayImpl c) comp).run s).2 ∧
      ((simulateQ (replayImpl c) comp).run s).2 ≤ c ∧
      Resolves ((simulateQ (replayImpl c) comp).run s).2 comp r := by
  induction h generalizing s with
  | pure value => exact ⟨rfl, le_rfl, hs, .pure value⟩
  | query input answer hanswer next value _ ih =>
      have hrun : (simulateQ (replayImpl c) (liftM (HashSpec.query input) >>= next)).run s =
          (simulateQ (replayImpl c) (next answer)).run (s.cacheQuery input answer) := by
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
          id_map, StateT.run_bind, replayImpl, hanswer, Option.getD_some]
        rfl
      have hs' : s.cacheQuery input answer ≤ c := by
        intro t u ht
        by_cases htx : t = input
        · subst htx
          rw [QueryCache.cacheQuery_self] at ht
          rw [← ht]
          exact hanswer
        · rw [QueryCache.cacheQuery_of_ne _ _ htx] at ht
          exact hs ht
      obtain ⟨hval, hle, hlec, hres⟩ := ih _ hs'
      rw [hrun]
      refine ⟨hval, (le_cacheQuery_of_le hs hanswer).trans hle, hlec, ?_⟩
      exact .query input answer (hle (QueryCache.cacheQuery_self _ _ _)) next value hres

/-- The replay of a resolved computation gives its value, a smaller cache, and a cache that
resolves it. -/
theorem replayRun_resolves {α : Type} {c : QueryCache HashSpec} {comp : OracleComp HashSpec α}
    {r : α} (h : Resolves c comp r) :
    (replayRun c comp).1 = r ∧ (replayRun c comp).2 ≤ c ∧ Resolves (replayRun c comp).2 comp r := by
  obtain ⟨hval, -, hle, hres⟩ := replay_run_resolves h ∅ (fun _ _ h => by simp at h)
  exact ⟨hval, hle, hres⟩

/-! ## The keys of the model from an ideal key -/

/-- The chain starts of an ideal key, as a vector. -/
def idealStartVector (key : IdealKey) (layer : Xmss.Layer) (e : UInt32) :
    Vector Xmss.Digest Xmss.Constants.V :=
  ((Vector.ofFn fun j => key.start layer e j).flatMap
    fun p => #v[Xmss.halfOf 0 p, Xmss.halfOf 1 p]).cast (by decide)

/-- The model parameter of an ideal key. -/
def idealParameter (key : IdealKey) : PublicParameter := toDigest key.publicParam

/-- The model chain starts of an ideal key, for one layer. -/
def idealStarts (key : IdealKey) (layer : Xmss.Layer) (e : UInt32) (i : ChainIndex) : Digest :=
  toDigest (idealStartVector key layer e)[i.val]

/-- The bottom chain starts of an ideal key. -/
def idealSecret (key : IdealKey) : LeafIndex → ChainIndex → Digest :=
  fun e => idealStarts key .bottom (ofLeafIndex e)

/-- The top chain starts of an ideal key. -/
def idealTopSecret (key : IdealKey) : TopIndex → ChainIndex → Digest :=
  fun b => idealStarts key .top (ofTopIndex b)

/-- The bottom root of tree `b`, replayed in a cache. -/
noncomputable def replayRoot (key : IdealKey) (c : QueryCache HashSpec) (b : TopIndex) : Digest :=
  evalWithAnswerFn (Concrete.replayHash c)
    (Concrete.treeNode (idealParameter key) (idealSecret key) treeHeight
      (Concrete.bottomRootNode b) : OracleComp HashSpec Digest)

/-- The top base of key `b`: the source's `R_0` at the replayed root, read in a cache. -/
noncomputable def replayTopBase (key : IdealKey) (c : QueryCache HashSpec) (b : TopIndex) :
    Randomness :=
  toRandomness (evalWithAnswerFn (Concrete.replayHash c)
    (Xmss.randomizerBase key.publicParam (key.prf queryH) .top (ofTopIndex b)
      (ofDigest (replayRoot key c b)).toArray : OracleComp HashSpec Xmss.Randomizer))

/-- The model key generation of an ideal key, with the top bases read in a cache. -/
noncomputable def replayKeygen (key : IdealKey) (c : QueryCache HashSpec) :
    OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
  Concrete.honestKeygen (idealParameter key) (idealSecret key) (idealTopSecret key)
    fun b _ => pure (replayTopBase key c b)

/-- The top base of key `b` at a root, as the source computes it: a hash call at the top base
input. -/
noncomputable def baseQuery (key : IdealKey) (b : TopIndex) (root : Digest) :
    OracleComp HashSpec Randomness :=
  (fun output => toRandomness (Xmss.halfOf 0 (HashSig.ofOutputLanes output))) <$>
    HashSig.oracleHash (baseInput key.publicParam .top (ofTopIndex b) (key.seed .top (ofTopIndex b))
      (ofDigest root).toArray)

/-! ## The source computations are the model computations -/

/-- A model chain as leanXMSS numbers it. -/
def chainIndexEquiv : Fin Xmss.Constants.V ≃ ChainIndex where
  toFun := chainOf
  invFun i := ⟨i.val, i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl


/-- Computations with no effect in order give their function. -/
theorem sequenceFin_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ (n : Nat) (f : Fin n → α), HashSig.sequenceFin (m := m) (fun i => pure (f i)) = pure f
  | 0, f => by
    simp only [HashSig.sequenceFin]
    congr 1
    funext i
    exact i.elim0
  | n + 1, f => by
    simp only [HashSig.sequenceFin, pure_bind]
    rw [sequenceFin_pure n (fun i => f i.succ), pure_bind]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

/-- The chain starts of an ideal key make no hash call, in every monad. -/
theorem chainStarts_ideal {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Array UInt64 → m Hash.Keccak.Lanes4) (key : IdealKey) (P : Xmss.PublicParam)
    (layer : Xmss.Layer) (e : UInt32) :
    Xmss.chainStarts P (key.prf H) layer e = pure (idealStartVector key layer e) := by
  unfold Xmss.chainStarts
  rw [HashSig.ofFnInOrder_eq_map_sequenceFin]
  simp only [IdealKey.prf]
  rw [sequenceFin_pure, map_pure, pure_bind]
  rfl

/-- The model chain starts of an ideal key, as the vector of leanXMSS. -/
theorem ofChains_idealStarts (key : IdealKey) (layer : Xmss.Layer) (e : UInt32) :
    ofChains (idealStarts key layer e) = idealStartVector key layer e := by
  apply Vector.ext
  intro i hi
  simp only [ofChains, Vector.getElem_ofFn, idealStarts, chainOf, ofDigest_toDigest]

theorem ofParam_idealParameter (key : IdealKey) : ofParam (idealParameter key) = key.publicParam :=
  ofDigest_toDigest _

/-- A bottom leaf of the source is the model's leaf. -/
theorem otsPublicLeaf_bottom (key : IdealKey) (index : LeafIndex) :
    (Xmss.otsPublicLeaf queryH key.publicParam (key.prf queryH) .bottom (ofLeafIndex index) :
      OracleComp HashSpec Xmss.Digest)
      = ofDigest <$> Concrete.leafAt (idealParameter key) (idealSecret key) index := by
  rw [← Bridge.leaf_bottom, ofParam_idealParameter]
  unfold Xmss.otsPublicLeaf
  rw [chainStarts_ideal, pure_bind, idealSecret, ofChains_idealStarts]

/-- A top leaf of the source is the model's leaf. -/
theorem otsPublicLeaf_top (key : IdealKey) (b : TopIndex) :
    (Xmss.otsPublicLeaf queryH key.publicParam (key.prf queryH) .top (ofTopIndex b) :
      OracleComp HashSpec Xmss.Digest)
      = ofDigest <$> Concrete.topLeafAt (idealParameter key) (idealTopSecret key) b := by
  rw [← Bridge.leaf_top, ofParam_idealParameter]
  unfold Xmss.otsPublicLeaf
  rw [chainStarts_ideal, pure_bind, idealTopSecret, ofChains_idealStarts]

/-- A node of a layer is the model's node, when its leaves are.

The hypothesis covers the first `2^bits` leaves, and the layer has at least that many leaves. -/
theorem node_eq_of_leaves (P : PublicParameter) (prf : Xmss.SeedPrf (OracleComp HashSpec))
    (layer : Xmss.Layer) (bits : Nat) (hheight : Xmss.Constants.LAYER_HEIGHT ≤ bits)
    (hbits : 2 ^ bits ≤ Concrete.layerLeaves layer) (leaves : Nat → OracleComp HashSpec Digest)
    (hleaves : ∀ j < 2 ^ bits,
      (Xmss.node queryH (ofParam P) prf layer 0 j : OracleComp HashSpec Xmss.Digest) =
        ofDigest <$> leaves j) :
    ∀ (level : Nat), level ≤ Xmss.Constants.LAYER_HEIGHT → ∀ (j : Nat), j < 2 ^ (bits - level) →
      (Xmss.node queryH (ofParam P) prf layer level j : OracleComp HashSpec Xmss.Digest) =
        ofDigest <$> EthLib.Cryptography.Merkle.node (Concrete.nodeAt P layer) leaves ⟨level, j⟩
  | 0, _, j, hj => by
    simpa [EthLib.Cryptography.Merkle.node_zero] using hleaves j (by simpa using hj)
  | l + 1, hlevel, j, hj => by
    have hl : l + 1 ≤ 16 := hlevel
    have hj2 : 2 * j + 1 < 2 ^ (bits - l) := by
      rw [show bits - l = bits - (l + 1) + 1 by omega, pow_succ]
      omega
    have hjN : j < Concrete.layerLeaves layer :=
      (hj.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))).trans_le hbits
    rw [Xmss.node_succ, EthLib.Cryptography.Merkle.node_succ,
      node_eq_of_leaves P prf layer bits hheight hbits leaves hleaves l (by omega)
          (2 * j) (by omega),
      node_eq_of_leaves P prf layer bits hheight hbits leaves hleaves l (by omega) (2 * j + 1) hj2]
    rw [map_bind, bind_map_left]
    refine bind_congr fun left => ?_
    rw [map_bind, bind_map_left]
    refine bind_congr fun right => ?_
    simp only [Concrete.nodeAt, show l < treeHeight by simp only [treeHeight]; omega, ↓reduceIte,
      Nat.mod_eq_of_lt hjN, Xmss.Unforgeability.map_ofDigest_toDigest]

/-- A bottom node of the source is the model's node. -/
theorem node_bottom (key : IdealKey) (level : Nat) (hlevel : level ≤ Xmss.Constants.LAYER_HEIGHT)
    (j : Nat) (hj : j < 2 ^ (32 - level)) :
    (Xmss.node queryH key.publicParam (key.prf queryH) .bottom level j :
      OracleComp HashSpec Xmss.Digest)
      = ofDigest <$> Concrete.treeNode (idealParameter key) (idealSecret key) level
          (Concrete.merkleNodeOfNat j) := by
  have hjN : j < lifetime := hj.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  rw [Concrete.treeNode, show (Concrete.merkleNodeOfNat j).val = j from Nat.mod_eq_of_lt hjN,
    ← ofParam_idealParameter key]
  refine node_eq_of_leaves _ _ .bottom 32 (by decide) le_rfl _ (fun j hj => ?_) level hlevel j hj
  rw [Xmss.node_zero, Bridge.ofNat_merkleNodeOfNat hj, ofParam_idealParameter]
  exact otsPublicLeaf_bottom key _

/-- A top node of the source is the model's node. -/
theorem node_top (key : IdealKey) (level : Nat) (hlevel : level ≤ Xmss.Constants.LAYER_HEIGHT)
    (j : Nat) (hj : j < 2 ^ (16 - level)) :
    (Xmss.node queryH key.publicParam (key.prf queryH) .top level j :
      OracleComp HashSpec Xmss.Digest)
      = ofDigest <$> Concrete.topTreeNode (idealParameter key) (idealTopSecret key) level
          (Concrete.topNodeOfNat j) := by
  have hjN : j < topLifetime := hj.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  rw [Concrete.topTreeNode, show (Concrete.topNodeOfNat j).val = j from Nat.mod_eq_of_lt hjN,
    ← ofParam_idealParameter key]
  refine node_eq_of_leaves _ _ .top 16 (by decide) le_rfl _ (fun j hj => ?_) level hlevel j hj
  rw [Xmss.node_zero, Bridge.ofNat_topNodeOfNat hj, ofParam_idealParameter]
  exact otsPublicLeaf_top key _

/-- The top search of a root is the model's top grinding. -/
theorem findCodeword_top (P : PublicParameter) (key : TopIndex) (root : Digest)
    (base : Randomness) :
    ∀ fuel trial,
      (Xmss.Internal.findCodeword queryH (ofParam P) .top (ofTopIndex key) (ofDigest root).toArray
          (ofRandomizer base) trial fuel : OracleComp HashSpec _)
        = (Option.map fun p => (ofRandomizer p.1, ofEncoding p.2)) <$>
            Concrete.topSignFrom P key root base fuel trial
  | 0, _ => by
    simp [Xmss.Internal.findCodeword_eq, Wots.findFirst, Concrete.topSignFrom]
  | fuel + 1, trial => by
    rw [Concrete.topSignFrom, Xmss.Internal.findCodeword_eq]
    unfold Wots.findFirst
    simp only [Xmss.Unforgeability.trialRandomizer_ofRandomizer,
      Xmss.Unforgeability.messageDigest_top, bind_map_left, map_bind]
    refine bind_congr fun digest => ?_
    rw [Xmss.Unforgeability.codeword?_ofDigest]
    cases TargetSum.decodeDigest digest with
    | none =>
      have next := findCodeword_top P key root base fuel (trial + 1)
      rw [Xmss.Internal.findCodeword_eq] at next
      simpa using next
    | some encoding => simp

/-- A replay of a map is a replay of the computation. -/
theorem resolves_of_map {α β : Type} {c : QueryCache HashSpec} {comp : OracleComp HashSpec α}
    {f : α → β} {v : β} (h : Resolves c (f <$> comp) v) : ∃ r, Resolves c comp r ∧ v = f r := by
  rw [map_eq_bind_pure_comp] at h
  obtain ⟨r, hr, hp⟩ := h.of_bind
  exact ⟨r, hr, hp.pure_inv.symm⟩

/-- A replayed computation evaluates to its value with the answers of the cache. -/
theorem resolves_eval_replay {α : Type} {c : QueryCache HashSpec} {comp : OracleComp HashSpec α}
    {v : α} (h : Resolves c comp v) : evalWithAnswerFn (Concrete.replayHash c) comp = v :=
  h.eval _ fun x a hx => by simp [Concrete.replayHash, hx]

/-- The `UInt32` of a top index is the `UInt32` of its natural number. -/
theorem ofNat_val_topIndex (b : TopIndex) : UInt32.ofNat b.val = ofTopIndex b := by
  rw [Bridge.ofNat_topNodeOfNat (lt_of_lt_of_eq b.isLt (by norm_num [topLifetime, treeHeight]))]
  congr 1
  apply Fin.ext
  simp [Concrete.topNodeOfNat, Nat.mod_eq_of_lt b.isLt]

/-- A replayed build of bottom tree `b` has the model's root on top. -/
theorem build_bottom_model (key : IdealKey) (c : QueryCache HashSpec) (b : TopIndex)
    (t : EthLib.Cryptography.Merkle.Built Xmss.Digest)
    (h : Resolves c (Xmss.build Xmss.Unforgeability.H key.publicParam
      (key.prf Xmss.Unforgeability.H) .bottom Xmss.Constants.LAYER_HEIGHT b.val) t) :
    ∃ root, Resolves c (Concrete.treeNode (idealParameter key) (idealSecret key) treeHeight
        (Concrete.bottomRootNode b) : OracleComp HashSpec Digest) root ∧ t.value =
            ofDigest root := by
  have hv := h.map EthLib.Cryptography.Merkle.Built.value
  rw [Xmss.build, EthLib.Cryptography.Merkle.value_build, ← Xmss.node] at hv
  have hv' := hv
  rw [show Xmss.node Xmss.Unforgeability.H key.publicParam (key.prf Xmss.Unforgeability.H) .bottom
      Xmss.Constants.LAYER_HEIGHT b.val = _ from node_bottom key 16 le_rfl b.val
        (lt_of_lt_of_eq b.isLt (by norm_num [topLifetime, treeHeight]))] at hv'
  obtain ⟨root, hroot, heq⟩ := resolves_of_map hv'
  rw [Bridge.Prepared.bottomRootNode_eq]
  exact ⟨root, hroot, heq⟩

/-- A replayed build of the top tree has the model's root on top. -/
theorem build_top_model (key : IdealKey) (c : QueryCache HashSpec)
    (t : EthLib.Cryptography.Merkle.Built Xmss.Digest)
    (h : Resolves c (Xmss.build Xmss.Unforgeability.H key.publicParam
      (key.prf Xmss.Unforgeability.H) .top Xmss.Constants.LAYER_HEIGHT 0) t) :
    ∃ root, Resolves c (Concrete.topTreeNode (idealParameter key) (idealTopSecret key) treeHeight
        Concrete.rootNode : OracleComp HashSpec Digest) root ∧ t.value = ofDigest root := by
  have hv := h.map EthLib.Cryptography.Merkle.Built.value
  rw [Xmss.build, EthLib.Cryptography.Merkle.value_build, ← Xmss.node] at hv
  rw [show Xmss.node Xmss.Unforgeability.H key.publicParam (key.prf Xmss.Unforgeability.H) .top
      Xmss.Constants.LAYER_HEIGHT 0 = _ from node_top key 16 le_rfl 0 (by decide)] at hv
  exact resolves_of_map hv

/-- The bottom root of a replayed build is the replayed root. -/
theorem replayRoot_eq {key : IdealKey} {c : QueryCache HashSpec} {b : TopIndex} {root : Digest}
    (h : Resolves c (Concrete.treeNode (idealParameter key) (idealSecret key) treeHeight
      (Concrete.bottomRootNode b) : OracleComp HashSpec Digest) root) :
    replayRoot key c b = root :=
  resolves_eval_replay h

/-- A replayed build of tree `b` is the model's tree and top grinding.

The grinding starts from the top base that the view reads in the cache. -/
theorem cacheTree_model (key : IdealKey) (sk : Xmss.SecretKey)
    (hparam : sk.publicParam = key.publicParam) (c : QueryCache HashSpec) (b : TopIndex)
    (tree : Xmss.CachedTree)
    (h : Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
      (key.prf Xmss.Unforgeability.H) sk b.val) tree) :
    ∃ root res,
      Resolves c (Concrete.treeNode (idealParameter key) (idealSecret key) treeHeight
        (Concrete.bottomRootNode b) : OracleComp HashSpec Digest) root ∧
      tree.tree.value = ofDigest root ∧
      Resolves c (Concrete.topSignFrom (idealParameter key) b root (replayTopBase key c b)
        signingAttemptLimit 0 : OracleComp HashSpec _) res ∧
      Resolves c (baseQuery key b root) (replayTopBase key c b) ∧
      (res = none → ∃ err, tree.top = .error err) ∧
      ∀ rho enc, res = some (rho, enc) → ∃ top, tree.top = .ok top ∧
        top.randomizer = ofRandomizer rho ∧
        top.path = sk.top.path Xmss.Constants.LAYER_HEIGHT b.val ∧
        ∀ i : Fin Xmss.Constants.V,
          Resolves c (Concrete.topChainWalk (idealParameter key) b (chainOf i) 0
            (enc (chainOf i)).val (idealTopSecret key b (chainOf i)) : OracleComp HashSpec Digest)
            (toDigest top.chainValues[i]) := by
  simp only [Xmss.Internal.cacheTreeWith] at h
  obtain ⟨t, ht, h⟩ := h.of_bind
  obtain ⟨top, htop, h⟩ := h.of_bind
  have htree := h.pure_inv
  subst htree
  rw [hparam] at ht
  obtain ⟨root, hroot, hval⟩ := build_bottom_model key c b t ht
  unfold Xmss.Internal.signRootWith at htop
  obtain ⟨o, ho, htop⟩ := htop.of_bind
  unfold Xmss.Internal.otsSignTrials at ho
  obtain ⟨base0, hbase, ho⟩ := ho.of_bind
  obtain ⟨f, hf, ho⟩ := ho.of_bind
  rw [hparam, hval, ofNat_val_topIndex] at hbase
  have htb : ofRandomizer (replayTopBase key c b) = base0 := by
    unfold replayTopBase
    rw [replayRoot_eq hroot, ofRandomizer_toRandomness]
    exact resolves_eval_replay hbase
  rw [hparam, hval, ofNat_val_topIndex, ← htb, ← ofParam_idealParameter key] at hf
  have hf' : Resolves c ((Option.map fun p => (ofRandomizer p.1, ofEncoding p.2)) <$>
      Concrete.topSignFrom (idealParameter key) b root (replayTopBase key c b)
        signingAttemptLimit 0 : OracleComp HashSpec _) f := by
    rw [← findCodeword_top]
    exact hf
  obtain ⟨res, hres, rfl⟩ := resolves_of_map hf'
  have hbaseQ : Resolves c (baseQuery key b root) (replayTopBase key c b) := by
    rw [randomizerBase_eq] at hbase
    unfold baseQuery
    rw [show replayTopBase key c b = toRandomness base0 by rw [← htb, toRandomness_ofRandomizer]]
    simpa only [Functor.map_map, Function.comp_def] using hbase.map toRandomness
  refine ⟨root, res, hroot, hval, hres, hbaseQ, ?_, ?_⟩
  · rintro rfl
    have hnone := ho.pure_inv
    subst hnone
    exact ⟨_, htop.pure_inv.symm⟩
  · rintro rho enc rfl
    simp only [Option.map_some] at ho
    obtain ⟨starts, hstarts, ho⟩ := ho.of_bind
    rw [chainStarts_ideal] at hstarts
    have hstarts' := hstarts.pure_inv
    subst hstarts'
    obtain ⟨y, hy, ho⟩ := ho.of_bind
    have ho' := ho.pure_inv
    subst ho'
    have htop' := htop.pure_inv
    subst htop'
    refine ⟨_, rfl, rfl, rfl, fun i => ?_⟩
    rw [HashSig.ofFnInOrder_eq_map_sequenceFin] at hy
    obtain ⟨g, hg, rfl⟩ := resolves_of_map hy
    have hgi := Resolves.of_sequenceFin hg i
    rw [hparam, ofNat_val_topIndex, ← ofChains_idealStarts, ← ofParam_idealParameter key] at hgi
    change Resolves c (Xmss.chain queryH (ofParam (idealParameter key)) .top (ofTopIndex b) i 0
      (ofEncoding enc)[i] (by simp) (ofChains (idealTopSecret key b))[i]) (g i) at hgi
    rw [show (ofChains (idealTopSecret key b))[i] = ofDigest (idealTopSecret key b (chainOf i)) from
      Vector.getElem_ofFn _, Xmss.Unforgeability.chain_top] at hgi
    rw [show ((ofEncoding enc)[i] : Nat) = (enc (chainOf i)).val from
      congrArg Fin.val (Vector.getElem_ofFn _)] at hgi
    obtain ⟨w, hw, hgw⟩ := resolves_of_map hgi
    have hvalue : toDigest (Vector.ofFn g)[i] = w := by
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, hgw, toDigest_ofDigest]
    show Resolves c _ (toDigest (Vector.ofFn g)[i])
    rw [hvalue]
    exact hw

/-- The replayed chain ends of a top key are the model's full walks. -/
theorem chainEnds_top_model (key : IdealKey) (c : QueryCache HashSpec) (b : TopIndex)
    (w : Vector Xmss.Digest Xmss.Constants.V)
    (h : Resolves c (chainEnds Xmss.Unforgeability.H key.publicParam
      (key.prf Xmss.Unforgeability.H) .top (ofTopIndex b)) w) (i : ChainIndex) :
    Resolves c (Concrete.topChainWalk (idealParameter key) b i 0 (chainLength - 1)
      (idealTopSecret key b i) : OracleComp HashSpec Digest) (toDigest w[i.val]) := by
  unfold chainEnds at h
  rw [chainStarts_ideal, pure_bind, HashSig.ofFnInOrder_eq_map_sequenceFin] at h
  obtain ⟨g, hg, rfl⟩ := resolves_of_map h
  have hgi := Resolves.of_sequenceFin hg (chainIndexEquiv.symm i)
  rw [← ofChains_idealStarts, ← ofParam_idealParameter key] at hgi
  change Resolves c (Xmss.chain queryH (ofParam (idealParameter key)) .top (ofTopIndex b)
    (chainIndexEquiv.symm i) 0 (Xmss.Constants.CHAIN_LENGTH - 1) (by decide)
    (ofChains (idealTopSecret key b))[chainIndexEquiv.symm i]) (g (chainIndexEquiv.symm i)) at hgi
  rw [show (ofChains (idealTopSecret key b))[chainIndexEquiv.symm i] =
      ofDigest (idealTopSecret key b (chainOf (chainIndexEquiv.symm i))) from
    Vector.getElem_ofFn _, Xmss.Unforgeability.chain_top] at hgi
  obtain ⟨w', hw', hgw⟩ := resolves_of_map hgi
  have hvalue : toDigest (Vector.ofFn g)[i.val] = w' := by
    simp only [Vector.getElem_ofFn]
    exact (congrArg toDigest hgw).trans (toDigest_ofDigest _)
  rw [hvalue]
  exact hw'

/-- The replayed chain ends of a bottom key are the model's full walks. -/
theorem chainEnds_bottom_model (key : IdealKey) (c : QueryCache HashSpec) (e : LeafIndex)
    (w : Vector Xmss.Digest Xmss.Constants.V)
    (h : Resolves c (chainEnds Xmss.Unforgeability.H key.publicParam
      (key.prf Xmss.Unforgeability.H) .bottom (ofLeafIndex e)) w) (i : ChainIndex) :
    Resolves c (Concrete.chainWalk (idealParameter key) e i 0 (chainLength - 1)
      (idealSecret key e i) : OracleComp HashSpec Digest) (toDigest w[i.val]) := by
  unfold chainEnds at h
  rw [chainStarts_ideal, pure_bind, HashSig.ofFnInOrder_eq_map_sequenceFin] at h
  obtain ⟨g, hg, rfl⟩ := resolves_of_map h
  have hgi := Resolves.of_sequenceFin hg (chainIndexEquiv.symm i)
  rw [← ofChains_idealStarts, ← ofParam_idealParameter key] at hgi
  change Resolves c (Xmss.chain queryH (ofParam (idealParameter key)) .bottom (ofLeafIndex e)
    (chainIndexEquiv.symm i) 0 (Xmss.Constants.CHAIN_LENGTH - 1) (by decide)
    (ofChains (idealSecret key e))[chainIndexEquiv.symm i]) (g (chainIndexEquiv.symm i)) at hgi
  rw [show (ofChains (idealSecret key e))[chainIndexEquiv.symm i] =
      ofDigest (idealSecret key e (chainOf (chainIndexEquiv.symm i))) from
    Vector.getElem_ofFn _, Xmss.Unforgeability.chain_bottom] at hgi
  obtain ⟨w', hw', hgw⟩ := resolves_of_map hgi
  have hvalue : toDigest (Vector.ofFn g)[i.val] = w' := by
    simp only [Vector.getElem_ofFn]
    exact (congrArg toDigest hgw).trans (toDigest_ofDigest _)
  rw [hvalue]
  exact hw'

/-- Key `k` of bottom tree `b` is the leaf index of the model. -/
theorem bottomKey_eq (b : TopIndex) (k : Fin topLifetime) :
    bottomKey b k = ofLeafIndex (leafOfTreeKey b k) := by
  apply UInt32.toNat.inj
  have hb := b.isLt
  have hk := k.isLt
  simp only [topLifetime, treeHeight] at hb hk
  simp only [bottomKey, toNat_ofLeafIndex, leafOfTreeKey, topLifetime, treeHeight,
    Xmss.Constants.LAYER_HEIGHT]
  rw [UInt32.toNat_ofNat_of_lt' (by simp only [UInt32.size]; omega)]

/-- The parameter of an ideal key makes no hash call. -/
theorem publicParamOf_ideal (key : IdealKey) :
    (Xmss.publicParamOf (key.prf Xmss.Unforgeability.H) : OracleComp HashSpec Xmss.PublicParam) =
      pure key.publicParam := by
  simp only [Xmss.publicParamOf, IdealKey.prf, bind_pure_comp, map_pure]
  rfl

/-- A replayed key generation is the model's top tree and top ends. -/
theorem keyGenFromIdeal_model (key : IdealKey) (c : QueryCache HashSpec) (pk : PublicKeyA)
    (s : StateA) (h : Resolves c (keyGenFromIdeal Xmss.Unforgeability.H key) (pk, s)) :
    ∃ rootM,
      Resolves c (Xmss.build Xmss.Unforgeability.H key.publicParam (key.prf Xmss.Unforgeability.H)
        .top Xmss.Constants.LAYER_HEIGHT 0) s.secretKey.top ∧
      Resolves c (Concrete.topTreeNode (idealParameter key) (idealTopSecret key) treeHeight
        Concrete.rootNode : OracleComp HashSpec Digest) rootM ∧
      pk.publicKey = ofPublicKey ⟨rootM, idealParameter key⟩ ∧
      ∀ (b : TopIndex) (i : ChainIndex),
        Resolves c (Concrete.topChainWalk (idealParameter key) b i 0 (chainLength - 1)
          (idealTopSecret key b i) : OracleComp HashSpec Digest)
          (toDigest pk.topChainEnds[b.val][i.val]) := by
  simp only [keyGenFromIdeal] at h
  obtain ⟨keys, hkeys, h⟩ := h.of_bind
  obtain ⟨ends, hends, h⟩ := h.of_bind
  obtain ⟨commitments, -, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.pure_inv
  simp only [Xmss.Internal.keyGenFrom] at hkeys
  obtain ⟨publicParam, hpublicParam, hkeys⟩ := hkeys.of_bind
  obtain ⟨top, htop, hkeys⟩ := hkeys.of_bind
  have hkeys' := hkeys.pure_inv
  subst hkeys'
  rw [publicParamOf_ideal] at hpublicParam
  have hP := hpublicParam.pure_inv
  subst hP
  obtain ⟨rootM, hroot, hvalue⟩ := build_top_model key c top htop
  refine ⟨rootM, htop, hroot, ?_, fun b i => ?_⟩
  · simp only [ofPublicKey, hvalue, ofParam_idealParameter]
  · rw [HashSig.ofFnInOrder_eq_map_sequenceFin] at hends
    obtain ⟨g, hg, rfl⟩ := resolves_of_map hends
    have hgb := Resolves.of_sequenceFin hg b
    rw [ofNat_val_topIndex] at hgb
    simp only [Vector.getElem_ofFn]
    exact chainEnds_top_model key c b _ hgb i

end LeanXmssStaged.CappedChain

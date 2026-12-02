module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSign
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Bridge.Signer
public import
  EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedChain.TreeCacheStable

/-!
# Proofs: the signer after its search at a source state

At a source state with a bound leaf index, the cache replays the whole signer after its search.
Its chain values and its path are those of the model key.
Its top part is the top part of the `tree` reply of the view.
So the signer draws nothing, and its reply is `OrdinaryReply`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.Prepared.xor_one_lt Bridge.Resolves.ofFnInOrder Bridge.leaf_bottom
    Bridge.ofNat_merkleNodeOfNat Bridge.queryH_eq ChainIndex
    Concrete.CacheReplay.eval_replayHash_chainWalk
    Concrete.CacheReplay.precomputedSecretKey_chainValue
    Concrete.CacheReplay.precomputedSecretKey_treeValue Concrete.CacheReplay.treeNode
    Concrete.CacheView.chainStep Concrete.CacheView.digestAt Concrete.CacheView.encodingHash
    Concrete.authenticationPathNode Concrete.chainWalk Concrete.layerLeaves Concrete.leafAt
    Concrete.materializePrecomputation Concrete.merkleNodeOfNat Concrete.nodeAt
    Concrete.oneTimePublicKey Concrete.precomputedSignWithEncoding Concrete.replayHash
    Concrete.topPart Concrete.treeNode Digest Encoding HashSpec LeafIndex MerkleNode
    PublicParameter SecretKey.keyChainStart_inl TargetSum.decodeDigest TreeSubtreeValid Wots.walk
    chainLength lifetime topKeyOf treeHeight truncateHash winternitzBits)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves resolves_of_run)

/-! ## The chain starts and the nodes of an ideal key -/

/-- The chain starts of an ideal key make no hash call. -/
theorem chainStarts_idealKey {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Array UInt64 → m Hash.Keccak.Lanes4) (key : IdealKey) (publicParam : Xmss.PublicParam)
    (layer : Xmss.Layer) (e : UInt32) :
    Xmss.chainStarts publicParam (key.prf H) layer e =
      pure (Xmss.chainStarts (m := Id) publicParam
        (key.prf fun _ => pure ⟨0, 0, 0, 0⟩) layer e).run := by
  have h := Xmss.chainStarts_map_monad (m := Id) (m' := m) (fun x => pure x.run) (fun _ => rfl)
    (fun x f => by simp) (key.prf fun _ => pure ⟨0, 0, 0, 0⟩) publicParam layer e
  exact h.symm

/-- A bottom node of an ideal key is the node of the model, when its chain starts are the secrets
of the model. -/
theorem node_idealKey (key : IdealKey) (p : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest)
    (hstarts : ∀ idx : LeafIndex, Xmss.chainStarts (ofParam p) (key.prf Xmss.Unforgeability.H)
      .bottom (ofLeafIndex idx) = pure (ofChains (secret idx))) :
    ∀ level, level ≤ Xmss.Constants.LAYER_HEIGHT → ∀ j, j < 2 ^ (32 - level) →
      (Xmss.node Xmss.Unforgeability.H (ofParam p) (key.prf Xmss.Unforgeability.H) .bottom level j :
        OracleComp HashSpec Xmss.Digest) =
      ofDigest <$> Merkle.node (Concrete.nodeAt p .bottom)
        (fun j => Concrete.leafAt p secret (Concrete.merkleNodeOfNat j)) ⟨level, j⟩
  | 0, _, j, hj => by
    rw [Merkle.node_zero, Xmss.node_zero, Bridge.ofNat_merkleNodeOfNat (by simpa using hj),
      ← Bridge.leaf_bottom]
    unfold Xmss.otsPublicLeaf
    rw [hstarts, pure_bind]
  | l + 1, hlevel, j, hj => by
    have hl : l + 1 ≤ 16 := hlevel
    have hj2 : 2 * j + 1 < 2 ^ (32 - l) := by
      rw [show 32 - l = 32 - (l + 1) + 1 by omega, pow_succ]
      omega
    have hjN : j < Concrete.layerLeaves .bottom :=
      hj.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    rw [Xmss.node_succ, Merkle.node_succ,
      node_idealKey key p secret hstarts l (by omega) (2 * j) (by omega),
      node_idealKey key p secret hstarts l (by omega) (2 * j + 1) hj2]
    simp only [map_bind, bind_map_left]
    refine bind_congr fun left => bind_congr fun right => ?_
    simp only [Concrete.nodeAt, show l < treeHeight by simp only [treeHeight]; omega, ↓reduceIte,
      Nat.mod_eq_of_lt hjN, Xmss.Unforgeability.map_ofDigest_toDigest]

/-- A bottom node of an ideal key is the model node, as a computation of `Concrete.treeNode`. -/
theorem node_idealKey_treeNode (key : IdealKey) (p : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest)
    (hstarts : ∀ idx : LeafIndex, Xmss.chainStarts (ofParam p) (key.prf Xmss.Unforgeability.H)
      .bottom (ofLeafIndex idx) = pure (ofChains (secret idx)))
    (level : Nat) (hlevel : level ≤ Xmss.Constants.LAYER_HEIGHT) (j : Nat)
        (hj : j < 2 ^ (32 - level)) :
    (Xmss.node Xmss.Unforgeability.H (ofParam p) (key.prf Xmss.Unforgeability.H) .bottom level j :
      OracleComp HashSpec Xmss.Digest) =
      ofDigest <$> Concrete.treeNode p secret level (Concrete.merkleNodeOfNat j) := by
  have hjN : j < lifetime := hj.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  rw [Concrete.treeNode, show (Concrete.merkleNodeOfNat j).val = j from Nat.mod_eq_of_lt hjN]
  exact node_idealKey key p secret hstarts level hlevel j hj

/-! ## The model tree and the model chains in the cache -/

/-- A node of a stable model tree resolves in each larger cache, to its replayed value. -/
theorem _root_.XmssSecurity.CappedChain.TreeCacheStable.resolves
    {p : PublicParameter} {secret : LeafIndex → ChainIndex → Digest}
    {base cache : QueryCache HashSpec} (hstable : TreeCacheStable p secret base)
    (hle : base ≤ cache) (levels : Nat) (node : MerkleNode) (hlevels : levels ≤ treeHeight)
    (hvalid : TreeSubtreeValid levels node) :
    Resolves cache (Concrete.treeNode p secret levels node : OracleComp HashSpec Digest)
      (Concrete.CacheReplay.treeNode base p secret levels node) := by
  have hmem : (Concrete.CacheReplay.treeNode base p secret levels node, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.treeNode p secret levels node : OracleComp HashSpec Digest)).run cache) := by
    rw [hstable levels node hlevels hvalid cache hle]
    simp
  exact resolves_of_run _ cache _ hmem

/-- A replayed chain walk replays each shorter walk from the same start. -/
theorem chainWalk_resolves_prefix {cache : QueryCache HashSpec} {p : PublicParameter}
    {idx : LeafIndex} {chain : ChainIndex} {position : Nat} {value : Digest} :
    ∀ (steps d : Nat) (w : Digest), d ≤ steps →
      Resolves cache (Concrete.chainWalk p idx chain position steps value :
        OracleComp HashSpec Digest) w →
      ∃ w', Resolves cache (Concrete.chainWalk p idx chain position d value :
        OracleComp HashSpec Digest) w'
  | steps, d, w, hd, h => by
    rcases Nat.eq_or_lt_of_le hd with rfl | hlt
    · exact ⟨w, h⟩
    · cases steps with
      | zero => omega
      | succ steps =>
        rw [Concrete.chainWalk] at h
        obtain ⟨previous, hprevious, -⟩ := h.of_bind
        exact chainWalk_resolves_prefix steps d previous (by omega) hprevious

/-- At a stable model tree, a bottom chain walk from its secret resolves to the model chain
value. -/
theorem chainWalk_resolves_of_stable {p : PublicParameter}
    {secret : LeafIndex → ChainIndex → Digest} {base cache : QueryCache HashSpec}
    (hstable : TreeCacheStable p secret base) (hle : base ≤ cache) (idx : LeafIndex)
    (chain : ChainIndex) (d : Nat) (hd : d ≤ chainLength - 1) :
    Resolves cache (Concrete.chainWalk p idx chain 0 d (secret idx chain) :
        OracleComp HashSpec Digest)
      (Wots.walk (Concrete.CacheView.chainStep base p idx chain) 0 d (secret idx chain)) := by
  have hleaf := hstable.resolves le_rfl 0 idx (Nat.zero_le _) (by
    simp only [TreeSubtreeValid, pow_zero, mul_one]
    exact idx.isLt)
  have hnode : Concrete.merkleNodeOfNat idx.val = idx := Fin.ext (Nat.mod_eq_of_lt idx.isLt)
  rw [Concrete.treeNode, Merkle.node_zero, hnode] at hleaf
  unfold Concrete.leafAt Concrete.oneTimePublicKey at hleaf
  obtain ⟨ends, hends, -⟩ := hleaf.of_bind
  obtain ⟨w, hw⟩ := chainWalk_resolves_prefix _ d _ hd (hends.of_sequenceFin chain)
  have heval := hw.eval (Concrete.replayHash base) fun x a hx => by
    simp [Concrete.replayHash, hx]
  rw [Concrete.CacheReplay.eval_replayHash_chainWalk] at heval
  rw [heval]
  exact hw.mono hle

/-! ## The path and the chain values of the signer -/

/-- The path of a leaf index of an ideal key resolves to the model path of a stable tree. -/
theorem path_resolves_of_stable (key : IdealKey) (p : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest)
    (hstarts : ∀ idx : LeafIndex, Xmss.chainStarts (ofParam p) (key.prf Xmss.Unforgeability.H)
      .bottom (ofLeafIndex idx) = pure (ofChains (secret idx)))
    {base cache : QueryCache HashSpec} (hstable : TreeCacheStable p secret base)
    (hle : base ≤ cache) (idx : LeafIndex) :
    Resolves cache (Xmss.path Xmss.Unforgeability.H (ofParam p) (key.prf Xmss.Unforgeability.H)
        .bottom idx.val : OracleComp HashSpec _)
      (ofPath fun level => Concrete.CacheReplay.treeNode base p secret level.val
        (Concrete.authenticationPathNode idx level)) := by
  rw [Xmss.path_eq_ofFnInOrder]
  refine Bridge.Resolves.ofFnInOrder fun level => ?_
  have hlevel : level.val < 16 := level.isLt
  have hb : idx.val / 2 ^ level.val < 2 ^ (32 - level.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show 32 - level.val + level.val = 32 by omega]
    exact lt_of_lt_of_eq idx.isLt (by norm_num [lifetime, treeHeight])
  have hsib : (idx.val / 2 ^ level.val) ^^^ 1 < 2 ^ (32 - level.val) :=
    Bridge.Prepared.xor_one_lt hb (by omega)
  rw [node_idealKey_treeNode key p secret hstarts level.val (by omega) _ hsib]
  refine (hstable.resolves hle level.val _ (by simp only [treeHeight]; omega) ?_).map ofDigest
  have hmod : (Concrete.merkleNodeOfNat ((idx.val / 2 ^ level.val) ^^^ 1)).val =
      (idx.val / 2 ^ level.val) ^^^ 1 :=
    Nat.mod_eq_of_lt (hsib.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  simp only [TreeSubtreeValid, hmod]
  calc (((idx.val / 2 ^ level.val) ^^^ 1) + 1) * 2 ^ level.val
      ≤ 2 ^ (32 - level.val) * 2 ^ level.val := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsib)
    _ = lifetime := by
      rw [← pow_add, show 32 - level.val + level.val = 32 by omega]
      rfl

/-- The path of a leaf index, read from a replayed build of its bottom tree, is its replayed
path. -/
theorem path_of_build {cache : QueryCache HashSpec} (prf : Xmss.SeedPrf (OracleComp HashSpec))
    (publicParam : Xmss.PublicParam) (e : Nat) {tree : Merkle.Built Xmss.Digest}
    {path : Vector Xmss.Digest Xmss.Constants.LAYER_HEIGHT}
    (htree : Resolves cache (Xmss.build Xmss.Unforgeability.H publicParam prf .bottom
      Xmss.Constants.LAYER_HEIGHT (e / 2 ^ Xmss.Constants.LAYER_HEIGHT)) tree)
    (hpath : Resolves cache (Xmss.path Xmss.Unforgeability.H publicParam prf .bottom e) path) :
    tree.path Xmss.Constants.LAYER_HEIGHT e = path := by
  -- Each query has its answer from the cache, so the build and the path evaluate to their values.
  let f : QueryImpl HashSpec Id := fun x => (cache x).getD default
  have hf : ∀ x a, cache x = some a → f x = a := fun x a hx => by simp [f, hx]
  rw [← htree.eval f hf, ← hpath.eval f hf]
  have hbuild := Xmss.build_map_monad (m := OracleComp HashSpec) (m' := Id)
    (fun {β} (c : OracleComp HashSpec β) => (evalWithAnswerFn f c : Id β)) (fun _ => rfl)
    (fun x g => evalWithAnswerFn_bind f x g) Xmss.Unforgeability.H prf publicParam .bottom
    Xmss.Constants.LAYER_HEIGHT (e / 2 ^ Xmss.Constants.LAYER_HEIGHT)
  have hpath' := Xmss.path_map_monad (m := OracleComp HashSpec) (m' := Id)
    (fun {β} (c : OracleComp HashSpec β) => (evalWithAnswerFn f c : Id β)) (fun _ => rfl)
    (fun x g => evalWithAnswerFn_bind f x g) Xmss.Unforgeability.H prf publicParam .bottom e
  rw [hbuild, hpath']
  exact Xmss.path_build_run e

/-- The chain values of a codeword at a leaf index of an ideal key resolve to the model chain
values of a stable tree. -/
theorem chains_resolves_of_stable (p : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    {base cache : QueryCache HashSpec} (hstable : TreeCacheStable p secret base)
    (hle : base ≤ cache) (idx : LeafIndex) (y : Vector (Fin Xmss.Constants.CHAIN_LENGTH)
        Xmss.Constants.V) :
    Resolves cache (Xmss.ofFnInOrder Xmss.Constants.V fun i => Xmss.chain
        Xmss.Unforgeability.H (ofParam p)
        .bottom (ofLeafIndex idx) i 0 y[i] (by simp) (ofChains (secret idx))[i] :
        OracleComp HashSpec _)
      (ofChains fun chain => Wots.walk (Concrete.CacheView.chainStep base p idx chain) 0
        y[chain.val].val (secret idx chain)) := by
  refine Bridge.Resolves.ofFnInOrder fun i => ?_
  rw [show (ofChains (secret idx))[i] = ofDigest (secret idx (chainOf i)) from
    Vector.getElem_ofFn _, Xmss.Unforgeability.chain_bottom]
  exact (chainWalk_resolves_of_stable hstable hle idx (chainOf i) y[i].val
    (by
      have := y[i].isLt
      simp only [chainLength, winternitzBits, Xmss.Constants.CHAIN_LENGTH] at *
      omega)).map ofDigest

/-- With the kept trees replayed, a replayed build of a tree gives a replayed fetch of it. -/
theorem KeptResolve.fetch_of_build {c : QueryCache HashSpec} {key : IdealKey}
    {sk : Xmss.SecretKey} (hkept : KeptResolve c key sk) (b : Nat) (tree : Xmss.CachedTree)
    (hbuild : Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
      (key.prf Xmss.Unforgeability.H) sk b) tree) :
    ∃ sk', Resolves c (Xmss.Internal.fetchTreeWith Xmss.Unforgeability.H
      (key.prf Xmss.Unforgeability.H) sk b) (tree, sk') := by
  unfold Xmss.Internal.fetchTreeWith
  split
  · rename_i kept hfind
    have hindex : kept.index = b := by simpa using List.find?_some hfind
    have hkept' := hkept kept (List.mem_of_find?_eq_some hfind)
    rw [hindex] at hkept'
    obtain rfl := hkept'.unique hbuild
    exact ⟨_, .pure _⟩
  · exact ⟨_, hbuild.bind (.pure _)⟩

/-! ## The codeword of the search -/

/-- A replayed search with a result replays the test of its result. -/
theorem findFirst_resolves_some {κ β : Type} {c : QueryCache HashSpec} (trial : Nat → κ)
    (test : κ → OracleComp HashSpec (Option β)) {k : κ} {y : β} :
    ∀ fuel n, Resolves c (Wots.findFirst trial test n fuel) (some (k, y)) →
      Resolves c (test k) (some y)
  | 0, _, h => by
    rw [Wots.findFirst] at h
    cases h.pure_inv
  | fuel + 1, n, h => by
    rw [Wots.findFirst] at h
    obtain ⟨o, ho, h⟩ := h.of_bind
    cases o with
    | some z =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h.pure_inv)
      exact ho
    | none => exact findFirst_resolves_some trial test fuel (n + 1) h

/-- A replayed search with a result has its codeword in the encoding hash of the cache. -/
theorem decode_of_search {c : QueryCache HashSpec} {st : StateA} {e : Xmss.LeafIndex}
    {m : Xmss.Message} {p : PublicParameter} (hP : st.key.publicParam = ofParam p)
    {r : Xmss.Randomizer} {y : Vector (Fin Xmss.Constants.CHAIN_LENGTH) Xmss.Constants.V}
    (h : Resolves c (search Xmss.Unforgeability.H st e m) (some (r, y))) :
    TargetSum.decodeDigest (Concrete.CacheView.encodingHash c p (toLeafIndex e)
      (toMessage m, toRandomness r)) = some (fun k => y[k.val] : Encoding) := by
  simp only [search, hP] at h
  obtain ⟨base, -, h⟩ := h.of_bind
  simp only [Xmss.Internal.findCodeword] at h
  have htest := findFirst_resolves_some _ _ _ _ h
  simp only [Xmss.hashTrials, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, Bridge.queryH_eq] at htest
  obtain ⟨out, hout, htest⟩ := htest.query_inv
  have hcode := htest.pure_inv
  rw [Xmss.Unforgeability.halfOf_zero_ofOutput, codeword?_ofDigest] at hcode
  have hinput := trialInput_eq p (toLeafIndex e) (toMessage m) (toRandomness r)
  rw [ofLeafIndex_toLeafIndex, ofMessage_toMessage, ofRandomizer_toRandomness] at hinput
  rw [Concrete.CacheView.encodingHash, Concrete.CacheView.digestAt, ← hinput, hout]
  cases hdecode : TargetSum.decodeDigest (truncateHash out) with
  | none => rw [hdecode] at hcode; cases hcode
  | some enc =>
    rw [hdecode, Option.map_some, Option.some.injEq] at hcode
    subst hcode
    refine congrArg some (funext fun k => Fin.ext ?_)
    simp [ofEncoding, chainOf]

/-! ## `SignAfterSearch` -/

/-- At a source state, the chain starts of each bottom key are the secrets of the view. -/
theorem SourceAt.chainStarts {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} (hs : SourceAt v pk initial st c l) (idx : LeafIndex) :
    Xmss.chainStarts (ofParam v.secretKey.parameter) (st.key.prf Xmss.Unforgeability.H) .bottom
      (ofLeafIndex idx) = pure (ofChains (v.secretKey.chainStart idx)) := by
  obtain ⟨-, -, hkey, -, hviewParam, -, hstarts, -⟩ := hs
  have hP : ofParam v.secretKey.parameter = initial.key.publicParam := by
    rw [← hviewParam]
    exact ofDigest_toDigest _
  rw [chainStarts_idealKey, hP, hkey]
  refine congrArg pure (Vector.ext fun k hk => ?_)
  have h := hstarts (.inl idx) ⟨k, hk⟩
  simp only [Sum.elim_inl, SecretKey.keyChainStart_inl] at h
  rw [ofChains, Vector.getElem_ofFn, show chainOf ⟨k, hk⟩ = ⟨k, hk⟩ from rfl, ← h,
    ofDigest_toDigest]

/-- The signature of the signer after its search, with the chain values of the view. -/
noncomputable def signatureOfView (v : View) (e : Xmss.LeafIndex) (r : Xmss.Randomizer)
    (y : Vector (Fin Xmss.Constants.CHAIN_LENGTH) Xmss.Constants.V)
    (path : Vector Xmss.Digest Xmss.Constants.LAYER_HEIGHT) (top : Xmss.LayerSignature) :
    Xmss.Signature where
  leafIndex := e
  bottom :=
    { randomizer := r
      chainValues := ofChains fun chain => Wots.walk
        (Concrete.CacheView.chainStep v.cache v.secretKey.parameter (toLeafIndex e) chain) 0
        y[chain.val].val (v.secretKey.chainStart (toLeafIndex e) chain)
      path }
  top

/-- With the path and the top part of the model, the signature is the model signature. -/
theorem signatureOfView_eq (v : View) (e : Xmss.LeafIndex) (r : Xmss.Randomizer)
    (y : Vector (Fin Xmss.Constants.CHAIN_LENGTH) Xmss.Constants.V)
    (path : Vector Xmss.Digest Xmss.Constants.LAYER_HEIGHT) (top : Xmss.LayerSignature)
    (hpath : path = ofPath fun level => Concrete.CacheReplay.treeNode v.cache
      v.secretKey.parameter v.secretKey.chainStart level.val
      (Concrete.authenticationPathNode (toLeafIndex e) level))
    (htop : toLayerSig top = Concrete.topPart
      (Concrete.materializePrecomputation v.cache v.secretKey) (topKeyOf (toLeafIndex e))) :
    signatureOfView v e r y path top =
      ofSignature (toLeafIndex e) (Concrete.precomputedSignWithEncoding
        (Concrete.materializePrecomputation v.cache v.secretKey) (toLeafIndex e)
        (toRandomness r) fun k => y[k.val]) := by
  subst hpath
  simp only [Concrete.materializePrecomputation] at htop
  simp only [signatureOfView, ofSignature, Concrete.precomputedSignWithEncoding,
    Concrete.materializePrecomputation, ofLeafIndex_toLeafIndex, ← htop, ofLayerSig_toLayerSig,
    Xmss.Signature.mk.injEq, true_and, and_true]
  simp only [ofLayerSig, ofRandomizer_toRandomness]
  refine congrArg₂ (fun chainValues path =>
    ({ randomizer := r, chainValues, path } : Xmss.LayerSignature)) ?_ ?_
  · exact congrArg ofChains (funext fun chain =>
      (Concrete.CacheReplay.precomputedSecretKey_chainValue _ _ _ _ _ _ _ _).symm)
  · exact congrArg ofPath (funext fun level =>
      (Concrete.CacheReplay.precomputedSecretKey_treeValue v.secretKey.parameter
        v.secretKey.chainStart v.secretKey.topChainStart v.secretKey.topSigned v.cache
        level.castSucc _).symm)

/-- `SignAfterSearch` holds.

At a source state with a bound leaf index, the cache replays the signer after its search.
Its chain values and its path are those of the model key.
Its top part is the top part of the `tree` reply of the view. -/
theorem signAfterSearch : SignAfterSearch := by
  intro v pk initial st c l hsource hview e m hbound x hx
  have hstartsV := hsource.chainStarts
  obtain ⟨-, hle, hkey, hparam, hviewParam, hgen, -, hprefix, hfound, htree⟩ := hsource
  have hr : st.refuses e m = false := by simp [StateA.refuses, hbound]
  cases hst : st.found e with
  | none =>
    rw [hst] at hx
    obtain rfl := run_eq_of_resolves
      (show Resolves c (signFrom Xmss.Unforgeability.H st.toStateA e none) _ from .pure _) x hx
    refine ⟨rfl, by simp [OrdinaryReply, hr, hst, Except.toOption], fun signature h => ?_⟩
    simp [Except.toOption] at h
  | some f =>
    obtain ⟨r, y⟩ := f
    rw [hst] at hx
    have hP : st.key.publicParam = ofParam v.secretKey.parameter := by
      rw [hkey, ← hviewParam]
      exact (ofDigest_toDigest _).symm
    have hsP : st.secretKey.publicParam = ofParam v.secretKey.parameter := hparam.trans hP
    -- The kept trees of the state replay their builds.
    obtain ⟨-, -, -, hinitialCache⟩ := keyGenFromIdeal_resolves _ _ _ hgen
    have hfamily : KeyFamily c initial.toStateA initial.toStateA := ⟨rfl, rfl, rfl, fun t ht => by
      rw [show initial.secretKey.cache = [] from hinitialCache] at ht
      cases ht⟩
    obtain ⟨-, -, -, hkept⟩ := hprefix.keyFamily hfamily
    -- The bottom tree of `e` is the tree of the `tree` reply of the view.
    obtain ⟨a, t', ha, hmatch⟩ := htree (topKeyOf (toLeafIndex e))
    obtain ⟨tree, hbuild, hreply⟩ := tree_resolves_build hkept _ a t' ha
    have hb : (topKeyOf (toLeafIndex e)).val = Xmss.bottomTree e := by
      rw [← Xmss.Unforgeability.bottomTree_ofLeafIndex, ofLeafIndex_toLeafIndex]
    rw [hb] at hbuild
    obtain ⟨sk', hfetch⟩ := hkept.fetch_of_build _ tree hbuild
    have htreeBuild : Resolves c (Xmss.build Xmss.Unforgeability.H st.secretKey.publicParam
        (st.key.prf Xmss.Unforgeability.H) .bottom Xmss.Constants.LAYER_HEIGHT
        (e.toNat / 2 ^ Xmss.Constants.LAYER_HEIGHT)) tree.tree := by
      unfold Xmss.Internal.cacheTreeWith at hbuild
      obtain ⟨built, hbuilt, hbuild⟩ := hbuild.of_bind
      obtain ⟨top, -, hbuild⟩ := hbuild.of_bind
      rw [← hbuild.pure_inv]
      exact hbuilt
    -- The path of the tree is the path of the model key.
    have hstable := trajectoryProgrammedGlobalChainKeygen_support_treeCacheStable v hview
    have hpath : tree.tree.path Xmss.Constants.LAYER_HEIGHT e.toNat =
        ofPath fun level => Concrete.CacheReplay.treeNode v.cache v.secretKey.parameter
          v.secretKey.chainStart level.val (Concrete.authenticationPathNode
              (toLeafIndex e) level) := by
      refine path_of_build _ _ e.toNat htreeBuild ?_
      rw [hsP]
      exact path_resolves_of_stable st.key _ _ hstartsV hstable hle (toLeafIndex e)
    -- The chain values are those of the model key.
    have hchains := chains_resolves_of_stable v.secretKey.parameter v.secretKey.chainStart
      hstable hle (toLeafIndex e) y
    have hstartsE := hstartsV (toLeafIndex e)
    rw [ofLeafIndex_toLeafIndex] at hchains hstartsE
    -- The encoding of the cache decodes to the codeword of the search.
    have hdecode := decode_of_search hP (hst ▸ hfound e m hbound)
    unfold treeReply at hreply
    cases htop : tree.top with
    | error err =>
      have hsign : Resolves c (signFrom Xmss.Unforgeability.H st.toStateA e (some (r, y)))
          (.error err, sk') := by
        simp only [signFrom, UInt32.ofNat_toNat, hsP, hstartsE, pure_bind]
        refine hchains.bind (hfetch.bind ?_)
        simp only [htop]
        exact .pure _
      obtain rfl := run_eq_of_resolves hsign x hx
      rw [htop] at hreply
      obtain rfl := hreply.pure_inv
      have hnone : v.secretKey.topSigned (topKeyOf (toLeafIndex e)) = none := by
        unfold TreeReplyMatches at hmatch
        split at hmatch
        · assumption
        · obtain ⟨d, hd, -⟩ := hmatch
          cases hd
      refine ⟨rfl, by simp [OrdinaryReply, hr, hnone, Except.toOption], fun signature h => ?_⟩
      simp [Except.toOption] at h
    | ok top =>
      have hsign : Resolves c (signFrom Xmss.Unforgeability.H st.toStateA e (some (r, y)))
          (.ok (signatureOfView v e r y (tree.tree.path Xmss.Constants.LAYER_HEIGHT e.toNat) top),
            sk') := by
        simp only [signFrom, UInt32.ofNat_toNat, hsP, hstartsE, pure_bind]
        refine hchains.bind (hfetch.bind ?_)
        simp only [htop]
        exact .pure _
      obtain rfl := run_eq_of_resolves hsign x hx
      rw [htop] at hreply
      obtain ⟨ends, -, hreply⟩ := hreply.of_bind
      obtain rfl := hreply.pure_inv
      unfold TreeReplyMatches at hmatch
      split at hmatch
      · cases hmatch
      · rename_i signed hsigned
        obtain ⟨d, hd, -, -, htopSig, -⟩ := hmatch
        obtain rfl := (AnswerA.tree.inj (Option.some.inj hd))
        have hsig := signatureOfView_eq v e r y _ top hpath htopSig
        refine ⟨rfl, ?_, fun signature h => ?_⟩
        · simp [OrdinaryReply, hr, hsigned, hst, Except.toOption, hsig]
          rfl
        · simp only [Except.toOption, Option.map_some, Option.some.injEq,
            AnswerA.signature.injEq] at h
          subst h
          refine ⟨rfl, by simp [hsigned], ?_⟩
          rw [hsig, toSignature_ofSignature]
          exact ⟨_, hdecode, rfl⟩

/-- A `sign` of the eager signer keeps the start of a step. -/
theorem ordinaryStepAt_sign (e : Xmss.LeafIndex) (m : Xmss.Message) : OrdinaryStepAt (.sign e m) :=
  ordinaryStepAt_sign_of signAfterSearch e m

end LeanXmssStaged.CappedChain

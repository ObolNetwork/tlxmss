module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepSign

/-!
# Proofs: the two views of key generation agree at a tree and at a signature

The source view and the view of the right start have the same `topSigned`, paths and bottom roots.
The right-hand program takes the chain values of a signature from its reveals.
So the reply of the source is the reply of the right-hand program.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (ChainIndex ChainKey Concrete.CacheReplay.keyOneTimePublicKey
    Concrete.CacheReplay.precomputedAuthenticationPath_eq
    Concrete.CacheReplay.precomputedSignedChainValues_eq Concrete.CacheReplay.signWithEncoding
    Concrete.CacheReplay.topPartFromCache Concrete.CacheReplay.treeNode
    Concrete.CacheReplay.treeNode_succ_eq Concrete.CacheReplay.treeNode_zero_eq
    Concrete.CacheView.digestAt Concrete.CacheView.keyLeafInput Concrete.CacheView.merkleHash
    Concrete.bottomRoot Concrete.materializePrecomputation Concrete.precomputedSignWithEncoding
    Concrete.precomputed_topPart_eq Concrete.topPart Digest Encoding GlobalTreeCacheCorrespondence
    HashSpec LayerSignature LeafIndex MerkleNode PublicParameter Randomness ReplayEndpointsMatch
    SecretKey Signature TopIndex hashCacheLookup merkleHashInput_merkleInput topKeyOf)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The top part of the materialized key is the top part of the cache replay. -/
theorem topPart_materializePrecomputation (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (key : TopIndex) :
    Concrete.topPart (Concrete.materializePrecomputation cache secretKey) key =
      Concrete.CacheReplay.topPartFromCache cache secretKey key :=
  Concrete.precomputed_topPart_eq _ _ _ _ cache key

/-- The signature of the materialized key is the signature of the cache replay. -/
theorem precomputedSignWithEncoding_materializePrecomputation (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (e : LeafIndex) (ρ : Randomness) (encoding : Encoding) :
    Concrete.precomputedSignWithEncoding (Concrete.materializePrecomputation cache secretKey) e ρ
      encoding = Concrete.CacheReplay.signWithEncoding cache secretKey e ρ encoding := by
  apply Signature.eq_of_fields
  · rfl
  · exact Concrete.CacheReplay.precomputedSignedChainValues_eq secretKey.parameter
      secretKey.chainStart secretKey.topChainStart secretKey.topSigned cache e encoding
  · exact Concrete.CacheReplay.precomputedAuthenticationPath_eq secretKey.parameter
      secretKey.chainStart secretKey.topChainStart secretKey.topSigned cache e
  · exact topPart_materializePrecomputation cache secretKey (topKeyOf e)

/-- Two caches with a tree correspondence replay the same bottom tree nodes.

The proof is the one of `KeygenRunRelation.treeNode_eq`, which uses only the correspondence and the
replayed chain ends. -/
theorem treeNode_eq_of_correspondence {parameter : PublicParameter}
    {leftStart rightStart leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest}
    {leftCache rightCache : QueryCache HashSpec}
    (htree : GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints leftCache
      rightCache)
    (hleft : ReplayEndpointsMatch parameter leftStart leftEndpoints leftCache)
    (hright : ReplayEndpointsMatch parameter rightStart rightEndpoints rightCache) :
    ∀ (levels : Nat) (node : MerkleNode),
      Concrete.CacheReplay.treeNode leftCache parameter
          (fun leafIndex => leftStart (.inl leafIndex)) levels node =
        Concrete.CacheReplay.treeNode rightCache parameter
          (fun leafIndex => rightStart (.inl leafIndex)) levels node := by
  have hleaf : ∀ key : ChainKey,
      Concrete.CacheView.digestAt leftCache (Concrete.CacheView.keyLeafInput parameter key
          (Concrete.CacheReplay.keyOneTimePublicKey leftCache parameter leftStart key)) =
        Concrete.CacheView.digestAt rightCache (Concrete.CacheView.keyLeafInput parameter key
          (Concrete.CacheReplay.keyOneTimePublicKey rightCache parameter rightStart key)) := by
    intro key
    have hlookup := GlobalTreeCacheCorrespondence.replayLeaves parameter leftStart rightStart
      leftCache rightCache _ _ htree hleft hright key
    unfold hashCacheLookup at hlookup
    unfold Concrete.CacheView.digestAt
    split <;> split <;> simp_all
  intro levels
  induction levels with
  | zero =>
      intro node
      rw [Concrete.CacheReplay.treeNode_zero_eq, Concrete.CacheReplay.treeNode_zero_eq]
      exact hleaf (.inl node)
  | succ levels ih =>
      intro node
      rw [Concrete.CacheReplay.treeNode_succ_eq, Concrete.CacheReplay.treeNode_succ_eq, ih, ih]
      split
      · unfold Concrete.CacheView.merkleHash Concrete.CacheView.digestAt
        rw [htree.merkle _ (merkleHashInput_merkleInput _ _ _ _ _)]
      · rfl

/-- The two views have the same bottom roots, also at a top key whose grind failed. -/
theorem bottomRoot_eq_of_stableRelation (v : View) (table : GlobalChainValueIndex → Digest)
    (r : RightStart)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation v ((r.view, table), r.edgeHigh))
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hr : r.view ∈ support trajectoryProgrammedGlobalChainKeygen) (b : TopIndex) :
    Concrete.bottomRoot v.cache v.secretKey b =
      Concrete.bottomRoot r.view.cache r.view.secretKey b := by
  obtain ⟨leftEndpoints, rightEndpoints, htree, hleft, hright⟩ := hrel.1.1.2
  have hP : r.view.secretKey.parameter = v.secretKey.parameter :=
    programmedGlobal_secretKey_parameter_eq v _ hrel hv hr
  rw [hP] at hright
  unfold Concrete.bottomRoot
  rw [hP]
  exact treeNode_eq_of_correspondence htree hleft hright _ _

/-- The signature of the view is the signature of the right-hand program, also at a bottom
tree whose top grind failed. -/
theorem signature_eq_rightSignature (v : View) (table : GlobalChainValueIndex → Digest)
    (r : RightStart) (revealed : GlobalChainValueIndex → Option Digest) (e : LeafIndex)
    (ρ : Randomness) (encoding : Encoding)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation v ((r.view, table), r.edgeHigh))
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrev : ∀ index ∈ rightSignIndices r e encoding, revealed index = some (table index)) :
    Concrete.precomputedSignWithEncoding (Concrete.materializePrecomputation v.cache v.secretKey)
      e ρ encoding = rightSignature r revealed e ρ encoding := by
  have hR := hrel.1.1.1
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult v hv
  have htable : globalKeygenChainValueTable v.cache v.secretKey = table := by
    rw [trajectoryProgrammedGlobalChainKeygen_support_table v hv, hR.1]
  have hTop : v.secretKey.topSigned (topKeyOf e) = r.view.secretKey.topSigned (topKeyOf e) :=
    congrFun hR.2.2.1 _
  rw [precomputedSignWithEncoding_materializePrecomputation]
  apply Signature.eq_of_fields
  · rfl
  · funext chain
    refine (Concrete.CacheReplay.signWithEncoding_chainValue_eq_keygenChainValueTable v.keyResult
      hleftKey v.cache le_rfl e ρ encoding chain).trans ?_
    change _ = (revealed (chain, .inl e, encoding chain)).getD 0
    rw [hrev _ (List.mem_append_left _ (by simp)), Option.getD_some, ← htable]
    rfl
  · exact hR.2.2.2.1 e
  · apply LayerSignature.eq_of_fields
    · change (Concrete.CacheReplay.topPartFromCache v.cache v.secretKey (topKeyOf e)).randomness =
        (Concrete.CacheReplay.topPartFromCache r.view.cache r.view.secretKey
          (topKeyOf e)).randomness
      simp only [Concrete.CacheReplay.topPartFromCache, hTop]
      rcases r.view.secretKey.topSigned (topKeyOf e) with _ | ⟨_, _⟩ <;> rfl
    · funext chain
      change (Concrete.CacheReplay.topPartFromCache v.cache v.secretKey (topKeyOf e)).chainValue
          chain = match r.view.secretKey.topSigned (topKeyOf e) with
        | some (_, topEncoding) =>
            (revealed (chain, .inr (topKeyOf e), topEncoding chain)).getD 0
        | none => 0
      cases hsigned : r.view.secretKey.topSigned (topKeyOf e) with
      | none => simp [Concrete.CacheReplay.topPartFromCache, hTop, hsigned]
      | some signed =>
          obtain ⟨topRandomness, topEncoding⟩ := signed
          refine (Concrete.CacheReplay.topPartFromCache_chainValue_eq_keygenChainValueTable
            v.keyResult hleftKey v.cache le_rfl _ topRandomness topEncoding (hTop.trans hsigned)
            chain).trans ?_
          have hmem : (chain, Sum.inr (topKeyOf e), topEncoding chain) ∈
              rightSignIndices r e encoding := by
            unfold rightSignIndices
            rw [hsigned]
            exact List.mem_append_right _ (by simp)
          simp only
          rw [hrev _ hmem, Option.getD_some, ← htable]
          rfl
    · change (Concrete.CacheReplay.topPartFromCache v.cache v.secretKey (topKeyOf e)).authPath =
        (Concrete.CacheReplay.topPartFromCache r.view.cache r.view.secretKey (topKeyOf e)).authPath
      simp only [Concrete.CacheReplay.topPartFromCache, hTop]
      cases r.view.secretKey.topSigned (topKeyOf e) with
      | none => rfl
      | some signed => exact funext (hR.2.2.2.2 (topKeyOf e))

/-- `SignatureAgrees` holds. -/
theorem signatureAgrees : SignatureAgrees :=
  fun v table r revealed e ρ encoding hrel hv _ _ hrev =>
    signature_eq_rightSignature v table r revealed e ρ encoding hrel hv hrev

/-- `TreeDataAgrees` holds. -/
theorem treeDataAgrees : TreeDataAgrees := by
  intro v table r revealed b signed d hrel hv hr hsigned hrev hseed hroot hsig hends
  obtain ⟨topRandomness, topEncoding⟩ := signed
  have hR := hrel.1.1.1
  have hvt : v.table = table := hR.1
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult v hv
  have htable : globalKeygenChainValueTable v.cache v.secretKey = table := by
    rw [trajectoryProgrammedGlobalChainKeygen_support_table v hv, hvt]
  have hTop : v.secretKey.topSigned b = some (topRandomness, topEncoding) :=
    (congrFun hR.2.2.1 b).trans hsigned
  have hmem := mem_treeReleaseIndices r.view.secretKey b topRandomness topEncoding hsigned
  obtain ⟨chainEnds, root, topSignature, topSeed⟩ := d
  unfold rightTreeData
  simp only [TreeData.mk.injEq]
  refine ⟨?_, ?_, ?_, hseed⟩
  · refine Vector.ext fun k hk => Vector.ext fun i hi => ?_
    have h := hends ⟨k, hk⟩ ⟨i, hi⟩
    simp only [Vector.getElem_ofFn, ofChains]
    rw [hrev _ ((hmem _).2 (Or.inr ⟨⟨k, hk⟩, rfl, rfl⟩)), Option.getD_some, ← hvt]
    exact (ofDigest_toDigest _).symm.trans (congrArg ofDigest h)
  · rw [← bottomRoot_eq_of_stableRelation v table r hrel hv hr b, ← hroot, ofDigest_toDigest]
  · rw [← ofLayerSig_toLayerSig topSignature, hsig, topPart_materializePrecomputation]
    congr 1
    apply LayerSignature.eq_of_fields
    · simp only [Concrete.CacheReplay.topPartFromCache, hTop, hsigned]
    · funext chain
      refine (Concrete.CacheReplay.topPartFromCache_chainValue_eq_keygenChainValueTable
        v.keyResult hleftKey v.cache le_rfl b _ _ hTop chain).trans ?_
      change _ = (revealed (chain, .inr b, topEncoding chain)).getD 0
      rw [hrev _ ((hmem _).2 (Or.inl ⟨_, _, hsigned, rfl, le_rfl⟩)), Option.getD_some, ← htable]
      rfl
    · simp only [Concrete.CacheReplay.topPartFromCache, hTop, hsigned]
      exact funext (hR.2.2.2.2 b)

/-- The adaptive step couples, with no hypothesis. -/
theorem rightStepCouplingLedger : RightStepCouplingLedger :=
  rightStepCouplingLedger_of_agrees treeDataAgrees signatureAgrees

end LeanXmssStaged.CappedChain

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointClassifyBottom

/-!
# Proofs: the bottom bad events of an accepted verification are fresh structural collisions

The verification caches the forged chain walks, the forged leaf and the forged path nodes.
Key generation caches the honest inputs, and a forged input other than the honest one is fresh.
The collisions are the bottom forms of `CappedTop.topBadEvent_afterKeygen`, with the arguments of
`chainCollision_afterKeygen_orientation`, `leafCollision_afterKeygen_orientation` and
`merkleCollision_afterKeygen_orientation` at any final cache.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (CappedLeaf.adaptiveFreshDigestCollisionWith_of_leafCollision
    CappedMerkle.keygenMerkleTargetInput CappedMerkle.keygenMerkleTargetInput_merkleInput
    CappedMerkle.pathNode_succ_lt CappedSuffix.adaptiveFreshDigestCollisionWith_of_chainCollision
    CappedTop.ForgedStepCollision CappedTop.forgedStepCollision_of_backward
    CappedTop.forgedStepCollision_of_suffix ChainIndex ChainStep Concrete.CacheReplay.leafAt
    Concrete.CacheReplay.leafHash_recovered_signWithEncoding Concrete.CacheReplay.oneTimePublicKey
    Concrete.CacheReplay.pairAt_authenticationPath Concrete.CacheReplay.pathNode
    Concrete.CacheReplay.randomOracle_cache_le
    Concrete.CacheReplay.recoveredEndpoints_signWithEncoding Concrete.CacheReplay.signWithEncoding
    Concrete.CacheReplay.treeNode
    Concrete.CacheReplay.verify_true_chain_query_cached_as_in_largerCache
    Concrete.CacheReplay.verify_true_leaf_query_cached_in_largerCache
    Concrete.CacheReplay.verify_true_merkle_query_cached_as_in_largerCache
    Concrete.CacheView.chainInput Concrete.CacheView.chainStep Concrete.CacheView.chainStep_eq
    Concrete.CacheView.encodingHash Concrete.CacheView.leafHash Concrete.CacheView.leafInput
    Concrete.CacheView.merkleHash Concrete.CacheView.merkleInput Concrete.CacheView.nodeAt
    Concrete.CacheView.nodeAt_bottom Concrete.CacheView.nodeInput
    Concrete.CacheView.nodeInput_bottom Concrete.childNode Concrete.erasePrecomputation
    Concrete.keygen Concrete.keygen_cache_has_leafInput
    Concrete.keygen_cache_leafInput_eq_none_of_ne Concrete.keygen_oneTimePublicKey_eq_of_cache_le
    Concrete.oldKeygen_support_materializedPrecomputedKeygen Concrete.precomputedKeygen
    Concrete.precomputedKeygen_cache_chainInput_eq_none_of_ne
    Concrete.precomputedKeygen_cache_forestMerkleInput_eq_none_of_ne_in_largerCache
    Concrete.precomputedKeygen_cache_has_chainInput
    Concrete.precomputedKeygen_cache_has_forestMerkleInput_in_largerCache
    Concrete.precomputedKeygen_chainWalk_eq_of_cache_le
    Concrete.precomputedKeygen_forestMerkleChildren_eq_of_cache_le
    Concrete.precomputedKeygen_support_oldKeygen Concrete.verify Digest Encoding HashOutput
    HashSpec LeafIndex Merkle.CollidesAt Merkle.CollidesAt.pairs Merkle.pairAt MerkleLevel Message
    PublicKey Randomness Rom.AdaptiveFreshDigestCollisionWith SecretKey Signature
    TargetSum.decodeDigest Wots.HasLeafCollision
    Wots.backwardWitness_eq_honest_or_hasStepCollision Wots.walk
    adaptiveFreshChainCollision_implies_structural adaptiveFreshLeafCollision_implies_structural
    adaptiveFreshMerkleCollision_implies_structural chainLength keygenChainTargetInput
    keygenLeafTargetInput keygenStructuralTargetInput recoveredEndpoints romImpl)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The target maps read the parameter and the chain starts -/

theorem keygenChainTargetInput_congr {sk sk' : SecretKey} (cache : QueryCache HashSpec)
    (hparameter : sk.parameter = sk'.parameter) (hstart : sk.chainStart = sk'.chainStart) :
    keygenChainTargetInput sk cache = keygenChainTargetInput sk' cache := by
  unfold keygenChainTargetInput
  rw [hparameter, hstart]

theorem keygenLeafTargetInput_congr {sk sk' : SecretKey} (cache : QueryCache HashSpec)
    (hparameter : sk.parameter = sk'.parameter) (hstart : sk.chainStart = sk'.chainStart) :
    keygenLeafTargetInput sk cache = keygenLeafTargetInput sk' cache := by
  unfold keygenLeafTargetInput
  rw [hparameter, hstart]

theorem keygenMerkleTargetInput_congr {sk sk' : SecretKey} (cache : QueryCache HashSpec)
    (hparameter : sk.parameter = sk'.parameter) (hstart : sk.chainStart = sk'.chainStart) :
    CappedMerkle.keygenMerkleTargetInput sk cache =
      CappedMerkle.keygenMerkleTargetInput sk' cache := by
  unfold CappedMerkle.keygenMerkleTargetInput
  rw [hparameter, hstart]

/-! ## The collisions after key generation -/

section Collisions

variable (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
  (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
  (finalCache : QueryCache HashSpec) (hle : keyResult.2 ≤ finalCache)

include hkeygen hle

/-- A cached bottom chain step that collides with the honest one at its address. -/
theorem bottomChainCollision_afterKeygen
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep) (forgedValue : Digest)
    (forgedOutput : HashOutput)
    (hforgedCached : finalCache
      (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain step forgedValue) =
        some forgedOutput)
    (hne : forgedValue ≠ Wots.walk
      (Concrete.CacheView.chainStep finalCache keyResult.1.2.parameter leafIndex chain)
      0 step.val (keyResult.1.2.chainStart leafIndex chain))
    (hstepCollision : Concrete.CacheView.chainStep finalCache keyResult.1.2.parameter leafIndex
        chain step.val forgedValue =
      Concrete.CacheView.chainStep finalCache keyResult.1.2.parameter leafIndex chain step.val
        (Wots.walk (Concrete.CacheView.chainStep finalCache keyResult.1.2.parameter leafIndex
          chain) 0 step.val (keyResult.1.2.chainStart leafIndex chain))) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (keygenChainTargetInput keyResult.1.2 keyResult.2) := by
  have hstable := Concrete.precomputedKeygen_chainWalk_eq_of_cache_le keyResult hkeygen
    finalCache hle leafIndex chain step.val (Nat.le_of_lt step.isLt)
  obtain ⟨honestOutput, hhonestCached⟩ :=
    Concrete.precomputedKeygen_cache_has_chainInput keyResult hkeygen leafIndex chain step
  have hforgedInitial := Concrete.precomputedKeygen_cache_chainInput_eq_none_of_ne
    keyResult hkeygen leafIndex chain step forgedValue (fun heq => hne (heq.trans hstable))
  have hcollision := hstepCollision
  rw [← hstable] at hcollision
  rw [Concrete.CacheView.chainStep_eq _ _ _ _ _ _ step.isLt,
    Concrete.CacheView.chainStep_eq _ _ _ _ _ _ step.isLt] at hcollision
  exact CappedSuffix.adaptiveFreshDigestCollisionWith_of_chainCollision keyResult.1.2
    keyResult.2 finalCache leafIndex chain step forgedValue forgedOutput honestOutput
    hforgedCached hforgedInitial hhonestCached hcollision

/-- A cached bottom leaf that collides with the honest one of its leaf index. -/
theorem bottomLeafCollision_afterKeygen
    (leafIndex : LeafIndex) (forgedEndpoints : ChainIndex → Digest) (forgedOutput : HashOutput)
    (hforgedCached : finalCache
      (Concrete.CacheView.leafInput keyResult.1.2.parameter leafIndex forgedEndpoints) =
        some forgedOutput)
    (hleafCollision : Wots.HasLeafCollision
      (Concrete.CacheView.leafHash finalCache keyResult.1.2.parameter leafIndex)
      forgedEndpoints
      (Concrete.CacheReplay.oneTimePublicKey finalCache keyResult.1.2.parameter
        keyResult.1.2.chainStart leafIndex)) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (keygenLeafTargetInput keyResult.1.2 keyResult.2) := by
  -- Name the old key result as a variable: the kernel would unfold a local definition of it.
  obtain ⟨oldKeyResult, holdKeygen, hold⟩ : ∃ oldKeyResult : (PublicKey × SecretKey) ×
      QueryCache HashSpec, oldKeyResult ∈ support ((simulateQ romImpl Concrete.keygen).run ∅) ∧
      oldKeyResult = ((keyResult.1.1, Concrete.erasePrecomputation keyResult.1.2), keyResult.2) :=
    ⟨_, Concrete.precomputedKeygen_support_oldKeygen keyResult hkeygen, rfl⟩
  have hold2 : oldKeyResult.2 = keyResult.2 := by rw [hold]
  have hold12 : oldKeyResult.1.2.parameter = keyResult.1.2.parameter := by rw [hold]; rfl
  have hold12' : oldKeyResult.1.2.chainStart = keyResult.1.2.chainStart := by rw [hold]; rfl
  have honeTimeStable := (Concrete.keygen_oneTimePublicKey_eq_of_cache_le oldKeyResult
    holdKeygen finalCache (hold2 ▸ hle) leafIndex).symm
  rw [hold2, hold12, hold12'] at honeTimeStable
  obtain ⟨honestOutput, hhonestCached⟩ :=
    Concrete.keygen_cache_has_leafInput oldKeyResult holdKeygen leafIndex
  rw [hold2, hold12, hold12'] at hhonestCached
  have hforgedInitial : keyResult.2
      (Concrete.CacheView.leafInput keyResult.1.2.parameter leafIndex forgedEndpoints) = none := by
    have h := Concrete.keygen_cache_leafInput_eq_none_of_ne oldKeyResult holdKeygen leafIndex
      forgedEndpoints
    rw [hold2, hold12, hold12'] at h
    apply h
    intro heq
    apply hleafCollision.1
    exact heq.trans honeTimeStable.symm
  -- State the honest output at its plain type: the kernel would compare its input otherwise.
  exact CappedLeaf.adaptiveFreshDigestCollisionWith_of_leafCollision keyResult.1.2 keyResult.2
    finalCache leafIndex forgedEndpoints forgedOutput (show HashOutput from honestOutput)
    hforgedCached hforgedInitial hhonestCached (hle hhonestCached) honeTimeStable
    hleafCollision.2

/-- A cached bottom node on a path that collides with the honest one at its address. -/
theorem bottomMerkleCollision_afterKeygen
    (leafIndex : LeafIndex) (level : MerkleLevel) (forged honest : Digest × Digest)
    (forgedOutput : HashOutput)
    (hforgedCached : finalCache
      (Concrete.CacheView.nodeInput keyResult.1.2.parameter .bottom level
        (leafIndex.val / 2 ^ (level.val + 1)) forged.1 forged.2) = some forgedOutput)
    (hne : forged ≠ honest)
    (heq : (Concrete.CacheView.nodeAt finalCache keyResult.1.2.parameter .bottom ⟨level.val + 1,
        leafIndex.val / 2 ^ (level.val + 1)⟩ forged.1 forged.2).run =
      (Concrete.CacheView.nodeAt finalCache keyResult.1.2.parameter .bottom ⟨level.val + 1,
        leafIndex.val / 2 ^ (level.val + 1)⟩ honest.1 honest.2).run)
    (hhonest : honest =
      (Concrete.CacheReplay.treeNode finalCache keyResult.1.2.parameter keyResult.1.2.chainStart
          level.val
          (Concrete.childNode (Concrete.CacheReplay.pathNode leafIndex (level.val + 1)) false),
        Concrete.CacheReplay.treeNode finalCache keyResult.1.2.parameter keyResult.1.2.chainStart
          level.val
          (Concrete.childNode (Concrete.CacheReplay.pathNode leafIndex (level.val + 1)) true))) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (CappedMerkle.keygenMerkleTargetInput keyResult.1.2 keyResult.2) := by
  let node := Concrete.CacheReplay.pathNode leafIndex (level.val + 1)
  have hnode := CappedMerkle.pathNode_succ_lt leafIndex level
  have hforgedInitial :=
    Concrete.precomputedKeygen_cache_forestMerkleInput_eq_none_of_ne_in_largerCache keyResult
      hkeygen finalCache hle level node hnode forged.1 forged.2
      (by rw [← hhonest]; exact hne)
  -- Key generation cached the honest children, which no later query changes.
  obtain ⟨honestOutput, hhonestCached⟩ :=
    Concrete.precomputedKeygen_cache_has_forestMerkleInput_in_largerCache keyResult hkeygen
      keyResult.2 le_rfl level node hnode
  obtain ⟨hleft, hright⟩ := Prod.mk.inj
    (Concrete.precomputedKeygen_forestMerkleChildren_eq_of_cache_le keyResult hkeygen
      finalCache hle level node hnode)
  rw [Concrete.CacheView.nodeInput_bottom] at hforgedCached
  -- The honest output is stated at its plain type, so its input is not compared.
  refine ⟨Concrete.CacheView.merkleInput keyResult.1.2.parameter level node forged.1 forged.2,
    forgedOutput, show HashOutput from honestOutput, hforgedCached, hforgedInitial, ?_, ?_⟩
  · rw [CappedMerkle.keygenMerkleTargetInput_merkleInput]
    exact hhonestCached
  · rw [CappedMerkle.keygenMerkleTargetInput_merkleInput, hleft, hright]
    rw [Concrete.CacheView.nodeAt_bottom, Concrete.CacheView.nodeAt_bottom, hhonest] at heq
    unfold Concrete.CacheView.merkleHash at heq
    exact heq

end Collisions

/-! ## The bottom events -/

section Events

variable (v : View) (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen)
  (start final : QueryCache HashSpec) (hstart : v.cache ≤ start)
  (e : LeafIndex) (m : Message) (f : Signature)
  (hverify : (true, final) ∈ support ((simulateQ randomOracle
    (Concrete.verify v.publicKey e m f : OracleComp HashSpec Bool)).run start))
  (bot : Encoding)
  (hbot : TargetSum.decodeDigest (Concrete.CacheView.encodingHash final v.secretKey.parameter e
    (m, f.randomness)) = some bot)

include hv hstart hverify hbot

/-- A forged bottom chain value whose verification walk first meets the honest walk at a step. -/
theorem bottomForgedStep_structural (chain : ChainIndex) (offset : Nat)
    (hoffset : offset < chainLength - 1 - (bot chain).val)
    (hcollision : CappedTop.ForgedStepCollision
      (fun chain => Concrete.CacheView.chainStep final v.secretKey.parameter e chain) bot
      f.chainValue (v.secretKey.chainStart e) chain offset) :
    Rom.AdaptiveFreshDigestCollisionWith v.cache final
      (keygenStructuralTargetInput v.secretKey v.cache) := by
  have hold := trajectoryProgrammedGlobalChainKeygen_support_keyResult v hv
  have hparameter : v.publicKey.parameter = v.secretKey.parameter :=
    keygen_parameter_eq v.keyResult hold
  have hfinal : v.cache ≤ final := hstart.trans
    (Concrete.CacheReplay.randomOracle_cache_le _ start (true, final) hverify)
  -- Name the materialized key result as a variable: the kernel would unfold its trees otherwise.
  obtain ⟨K, hK, hKp, hKs, hKc⟩ : ∃ K : (PublicKey × SecretKey) × QueryCache HashSpec,
      K ∈ support ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) ∧
      K.1.2.parameter = v.secretKey.parameter ∧ K.1.2.chainStart = v.secretKey.chainStart ∧
      K.2 = v.cache :=
    ⟨_, Concrete.oldKeygen_support_materializedPrecomputedKeygen v.keyResult hold, rfl, rfl, rfl⟩
  have hle : K.2 ≤ final := hKc ▸ hfinal
  -- State the output at its plain type: the kernel would compare its input otherwise.
  obtain ⟨output, hcached⟩ : ∃ output : HashOutput, final (Concrete.CacheView.chainInput
      v.publicKey.parameter e chain ⟨(bot chain).val + offset, by omega⟩ (Wots.walk
        (Concrete.CacheView.chainStep final v.publicKey.parameter e chain) (bot chain).val offset
        (f.chainValue chain))) = some output := by
    obtain ⟨output, hcached⟩ :=
      Concrete.CacheReplay.verify_true_chain_query_cached_as_in_largerCache v.publicKey e m f bot
        chain offset hoffset start final final hverify (by rw [hparameter]; exact hbot) le_rfl
    exact ⟨show HashOutput from output, hcached⟩
  rw [hparameter.trans hKp.symm] at hcached
  obtain ⟨hne, hstep⟩ := hcollision
  rw [← hKp, ← hKs] at hne hstep
  have h := bottomChainCollision_afterKeygen K hK final hle e chain
    ⟨(bot chain).val + offset, by omega⟩ _ output hcached hne hstep
  rw [keygenChainTargetInput_congr (sk' := v.secretKey) _ hKp hKs, hKc] at h
  exact adaptiveFreshChainCollision_implies_structural _ _ _ h

/-- A forged bottom leaf that collides with the honest one. -/
theorem bottomLeaf_structural
    (hcollision : Wots.HasLeafCollision (Concrete.CacheView.leafHash final v.secretKey.parameter e)
      (recoveredEndpoints (fun chain => Concrete.CacheView.chainStep final v.secretKey.parameter e
        chain) bot f.chainValue)
      (Concrete.CacheReplay.oneTimePublicKey final v.secretKey.parameter v.secretKey.chainStart
        e)) :
    Rom.AdaptiveFreshDigestCollisionWith v.cache final
      (keygenStructuralTargetInput v.secretKey v.cache) := by
  have hold := trajectoryProgrammedGlobalChainKeygen_support_keyResult v hv
  have hparameter : v.publicKey.parameter = v.secretKey.parameter :=
    keygen_parameter_eq v.keyResult hold
  have hfinal : v.cache ≤ final := hstart.trans
    (Concrete.CacheReplay.randomOracle_cache_le _ start (true, final) hverify)
  -- Name the materialized key result as a variable: the kernel would unfold its trees otherwise.
  obtain ⟨K, hK, hKp, hKs, hKc⟩ : ∃ K : (PublicKey × SecretKey) × QueryCache HashSpec,
      K ∈ support ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) ∧
      K.1.2.parameter = v.secretKey.parameter ∧ K.1.2.chainStart = v.secretKey.chainStart ∧
      K.2 = v.cache :=
    ⟨_, Concrete.oldKeygen_support_materializedPrecomputedKeygen v.keyResult hold, rfl, rfl, rfl⟩
  have hle : K.2 ≤ final := hKc ▸ hfinal
  -- State the output at its plain type: the kernel would compare its input otherwise.
  obtain ⟨output, hcached⟩ : ∃ output : HashOutput, final (Concrete.CacheView.leafInput
      v.publicKey.parameter e (recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep final v.publicKey.parameter e chain) bot
        f.chainValue)) = some output := by
    obtain ⟨encoding, output, hdecode, hcached⟩ :=
      Concrete.CacheReplay.verify_true_leaf_query_cached_in_largerCache v.publicKey e m f start
        final final hverify le_rfl
    rw [hparameter] at hdecode
    rw [Option.some.inj (hdecode.symm.trans hbot)] at hcached
    exact ⟨show HashOutput from output, hcached⟩
  rw [hparameter.trans hKp.symm] at hcached
  rw [← hKp, ← hKs] at hcollision
  have h := bottomLeafCollision_afterKeygen K hK final hle e _ output hcached hcollision
  rw [keygenLeafTargetInput_congr (sk' := v.secretKey) _ hKp hKs, hKc] at h
  exact adaptiveFreshLeafCollision_implies_structural _ _ _ h

/-- A forged bottom path that collides with an honest path. -/
theorem bottomPath_structural (rand : Randomness) (x : Encoding) (level : MerkleLevel)
    (hcollision : Merkle.CollidesAt (Concrete.CacheView.nodeAt final v.secretKey.parameter .bottom)
      e.val f.authPath (Concrete.CacheReplay.signWithEncoding final v.secretKey e rand x).authPath
      (Concrete.CacheView.leafHash final v.secretKey.parameter e
        (recoveredEndpoints (fun chain => Concrete.CacheView.chainStep final v.secretKey.parameter
          e chain) bot f.chainValue))
      (Concrete.CacheReplay.leafAt final v.secretKey.parameter v.secretKey.chainStart e)
      (level.val + 1)) :
    Rom.AdaptiveFreshDigestCollisionWith v.cache final
      (keygenStructuralTargetInput v.secretKey v.cache) := by
  have hold := trajectoryProgrammedGlobalChainKeygen_support_keyResult v hv
  have hparameter : v.publicKey.parameter = v.secretKey.parameter :=
    keygen_parameter_eq v.keyResult hold
  have hfinal : v.cache ≤ final := hstart.trans
    (Concrete.CacheReplay.randomOracle_cache_le _ start (true, final) hverify)
  -- Name the materialized key result as a variable: the kernel would unfold its trees otherwise.
  obtain ⟨K, hK, hKp, hKs, hKc⟩ : ∃ K : (PublicKey × SecretKey) × QueryCache HashSpec,
      K ∈ support ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) ∧
      K.1.2.parameter = v.secretKey.parameter ∧ K.1.2.chainStart = v.secretKey.chainStart ∧
      K.2 = v.cache :=
    ⟨_, Concrete.oldKeygen_support_materializedPrecomputedKeygen v.keyResult hold, rfl, rfl, rfl⟩
  have hle : K.2 ≤ final := hKc ▸ hfinal
  obtain ⟨hne, heq⟩ := Merkle.CollidesAt.pairs _ hcollision
  rw [EthLib.Cryptography.Merkle.Position.ancestor_mk_zero] at heq
  -- State the output at its plain type: the kernel would compare its input otherwise.
  obtain ⟨output, hcached⟩ : ∃ output : HashOutput, final (Concrete.CacheView.nodeInput
      v.publicKey.parameter .bottom level (e.val / 2 ^ (level.val + 1))
      (Merkle.pairAt (Concrete.CacheView.nodeAt final v.publicKey.parameter .bottom) e.val
        f.authPath (Concrete.CacheView.leafHash final v.publicKey.parameter e (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep final v.publicKey.parameter e chain) bot
          f.chainValue)) level).1
      (Merkle.pairAt (Concrete.CacheView.nodeAt final v.publicKey.parameter .bottom) e.val
        f.authPath (Concrete.CacheView.leafHash final v.publicKey.parameter e (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep final v.publicKey.parameter e chain) bot
          f.chainValue)) level).2) = some output := by
    obtain ⟨output, hcached⟩ :=
      Concrete.CacheReplay.verify_true_merkle_query_cached_as_in_largerCache v.publicKey e m f bot
        level start final final hverify (by rw [hparameter]; exact hbot) le_rfl
    exact ⟨show HashOutput from output, hcached⟩
  rw [hparameter.trans hKp.symm] at hcached
  have hhonest := Concrete.CacheReplay.pairAt_authenticationPath final v.secretKey e rand x level
  rw [← hKp, ← hKs] at hne heq
  rw [← hKp, ← hKs] at hhonest
  rw [hhonest] at hne heq
  have h := bottomMerkleCollision_afterKeygen K hK final hle e level _ _ output hcached hne heq rfl
  rw [keygenMerkleTargetInput_congr (sk' := v.secretKey) _ hKp hKs, hKc] at h
  exact adaptiveFreshMerkleCollision_implies_structural _ _ _ h

end Events

/-- `BottomStructural` holds. -/
theorem bottomStructural : BottomStructural := by
  intro v hv start final hstart e m f hverify bot hbot p
  have hstep := bottomForgedStep_structural v hv start final hstart e m f hverify bot hbot
  have hleaf := bottomLeaf_structural v hv start final hstart e m f hverify bot hbot
  have hpath := bottomPath_structural v hv start final hstart e m f hverify bot hbot
  refine ⟨fun hvalid ev hne hev => ?_, fun m' rand x hx ev hne hchain hev => ?_⟩
  · -- A fresh-leaf-index event.
    cases ev with
    | encoding => exact hev.elim
    | chain i => exact absurd rfl (hne i)
    | suffixCollision slot =>
        obtain ⟨position, -, hsuffix⟩ := hev
        obtain ⟨chain, offset, hoffset, hcollision⟩ :=
          CappedTop.forgedStepCollision_of_suffix _ _ _ _ _ position hsuffix
        exact hstep chain offset hoffset hcollision
    | leaf => exact hleaf hev
    | merkle level => exact hpath f.randomness bot level hev
  · -- An event against an honest signature at the same leaf index.
    cases ev with
    | encoding => exact absurd rfl hne
    | chain i =>
        rcases Wots.backwardWitness_eq_honest_or_hasStepCollision _ x bot _ f.chainValue
            (v.secretKey.chainStart e) i rfl hev with hhonest | hcollision
        · exact absurd hhonest (hchain i rfl)
        · obtain ⟨offset, hoffset, hcollision⟩ :=
            CappedTop.forgedStepCollision_of_backward _ _ _ _ _ i hev.1 hcollision
          exact hstep i offset hoffset hcollision
    | suffixCollision slot =>
        obtain ⟨position, -, hsuffix⟩ := hev
        obtain ⟨chain, offset, hoffset, hcollision⟩ :=
          CappedTop.forgedStepCollision_of_suffix _ _ _ _ _ position hsuffix
        exact hstep chain offset hoffset hcollision
    | leaf =>
        have hevent := hev
        change Wots.HasLeafCollision _ _ (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep final p e chain) x
          (Concrete.CacheReplay.signWithEncoding final v.secretKey e rand x).chainValue) at hevent
        rw [Concrete.CacheReplay.recoveredEndpoints_signWithEncoding] at hevent
        exact hleaf hevent
    | merkle level =>
        refine hpath rand x level ?_
        have hevent := hev
        change Merkle.CollidesAt _ _ _ _ _ (Concrete.CacheView.leafHash final p e
          (recoveredEndpoints (fun chain => Concrete.CacheView.chainStep final p e chain) x
            (Concrete.CacheReplay.signWithEncoding final v.secretKey e rand x).chainValue)) _
          at hevent
        rwa [Concrete.CacheReplay.leafHash_recovered_signWithEncoding] at hevent

/-! ## The classification -/

/-- Each winning signature of the prepared run is classified, for each start law of `Starts`. -/
theorem classifiesPrepared_of_starts (j : StartLaw) (hj : Starts j) : ClassifiesPrepared j :=
  classifiesPrepared_of_bottomHonestTop (bottomHonestTop bottomStructural) j hj

end LeanXmssStaged.CappedChain

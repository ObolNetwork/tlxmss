module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSteps

/-!
# Proofs: a winning signature of the prepared run has its postcondition

An accepted verification leaves both encoding inputs in its final cache. The top check gives the
honest top part or a hidden top event. For a top chain event, the forged value can equal the
key-generation table at a coordinate outside the release record. Else the final cache contains a
fresh collision at a top target.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (CappedTop.keygenTopTargetInput CappedTop.topBadEvent_afterKeygen
    Concrete.CacheReplay.TopQueriesCached
    Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
    Concrete.CacheReplay.eval_honestKeygen Concrete.CacheReplay.publicKeyFromCache
    Concrete.CacheReplay.publicKey_eq_publicKeyFromCache
    Concrete.CacheReplay.randomOracle_cache_le Concrete.CacheReplay.topPartFromCache
    Concrete.CacheReplay.topSignFrom_decode_of_eval
    Concrete.CacheReplay.verifyFromCache_eq_of_mem_support
    Concrete.CacheReplay.verifyTop_true_queries_cached
    Concrete.CacheReplay.verify_true_verifyTop_run Concrete.CacheView.encodingHash
    Concrete.CacheView.keyChainStep_inr Concrete.CacheView.topChainStep
    Concrete.CacheView.topEncodingHash Concrete.bottomRoot Concrete.keygen
    Concrete.keygen_chainWalk_eq_of_cache_le Concrete.keygen_support_rootTree
    Concrete.oldKeygen_support_materializedPrecomputedKeygen Concrete.verify
    Concrete.verifyFromCache_eq_true_iff Concrete.verifyTopFromCache
    Concrete.verifyTopFromCache_eq_true_iff HashSpec LeafIndex Message PublicKey
    Rom.AdaptiveFreshDigestCollisionWith SecretKey SecretKey.keyChainStart_inr
    SecretKey.withoutPrecomputation Signature TargetSum.decodeDigest Wots.signChain
    keygenChainValueTable romImpl signingAttemptLimit topKeyOf xmssRom_cache_le)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## Key generation in a larger cache -/

/-- A larger cache than the cache of key generation replays the public key and decodes each top
signature on its bottom root. -/
theorem keygen_publicKey_topSigned_of_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support ((simulateQ romImpl Concrete.keygen).run ∅))
    (larger : QueryCache HashSpec) (hle : keyResult.2 ≤ larger) :
    keyResult.1.1 = Concrete.CacheReplay.publicKeyFromCache larger keyResult.1.2 ∧
      ∀ key randomness encoding, keyResult.1.2.topSigned key = some (randomness, encoding) →
        TargetSum.decodeDigest (Concrete.CacheView.topEncodingHash larger keyResult.1.2.parameter
          key (Concrete.bottomRoot larger keyResult.1.2 key, randomness)) = some encoding := by
  obtain ⟨parameter, secret, topSecret, topBase, result, hkey, hrun⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  have heval := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support _ ∅ keyResult.2
    larger result hrun hle
  rw [Concrete.CacheReplay.eval_honestKeygen] at heval
  rw [hkey]
  refine ⟨Concrete.CacheReplay.publicKey_eq_publicKeyFromCache larger
    (SecretKey.withoutPrecomputation parameter secret topSecret result.2) _
    (congrArg Prod.fst heval).symm, fun key randomness encoding hsigned => ?_⟩
  have hkey' := congrFun (congrArg Prod.snd heval) key
  simp only at hkey'
  change result.2 key = _ at hsigned
  rw [hsigned] at hkey'
  exact Concrete.CacheReplay.topSignFrom_decode_of_eval larger _ key _ (topBase key)
    signingAttemptLimit 0 randomness encoding hkey'

/-! ## An accepted verification -/

/-- An accepted verification gives the postcondition of a win, for a view of key generation
whose cache is in the cache before the verification. -/
theorem winPost_of_verify (v : View) (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen)
    (start final : QueryCache HashSpec) (hstart : v.cache ≤ start) (log : StagedLog)
    (e : LeafIndex) (m : Message) (f : Signature)
    (hverify : (true, final) ∈ support ((simulateQ randomOracle
      (Concrete.verify v.publicKey e m f : OracleComp HashSpec Bool)).run start)) :
    let p := v.secretKey.parameter
    let b := topKeyOf e
    ∃ bot enc, TargetSum.decodeDigest (Concrete.CacheView.encodingHash final p e
      (m, f.randomness)) = some bot ∧
      let root := forgedBottomRoot final p e bot f
      TargetSum.decodeDigest (Concrete.CacheView.topEncodingHash final p b
        (root, f.top.randomness)) = some enc ∧
      ((root = Concrete.bottomRoot final v.secretKey b ∧
        f.top = Concrete.CacheReplay.topPartFromCache final v.secretKey b ∧
        (v.secretKey.topSigned b).isSome) ∨
        ∃ ev, TopHiddenBadEventOccurs final v.secretKey b root f.top enc ev) ∧
      ∀ i, TopHiddenBadEventOccurs final v.secretKey b root f.top enc (.chain i) →
        (BelowEnd (enc i) ∧ f.top.chainValue i = v.table (i, .inr b, enc i) ∧
          ¬ Released final v.secretKey log (i, .inr b, enc i)) ∨
        Rom.AdaptiveFreshDigestCollisionWith v.cache final
          (CappedTop.keygenTopTargetInput v.secretKey v.cache) := by
  intro p b
  have hold := trajectoryProgrammedGlobalChainKeygen_support_keyResult v hv
  have hparameter : v.publicKey.parameter = p := keygen_parameter_eq v.keyResult hold
  have hfinal : v.cache ≤ final := hstart.trans
    (Concrete.CacheReplay.randomOracle_cache_le _ start (true, final) hverify)
  obtain ⟨hpk, htopSigned⟩ := keygen_publicKey_topSigned_of_le v.keyResult hold final hfinal
  change v.publicKey = Concrete.CacheReplay.publicKeyFromCache final v.secretKey at hpk
  have haccept := Concrete.CacheReplay.verifyFromCache_eq_of_mem_support v.publicKey e m f start
    final true hverify
  obtain ⟨bot, hbot, htop⟩ := (Concrete.verifyFromCache_eq_true_iff _ _ _ _ _).mp haccept
  obtain ⟨topCache, htopRun⟩ := Concrete.CacheReplay.verify_true_verifyTop_run v.publicKey e m f
    bot start final final hverify hbot le_rfl
  have hcached := Concrete.CacheReplay.verifyTop_true_queries_cached v.publicKey _ _ _ topCache
    final final htopRun le_rfl
  rw [hparameter] at hbot htop hcached
  change Concrete.verifyTopFromCache final v.publicKey b (forgedBottomRoot final p e bot f) f.top =
    true at htop
  change Concrete.CacheReplay.TopQueriesCached final p b (forgedBottomRoot final p e bot f)
    f.top at hcached
  obtain ⟨enc, henc, -⟩ := (Concrete.verifyTopFromCache_eq_true_iff _ _ _ _ _).mp htop
  rw [hparameter] at henc
  rw [hpk] at htop
  refine ⟨bot, enc, hbot, henc, ?_, fun i hev => ?_⟩
  · rcases topHiddenBadEventOrHonest final v.secretKey htopSigned b _ f.top htop with
      ⟨enc', ev, hdecode, hev⟩ | hhonest
    · cases Option.some.inj (hdecode.symm.trans henc)
      exact Or.inr ⟨ev, hev⟩
    · exact Or.inl hhonest
  by_cases hvalue : f.top.chainValue i = Wots.signChain
      (Concrete.CacheView.topChainStep final p b i) (enc i) (v.secretKey.topChainStart b i)
  · obtain ⟨hbelow, hnot⟩ := topOriginExclusion final final v.secretKey log b _ f.top enc i hev
    refine Or.inl ⟨hbelow, ?_, hnot⟩
    have hwalk := Concrete.keygen_chainWalk_eq_of_cache_le _ hold final hfinal (.inr b) i
      (enc i).val (Nat.le_pred_of_lt (enc i).isLt)
    rw [hvalue, ← trajectoryProgrammedGlobalChainKeygen_support_table v hv]
    unfold globalKeygenChainValueTable keygenChainValueTable
    simp only [Concrete.CacheView.keyChainStep_inr, SecretKey.keyChainStart_inr] at hwalk ⊢
    exact hwalk.symm
  · refine Or.inr ?_
    unfold TopHiddenBadEventOccurs at hev
    cases hsigned : v.secretKey.topSigned b with
    | none =>
        rw [hsigned] at hev
        obtain ⟨_, -, hfresh⟩ := hev
        exact absurd hfresh hvalue
    | some signed =>
        rw [hsigned] at hev
        exact CappedTop.topBadEvent_afterKeygen _
          (Concrete.oldKeygen_support_materializedPrecomputedKeygen v.keyResult hold) final hfinal
          _ rfl b _ f.top enc hcached henc (.chain i) hev fun _ h => by
            cases h
            exact hvalue

/-! ## The prepared run -/

/-- The check of a forged signature is the verification of the model in the random oracle. -/
theorem verifyWith_eq_verify (v : View) (pk : PublicKeyA)
    (hpk : pk.publicKey = ofPublicKey v.publicKey) (message : Xmss.Message) (s : Xmss.Signature) :
    (Xmss.verifyWith Xmss.Unforgeability.H pk.publicKey message s : OracleComp HashSpec Bool) =
      Concrete.verify v.publicKey (toLeafIndex s.leafIndex) (toMessage message)
        (toSignature s) := by
  rw [← verifyWith_queryH, ofMessage_toMessage, ofSignature_toSignature, ← hpk]

end LeanXmssStaged.CappedChain

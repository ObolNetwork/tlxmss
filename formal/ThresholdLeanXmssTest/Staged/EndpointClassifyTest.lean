module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointClassifyRun

/-!
# Proofs: a signer that lowers one chain value breaks the signed source state

At a successful decode, replacing one component by a digest different from the model value
violates `SignReplyMatches`.
Logging that reply violates `SignedSource`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (ChainIndex Concrete.CacheView.encodingHash Concrete.materializePrecomputation
    Concrete.precomputedSignWithEncoding Digest Encoding HashSpec Signature TargetSum.decodeDigest)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- A reply that replaces one chain value of the honest signature by another value does not match
the model key. -/
theorem not_signReplyMatches_lowered (v : View) (c : QueryCache HashSpec) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (t : Xmss.Signature) (x : Encoding)
    (hx : TargetSum.decodeDigest (Concrete.CacheView.encodingHash c v.secretKey.parameter
      (toLeafIndex e) (toMessage m, (toSignature t).randomness)) = some x)
    (i : ChainIndex) (lowered : Digest)
    (hlowered : toSignature t = replaceSignatureChainValue (Concrete.precomputedSignWithEncoding
      (Concrete.materializePrecomputation v.cache v.secretKey) (toLeafIndex e)
      (toSignature t).randomness x) i lowered)
    (hmoves : lowered ≠ (Concrete.materializePrecomputation v.cache v.secretKey).chainValue
      (toLeafIndex e) i (x i)) :
    ¬ SignReplyMatches v c e m (some (.signature t)) := by
  intro h
  obtain ⟨-, -, encoding, hdecode, hsignature⟩ := h t rfl
  cases Option.some.inj (hdecode.symm.trans hx)
  apply hmoves
  have hvalue := congrArg (fun signature : Signature => signature.chainValue i)
    (hlowered.symm.trans hsignature)
  simpa [replaceSignatureChainValue, Concrete.precomputedSignWithEncoding] using hvalue

/-- The lowered reply in the log breaks the signed source state, at each cache. -/
theorem not_signedSource_lowered (v : View) (pk : PublicKeyA) (initial st : StateE)
    (c : QueryCache HashSpec) (l : SLog) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (t : Xmss.Signature) (x : Encoding)
    (hx : TargetSum.decodeDigest (Concrete.CacheView.encodingHash c v.secretKey.parameter
      (toLeafIndex e) (toMessage m, (toSignature t).randomness)) = some x)
    (i : ChainIndex) (lowered : Digest)
    (hlowered : toSignature t = replaceSignatureChainValue (Concrete.precomputedSignWithEncoding
      (Concrete.materializePrecomputation v.cache v.secretKey) (toLeafIndex e)
      (toSignature t).randomness x) i lowered)
    (hmoves : lowered ≠ (Concrete.materializePrecomputation v.cache v.secretKey).chainValue
      (toLeafIndex e) i (x i)) :
    ¬ SignedSource v pk initial st c (l ++ [⟨.sign e m, some (.signature t)⟩]) := fun h =>
  not_signReplyMatches_lowered v c e m t x hx i lowered hlowered hmoves
    (h.2 e m t (List.mem_append_right _ (List.mem_singleton.mpr rfl)))

end LeanXmssStaged.CappedChain

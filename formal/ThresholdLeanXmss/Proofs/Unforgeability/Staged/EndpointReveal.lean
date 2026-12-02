module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.ForgeryCases
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.ChainHiddenTable
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.TreeCacheVocabulary

/-!
# Proofs: a forgery needs a chain value below the chain end

The staged scheme publishes the end of every chain.

A valid codeword has a digit below the end, because its digit sum `106` is below `58 * 3`.

This file classifies a forgery with a chain event below the end, so the charged value is no end.
-/

@[expose] public section

open OracleSpec
open EthLib.Cryptography

namespace LeanXmssStaged

open XmssSecurity (BadEvent ChainIndex ChainValueIndex Concrete.CacheView.encodingHash Digest
    Digit Encoding FreshLeafIndexBadEventOccurs GameOutcome HashSpec Merkle.samePath_or_collidesAt
    ReturnedChainValueIndex SecretKey SignRequest Signature SigningSpec SigningTranscript.Returned
    TargetSum.Valid TargetSum.decodeDigest TargetSum.enumerateSuffixPositions
    TargetSum.verificationWork TargetSum.verificationWork_eq WinningOutcomeBadEventOccurs
    Wots.IsFreshChainValueAt Wots.eq_or_hasLeafCollision Wots.publicChain chainEndpointDigit
    chainLength mem_returnedChainValueIndices_iff recoveredEndpoints treeHeight winternitzBits)

/-- A valid codeword has a digit below the chain end. -/
theorem TargetSum.exists_digit_lt_end (encoding : Encoding) (hvalid : TargetSum.Valid encoding) :
    ∃ i, (encoding i).val < chainLength - 1 := by
  -- The verifier walks `68` chain steps in total, so one chain has a step left.
  have hwork := TargetSum.verificationWork_eq encoding hvalid
  by_contra hnone
  push Not at hnone
  have hzero : TargetSum.verificationWork encoding = 0 := by
    unfold TargetSum.verificationWork
    exact Finset.sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hnone i)
  rw [hzero] at hwork
  exact absurd hwork (by decide)

/-- A chain position below the end of the chain. -/
def BelowEnd (digit : Digit) : Prop := digit.val < chainLength - 1

theorem BelowEnd.ne_end {digit : Digit} (h : BelowEnd digit) : digit ≠ chainEndpointDigit := by
  intro heq
  rw [heq] at h
  simp [BelowEnd, chainEndpointDigit] at h

/-- A position below a signed position is below the end. -/
theorem belowEnd_of_lt {forged signed : Digit} (h : forged < signed) : BelowEnd forged := by
  have := signed.isLt
  unfold BelowEnd
  change forged.val < signed.val at h
  simp only [chainLength, winternitzBits] at this ⊢
  omega

namespace Wots

open XmssSecurity.Wots

-- At a fresh leaf index, the proof of leanXMSS takes chain 0, whose forged position can be the end.
-- At a leaf index that a signature used, the charged value is below the signed position.
/-- Take a fresh-leaf-index opening of a valid codeword.

It reveals an honest chain value below the chain end, or it makes a suffix collision. -/
theorem freshHiddenChainValue_or_suffixCollision {α : Type}
    (step : ChainIndex → Nat → α → α) (encoding : Encoding) (hvalid : TargetSum.Valid encoding)
    (forgedValue secret : ChainIndex → α)
    (hendpoints : ∀ i,
      recoverChain (step i) (encoding i) (forgedValue i) = publicChain (step i) (secret i)) :
    (∃ i, BelowEnd (encoding i) ∧ IsFreshChainValueAt step encoding forgedValue secret i) ∨
      HasSuffixCollisionWitness step encoding encoding
        (fun i => signChain (step i) (encoding i) (secret i)) forgedValue := by
  by_cases hall : ∀ i, forgedValue i = signChain (step i) (encoding i) (secret i)
  · obtain ⟨i, hi⟩ := TargetSum.exists_digit_lt_end encoding hvalid
    exact Or.inl ⟨i, hi, hall i⟩
  · right
    apply suffixCollision_of_sameEncoding_of_values_ne step encoding
    · intro heq
      exact hall fun i => (congrFun heq i).symm
    · intro i
      rw [recover_signChain_eq_publicChain]
      exact hendpoints i

end Wots

/-- The bad events of a fresh-leaf-index forgery with public chain ends.

Only the chain event changes: its chain has a forged position below the end. -/
noncomputable def FreshLeafIndexHiddenBadEventOccurs
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Merkle.Position → Digest → Digest → Id Digest) (leafIndex : Nat)
    (forgedEncoding : Encoding)
    (forgedValue secret : ChainIndex → Digest)
    (forgedPath honestPath : Fin treeHeight → Digest)
    (hforgedValid : TargetSum.Valid forgedEncoding) : BadEvent → Prop
  | .chain chain => BelowEnd (forgedEncoding chain) ∧
      Wots.IsFreshChainValueAt step forgedEncoding forgedValue secret chain
  | event => FreshLeafIndexBadEventOccurs step leafHash nodeHash leafIndex
      forgedEncoding forgedValue
      secret forgedPath honestPath hforgedValid event

/-- The fresh-leaf-index classification with public chain ends.

A forgery that reaches the honest root makes one of the bad events, with the chain event below the
end. -/
theorem classify_freshLeafIndex_forgery_hidden
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Merkle.Position → Digest → Digest → Id Digest) (leafIndex : Nat)
    (forgedEncoding : Encoding) (hforgedValid : TargetSum.Valid forgedEncoding)
    (forgedValue secret : ChainIndex → Digest)
    (forgedPath honestPath : Fin treeHeight → Digest)
    (hroot : (Merkle.climb nodeHash ⟨0, leafIndex⟩
        (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
        (List.ofFn forgedPath)).run =
      (Merkle.climb nodeHash ⟨0, leafIndex⟩
        (leafHash (fun i => Wots.publicChain (step i) (secret i)))
        (List.ofFn honestPath)).run) :
    ∃ event, FreshLeafIndexHiddenBadEventOccurs step leafHash nodeHash leafIndex forgedEncoding
      forgedValue secret forgedPath honestPath hforgedValid event := by
  rcases Merkle.samePath_or_collidesAt nodeHash leafIndex forgedPath honestPath
      (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
      (leafHash (fun i => Wots.publicChain (step i) (secret i))) hroot with
    ⟨hleaf, _hpath⟩ | ⟨level, hlevel⟩
  · rcases Wots.eq_or_hasLeafCollision leafHash
      (recoveredEndpoints step forgedEncoding forgedValue)
      (fun i => Wots.publicChain (step i) (secret i)) hleaf with hendpoints | hleafCollision
    · rcases Wots.freshHiddenChainValue_or_suffixCollision step forgedEncoding hforgedValid
          forgedValue secret (fun i => congrFun hendpoints i) with
        ⟨chain, hbelow, hfresh⟩ | ⟨position, hposition⟩
      · exact ⟨.chain chain, hbelow, hfresh⟩
      · exact ⟨.suffixCollision (TargetSum.enumerateSuffixPositions forgedEncoding hforgedValid
          position), position, rfl, hposition⟩
    · exact ⟨.leaf, hleafCollision⟩
  · exact ⟨.merkle level, hlevel⟩

end LeanXmssStaged

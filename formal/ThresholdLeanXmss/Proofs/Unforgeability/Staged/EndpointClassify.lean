module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointWins

/-!
# Proofs: the classification of a winning signature of the prepared run

The returned signatures at its leaf index decide whether a bottom value below the end is in the
record.
A winning signature charges a hidden bottom or top value, an encoding collision with a returned
signature, or a fresh structural collision.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (ChainIndex ChainKey Concrete.CacheReplay.topPartFromCache
    Concrete.CacheView.encodingHash Concrete.CacheView.encodingInput
    Concrete.CacheView.topEncodingHash Concrete.bottomRoot Concrete.verify Digest Digit Encoding
    HashSpec LeafIndex Rom.AdaptiveFreshDigestCollisionWith SecretKey SigningCacheTrace
    TargetSum.decodeDigest keygenStructuralTargetInput topKeyOf truncateHash)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The bottom record -/

/-- Take a bottom value below the end. It is outside the record if and only if each returned
signature at its leaf index has a later position at that chain. -/
theorem not_released_bottom_iff (c : QueryCache HashSpec) (sk : SecretKey) (l : StagedLog)
    (i : ChainIndex) (e : LeafIndex) (d : Digit) (hbelow : BelowEnd d) :
    ¬ Released c sk l (i, .inl e, d) ↔
      ∀ m t x, (⟨.sign e m, some (.signature t)⟩ :
        (_ : ModelRequest) × Option ModelAnswer) ∈ l →
        TargetSum.decodeDigest
          (Concrete.CacheView.encodingHash c sk.parameter e (m, t.randomness)) = some x →
        d < x i := by
  constructor
  · intro hnot m t x hmem hdecode
    by_contra hle
    exact hnot (Or.inr (Or.inr ⟨e, m, t, hmem, Or.inl ⟨x, hdecode, rfl, not_lt.mp hle⟩⟩))
  · rintro hall (⟨_, hkey, -⟩ | ⟨_, _, -, ⟨_, _, -, hkey, -⟩ | ⟨_, -, hend⟩⟩ |
      ⟨e', m, t, hmem, ⟨x, hdecode, hkey, hle⟩ | ⟨_, _, -, hkey, -⟩⟩)
    · cases hkey
    · cases hkey
    · exact hbelow.ne_end hend
    · cases Sum.inl_injective hkey
      exact absurd (hall m t x hmem hdecode) (not_lt.mpr hle)
    · cases hkey

/-! ## The classification -/

/-- A chain of key `k` has a value below the end at the forged position. That value is the value
of key generation, and it is outside the record. -/
def HiddenAt (r : Outcome) (v : View) (k : ChainKey) (x : Encoding)
    (values : ChainIndex → Digest) : Prop :=
  ∃ i, BelowEnd (x i) ∧ values i = v.table (i, k, x i) ∧
    ¬ Released r.2 v.secretKey (releaseEntries r.1.2.1.2) (i, k, x i)

/-- A returned signature at the forged leaf index has another encoding input with the same
digest. -/
def ReturnedEncodingCollision (r : Outcome) (v : View) (s : Xmss.Signature) : Prop :=
  let e := toLeafIndex s.leafIndex
  let u := (toMessage r.1.2.1.1.message, (toSignature s).randomness)
  ∃ m t, (⟨.sign s.leafIndex m, some (.signature t)⟩ :
      (_ : RequestA) × Option AnswerA) ∈ r.1.2.1.2 ∧
    let u' := (toMessage m, (toSignature t).randomness)
    u' ≠ u ∧ ∃ a b,
      r.2 (Concrete.CacheView.encodingInput v.secretKey.parameter e u') = some a ∧
      r.2 (Concrete.CacheView.encodingInput v.secretKey.parameter e u) = some b ∧
      truncateHash a = truncateHash b

/-- In a classified signature, the log keeps the rule, does not return the forgery, and the
verifier accepts it. The honest top part and each hidden top event charge a hidden
value, an encoding collision with a returned signature, or a fresh structural collision. -/
def ClassifiedSignature (r : Outcome) (v : View) (s : Xmss.Signature) : Prop :=
  let c := r.2
  let e := toLeafIndex s.leafIndex
  let f := toSignature s
  let m := toMessage r.1.2.1.1.message
  let p := v.secretKey.parameter
  let b := topKeyOf e
  let collision := Rom.AdaptiveFreshDigestCollisionWith v.cache c
    (keygenStructuralTargetInput v.secretKey v.cache)
  schemeEager.Admissible r.1.2.1.2 ∧
    ¬ SufCma.Returned schemeEager r.1.2.1.2 r.1.2.1.1 ∧
    (∃ mid, v.cache ≤ mid ∧ (true, c) ∈ support
      ((simulateQ randomOracle (Concrete.verify v.publicKey e m f :
        OracleComp HashSpec Bool)).run mid)) ∧
    ∃ bot enc, TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash c p e (m, f.randomness)) = some bot ∧
      let root := forgedBottomRoot c p e bot f
      TargetSum.decodeDigest
        (Concrete.CacheView.topEncodingHash c p b (root, f.top.randomness)) = some enc ∧
      ((root = Concrete.bottomRoot c v.secretKey b ∧
        f.top = Concrete.CacheReplay.topPartFromCache c v.secretKey b ∧
        (v.secretKey.topSigned b).isSome) →
        HiddenAt r v (.inl e) bot f.chainValue ∨ ReturnedEncodingCollision r v s ∨ collision) ∧
      (∀ ev, TopHiddenBadEventOccurs c v.secretKey b root f.top enc ev →
        HiddenAt r v (.inr b) enc f.top.chainValue ∨ collision)

/-- Each winning signature of the prepared run is classified. -/
def ClassifiesPrepared (j : StartLaw) : Prop :=
  ∀ (a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA)
    (z : Outcome × View), z ∈ support (preparedRun j a.main (SufCma.checkForgery schemeEager)) →
    ∀ s : Xmss.Signature, z.1.1.2.2 = true → z.1.1.2.1.1.signature = .signature s →
      ClassifiedSignature z.1 z.2 s

/-! ## The two lanes with the binding ledger -/

/-- The two lanes of a classified signature, with the ledger `bindings` of the run.

The first lane is a hidden value, or an encoding collision that no binding selected from its cache.
The second lane is an encoding collision that a binding selected from its cache, or a fresh
structural collision. The ledger must come from the run, with the cache before its first binding. -/
def TwoLanes (bindings : SigningCacheTrace) (r : Outcome) (v : View) (s : Xmss.Signature)
    (bot enc : Encoding) : Prop :=
  let f := toSignature s
  let e := toLeafIndex s.leafIndex
  let encoding := ReturnedEncodingCollision r v s
  let cached := encoding ∧ ∃ t ∈ bindings, t.CachedSelectionCollision v.secretKey r.2
  let hidden := HiddenAt r v (.inl e) bot f.chainValue ∨
    HiddenAt r v (.inr (topKeyOf e)) enc f.top.chainValue
  (hidden ∨ (encoding ∧ ¬ cached)) ∨
    (cached ∨ Rom.AdaptiveFreshDigestCollisionWith v.cache r.2
      (keygenStructuralTargetInput v.secretKey v.cache))

end LeanXmssStaged.CappedChain

module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedGlobalChainHighCoverage
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointRevealGlobal
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Scheme

/-!
# Proofs: the record of the chain values that the staged signer gives out

The record has the top ends, and the top suffix of each successful `tree` and `sign`.
It also has the bottom ends of each successful `tree`, and the bottom suffix of each successful
`sign`.
This file states the start, a failed `tree` and the top origin against it.
The file `EndpointSteps.lean` states a successful `tree` and `sign` on the log of an actual run.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (BadEvent ChainIndex Concrete.CacheView.encodingHash Concrete.CacheView.nodeAt
    Concrete.CacheView.topChainStep Concrete.CacheView.topLeafHash Concrete.TopBadEventOccurs
    Concrete.honestTopPath Digest Digit Encoding HashSpec LayerSignature Randomness SecretKey
    TargetSum.Valid TargetSum.decodeDigest TopIndex chainEndpointDigit topKeyOf)
open XmssSecurity.CappedChain


/-- The log of the staged signer of the model. -/
abbrev StagedLog := QueryLog (ModelRequest →ₒ Option ModelAnswer)

/-- A top chain value that the top signature of bottom tree `key` gives out.

It is at or after the position of the top codeword. -/
def TopSuffix (secretKey : SecretKey) (key : TopIndex) (index : GlobalChainValueIndex) : Prop :=
  ∃ randomness topEncoding, secretKey.topSigned key = some (randomness, topEncoding) ∧
    index.2.1 = .inr key ∧ topEncoding index.1 ≤ index.2.2

/-- The end of a chain of a top key. -/
def TopEnd (index : GlobalChainValueIndex) : Prop :=
  ∃ key, index.2.1 = .inr key ∧ index.2.2 = chainEndpointDigit

/-- The end of a chain of a key of bottom tree `key`. -/
def TreeEnd (key : TopIndex) (index : GlobalChainValueIndex) : Prop :=
  ∃ k, index.2.1 = .inl (leafOfTreeKey key k) ∧ index.2.2 = chainEndpointDigit

-- The record is the set of the released values only for a log of a matched handler.
-- The key must give the encodings of the signer.
-- The cache must resolve the returned bottom signatures.
-- `SourceStep`, `OrdinaryReply` and `SignReplyMatches` of the endpoint contract state these
-- conditions.
/-- The chain values that the staged signer gave out, with every later value of their chains.

- The top ends of the public key.
- At a successful `tree`, the top suffix and the ends of the bottom keys.
- At a successful `sign`, the bottom suffix and the top suffix. -/
def Released (cache : QueryCache HashSpec) (secretKey : SecretKey) (log : StagedLog)
    (index : GlobalChainValueIndex) : Prop :=
  TopEnd index ∨
    (∃ key data, (⟨.tree key, some (.tree data)⟩ : (_ : ModelRequest) × Option ModelAnswer) ∈ log ∧
      (TopSuffix secretKey key index ∨ TreeEnd key index)) ∨
    (∃ leafIndex message signature,
      (⟨.sign leafIndex message, some (.signature signature)⟩ :
        (_ : ModelRequest) × Option ModelAnswer) ∈ log ∧
      ((∃ encoding, TargetSum.decodeDigest (Concrete.CacheView.encodingHash cache
          secretKey.parameter leafIndex (message, signature.randomness)) = some encoding ∧
          index.2.1 = .inl leafIndex ∧ encoding index.1 ≤ index.2.2) ∨
        TopSuffix secretKey (topKeyOf leafIndex) index))

/-- The chain values that a successful `tree` reveals are its top suffix and its bottom ends. -/
noncomputable def treeReleaseIndices (secretKey : SecretKey) (key : TopIndex) :
    List GlobalChainValueIndex :=
  match secretKey.topSigned key with
  | none => []
  | some (_, topEncoding) =>
      (Finset.univ.filter fun index : GlobalChainValueIndex =>
        index.2.1 = .inr key ∧ topEncoding index.1 ≤ index.2.2).toList ++ treeEndIndices key

/-! ## The start, a successful `tree` and a failed `tree` -/

/-- The start relation of the monitor with the top ends only.

The ends are values of the left table of the coupled key generation.
This relation does not read the public key, and its cache is the cache of the model key generation.
`Starts` of the sibling file `SourceContract.lean` states the start at the cache of the source. -/
def StagedStartRelation : Prop :=
  ∀ (left : ProgrammedGlobalChainKeygenView)
    (right : (ProgrammedGlobalChainKeygenView × (GlobalChainValueIndex → Digest)) ×
      (GlobalChainEdgeIndex → Digest)),
    ProgrammedGlobalChainKeygenBaseHighStableRelation left right →
    left ∈ support trajectoryProgrammedGlobalChainKeygen →
    right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen →
      (∀ index, globalKeygenChainValueTable left.cache left.secretKey index = left.table index) ∧
      GlobalMonitoredFilteredStateRelation left right.1 left.cache
        ⟨globalIndicesRevealResult left.table topEndIndices
            (globalFilteredCausalKeygenState right.1.1),
          globalIndicesRevealTrace left.table topEndIndices⟩

/-! ## The top origin -/

/-- The top bad events, with a chain event below the end when the top grinding failed.

With a top signature, they are the events of `Concrete.TopBadEventOccurs`. -/
noncomputable def TopHiddenBadEventOccurs (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (key : TopIndex) (root : Digest) (forged : LayerSignature) (forgedEncoding : Encoding)
    (event : BadEvent) : Prop :=
  match secretKey.topSigned key with
  | some _ => Concrete.TopBadEventOccurs cache secretKey key root forged forgedEncoding event
  | none =>
      ∃ hvalid : TargetSum.Valid forgedEncoding,
        FreshLeafIndexHiddenBadEventOccurs
          (fun chain => Concrete.CacheView.topChainStep cache secretKey.parameter key chain)
          (Concrete.CacheView.topLeafHash cache secretKey.parameter key)
          (Concrete.CacheView.nodeAt cache secretKey.parameter .top) key.val
          forgedEncoding forged.chainValue (secretKey.topChainStart key)
          forged.authPath (Concrete.honestTopPath cache secretKey key) hvalid event

/-- A top chain event charges a value below the end that the record does not have. -/
def TopOriginExclusion : Prop :=
  ∀ (cache recordCache : QueryCache HashSpec) (secretKey : SecretKey) (log : StagedLog)
    (key : TopIndex) (root : Digest) (forged : LayerSignature) (forgedEncoding : Encoding)
    (chain : ChainIndex),
    TopHiddenBadEventOccurs cache secretKey key root forged forgedEncoding (.chain chain) →
      BelowEnd (forgedEncoding chain) ∧
        ¬ Released recordCache secretKey log (chain, .inr key, forgedEncoding chain)

/-! ## Facts of the record -/

/-- A successful `tree` reveals its top suffix and its bottom ends, as the record adds them. -/
theorem mem_treeReleaseIndices (secretKey : SecretKey) (key : TopIndex) (randomness : Randomness)
    (topEncoding : Encoding) (htop : secretKey.topSigned key = some (randomness, topEncoding))
    (index : GlobalChainValueIndex) :
    index ∈ treeReleaseIndices secretKey key ↔ TopSuffix secretKey key index ∨ TreeEnd
        key index := by
  obtain ⟨chain, chainKey, digit⟩ := index
  simp only [treeReleaseIndices, htop, List.mem_append, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, treeEndIndices, List.mem_map, Prod.exists, TopSuffix, TreeEnd,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨_, k, -, hkey, hdigit⟩)
    · exact Or.inl ⟨randomness, topEncoding, ⟨rfl, rfl⟩, h⟩
    · exact Or.inr ⟨k, hkey.symm, hdigit.symm⟩
  · rintro (⟨_, _, ⟨rfl, rfl⟩, h⟩ | ⟨k, hkey, hdigit⟩)
    · exact Or.inl h
    · exact Or.inr ⟨chain, k, rfl, hkey.symm, hdigit.symm⟩

/-- A top value below the end and before every top codeword of its key is not in the record. -/
theorem not_released_top (cache : QueryCache HashSpec) (secretKey : SecretKey) (log : StagedLog)
    (chain : ChainIndex) (key : TopIndex) (digit : Digit) (hbelow : BelowEnd digit)
    (hbefore : ∀ randomness topEncoding,
      secretKey.topSigned key = some (randomness, topEncoding) → digit < topEncoding chain) :
    ¬ Released cache secretKey log (chain, .inr key, digit) := by
  have hsuffix : ∀ key', ¬ TopSuffix secretKey key' (chain, .inr key, digit) := by
    rintro key' ⟨randomness, topEncoding, htop, hkey, hle⟩
    cases Sum.inr_injective hkey
    exact absurd (hbefore randomness topEncoding htop) (not_lt_of_ge hle)
  rintro (⟨_, -, hend⟩ | ⟨key', _, -, hsuffix' | ⟨_, hkey, -⟩⟩ |
    ⟨_, _, _, -, ⟨_, -, hkey, -⟩ | hsuffix'⟩)
  · exact hbelow.ne_end hend
  · exact hsuffix key' hsuffix'
  · cases hkey
  · cases hkey
  · exact hsuffix _ hsuffix'

/-- `TopOriginExclusion` holds. -/
theorem topOriginExclusion : TopOriginExclusion := by
  intro cache recordCache secretKey log key root forged forgedEncoding chain hevent
  unfold TopHiddenBadEventOccurs at hevent
  cases htop : secretKey.topSigned key with
  | none =>
      rw [htop] at hevent
      obtain ⟨_, hbelow, -⟩ := hevent
      refine ⟨hbelow, not_released_top recordCache secretKey log chain key _ hbelow ?_⟩
      intro _ _ h
      cases htop.symm.trans h
  | some signed =>
      obtain ⟨randomness, topEncoding⟩ := signed
      rw [htop] at hevent
      unfold Concrete.TopBadEventOccurs at hevent
      rw [htop] at hevent
      obtain ⟨_, hbackward⟩ := hevent
      have hbelow := belowEnd_of_lt hbackward.1
      refine ⟨hbelow, not_released_top recordCache secretKey log chain key _ hbelow ?_⟩
      intro randomness' topEncoding' h
      cases htop.symm.trans h
      exact hbackward.1

end LeanXmssStaged.CappedChain

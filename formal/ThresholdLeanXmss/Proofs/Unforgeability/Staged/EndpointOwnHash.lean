module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSteps
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SourceReplay
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.EncodingLemmas

/-!
# Proofs: an own hash call keeps the start of a step

The source relation holds in each larger cache.
The record is closed under later positions, and it grows with the cache.
So the hash step of the monitored game keeps the source relation and the coverage.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheView.digestAt Concrete.CacheView.encodingHash
    Concrete.CacheView.encodingInput Digit Encoding HashSpec LeafIndex Message PublicParameter
    Randomness SecretKey TargetSum.decodeDigest TargetSum.decodeDigest_zero_eq_none
    chainEndpointDigit chainLength relTriple_strengthen_support winternitzBits)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-- The source relation holds in each larger cache. -/
theorem SourceAt.mono {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c c' : QueryCache HashSpec} {l : SLog} (hs : SourceAt v pk initial st c l) (hle : c ≤ c') :
    SourceAt v pk initial st c' l := by
  obtain ⟨hpublic, hview, hkey, hparam, hparamView, hgen, hstarts, hprefix, hbound, htree⟩ := hs
  refine ⟨hpublic, hview.trans hle, hkey, hparam, hparamView, hgen.mono hle, hstarts,
    hprefix.mono hle, fun e m hb => (hbound e m hb).mono hle, fun b => ?_⟩
  obtain ⟨a, t, ha, hmatch⟩ := htree b
  exact ⟨a, t, ha.mono hle, hmatch⟩

/-- A decode of an encoding hash stays in each larger cache. -/
theorem decodeDigest_encodingHash_mono {c c' : QueryCache HashSpec} (hle : c ≤ c')
    (parameter : PublicParameter) (leafIndex : LeafIndex) (input : Message × Randomness)
    (encoding : Encoding)
    (h : TargetSum.decodeDigest (Concrete.CacheView.encodingHash c parameter leafIndex input) =
      some encoding) :
    TargetSum.decodeDigest (Concrete.CacheView.encodingHash c' parameter leafIndex input) =
      some encoding := by
  simp only [Concrete.CacheView.encodingHash, Concrete.CacheView.digestAt] at h ⊢
  cases hc : c (Concrete.CacheView.encodingInput parameter leafIndex input) with
  | none =>
      rw [hc, TargetSum.decodeDigest_zero_eq_none] at h
      cases h
  | some output =>
      rw [hle hc]
      rwa [hc] at h

/-- The record grows with the cache. -/
theorem Released.mono_cache {c c' : QueryCache HashSpec} (hle : c ≤ c') {secretKey : SecretKey}
    {log : StagedLog} {index : GlobalChainValueIndex} (h : Released c secretKey log index) :
    Released c' secretKey log index := by
  rcases h with h | h | ⟨leafIndex, message, signature, hmem, ⟨encoding, hdecode, h⟩ | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨leafIndex, message, signature, hmem,
      Or.inl ⟨encoding, decodeDigest_encodingHash_mono hle _ _ _ _ hdecode, h⟩⟩)
  · exact Or.inr (Or.inr ⟨leafIndex, message, signature, hmem, Or.inr h⟩)

/-- No position is after the end of a chain. -/
theorem eq_chainEndpointDigit_of_le {earlier later : Digit} (hend : earlier = chainEndpointDigit)
    (hle : earlier ≤ later) : later = chainEndpointDigit := by
  apply Fin.ext
  have := later.isLt
  have hle' : earlier.val ≤ later.val := hle
  rw [hend] at hle'
  simp only [chainEndpointDigit, chainLength, winternitzBits] at hle' this ⊢
  omega

/-- The record is closed under later positions of each chain. -/
theorem released_forwardClosed (c : QueryCache HashSpec) (secretKey : SecretKey)
    (log : StagedLog) :
    GlobalChainValueIndicesForwardClosed {index | Released c secretKey log index} := by
  intro chain key earlier later h hle
  simp only [Set.mem_ofPred_eq] at h ⊢
  rcases h with ⟨k, hkey, hend⟩ |
    ⟨b, data, hmem, ⟨randomness, topEncoding, htop, hkey, hfrom⟩ | ⟨k, hkey, hend⟩⟩ |
    ⟨leafIndex, message, signature, hmem,
      ⟨encoding, hdecode, hkey, hfrom⟩ | ⟨randomness, topEncoding, htop, hkey, hfrom⟩⟩
  · exact Or.inl ⟨k, hkey, eq_chainEndpointDigit_of_le hend hle⟩
  · exact Or.inr (Or.inl ⟨b, data, hmem,
      Or.inl ⟨randomness, topEncoding, htop, hkey, le_trans hfrom hle⟩⟩)
  · exact Or.inr (Or.inl ⟨b, data, hmem,
      Or.inr ⟨k, hkey, eq_chainEndpointDigit_of_le hend hle⟩⟩)
  · exact Or.inr (Or.inr ⟨leafIndex, message, signature, hmem,
      Or.inl ⟨encoding, hdecode, hkey, le_trans hfrom hle⟩⟩)
  · exact Or.inr (Or.inr ⟨leafIndex, message, signature, hmem,
      Or.inr ⟨randomness, topEncoding, htop, hkey, le_trans hfrom hle⟩⟩)

/-- A larger set covers each state that a set covers. -/
theorem _root_.XmssSecurity.CappedChain.GlobalMonitoredCausalStateCovered.mono
    {covered covered' : Set GlobalChainValueIndex}
    {state : GlobalMonitoredCausalState} (h : GlobalMonitoredCausalStateCovered covered state)
    (hsubset : covered ⊆ covered') : GlobalMonitoredCausalStateCovered covered' state :=
  ⟨fun index value hvalue => hsubset (h.1 index value hvalue),
    fun index value hvalue => hsubset (h.2 index value hvalue)⟩

/-- `OwnHashStep` holds. An own hash call keeps the start of a step, or the monitor is bad. -/
theorem ownHashStep : OwnHashStep := by
  intro v w pk initial st c l s input hstart
  obtain ⟨hsource, hstable, hview, hright, hmonitor, hcovered⟩ := hstart
  have hbase := relTriple_programmed_monitoredGlobalAttackerHashQuery_until_hit v w hstable
    hview hright c s hmonitor input
  have hstrong := relTriple_strengthen_support hbase
    (leftProperty := fun x => c ≤ x.2)
    (rightProperty := fun y => GlobalMonitoredCausalStateCovered
      {index | Released c v.secretKey (releaseEntries l) index} y.2)
    (fun x hx => QueryImpl.withCaching_cache_le _ input c x hx)
    (fun y hy => monitorGlobalCausalTrace_support_covered _ s _ hcovered y hy fun raw hraw =>
      simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_covered w.1.2
        (globalChainValueHighTableOfEdges w.2) w.1.1.secretKey input s.causal _ hcovered.1
        (released_forwardClosed _ _ _) raw hraw)
  refine relTriple_post_mono hstrong ?_
  rintro x y ⟨hrel | hbad, hle, hcoveredNext⟩
  · exact Or.inl ⟨hrel.1, hsource.mono hle, hstable, hview, hright, hrel.2,
      hcoveredNext.mono fun index hindex => Released.mono_cache hle hindex⟩
  · exact Or.inr hbad

end LeanXmssStaged.CappedChain

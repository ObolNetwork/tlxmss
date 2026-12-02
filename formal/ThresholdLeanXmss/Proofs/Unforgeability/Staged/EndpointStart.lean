module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointTree

/-!
# Proofs: the monitored state of the start at the cache of the source

The start relation of the monitor holds at the cache of the view, with the top ends revealed.
It gives the start relation at each larger cache.
The monitored cache takes each entry of the source cache that the view does not have.
The record of the empty log covers the reveals of the top ends.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Digest HashSpec)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The start relation of the monitor holds with the top ends only. -/
theorem stagedStartRelation : StagedStartRelation := by
  intro left right hrel hleft hright
  have htable : left.table = right.1.2 := hrel.1.toStable.1.1
  refine ⟨fun index =>
    congrFun (trajectoryProgrammedGlobalChainKeygen_support_table left hleft) index, ?_⟩
  have hinitial := globalMonitoredFilteredStateRelation_initial left right.1 left.cache
    (globalFilteredCausalKeygenState right.1.1)
    (programmedGlobal_filteredKeygen_stateRelation left right hrel hleft hright)
    (globalFilteredCausalKeygenState_merkleRetained right.1.1)
    (fun index => by simp [globalFilteredCausalKeygenState])
  have hreveal := hinitial.reveal topEndIndices
  rw [htable]
  simpa using hreveal

/-- Reveals of a list keep a change of the cache. -/
theorem globalIndicesRevealResult_setCache (table : GlobalChainValueIndex → Digest)
    (ids : List GlobalChainValueIndex) (state : GlobalCausalHashState)
    (cache : QueryCache HashSpec) :
    globalIndicesRevealResult table ids (state.setCache cache) =
      (globalIndicesRevealResult table ids state).setCache cache := by
  induction ids generalizing state with
  | nil => rfl
  | cons head ids ih =>
      simp only [globalIndicesRevealResult]
      exact ih (state.recordReveal head (table head))

/-- An index of a top end is a top end. -/
theorem topEnd_of_mem_topEndIndices {index : GlobalChainValueIndex}
    (h : index ∈ topEndIndices) : TopEnd index := by
  obtain ⟨pair, -, rfl⟩ := List.mem_map.mp h
  exact ⟨pair.2, rfl, rfl⟩

/-- The start relation of the monitor holds at each cache that has the cache of the view, with
the monitored state `startAt`. The record of the empty log covers this state. -/
theorem startAt_relation (hstart : StagedStartRelation) (v : View) (w : StableRight)
    (c : QueryCache HashSpec) (hstable : ProgrammedGlobalChainKeygenBaseHighStableRelation v w)
    (hview : v ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hright : w.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen) (hle : v.cache ≤ c) :
    GlobalMonitoredFilteredStateRelation v w.1 c (startAt v w c) ∧
      GlobalMonitoredCausalStateCovered {index | Released c v.secretKey [] index}
        (startAt v w c) := by
  obtain ⟨-, monitor, hobserved, hagrees, hrevealed, hcausal, hretained⟩ :=
    hstart v w hstable hview hright
  obtain ⟨hagreeOn, hfiltered, -, hkeygen, hreveals⟩ := hcausal
  obtain ⟨hcache, hkeygenCache, -⟩ := globalIndicesRevealResult_cache v.table topEndIndices
    (globalFilteredCausalKeygenState w.1.1)
  dsimp only at hagreeOn hfiltered hkeygen hreveals hretained hrevealed
  rw [hcache] at hagreeOn hfiltered
  have hstartAt : startAt v w c =
      ⟨(globalIndicesRevealResult v.table topEndIndices
        (globalFilteredCausalKeygenState w.1.1)).setCache (QueryCache.ofFn fun i =>
          if (v.cache i).isNone then
            ((globalFilteredCausalKeygenState w.1.1).cache i).orElse (fun _ => c i)
          else (globalFilteredCausalKeygenState w.1.1).cache i),
        globalIndicesRevealTrace v.table topEndIndices⟩ := by
    simp only [startAt]
    rw [← globalIndicesRevealResult_setCache]
    rfl
  rw [hstartAt]
  refine ⟨⟨monitor, hobserved, hagrees, hrevealed, ⟨?_, ?_, hle, hkeygen, hreveals⟩, ?_⟩,
    fun index value hvalue => ?_, fun index value hvalue => ?_⟩
  · intro input hinput
    have hbase := hagreeOn input hinput
    cases hv : v.cache input with
    | none =>
        rw [hv] at hbase
        simp [GlobalCausalHashState.setCache, hv, ← hbase]
    | some output =>
        rw [hv] at hbase
        simp [GlobalCausalHashState.setCache, hv, ← hbase, hle hv]
  · intro input
    cases hv : v.cache input with
    | none =>
        left
        rcases hfiltered input with hbase | ⟨-, hbase⟩
        · rw [hv] at hbase
          simp [GlobalCausalHashState.setCache, hv, ← hbase]
        · simp [GlobalCausalHashState.setCache, hv, hbase]
    | some output =>
        rcases hfiltered input with hbase | ⟨-, hbase⟩
        · left
          rw [hv] at hbase
          simp [GlobalCausalHashState.setCache, hv, ← hbase, hle hv]
        · right
          simp [GlobalCausalHashState.setCache, hv, hbase, hle hv]
  · intro input hmerkle output hkeygenOutput
    have hbase := hretained input hmerkle output hkeygenOutput
    rw [hcache] at hbase
    cases hv : v.cache input <;> simp [GlobalCausalHashState.setCache, hv, hbase]
  · left
    by_cases hmem : index ∈ topEndIndices
    · exact topEnd_of_mem_topEndIndices hmem
    · have hhidden := globalIndicesRevealResult_revealed_of_not_mem v.table topEndIndices
        (globalFilteredCausalKeygenState w.1.1) index hmem
      simp only [GlobalCausalHashState.setCache_revealed] at hvalue
      rw [hhidden] at hvalue
      cases hvalue
  · left
    exact topEnd_of_mem_topEndIndices (mem_of_reveal_mem_globalIndicesRevealTrace hvalue)

/-- `Starts` holds for a start law with its two marginals and the source relation.

The monitored relation and the coverage of each result follow. -/
theorem starts_of_source (j : StartLaw)
    (hleft : (Prod.fst <$> j) =ᵈ ((simulateQ HashSpec.romImpl WarmKeys).run ∅))
    (hright : (Prod.snd <$> j) =ᵈ trajectoryProgrammedGlobalChainKeygen)
    (hsource : ∀ z ∈ support j, SourceAt z.2 z.1.1.1 z.1.1.2 z.1.1.2 z.1.2 []) : Starts j := by
  refine ⟨hleft, hright, fun z hz => ⟨hsource z hz, fun w hw hwSupport => ?_⟩⟩
  have hview : z.2 ∈ support trajectoryProgrammedGlobalChainKeygen := by
    rw [← OracleComp.support_eq_of_evalDistEq hright, support_map]
    exact ⟨z, hz, rfl⟩
  exact startAt_relation stagedStartRelation z.2 w z.1.2 hw hview hwSupport (hsource z hz).2.1

end LeanXmssStaged.CappedChain

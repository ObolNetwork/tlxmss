module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSteps
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SourceTrees

/-!
# Proofs: a `tree` of the eager signer has the postcondition of the contract

Reveals with the values of the table keep the monitored relation.
A `tree` at a source state draws nothing, so the monitored state after it is the reveals only.
The leaf hash of each key of an answered tree has the output of key generation on both sides.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (AdaptiveRevealMonitor.State AdaptiveRevealMonitor.State.install
    Concrete.CacheView.keyLeafInput Digest HashSpec
    RevealProbeOracleSimulation.ObservedAction.reveal
    RevealProbeOracleSimulation.advanceObserved_append_of_some
    RevealProbeOracleSimulation.tableHits_eq_false_iff SecretKey TopIndex chainEndpointDigit
    topLifetime)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open XmssSecurity.RevealProbeOracleSimulation (advanceObserved StateAgrees)

/-! ## Reveals with the values of the table -/

/-- Reveals with the values of the table start from a monitor with no hit.

They give a monitor that agrees with the table and has the revealed values of the causal state. -/
theorem advanceObserved_revealTrace (table : GlobalChainValueIndex → Digest)
    (ids : List GlobalChainValueIndex) :
    ∀ (monitor : AdaptiveRevealMonitor.State GlobalChainValueIndex)
      (causal : GlobalCausalHashState),
      (¬ ∃ index, table index ∈ monitor.pending index) → StateAgrees table monitor →
      monitor.revealed = causal.revealed →
      ∃ final, advanceObserved table monitor (globalIndicesRevealTrace table ids) = some final ∧
        StateAgrees table final ∧
        final.revealed = (globalIndicesRevealResult table ids causal).revealed := by
  induction ids with
  | nil =>
      intro monitor causal hnoHit hagrees hrevealed
      refine ⟨monitor, ?_, hagrees, hrevealed⟩
      simp [globalIndicesRevealTrace, advanceObserved,
        (RevealProbeOracleSimulation.tableHits_eq_false_iff _ _).mpr hnoHit]
  | cons head ids ih =>
      intro monitor causal hnoHit hagrees hrevealed
      simp only [globalIndicesRevealTrace, advanceObserved, globalIndicesRevealResult]
      split
      · rename_i value hvalue
        refine ih monitor _ hnoHit hagrees ?_
        funext index
        by_cases h : index = head
        · subst h
          simp [GlobalCausalHashState.recordReveal, hvalue, hagrees index value hvalue]
        · simp [GlobalCausalHashState.recordReveal, Function.update_of_ne h, hrevealed]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hnoHit ⟨head, h⟩)]
        refine ih _ _ ?_ ?_ ?_
        · rintro ⟨index, hindex⟩
          by_cases h : index = head
          · subst h
            simp [AdaptiveRevealMonitor.State.install] at hindex
          · simp only [AdaptiveRevealMonitor.State.install, Function.update_of_ne h] at hindex
            exact hnoHit ⟨index, hindex⟩
        · intro index value hvalue
          by_cases h : index = head
          · subst h
            simpa [AdaptiveRevealMonitor.State.install] using hvalue
          · simp only [AdaptiveRevealMonitor.State.install, Function.update_of_ne h] at hvalue
            exact hagrees index value hvalue
        · simp only [AdaptiveRevealMonitor.State.install, GlobalCausalHashState.recordReveal,
            hrevealed]

/-- Reveals with the values of the table keep the monitored relation. -/
theorem _root_.XmssSecurity.CappedChain.GlobalMonitoredFilteredStateRelation.reveal {v : View}
    {right : View × (GlobalChainValueIndex → Digest)} {c : QueryCache HashSpec}
    {s : GlobalMonitoredCausalState} (h : GlobalMonitoredFilteredStateRelation v right c s)
    (ids : List GlobalChainValueIndex) :
    GlobalMonitoredFilteredStateRelation v right c
      ⟨globalIndicesRevealResult right.2 ids s.causal,
        s.trace ++ globalIndicesRevealTrace right.2 ids⟩ := by
  obtain ⟨monitor, hobserved, hagrees, hrevealed, hcausal, hretained⟩ := h
  obtain ⟨final, hfinal, hfinalAgrees, hfinalRevealed⟩ :=
    advanceObserved_revealTrace right.2 ids monitor s.causal
      (advanceObserved_noHit_of_some right.2 s.trace _ monitor hobserved) hagrees hrevealed
  obtain ⟨hcache, hkeygen, -⟩ := globalIndicesRevealResult_cache right.2 ids s.causal
  refine ⟨final, ?_, hfinalAgrees, hfinalRevealed, ⟨?_, ?_, hcausal.2.2.1, ?_, ?_⟩, ?_⟩
  · simp only [GlobalMonitoredCausalState.observed] at hobserved ⊢
    rw [RevealProbeOracleSimulation.advanceObserved_append_of_some right.2 _ monitor _ _
      hobserved]
    exact hfinal
  · dsimp only
    rw [hcache]
    exact hcausal.1
  · dsimp only
    rw [hcache]
    exact hcausal.2.1
  · dsimp only
    rw [hkeygen]
    exact hcausal.2.2.2.1
  · intro index value hvalue
    dsimp only at hvalue
    rw [← hfinalRevealed] at hvalue
    exact hfinalAgrees index value hvalue
  · intro input hmerkle output hkeygenOutput
    dsimp only at hkeygenOutput ⊢
    rw [hcache]
    rw [hkeygen] at hkeygenOutput
    exact hretained input hmerkle output hkeygenOutput

/-- A reveal of the trace of a list of reveals is at an index of the list. -/
theorem mem_of_reveal_mem_globalIndicesRevealTrace {table : GlobalChainValueIndex → Digest}
    {ids : List GlobalChainValueIndex} {index : GlobalChainValueIndex} {value : Digest}
    (h : RevealProbeOracleSimulation.ObservedAction.reveal index value ∈
      globalIndicesRevealTrace table ids) : index ∈ ids := by
  induction ids with
  | nil => simp [globalIndicesRevealTrace] at h
  | cons head ids ih =>
      simp only [globalIndicesRevealTrace, List.mem_cons] at h
      rcases h with h | h
      · cases h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-! ## The record and the log -/

/-- The entries of the record of two logs in a row. -/
theorem releaseEntries_append (l l' : SLog) :
    releaseEntries (l ++ l') = releaseEntries l ++ releaseEntries l' := by
  simp [releaseEntries]

/-- The record grows with the log. -/
theorem Released.mono_log {c : QueryCache HashSpec} {secretKey : SecretKey}
    {log log' : StagedLog} {index : GlobalChainValueIndex} (h : Released c secretKey log index) :
    Released c secretKey (log ++ log') index := by
  rcases h with h | ⟨key, data, hmem, h⟩ | ⟨leafIndex, message, signature, hmem, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨key, data, List.mem_append_left _ hmem, h⟩)
  · exact Or.inr (Or.inr ⟨leafIndex, message, signature, List.mem_append_left _ hmem, h⟩)

/-! ## The reply of a `tree` and the top grind -/

/-- A reply that matches the view is an answer exactly when the top grind of the view has a
codeword. -/
theorem TreeReplyMatches.isSome_iff {sk : IdealKey} {v : View} {b : TopIndex}
    {reply : Option AnswerA} (h : TreeReplyMatches sk v b reply) :
    reply.isSome ↔ (v.secretKey.topSigned b).isSome := by
  unfold TreeReplyMatches at h
  split at h
  · rename_i hnone
    simp [h, hnone]
  · rename_i signed hsome
    obtain ⟨d, rfl, -⟩ := h
    simp [hsome]

/-- An answer that matches the view is the data of a tree. -/
theorem TreeReplyMatches.exists_tree {sk : IdealKey} {v : View} {b : TopIndex}
    {reply : Option AnswerA} (h : TreeReplyMatches sk v b reply) (hsome : reply.isSome) :
    ∃ d : TreeData, reply = some (.tree d) := by
  unfold TreeReplyMatches at h
  split at h
  · rw [h] at hsome
    cases hsome
  · obtain ⟨d, hd, -⟩ := h
    exact ⟨d, hd⟩

/-! ## `TreeStep` -/

/-- `TreeStep` holds. A `tree` of the eager signer has the postcondition of `TreeStepPost` and
the leaf answers. -/
theorem treeStep : TreeStep := by
  intro v w pk initial st c l s b hstart x hx
  obtain ⟨hsource, hstable, hview, hright, hmonitor, hcovered⟩ := hstart
  obtain ⟨hcache, hreply⟩ := hsource.tree_run b x hx
  rw [hcache]
  have htable : v.table = w.1.2 := hstable.1.toStable.1.1
  have hparam := programmedGlobal_secretKey_parameter_eq v w hstable hview hright
  have hnext : GlobalMonitoredFilteredStateRelation v w.1 c
      (treeStepNext w.1.2 v.secretKey b s) := hmonitor.reveal _
  obtain ⟨-, -, hagrees, -, hcausal, -⟩ := hmonitor
  obtain ⟨-, -, -, -, hnextCausal, -⟩ := id hnext
  have hsigned : ∀ index, x.1.1.isSome →
      (index ∈ treeReleaseIndices v.secretKey b ↔
        TopSuffix v.secretKey b index ∨ TreeEnd b index) := by
    intro index hsome
    have htop := hreply.isSome_iff.mp hsome
    obtain ⟨⟨randomness, topEncoding⟩, htop⟩ := Option.isSome_iff_exists.mp htop
    exact mem_treeReleaseIndices v.secretKey b randomness topEncoding htop index
  have hnotSigned : ¬ x.1.1.isSome → treeReleaseIndices v.secretKey b = [] := by
    intro hnone
    have htop : v.secretKey.topSigned b = none := by
      cases htop : v.secretKey.topSigned b with
      | none => rfl
      | some signed => exact absurd (hreply.isSome_iff.mpr (by simp [htop])) hnone
    simp [treeReleaseIndices, htop]
  have hinstall : ∀ index, x.1.1.isSome ∧ (TopSuffix v.secretKey b index ∨ TreeEnd b index) →
      (treeStepNext w.1.2 v.secretKey b s).causal.revealed index = some (w.1.2 index) := by
    rintro index ⟨hsome, hmem⟩
    rw [treeStepNext_revealed]
    split_ifs with hcond
    · rfl
    · cases hvalue : s.causal.revealed index with
      | none => exact absurd ⟨(hsigned index hsome).mpr hmem, hvalue⟩ hcond
      | some value => rw [hcausal.2.2.2.2 index value hvalue]
  have hkeep : ∀ index,
      ¬ (x.1.1.isSome ∧ (TopSuffix v.secretKey b index ∨ TreeEnd b index)) →
      (treeStepNext w.1.2 v.secretKey b s).causal.revealed index = s.causal.revealed index := by
    intro index hnot
    rw [treeStepNext_revealed, ite_eq_right]
    rintro ⟨hmem, -⟩
    by_cases hsome : x.1.1.isSome
    · exact hnot ⟨hsome, (hsigned index hsome).mp hmem⟩
    · rw [hnotSigned hsome] at hmem
      cases hmem
  have hold : ∀ index, Released c v.secretKey (releaseEntries l) index →
      Released c v.secretKey (releaseEntries (l ++ [⟨.tree b, x.1.1⟩])) index := by
    intro index h
    rw [releaseEntries_append]
    exact h.mono_log
  have hnew : ∀ index ∈ treeReleaseIndices v.secretKey b,
      Released c v.secretKey (releaseEntries (l ++ [⟨.tree b, x.1.1⟩])) index := by
    intro index hmem
    by_cases hsome : x.1.1.isSome
    · obtain ⟨d, hd⟩ := hreply.exists_tree hsome
      rw [hd]
      exact (released_releaseEntries_append_tree c v.secretKey l b d index).mpr
        (Or.inr ((hsigned index hsome).mp hmem))
    · rw [hnotSigned hsome] at hmem
      cases hmem
  have hcoveredNext : GlobalMonitoredCausalStateCovered
      {index | Released c v.secretKey (releaseEntries (l ++ [⟨.tree b, x.1.1⟩])) index}
      (treeStepNext w.1.2 v.secretKey b s) := by
    refine ⟨fun index value hvalue => ?_, fun index value hvalue => ?_⟩
    · rw [treeStepNext_revealed] at hvalue
      split_ifs at hvalue with hcond
      · exact hnew index hcond.1
      · exact hold index (hcovered.1 index value hvalue)
    · rcases List.mem_append.mp hvalue with h | h
      · exact hold index (hcovered.2 index value h)
      · exact hnew index (List.mem_filter.mp (mem_of_reveal_mem_globalIndicesRevealTrace h)).1
  have hleaf : x.1.1.isSome → ∀ k : Fin topLifetime,
      GlobalLeafRevealsMatch (treeStepNext w.1.2 v.secretKey b s).causal
          (.inl (leafOfTreeKey b k))
          (fun chain => w.1.2 (chain, .inl (leafOfTreeKey b k), chainEndpointDigit)) ∧
        globalHiddenLeafProbe? (treeStepNext w.1.2 v.secretKey b s).causal
          (.inl (leafOfTreeKey b k))
          (fun chain => w.1.2 (chain, .inl (leafOfTreeKey b k), chainEndpointDigit)) =
          none := by
    intro hsome k
    have hmatch : GlobalLeafRevealsMatch (treeStepNext w.1.2 v.secretKey b s).causal
        (.inl (leafOfTreeKey b k))
        (fun chain => w.1.2 (chain, .inl (leafOfTreeKey b k), chainEndpointDigit)) :=
      fun chain => hinstall _ ⟨hsome, Or.inr ⟨k, rfl, rfl⟩⟩
    refine ⟨hmatch, (globalHiddenLeafProbe?_eq_none_iff _ _ _).mpr fun chain hnone => ?_⟩
    rw [hmatch chain] at hnone
    cases hnone
  refine ⟨⟨hreply, Or.inr hnext, hinstall, hkeep, hcoveredNext, fun hsome k => ?_⟩,
    fun hsome k => ?_⟩
  · obtain ⟨hmatch, hprobe⟩ := hleaf hsome k
    obtain ⟨output, -, houtput⟩ := programmedGlobal_leaf_cache_pair_of_reveals_match v w hstable
      hview hright (treeStepNext w.1.2 v.secretKey b s).causal hnextCausal.2.2.2.1
      hnextCausal.2.2.2.2 _ _ _ rfl hmatch
    exact ⟨hprobe, hmatch, fun hnone => ⟨output, houtput,
      globalFilteredCausalAttackerHashPlan_eq_leafRedirect w.1.1.secretKey _ _ _ _ output rfl
        hnone hprobe hmatch houtput⟩⟩
  · obtain ⟨hmatch, hprobe⟩ := hleaf hsome k
    obtain ⟨output, hleft, houtput⟩ := programmedGlobal_leaf_cache_pair_of_reveals_match v w
      hstable hview hright (treeStepNext w.1.2 v.secretKey b s).causal hnextCausal.2.2.2.1
      hnextCausal.2.2.2.2 _ _ _ rfl hmatch
    dsimp only
    rw [htable, ← hparam]
    refine ⟨output, hcausal.2.2.1 hleft, houtput, ?_⟩
    cases hcached : (treeStepNext w.1.2 v.secretKey b s).causal.cache
        (Concrete.CacheView.keyLeafInput w.1.1.secretKey.parameter
          (.inl (leafOfTreeKey b k))
          (fun chain => w.1.2 (chain, .inl (leafOfTreeKey b k), chainEndpointDigit))) with
    | none =>
        rw [globalFilteredCausalAttackerHashPlan_eq_leafRedirect w.1.1.secretKey _ _ _ _ output
          rfl hcached hprobe hmatch houtput]
        rfl
    | some cached =>
        have hplan : globalFilteredCausalAttackerHashPlan w.1.1.secretKey
            (Concrete.CacheView.keyLeafInput w.1.1.secretKey.parameter
              (.inl (leafOfTreeKey b k))
              (fun chain => w.1.2 (chain, .inl (leafOfTreeKey b k), chainEndpointDigit)))
            (treeStepNext w.1.2 v.secretKey b s).causal = .cached cached := by
          rw [globalFilteredCausalAttackerHashPlan, hcached]
        rw [hplan]
        rcases hnextCausal.2.1 _ with hsame | ⟨-, hnone⟩
        · rw [hcached, hcausal.2.2.1 hleft] at hsame
          rw [Option.some.inj hsame]
          rfl
        · rw [hcached] at hnone
          cases hnone

end LeanXmssStaged.CappedChain

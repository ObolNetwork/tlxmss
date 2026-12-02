module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationRight

/-!
# Proofs: the trace of the right-hand program and the bound of a hit

The enforced trace of each program of the world of the monitor has a hit with probability at most
`fuel / 2^128`. The finish relation turns a hidden coordinate of a forgery into a hit.
So an event of the prepared run that gives a hidden coordinate costs `(q + 462) / 2^128`.
The projections of the trace to the monitored steps are stated.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (AdaptiveRevealMonitor.State.empty ChainIndex Concrete.CacheView.encodingHash
    Digest Digit Encoding EncodingMonitor.State.empty FirstLaneOracleSimulation.CombinedHit
    FirstLaneOracleSimulation.ExperimentHit
    FirstLaneOracleSimulation.combinedHit_probability_eq_structuralExperiment
    FirstLaneOracleSimulation.eagerExperiment
    FirstLaneOracleSimulation.eagerExperiment_enforceHazardBound_eq_map
    FirstLaneOracleSimulation.eagerTraceImpl FirstLaneOracleSimulation.enforceEagerResult
    FirstLaneOracleSimulation.enforceHazardBound
    FirstLaneOracleSimulation.enforceHazardBound_isHazardQueryBoundP
    FirstLaneOracleSimulation.enforceHazardTrace
    FirstLaneOracleSimulation.enforceHazardTrace_eq_self_of_count_le
    FirstLaneOracleSimulation.hazardCount FirstLaneOracleSimulation.structuralExperiment
    FirstLaneOracleSimulation.structuralExperiment_empty_true_probability_le Forgery HashInput
    HashSpec RevealProbeOracleSimulation.ActionTrace RevealProbeOracleSimulation.ObservedAction
    RevealProbeOracleSimulation.ObservedAction.probe
    RevealProbeOracleSimulation.advanceObserved_append_of_some
    RevealProbeOracleSimulation.advanceObserved_eq_none_append
    RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true
    RevealProbeOracleSimulation.eagerTraceImpl RevealProbeOracleSimulation.runObserved
    TargetSum.decodeDigest digestBits topKeyOf)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-! ## A hidden coordinate is a hit -/

/-- Each final probe of a forged signature is a probe. -/
theorem signatureProbes_probe (g : Forgery) (x : Encoding)
    (action : RevealProbeOracleSimulation.ObservedAction GlobalChainValueIndex)
    (h : action ∈ SignatureProbes g x) : ∃ index target, action = .probe index target := by
  simp only [SignatureProbes, globalForgeryTopProbeTrace, List.mem_append, List.mem_ofFn,
    List.mem_flatten] at h
  rcases h with ⟨i, rfl⟩ | ⟨l, ⟨i, rfl⟩, h⟩
  · exact ⟨_, _, rfl⟩
  · obtain ⟨d, rfl⟩ := List.mem_ofFn.mp h
    exact ⟨_, _, rfl⟩

/-- The final probes have the bottom value of the forgery at each digit of the decode. -/
theorem bottomProbe_mem (g : Forgery) (x : Encoding) (i : ChainIndex) :
    RevealProbeOracleSimulation.ObservedAction.probe (i, .inl g.leafIndex, x i)
      (g.signature.chainValue i) ∈ SignatureProbes g x :=
  List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- The final probes have the top value of the forgery at every digit. -/
theorem topProbe_mem (g : Forgery) (x : Encoding) (i : ChainIndex) (d : Digit) :
    RevealProbeOracleSimulation.ObservedAction.probe (i, .inr (topKeyOf g.leafIndex), d)
      (g.signature.top.chainValue i) ∈ SignatureProbes g x := by
  refine List.mem_append_right _ ?_
  simp only [globalForgeryTopProbeTrace, List.mem_flatten, List.mem_ofFn]
  exact ⟨_, ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨d, rfl⟩⟩

/-- A probe of the table value at a coordinate outside the record is a hit.

The monitored relation and the coverage hold at the state `n`, and `probes` has only probes. -/
theorem runObserved_of_hidden_probe (v : View) (w : StableRight) (c : QueryCache HashSpec)
    (log : SLog) (n : GlobalMonitoredCausalState)
    (probes : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : n.bad w.1.2 ∨ (GlobalMonitoredFilteredStateRelation v w.1 c n ∧
      GlobalMonitoredCausalStateCovered {i | Released c v.secretKey (releaseEntries log) i} n))
    (hprobes : ∀ action ∈ probes, ∃ index target, action = .probe index target)
    (index : GlobalChainValueIndex) (target : Digest)
    (hmem : RevealProbeOracleSimulation.ObservedAction.probe index target ∈ probes)
    (hvalue : w.1.2 index = target)
    (hhidden : ¬ Released c v.secretKey (releaseEntries log) index) :
    RevealProbeOracleSimulation.runObserved w.1.2 AdaptiveRevealMonitor.State.empty
      (n.trace ++ probes) = true := by
  apply (RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true _ _ _).1
  rcases hstate with hbad | ⟨⟨monitor, hobserved, -, hrevealed, -, -⟩, hcovered, -⟩
  · exact RevealProbeOracleSimulation.advanceObserved_eq_none_append _ _ _ _ hbad
  · rw [RevealProbeOracleSimulation.advanceObserved_append_of_some _ _ monitor _ _ hobserved]
    apply (RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true _ _ _).2
    refine globalRunObserved_eq_true_of_probe_mem_of_no_reveal _ monitor probes index target ?_
      hmem hvalue ?_
    · rw [hrevealed]
      by_contra hsome
      obtain ⟨value, hvalue'⟩ := Option.ne_none_iff_exists'.mp hsome
      exact hhidden (hcovered index value hvalue')
    · intro value hreveal
      obtain ⟨_, _, h⟩ := hprobes _ hreveal
      cases h

/-- The final probes of a forged signature are 290 probes. -/
theorem signatureProbes_length (g : Forgery) (x : Encoding) :
    (SignatureProbes g x).length = forgeryProbeCount := by
  simp only [SignatureProbes, globalForgeryTopProbeTrace, List.length_append, List.length_ofFn,
    List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, forgeryProbeCount]

/-- The finish relation turns a hidden bottom or top value of a winning forgery into a hit.

The value of the forgery is the value of the table at a coordinate outside the record. -/
theorem finishMatches_hidden_hit (r : Outcome) (v : View) (w : StableRight)
    (y : SufCma.Forgery Xmss.Message AnswerA × SLog) (n : GlobalMonitoredCausalState)
    (probes : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (won : Bool) (hwon : won = true) (hfinish : FinishMatches r v w y won n probes)
    (s : Xmss.Signature)
    (hsignature : y.1.signature = .signature s) (x : Encoding)
    (hdecode : TargetSum.decodeDigest (Concrete.CacheView.encodingHash r.2 v.secretKey.parameter
      (toLeafIndex s.leafIndex) (toMessage y.1.message, (toSignature s).randomness)) = some x)
    (index : GlobalChainValueIndex)
    (hindex : (∃ i, index = (i, .inl (toLeafIndex s.leafIndex), x i) ∧
        (toSignature s).chainValue i = v.table index) ∨
      (∃ i d, index = (i, .inr (topKeyOf (toLeafIndex s.leafIndex)), d) ∧
        (toSignature s).top.chainValue i = v.table index))
    (hhidden : ¬ Released r.2 v.secretKey (releaseEntries y.2) index) :
    RevealProbeOracleSimulation.runObserved w.1.2 AdaptiveRevealMonitor.State.empty
      (n.trace ++ probes) = true := by
  subst hwon
  obtain ⟨hstable, hrest⟩ := hfinish
  have htable : v.table = w.1.2 := hstable.1.1.1.1
  rcases hrest with hbad | ⟨-, hstate, hcovered, hprobes⟩
  · apply (RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true _ _ _).1
    exact RevealProbeOracleSimulation.advanceObserved_eq_none_append _ _ _ _ hbad
  · have hp := hprobes s x rfl hsignature hdecode
    subst hp
    rcases hindex with ⟨i, rfl, hvalue⟩ | ⟨i, d, rfl, hvalue⟩
    · exact runObserved_of_hidden_probe v w r.2 y.2 n _ (Or.inr ⟨hstate, hcovered⟩)
        (signatureProbes_probe _ _) _ _ (bottomProbe_mem _ x i) (htable ▸ hvalue.symm) hhidden
    · exact runObserved_of_hidden_probe v w r.2 y.2 n _ (Or.inr ⟨hstate, hcovered⟩)
        (signatureProbes_probe _ _) _ _ (topProbe_mem _ x i d) (htable ▸ hvalue.symm) hhidden

/-! ## The bound of an event that the coupling turns into a hit -/

/-- A winning signature has a value of the table at a coordinate outside the record.

The coordinate is at a digit of the bottom decode, or at a digit of the top key. -/
def HiddenWin (z : Outcome × View) : Prop :=
  z.1.1.2.2 = true ∧ ∃ (s : Xmss.Signature) (x : Encoding) (index : GlobalChainValueIndex),
    z.1.1.2.1.1.signature = .signature s ∧
    TargetSum.decodeDigest (Concrete.CacheView.encodingHash z.1.2 z.2.secretKey.parameter
      (toLeafIndex s.leafIndex)
      (toMessage z.1.1.2.1.1.message, (toSignature s).randomness)) = some x ∧
    ((∃ i, index = (i, .inl (toLeafIndex s.leafIndex), x i) ∧
        (toSignature s).chainValue i = z.2.table index) ∨
      (∃ i d, index = (i, .inr (topKeyOf (toLeafIndex s.leafIndex)), d) ∧
        (toSignature s).top.chainValue i = z.2.table index)) ∧
    ¬ Released z.1.2 z.2.secretKey (releaseEntries z.1.1.2.1.2) index

/-! ## The projections of the trace -/

/-- An own hash call of the right-hand program is the monitored call of `OwnHashStep`.

The projection drops the actions of the encoding monitor. -/
def OwnHashProjects : Prop :=
  ∀ (r : RightStart) (table : GlobalChainValueIndex → Digest) (input : HashInput)
    (state : GlobalCausalHashState),
    (fun x => (x.1, x.2.chainActions)) <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (globalFirstLaneOracleExecution r.view r.edgeHigh (.inr input) state)).run =ᵈ
      (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh (globalChainValueHighTableOfEdges r.edgeHigh)
          r.view.secretKey input).run state)).run

/-- The binding of the right-hand program has the draws of `bindingDraws` on its own cache.

Its trace has no chain action and no hazard, and it changes only the cache of the state. -/
def BindingProjects : Prop :=
  ∀ (r : RightStart) (table : GlobalChainValueIndex → Digest) (s : RightState) (st : StateE)
    (q : RequestA), st.bound = s.bound → st.found = s.found →
    st.key.publicParam = r.key.publicParam → st.key.seed = r.key.seed →
    let run := (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((simulateQ (rightSignerImpl r) (rightBindingDraws r s q)).run s.causal)).run
    ((fun x => (x.1.1, x.1.2.cache)) <$> run =ᵈ
      (fun y => ((y.1.bound, y.1.found), y.2)) <$>
        (simulateQ HashSpec.romImpl (bindingDraws st q)).run s.causal.cache) ∧
    ∀ x ∈ support run, x.2.chainActions = [] ∧ FirstLaneOracleSimulation.hazardCount x.2 = 0 ∧
      x.1.2 = s.causal.setCache x.1.2.cache

end LeanXmssStaged.CappedChain

module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedGlobalCausalSetup
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointReveal
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.BindingTrace

/-!
# Proofs: the chain ends as reveals of the hidden-value world

The staged scheme sends the ends of every top key at the start, and the ends of a bottom tree at
`tree`.

Here these are reveals of a list of indices of the eager table.

A reveal makes no probe, and a reveal of ends leaves every index below the end as it was.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (ChainIndex Digest RevealProbeOracleSimulation.IsProbeQuery
    RevealProbeOracleSimulation.revealQuery_isProbeQueryBoundP
    RevealProbeOracleSimulation.simulate_eagerTrace_revealQuery TopIndex chainEndpointDigit
    topLifetime)
open XmssSecurity.CappedChain

open XmssSecurity.RevealProbeOracleSimulation (World revealQuery eagerTraceImpl ActionTrace)

/-- Reveal a list of table indices, in order. -/
noncomputable def revealGlobalIndices :
    List GlobalChainValueIndex →
      StateT GlobalCausalHashState (OracleComp (World GlobalChainValueIndex)) Unit
  | [] => pure ()
  | index :: indices => fun state => do
      let value ← revealQuery index
      (revealGlobalIndices indices).run (state.recordReveal index value)

/-- The state after the reveals, with the values of an eager table. -/
def globalIndicesRevealResult (table : GlobalChainValueIndex → Digest) :
    List GlobalChainValueIndex → GlobalCausalHashState → GlobalCausalHashState
  | [], state => state
  | index :: indices, state =>
      globalIndicesRevealResult table indices (state.recordReveal index (table index))

/-- The trace of the reveals, with the values of an eager table. -/
def globalIndicesRevealTrace (table : GlobalChainValueIndex → Digest) :
    List GlobalChainValueIndex → ActionTrace GlobalChainValueIndex
  | [] => []
  | index :: indices => .reveal index (table index) :: globalIndicesRevealTrace table indices

theorem simulate_eagerTrace_revealGlobalIndices
    (table : GlobalChainValueIndex → Digest) (indices : List GlobalChainValueIndex)
    (state : GlobalCausalHashState) :
    (simulateQ (eagerTraceImpl table) ((revealGlobalIndices indices).run state)).run =
      pure (((), globalIndicesRevealResult table indices state),
        globalIndicesRevealTrace table indices) := by
  induction indices generalizing state with
  | nil => simp [revealGlobalIndices, globalIndicesRevealResult, globalIndicesRevealTrace]
  | cons index indices ih =>
      rw [revealGlobalIndices]
      change (simulateQ (eagerTraceImpl table) (do
          let value ← revealQuery index
          (revealGlobalIndices indices).run (state.recordReveal index value))).run = _
      rw [simulateQ_bind, WriterT.run_bind',
          RevealProbeOracleSimulation.simulate_eagerTrace_revealQuery]
      simp only [pure_bind]
      rw [ih]
      simp [globalIndicesRevealResult, globalIndicesRevealTrace]

/-- A reveal makes no probe. -/
theorem revealGlobalIndices_run_isProbeQueryBoundP (indices : List GlobalChainValueIndex)
    (state : GlobalCausalHashState) :
    (revealGlobalIndices indices).run state
        |>.IsQueryBoundP RevealProbeOracleSimulation.IsProbeQuery 0 := by
  induction indices generalizing state with
  | nil => simp [revealGlobalIndices]
  | cons index indices ih =>
      rw [revealGlobalIndices]
      apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (RevealProbeOracleSimulation.revealQuery_isProbeQueryBoundP index 0)
      intro value _hvalue
      exact ih (state.recordReveal index value)

theorem globalIndicesRevealResult_revealed_of_not_mem (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState)
    (index : GlobalChainValueIndex) (hnotmem : index ∉ indices) :
    (globalIndicesRevealResult table indices state).revealed index = state.revealed index := by
  induction indices generalizing state with
  | nil => rfl
  | cons head indices ih =>
      simp only [List.mem_cons, not_or] at hnotmem
      rw [globalIndicesRevealResult, ih _ hnotmem.2]
      simp [GlobalCausalHashState.recordReveal, Function.update_of_ne hnotmem.1]

theorem globalIndicesRevealResult_revealed_of_mem (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState)
    (index : GlobalChainValueIndex) (hmem : index ∈ indices) :
    (globalIndicesRevealResult table indices state).revealed index = some (table index) := by
  induction indices generalizing state with
  | nil => simp at hmem
  | cons head indices ih =>
      rw [globalIndicesRevealResult]
      by_cases hin : index ∈ indices
      · exact ih _ hin
      · have hhead : index = head := by simpa [hin] using hmem
        subst hhead
        rw [globalIndicesRevealResult_revealed_of_not_mem table indices _ index hin]
        simp [GlobalCausalHashState.recordReveal]

theorem globalIndicesRevealResult_cache (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState) :
    (globalIndicesRevealResult table indices state).cache = state.cache ∧
      (globalIndicesRevealResult table indices state).keygenCache = state.keygenCache ∧
      (globalIndicesRevealResult table indices state).probes = state.probes := by
  induction indices generalizing state with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons head indices ih =>
      rw [globalIndicesRevealResult]
      exact ih _

/-! ## The chain ends -/

/-- The ends of every chain of every top key. -/
noncomputable def topEndIndices : List GlobalChainValueIndex :=
  (Finset.univ : Finset (ChainIndex × TopIndex)).toList.map fun index =>
    (index.1, .inr index.2, chainEndpointDigit)

/-- The ends of every chain of the keys of bottom tree `key`. -/
noncomputable def treeEndIndices (key : TopIndex) : List GlobalChainValueIndex :=
  (Finset.univ : Finset (ChainIndex × Fin topLifetime)).toList.map fun index =>
    (index.1, .inl (leafOfTreeKey key index.2), chainEndpointDigit)

end LeanXmssStaged.CappedChain

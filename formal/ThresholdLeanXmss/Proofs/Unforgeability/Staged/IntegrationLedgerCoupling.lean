module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerInit
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStable

/-!
# Proofs: the composition of the coupling with the ledger

The run of the instrumented signer is the run of `countImpl` on one state.
Four statements compose to the coupling of the whole run with the right-hand experiment.
They are the joint start, the first state, the step and the check with ordered limits.
The count limit is `q + 172` and the hit limit is `q + 172 + forgeryProbeCount`.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheView.digestAt Concrete.CacheView.encodingHash Digest Encoding
    FirstLaneOracleSimulation.ActionTrace.chainActions_append
    FirstLaneOracleSimulation.ActionTrace.encodingActions_append
    FirstLaneOracleSimulation.CombinedHit.enforce_append_of_prefix
    FirstLaneOracleSimulation.eagerExperiment FirstLaneOracleSimulation.eagerTraceImpl
    FirstLaneOracleSimulation.hazardCount_append
    FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp HashCachesAgreeOn HashSpec
    PublicParameter RevealProbeOracleSimulation.ActionTrace
    RevealProbeOracleSimulation.TraceAgrees RevealProbeOracleSimulation.emitObservedTrace
    RevealProbeOracleSimulation.observedProbeCount TargetSum.decodeDigest relTriple_with_support)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The left run on one state -/

/-- The run of `countImpl` is the run of the instrumented signer. -/
theorem countImpl_run (v : View) {α : Type} (oa : OracleComp AdversarySpec α) (s : LedgerState)
    (c : QueryCache HashSpec) :
    (simulateQ (countImpl v) oa).run (s, c) =
      (fun x => (x.1.1, (x.1.2, x.2))) <$> ((simulateQ (ledgerImpl v) oa).run s).run c := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure x => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, countImpl, StateT.run_mk,
        bind_map_left, map_bind, ih]

/-! ## The right-hand experiment after its start -/

/-- The final probes have no reveal, so each table agrees with them. -/
theorem rightProbes_agrees (table : GlobalChainValueIndex → Digest) (r : RightStart)
    (w : RightResult × RightState) :
    RevealProbeOracleSimulation.TraceAgrees table (rightResultProbes r w) := by
  apply traceAgrees_of_all_probes
  intro action haction
  simp only [rightResultProbes, rightProbes] at haction
  split at haction
  · split at haction
    · exact signatureProbes_probe _ _ action haction
    · simp at haction
  · simp at haction

/-! ## The final probes -/

/-- A trace has at most one probe for each action. -/
theorem observedProbeCount_le_length
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    RevealProbeOracleSimulation.observedProbeCount trace ≤ trace.length := by
  induction trace with
  | nil => exact le_rfl
  | cons action trace ih =>
      cases action <;> simp only [RevealProbeOracleSimulation.observedProbeCount,
        List.length_cons] <;> omega

/-- The final probes are at most `forgeryProbeCount` actions. -/
theorem rightResultProbes_length_le (r : RightStart) (w : RightResult × RightState) :
    (rightResultProbes r w).length ≤ forgeryProbeCount := by
  simp only [rightResultProbes, rightProbes]
  split
  · split
    · exact (signatureProbes_length _ _).le
    · simp
  · simp

/-- Take a winning signature with a successful decode. Its final probes are the probes of the decode
in a cache that agrees on the encoding inputs. -/
theorem rightResultProbes_of_decode (r : RightStart) (w : RightResult × RightState)
    (c : QueryCache HashSpec) (parameter : PublicParameter)
    (hparameter : r.view.secretKey.parameter = parameter)
    (hagree : HashCachesAgreeOn (GlobalSigningComparableHashInput parameter) c w.2.causal.cache)
    (s : Xmss.Signature) (e : Encoding) (hwon : w.1.2 = true)
    (hsignature : w.1.1.1.signature = .signature s)
    (hdecode : TargetSum.decodeDigest (Concrete.CacheView.encodingHash c parameter
      (toLeafIndex s.leafIndex) (toMessage w.1.1.1.message, (toSignature s).randomness)) = some e) :
    rightResultProbes r w =
      SignatureProbes ⟨toLeafIndex s.leafIndex, toMessage w.1.1.1.message, toSignature s⟩ e := by
  obtain ⟨⟨⟨y, log⟩, won⟩, st⟩ := w
  dsimp only at hwon hsignature hdecode hagree ⊢
  subst hwon hparameter
  have hhash : Concrete.CacheView.encodingHash st.causal.cache r.view.secretKey.parameter
      (toLeafIndex s.leafIndex) (toMessage y.message, (toSignature s).randomness) =
      Concrete.CacheView.encodingHash c r.view.secretKey.parameter
      (toLeafIndex s.leafIndex) (toMessage y.message, (toSignature s).randomness) := by
    rw [Concrete.CacheView.encodingHash, Concrete.CacheView.encodingHash,
      Concrete.CacheView.digestAt, Concrete.CacheView.digestAt, hagree _ ⟨_, _, _, rfl⟩]
  delta rightResultProbes rightProbes
  rw [hsignature]
  dsimp only
  rw [hhash, hdecode]

end LeanXmssStaged.CappedChain

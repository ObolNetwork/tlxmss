module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationSeed
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Ledger
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointTransport
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneAlignedHash

/-!
# Proofs: the run of the seed lane is the actual run of the adversary with a trace

The signer of the game runs the adversary with a trace. Its log is the requests of the trace, and
the trace is the trace of `tracedImpl`. So `laneRun` is the actual run with a trace.
The bound of the seed lane then holds on each prepared run with the left marginal of `Starts`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec OracleWorld SigningCacheTrace)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The log of the signer is the requests of the trace -/

/-- The signer of the game, on the adversary with a trace, logs the requests of the trace.

The trace and the state are those of `tracedImpl`. -/
theorem signerRun_withTrace {α : Type} (oa : OracleComp AdversarySpec α) (st : StateE) :
    ((simulateQ signerImpl (simulateQ traceImpl oa).run).run st).run =
      (fun z => (((z.1.1, z.2), z.1.2), Event.requests z.2)) <$>
        ((simulateQ tracedImpl oa).run st).run := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp [Event.requests]
  | query_bind t k ih =>
      simp only [signerImpl, traceImpl] at ih
      rcases t with (n | input) | q <;>
        simp [simulateQ_bind, traceImpl, eventOf, tracedImpl, signerImpl, ih, Event.requests,
          map_bind, bind_map_left, Functor.map_map, SufCma.signingOracle] <;>
        · erw [WriterT.run_monadLift']
          simp [bind_map_left]
          rfl

/-- The adversary with a trace, with the signer of the game, is `tracedImpl` with its log. -/
theorem runWithSigner_withTrace_eq {α : Type} (main : PublicKeyA → OracleComp AdversarySpec α)
    (publicKey : PublicKeyA) (st : StateE) :
    runWithSigner schemeEager (withTrace main publicKey) st =
      (fun z => ((z.1.1, z.2), Event.requests z.2)) <$>
        ((simulateQ tracedImpl (main publicKey)).run st).run := by
  rw [runWithSigner, withTrace, ← signerImpl, signerRun_withTrace, Functor.map_map]

/-! ## The run of the seed lane -/

/-- The run of the seed lane is the actual run of the adversary with a trace. -/
theorem laneRunIsStagedRun : LaneRunIsStagedRun := by
  intro a
  have hbody : (do
      let (publicKey, st) ← keyGenE
      let ((forgery, _), trace) ← ((simulateQ tracedImpl (a.main publicKey)).run st).run
      let won ← SufCma.checkForgery schemeEager publicKey (forgery, Event.requests trace)
      pure (st.key, publicKey, trace, forgery, won) : OracleComp OracleWorld _) =
      laneOf <$> (do
        let keys ← keyGenE
        let y ← runWithSigner schemeEager (withTrace a.main keys.1) keys.2
        let z ← checkTraced keys.1 y
        pure (keys, y, z)) := by
    simp only [map_bind, runWithSigner_withTrace_eq, bind_map_left, checkTraced, map_pure, laneOf]
  have h : laneRun a = (fun r => laneOf r.1) <$> stagedRun (withTrace a.main) checkTraced := by
    unfold laneRun SufCma.runIn
    rw [hbody]
    simp only [SufCma.randomOracleModel, pure_bind]
    change Prod.fst <$> (simulateQ HashSpec.romImpl (laneOf <$> _)).run ∅ = _
    rw [simulateQ_map, StateT.run_map, Functor.map_map, stagedRun]
  rw [h]

/-- The adversary with a trace makes the queries of the adversary, so it keeps each bound. -/
theorem isQueryBoundP_withTrace {α : Type} (main : PublicKeyA → OracleComp AdversarySpec α)
    (publicKey : PublicKeyA) (p : AdversarySpec.Domain → Prop) [DecidablePred p] (n : ℕ)
    (h : IsQueryBoundP (main publicKey) p n) : IsQueryBoundP (withTrace main publicKey) p n :=
  (isQueryBoundP_iff_of_map_eq (withTrace_erase main publicKey)).2 h

end LeanXmssStaged.CappedChain

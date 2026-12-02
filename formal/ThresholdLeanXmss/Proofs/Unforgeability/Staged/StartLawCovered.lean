module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawEntries

/-!
# Proofs: the replay law under a covering run

The two key generations hash in different orders.
In the lazy random oracle the two runs commute, so a replay in a covering run has the law of a run.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-- A run from a cache that resolves the computation draws nothing. -/
theorem run_randomOracle_of_resolves {α : Type} {c : QueryCache HashSpec}
    {comp : OracleComp HashSpec α} {v : α} (h : Resolves c comp v) :
    (simulateQ randomOracle comp).run c = pure (v, c) := by
  induction h with
  | pure value => rfl
  | query input answer hanswer next value _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [QueryImpl.withCaching_run_some _ hanswer, pure_bind]
      exact ih

/-- The replay of a computation in the final cache of a run that covers it has the law of a
run of the computation alone. -/
theorem evalDist_replayRun_of_covered {α β : Type} (W : OracleComp HashSpec β)
    (M : OracleComp HashSpec α)
    (hcov : ∀ w ∈ support ((simulateQ randomOracle W).run ∅), ∃ r, Resolves w.2 M r) :
    ((fun w => replayRun w.2 M) <$> (simulateQ randomOracle W).run ∅) =ᵈ
      ((simulateQ randomOracle M).run ∅) := by
  symm
  calc ((simulateQ randomOracle M).run ∅)
      =ᵈ ((simulateQ randomOracle M).run ∅ >>= fun m =>
          (simulateQ randomOracle W).run m.2 >>= fun w => pure (replayRun w.2 M)) := by
        rw [← bind_pure ((simulateQ randomOracle M).run ∅)]
        rw [bind_assoc]
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun m hm => ?_
        simp only [pure_bind]
        have hres := DeterministicSigning.resolves_of_run M ∅ m hm
        have hval : ∀ w ∈ support ((simulateQ randomOracle W).run m.2), replayRun w.2 M = m :=
          fun w hw => by
            unfold replayRun
            rw [← replay_run_mono hres (DeterministicSigning.cache_le_of_run W m.2 w hw)]
            exact run_eq_replay M ∅ m hm
        refine (OracleComp.EvalDistEq.bind_const ((simulateQ randomOracle W).run m.2)
          (pure m : ProbComp (α × QueryCache HashSpec))).symm.trans
          (OracleComp.EvalDistEq.bind_congr_of_support _ fun w hw => ?_)
        rw [hval w hw]
    _ =ᵈ ((simulateQ randomOracle W).run ∅ >>= fun w =>
          (simulateQ randomOracle M).run w.2 >>= fun m => pure (replayRun m.2 M)) :=
        letI : MeasurableSpace (α × QueryCache HashSpec) := ⊤
        EvalDistEq.of_evalDist_eq
          (EthLib.Cryptography.HashSig.evalDist_simulateQ_run_bind_swap M W ∅
            fun _ _ c => pure (replayRun c M))
    _ =ᵈ ((fun w => replayRun w.2 M) <$> (simulateQ randomOracle W).run ∅) := by
        rw [map_eq_bind_pure_comp]
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun w hw => ?_
        obtain ⟨r, hr⟩ := hcov w hw
        rw [run_randomOracle_of_resolves hr, pure_bind]
        rfl

end LeanXmssStaged.CappedChain

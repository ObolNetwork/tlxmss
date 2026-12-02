module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedShareCommon

/-!
# The corruption query of the staged hop

`corruptContract` proves `∀ i, QueryContract (hopInduction C) (.inr (.corrupt i))` from
`SimulatorContract` and `InnerStep` at `hopInduction C`. After the stop, the two sides refuse.
`coupled_of_core` gives the relation after the query.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.CorruptProof

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.ExposureProof (withBit)
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point Keys)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The left side -/

/-- The left corruption query to the threshold-PRF experiment is a step of the simulator under the
next log. -/
theorem leftRun_askCorrupt (answers : Answers) (s : LeftWorld C) {i : C.Party} {next : Log C}
    (hstep : s.log.step true (.corrupt i) = some next) :
    leftRun answers (liftM (askB (C := C) (.corrupt i)) : MonitorM C (Option (OperatorKeys C))) s =
      (fun z => (some z.1, z.2)) <$> leftSim answers next ((simulator C).corrupt i) s := by
  erw [leftRun_liftM, simulateQ_askB]
  have hstep' : Log.step true s.ideal.1 (.corrupt i) = some next := hstep
  show _ <$> answersRun answers (idealStepOver deferredSource s.ideal (.inr (.corrupt i))) s.cache = _
  simp only [idealStepOver, hstep']
  simp only [leftSim, answersRun, bind_pure_comp, simulateQ_map, StateT.run_map]
  erw [Functor.map_map, Functor.map_map]
  rfl

/-- The corruption of `D` is its cap test and one query `corrupt` of the threshold-PRF
experiment. -/
theorem leftRun_corrupt (answers : Answers) (publicParam : PublicParam) (i : C.Party) (s : LeftWorld C) :
    leftRun answers (answerMonitored publicParam (.corrupt i)) s =
      if C.t - 1 < (insert i s.monitor.signer.corrupt).card then pure (none, s)
      else (fun z => (some ((z.1.getD ⟨fun _ => ⟨0, 0, 0, 0⟩, fun _ => ⟨0, 0, 0, 0⟩⟩).withParam publicParam),
          { z.2 with monitor := { z.2.monitor with signer :=
            { s.monitor.signer with corrupt := insert i s.monitor.signer.corrupt } } })) <$>
        leftRun answers (liftM (askB (C := C) (.corrupt i)) : MonitorM C (Option (OperatorKeys C))) s := by
  simp only [answerMonitored, answerPlain, leftRun_bind, leftRun_get, pure_bind]
  split_ifs with hg
  · simp only [answerWith, hg, ↓reduceIte]
    simp [leftRun_modify, leftRun_pure]
    rfl
  · simp only [answerWith, hg, ↓reduceIte]
    simp [keysD, leftRun_modify, leftRun_pure]
    erw [leftRun_map, leftRun_liftM, leftRun_liftM, simulateQ_map]
    simp [StateT.run_map, Functor.map_map, answersRun]
    rfl

/-! ## The right side -/

theorem rightRun_corrupt_none (answers : Answers) (pk : PublicKeyA) (i : C.Party) (w : StagedRun.World C)
    (hstep : w.r.log.step true (.corrupt i) = none) :
    rightRun answers (answerR pk (.corrupt i)) w = pure (none, w) := by
  simp only [answerR, rightRun_bind, rightRun_get, pure_bind, hstep]
  exact rightRun_pure answers _ w

theorem rightRun_corrupt_some (answers : Answers) (pk : PublicKeyA) (i : C.Party) (w : StagedRun.World C)
    {next : Log C} (hstep : w.r.log.step true (.corrupt i) = some next) :
    rightRun answers (answerR pk (.corrupt i)) w =
      (fun z => (some (z.1.withParam pk.publicKey.publicParam), z.2)) <$>
        rightRun answers (runSim next ((simulator C).corrupt i)) w := by
  simp only [answerR, rightRun_bind, rightRun_get, pure_bind, hstep]
  rw [map_eq_bind_pure_comp]
  exact bind_congr fun z => rightRun_pure answers _ z.2

/-! ## The coupling -/

/-- On an accepted corruption, the left log and the right log take the same step. The entry of the
pending-query induction (`innerCuts.sweepEntry`) gives the invariant inside the sweep. The one
simulator gives the same keys and the same state of the simulator on the two sides, and the two
sides add `P` of the staged public key. -/
theorem accept_coupled (hsim : SimulatorContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA}
    {i : C.Party} {s : LeftWorld C} {w : StagedRun.World C} (hrel : Rel (hopInduction C) answers pk s w)
    (hcap : ¬C.t - 1 < (insert i w.r.log.corrupt).card) :
    RelTriple (leftRun answers (answerMonitored pk.publicKey.publicParam (.corrupt i)) s)
      (rightRun answers (answerR pk (.corrupt i)) w)
      fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2 := by
  have hcorrupt : s.monitor.signer.corrupt = w.r.log.corrupt := by
    rw [← hrel.synced.guard.1, hrel.synced.log]
  obtain ⟨next, hstepL, hlogInv⟩ := RealIdentity.step_corrupt hrel.synced.guard (i := i) (by rwa [hcorrupt])
  have hstepR : w.r.log.step true (.corrupt i) = some next := by
    rw [← hrel.synced.log]
    exact hstepL
  have hinv' : (hopInduction C).Inv pk (.corrupt i) next (withBit false w) :=
    ExposureProof.innerCuts.sweepEntry pk w.r.log next (withBit false w) i hrel.pending hstepR
  have hin' : Inner answers pk (.corrupt i) next w :=
    { hrel.inner with read := (hopInduction C).content _ _ _ _ hinv' }
  rw [leftRun_corrupt, ite_eq_right (by rwa [hcorrupt]), leftRun_askCorrupt answers s hstepL,
    rightRun_corrupt_some answers pk i w hstepR]
  erw [Functor.map_map]
  refine relTriple_map_left (relTriple_map_right (relTriple_post_mono
    (relTriple_and_support (hsim answers pk (.corrupt i) next _ _ s w hrel.shared hin' hinv' hrel.synced.sim)) ?_))
  rintro a b ⟨⟨hab, hsh, hsm, hlg, hr⟩, ha, -⟩
  obtain ⟨hmon, hlogL⟩ := leftSim_support ha
  obtain ⟨⟨key, dealer, bound, trees, topSeed, pads, fresh, openings⟩, hcache⟩ := hsh
  rw [hmon] at dealer bound trees
  refine ⟨congrArg (fun keys => some (keys.withParam pk.publicKey.publicParam)) hab,
    ⟨⟨key, dealer, bound, trees, topSeed, pads, fresh, openings⟩, hcache⟩,
    ⟨hsm, hlogL.trans hlg.symm, hlogL ▸ hlogInv, ?_, ?_⟩⟩
  · show a.2.monitor.log = b.2.r.operatorLog
    rw [hmon, hr]
    exact hrel.synced.operatorLog
  · show a.2.monitor.stop = b.2.r.alternative
    rw [hmon, hr]
    exact hrel.synced.stop

/-- In the body of a corruption with no stop, the cap test of `D` and the step of the log of the
threshold-PRF experiment are one test on one set (`step_corrupt` of the real identity). Over the
cap, the two sides refuse and change no state. A repeated corruption takes the same test, so it
needs no own branch. -/
theorem body_coupled (hsim : SimulatorContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA}
    (i : C.Party) {s : LeftWorld C} {w : StagedRun.World C} (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers (answerMonitored pk.publicKey.publicParam (.corrupt i)) s)
      (rightRun answers (answerR pk (.corrupt i)) w)
      fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2 := by
  have hcorrupt : s.monitor.signer.corrupt = w.r.log.corrupt := by
    rw [← hrel.synced.guard.1, hrel.synced.log]
  by_cases hcap : C.t - 1 < (insert i w.r.log.corrupt).card
  · have hstep : w.r.log.step true (.corrupt i) = none := by
      simp only [Log.step, hcap, ↓reduceIte]
    rw [leftRun_corrupt, ite_eq_left (by rwa [hcorrupt]), rightRun_corrupt_none answers pk i w hstep]
    exact relTriple_pure_pure ⟨rfl, hrel.shared, hrel.synced⟩
  · exact accept_coupled hsim hrel hcap

/-- The corruption query on `SharedAt` and `Synced`, with the stop test and the log of the
operators. -/
theorem corrupt_core (hsim : SimulatorContract (hopInduction C)) (answers : Answers) (pk : PublicKeyA)
    (i : C.Party) (s : LeftWorld C) (w : StagedRun.World C) (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers ((ownMonitored (C := C) + operatorMonitored (C := C) pk.publicKey.publicParam)
        (.inr (.corrupt i))) s)
      (rightRun answers ((ownR (C := C) + operatorR (C := C) pk) (.inr (.corrupt i))) w)
      fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2 := by
  simp only [QueryImpl.add_apply_inr, operatorMonitored, operatorR]
  rw [leftRun_bind, leftRun_get, pure_bind, rightRun_bind, rightRun_get, hrel.synced.stop]
  simp only [pure_bind]
  cases halt : w.r.alternative with
  | some stop =>
    simp only [Option.isSome_some, ↓reduceIte]
    erw [leftRun_bind, leftRun_modify, pure_bind, leftRun_pure, rightRun_bind, rightRun_modify, pure_bind,
      rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, append_shared_synced hrel.shared hrel.synced (.corrupt i) none⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    erw [leftRun_bind, rightRun_bind]
    refine relTriple_bind (body_coupled hsim i hrel) fun a b hab => ?_
    erw [leftRun_bind, leftRun_modify, pure_bind, leftRun_pure, rightRun_bind, rightRun_modify, pure_bind,
      rightRun_pure]
    rw [← hab.1]
    exact relTriple_pure_pure ⟨rfl, append_shared_synced hab.2.1 hab.2.2 (.corrupt i) a.1⟩

/-- The corruption query of the staged hop. -/
theorem corruptContract (hsim : SimulatorContract (hopInduction C)) (hinner : InnerStep (hopInduction C)) :
    ∀ i, QueryContract (hopInduction C) (.inr (.corrupt i)) :=
  fun i answers pk => coupled_of_core hinner _ fun s w hrel => corrupt_core hsim answers pk i s w hrel

end ThresholdLeanXmss.Reduction.StagedCoupling.CorruptProof

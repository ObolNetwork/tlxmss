module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.CouplingControls
public import ThresholdLeanXmssTest.Reduction.Checks
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReductionBudget

/-!
# The flag and the control of the rule of use

- `doubleSignLoses`: two `sign` requests at one leaf index never win, so the advantage is zero.
- `flagKeepsWin`: after the alternative opening, a query of the adversary makes no request to the
  staged signer, and it keeps the alternative opening.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.FlagControlsProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA)
open ThresholdLeanXmss.Tprf

/-- Two `sign` requests at one leaf index never win, so the advantage is zero. -/
theorem doubleSignLoses : DoubleSignLoses := by
  intro leafIndex message forgery
  unfold SufCma.advantage SufCma.runIn
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hbt => ?_
  rw [mem_support_bind_iff] at hb
  obtain ⟨cache, -, hb⟩ := hb
  have hgame := support_simulateQ_run'_subset (n := ProbComp) _ _ cache hb
  rw [SufCma.game, mem_support_bind_iff] at hgame
  obtain ⟨keys, -, hgame⟩ := hgame
  rw [SufCma.gameAfterKeys, mem_support_bind_iff] at hgame
  obtain ⟨x, hx, hcheck⟩ := hgame
  unfold SufCma.checkForgery at hcheck
  rw [mem_support_bind_iff] at hcheck
  obtain ⟨verified, -, hcheck⟩ := hcheck
  rw [support_pure, Set.mem_singleton_iff, hbt] at hcheck
  simp [doubleSign, SufCma.signingOracle] at hx
  obtain ⟨a₁, k₁, -, a₂, k₂, -, hxeq⟩ := hx
  subst hxeq
  have hnot : ¬schemeA.Admissible [⟨RequestA.sign leafIndex message, a₁⟩, ⟨RequestA.sign leafIndex message, a₂⟩] :=
    not_admissible_second_sign leafIndex message message a₁ a₂
  simp [hnot] at hcheck

variable {C : Committee}

/-- The request predicate of the staged game. -/
abbrev IsReq := SufCma.IsAdversaryRequest HashSpec RequestA AnswerA

theorem simulatorOracle_liftM (log : Log C) {α : Type} (pc : ProbComp α) :
    simulateQ (simulatorOracle (C := C) log) (liftM pc : OracleComp SimulatorSpec α) =
      (liftM (liftM pc : OracleComp StagedSpec α) : RM C α) := by
  induction pc using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    simp only [liftM_bind, simulateQ_bind, ih]
    congr 1

/-- The hash table of the simulator samples coins and reads no value of `f`. -/
theorem readHash_run (input : HashSig.HashInput) (sim : SimulatorState C) :
    ∃ pc : ProbComp (HashSig.HashOutput × SimulatorState C),
      (readHash input).run sim = (liftM pc : OracleComp SimulatorSpec _) := by
  unfold readHash
  cases h : sim.table input with
  | some output => exact ⟨pure (output, sim), by simp [h]⟩
  | none =>
      refine ⟨($ᵗ HashSig.HashOutput) >>= fun output =>
        pure (output, { sim with table := Function.update sim.table input (some output) }), ?_⟩
      simp [h]

/-- A tagged hash call of the adversary is a run of the simulator on coins alone. -/
theorem ownR_tagged_run (input : HashSig.HashInput) (h : Tagged input) (st : RState C) :
    ∃ pc : ProbComp (HashSig.HashOutput × SimulatorState C), (ownR (C := C) (.inr input)).run st =
      (liftM pc : OracleComp StagedSpec _) >>= fun p => pure (p.1, { st with sim := p.2, log := st.log }) := by
  obtain ⟨pc, hpc⟩ := readHash_run input st.sim
  refine ⟨pc, ?_⟩
  simp only [ownR, h, ite_true, runSim, simulator, StateT.run_bind, StateT.run_get, pure_bind, hpc,
    simulatorOracle_liftM, StateT.run_monadLift, monadLift_self, bind_assoc, StateT.run_modify, StateT.run_pure]
  rfl

/-- After the alternative opening, a query of the adversary makes no request to the staged signer,
and it keeps the alternative opening. -/
theorem flagKeepsWin : FlagKeepsWin C := by
  intro pk t st hst
  have hcoin : ∀ {β : Type} (pc : ProbComp β), IsQueryBoundP (liftM pc : OracleComp StagedSpec β) IsReq 0 :=
    ReductionBudget.isQueryBoundP_liftM_probComp _ fun _ h => h
  rcases t with (n | input) | request
  · have hrun : (ownR (C := C) (.inl n)).run st =
        (liftM (StagedSpec.query (.inl (.inl n))) : OracleComp StagedSpec _) >>= fun a => pure (a, st) := by
      simp [ownR, StateT.run_monadLift]
    change IsQueryBoundP ((ownR (C := C) (.inl n)).run st) IsReq 0 ∧
      (fun z => z.2.alternative) <$> (ownR (C := C) (.inl n)).run st =
        (fun _ => st.alternative) <$> (ownR (C := C) (.inl n)).run st
    rw [hrun]
    exact ⟨isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := StagedSpec) IsReq _ 0).2 fun h => (h : False).elim)
      fun _ => isQueryBoundP_pure _ _ _, by simp⟩
  · by_cases htag : Tagged input
    · obtain ⟨pc, hpc⟩ := ownR_tagged_run input htag st
      change IsQueryBoundP ((ownR (C := C) (.inr input)).run st) IsReq 0 ∧
        (fun z => z.2.alternative) <$> (ownR (C := C) (.inr input)).run st =
          (fun _ => st.alternative) <$> (ownR (C := C) (.inr input)).run st
      rw [hpc]
      exact ⟨isQueryBoundP_bind_zero _ _ (hcoin pc) fun _ => isQueryBoundP_pure _ _ _, by simp⟩
    · have hrun : (ownR (C := C) (.inr input)).run st =
          (liftM (StagedSpec.query (.inl (.inr input))) : OracleComp StagedSpec _) >>= fun a => pure (a, st) := by
        simp [ownR, htag, StateT.run_monadLift]
      change IsQueryBoundP ((ownR (C := C) (.inr input)).run st) IsReq 0 ∧
        (fun z => z.2.alternative) <$> (ownR (C := C) (.inr input)).run st =
          (fun _ => st.alternative) <$> (ownR (C := C) (.inr input)).run st
      rw [hrun]
      exact ⟨isQueryBoundP_bind_zero _ _
        ((isQueryBoundP_query_iff (spec := StagedSpec) IsReq _ 0).2 fun h => (h : False).elim)
        fun _ => isQueryBoundP_pure _ _ _, by simp⟩
  · change IsQueryBoundP ((operatorR pk request).run st) IsReq 0 ∧
      (fun z => z.2.alternative) <$> (operatorR pk request).run st =
        (fun _ => st.alternative) <$> (operatorR pk request).run st
    rw [operatorR_after_stop pk request st hst]
    exact ⟨isQueryBoundP_pure _ _ _, by simp⟩

end ThresholdLeanXmss.Reduction.FlagControlsProof

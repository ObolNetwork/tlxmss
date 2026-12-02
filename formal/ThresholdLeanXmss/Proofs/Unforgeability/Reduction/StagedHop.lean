module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRows
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedStartCore
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedReadSim
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRound2
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRound1
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCorrupt
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedStartTop
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTreeQuery
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTerminal
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedInner

/-!
# The own queries and the assembly of the staged hop

`ownContract` proves `∀ t, QueryContract (hopInduction C) (.inl t)` from `SimulatorContract` and
`InnerStep` at `hopInduction C`. The assembly links the proved contracts into
`Contracts (hopInduction C)`, and so into `StagedHop C` and `IdealLeShadow C`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.HopProof

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput)
open LeanXmssStaged (PublicKeyA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## A coin

A coin is the same coin on the two sides, and it keeps the two states. -/

theorem leftRun_ownCoin (answers : Answers) (n : ℕ) (s : LeftWorld C) :
    leftRun answers (ownMonitored (C := C) (.inl n)) s =
      (fun u => (u, s)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  erw [RunCommon.leftRun_liftM, simulateQ_spec_query]
  show _ <$> answersRun answers (idealStepOver deferredSource s.ideal (.inl (.inl n))) s.cache = _
  simp only [idealStepOver, answersRun, simulateQ_map, StateT.run_map]
  erw [simulateQ_spec_query, answersImpl_coin_run]
  simp only [Functor.map_map]
  rfl

theorem rightRun_ownCoin (answers : Answers) (n : ℕ) (w : StagedRun.World C) :
    rightRun answers (ownR (C := C) (.inl n)) w =
      (fun u => (u, w)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp only [rightRun, ownR, answersRun]
  simp [StagedRun.signerImpl]
  erw [WriterT.run_monadLift', simulateQ_map, simulateQ_spec_query]
  simp [StateT.run_map]
  erw [answersImpl_coin_run]
  simp only [Functor.map_map]

/-! ## A tagged hash call -/

theorem leftRun_ownTagged (answers : Answers) {x : HashInput} (hx : Tagged x) (s : LeftWorld C) :
    leftRun answers (ownMonitored (C := C) (.inr x)) s = leftSim answers s.log ((simulator C).hash x) s := by
  erw [RunCommon.leftRun_liftM, simulateQ_spec_query]
  show _ <$> answersRun answers (idealStepOver deferredSource s.ideal (.inl (.inr x))) s.cache = _
  simp only [idealStepOver, hx, ite_true]
  simp only [leftSim, answersRun, bind_pure_comp, simulateQ_map, StateT.run_map]
  erw [Functor.map_map]
  rfl

theorem rightRun_ownTagged (answers : Answers) {x : HashInput} (hx : Tagged x) (w : StagedRun.World C) :
    rightRun answers (ownR (C := C) (.inr x)) w = rightRun answers (runSim w.r.log ((simulator C).hash x)) w := by
  simp only [ownR, hx, ite_true]
  rw [rightRun_bind, RunCommon.rightRun_get, pure_bind]

/-- A tagged hash call is one step of the persistent simulator of the threshold-PRF experiment
under the log in force on the two sides. `SimulatorContract` gives the same answer and the same
state of the simulator. -/
theorem tagged_coupled (hsim : SimulatorContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA}
    {x : HashInput} (hx : Tagged x) {s : LeftWorld C} {w : StagedRun.World C}
    (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers (ownMonitored (C := C) (.inr x)) s) (rightRun answers (ownR (C := C) (.inr x)) w)
      fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2 := by
  rw [leftRun_ownTagged answers hx, rightRun_ownTagged answers hx, hrel.synced.log]
  refine relTriple_post_mono (relTriple_and_support
    (hsim answers pk .idle w.r.log _ _ s w hrel.shared hrel.inner hrel.pending hrel.synced.sim)) ?_
  rintro a b ⟨⟨hab, hsh, hsm, hlg, hr⟩, ha, -⟩
  obtain ⟨hmon, hlogL⟩ := RunCommon.leftSim_support ha
  refine ⟨hab, hsh, hsm, hlogL.trans hlg.symm, ?_, ?_, ?_⟩
  · rw [hmon, hlogL, ← hrel.synced.log]
    exact hrel.synced.guard
  · show a.2.monitor.log = b.2.r.operatorLog
    rw [hmon, hr]
    exact hrel.synced.operatorLog
  · show a.2.monitor.stop = b.2.r.alternative
    rw [hmon, hr]
    exact hrel.synced.stop

/-! ## The own queries -/

/-- An own query on `SharedAt` and `Synced` does not test the stop, so it continues after the stop
on the two sides. An untagged hash call gives the answer on the two sides from two agreeing
records, in each combination of a hit and a miss. Only the records change. -/
theorem own_core (hsim : SimulatorContract (hopInduction C)) (answers : Answers) (pk : PublicKeyA)
    (t : (unifSpec + HashSpec).Domain) (s : LeftWorld C) (w : StagedRun.World C)
    (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers ((ownMonitored (C := C) + operatorMonitored (C := C) pk.publicKey.publicParam)
        (.inl t)) s)
      (rightRun answers ((ownR (C := C) + operatorR (C := C) pk) (.inl t)) w)
      fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2 := by
  simp only [QueryImpl.add_apply_inl]
  rcases t with n | x
  · rw [leftRun_ownCoin, rightRun_ownCoin]
    exact relTriple_map (relTriple_refl_of_mem_support _ fun u _ => ⟨rfl, hrel.shared, hrel.synced⟩)
  · by_cases hx : Tagged x
    · exact tagged_coupled hsim hx hrel
    · obtain ⟨left, hleft, hleftAgrees, -, -⟩ := leftRun_ownByte answers hx s hrel.shared.2
      obtain ⟨right, hright, -, -, -⟩ := rightRun_ownByte answers hx w hrel.inner.agrees
      rw [hleft, hright]
      obtain ⟨key, dealer, bound, trees, topSeed, pads, fresh, openings⟩ := hrel.shared.1
      obtain ⟨sim, log, guard, operatorLog, stop⟩ := hrel.synced
      exact relTriple_pure_pure ⟨rfl, ⟨⟨key, dealer, bound, trees, topSeed, pads, fresh, openings⟩, hleftAgrees⟩,
        ⟨sim, log, guard, operatorLog, stop⟩⟩

/-- The own queries of the staged hop. -/
theorem ownContract (hinner : InnerStep (hopInduction C)) (hsim : SimulatorContract (hopInduction C)) :
    ∀ t, QueryContract (hopInduction C) (.inl t) :=
  fun t answers pk => coupled_of_core hinner _ fun s w hrel => own_core hsim answers pk t s w hrel

/-! ## The assembly

The bottom tree, the tree query and the terminal check take the fixed-key calculation
`StartProof.fixedKey`. -/

/-- The contracts of the staged hop from the bottom tree, the tree query and the terminal check. -/
theorem contracts_of (hbottom : BottomContract (hopInduction C))
    (htree : ∀ b, QueryContract (hopInduction C) (.inr (.tree b)))
    (hterminal : TerminalContract (hopInduction C)) : Contracts (hopInduction C) :=
  have hinner : InnerStep (hopInduction C) := InnerProof.innerStep
  have hsim : SimulatorContract (hopInduction C) := ReadProof.simulatorContract InnerProof.exposedReadStep
  ⟨completionLift, rowsDeferred C, shapes, StartProof.startContract, ownContract hinner hsim,
    CorruptProof.corruptContract hsim hinner, htree, Round1Proof.round1Contract hsim hinner,
    Round2Proof.round2Contract hbottom hsim hinner, hterminal⟩

/-- The contracts of the staged hop. -/
theorem contracts : Contracts (hopInduction C) :=
  contracts_of (StagedTreeProof.bottomContract StartProof.fixedKey)
    (StagedTreeProof.treeQuery StartProof.fixedKey InnerProof.innerStep)
    (TerminalProof.terminalContract StartProof.fixedKey)

/-- `IdealLeShadow C`. -/
theorem idealLeShadow : IdealLeShadow C :=
  idealLeShadow_of_contracts contracts

end ThresholdLeanXmss.Reduction.StagedCoupling.HopProof

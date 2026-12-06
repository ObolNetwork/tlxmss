module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CorrectOpen

/-!
# Correctness and completeness of a run from the step lemmas

The step of the check for correctness keeps the registers, and the relation keeps the clean cut
after a passed check, so the check is paid one time, in the emulation error.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E P : Type}

section Steps

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The run of the check at one operator keeps the public value. -/
private theorem runFrom_check_pub (hash : Hash C (OracleComp (unifSpec + hs))) (em : Option (Emulation C))
    (a : ExecState C P) :
    ∀ o ∈ support ((Program.exec hash K mode em ([.check] : Program P)).runFrom a).run,
      ∀ a', o = some a' → a'.pub = a.pub := by
  intro o ho a' hoa
  subst hoa
  simp [Program.exec, Instr.exec, ExecM.runFrom, party] at ho
  obtain ⟨_, _, _, rfl⟩ := ho
  rfl

/-- The step of the check for the facts of correctness, with each error. The check keeps the
registers. The clean cut after a passed check is a clause of the relation. -/
private theorem correctStep_check (Bounded : NetAdversary (StreamWorld hs C) C E → Prop)
    (err : Sym → Instr P → ℝ≥0∞) : CorrectStep real K mode Bounded err (.check : Instr P) := by
  intro R _ s _ pre _ _ hsym net _ _ (c : Cut C P (World hs C) net.State)
    ⟨⟨c', s₀, hs₀, rel⟩, facts⟩ fuel _
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_).trans_le zero_le
  obtain ⟨le, hzi⟩ := phase_out R.D net fuel _ c
    (fun j a' => ∃ a, c.1.2 j = some a ∧ a'.pub = a.pub)
    (fun j a _ ha st hst => advance_stepOut _ _
      (fun o ho a' hoa => ⟨a, ha, runFrom_check_pub K mode _ _ a o ho a' hoa⟩) st hst) z hz
  obtain ⟨cs, hcs, _⟩ := rel.correct
  intro cs' hcs' i a' ha'
  obtain ⟨a, ha, hpub'⟩ := hzi i a' ha'
  obtain ⟨hfail, hpub⟩ := facts cs hcs i a ha
  have h := hcs'
  rw [Run.clear_append] at h
  obtain ⟨cs₀, h0, h1⟩ := h.bind_inv
  obtain rfl := Settled.unique h0 (hcs.mono le)
  simp only [Instr.clearStep, hfail, Bool.false_eq_true, ↓reduceIte, Instr.clear,
    pure_bind] at h1
  obtain rfl := Settled.unique h1 (Settled.of_pure _ _)
  exact ⟨hfail, hpub'.trans hpub⟩

/-- **Completeness step for the check**. The honest check preserves the invariant up to its
abort error. -/
def CheckCompleteStep [Fintype E] : Prop :=
  CompleteStep real K mode (P := P) .check fun s => Instr.abortError (P := P) E s .check

/-- The completeness of the real run of the program of a proper run with the empty coalition,
from the completeness step of the check. -/
theorem Run.complete [Fintype E]
    (prfs : ∀ seed x, Settles (Dkg.liftStreams (C := C) (real.prf seed x)))
    (lanes : ∀ input, Settles (Dkg.liftStreams (C := C) (real.lanes input)))
    (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (check : CheckCompleteStep real K mode (P := P)) (R : Run C P) (proper : R.Proper)
    (empty : R.D = noCoalition) :
    (R.completeFrame real (E := E)).Keeps (hiddenHash real R.D) K mode Sym.start [] R.program
      (Program.sumFrom (fun s i => i.completeError (fun s => Instr.abortError (P := P) E s .check) s)
        Sym.start R.program) :=
  Run.complete_of_steps real K mode (fun s => Instr.abortError (P := P) E s .check)
    (completeStep_input real K mode prfs)
    (completeStep_and real K mode) (completeStep_out real K mode) (completeStep_rerand real K mode)
    check (completeStep_open real K copies mode) (completeStep_public real K mode lanes) R proper
    empty

/-- The correctness of the real run of the program of a proper run up to a collision of the copy
hash, from the contracts. -/
theorem Run.correct [Fintype E] (streams : StreamsSettle hs C real)
    (lanes : ∀ input, Settles (Dkg.liftStreams (C := C) (real.lanes input)))
    (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (check : CheckContract real K mode P)
    (Bounded : NetAdversary (StreamWorld hs C) C E → Prop) (err : Sym → Instr P → ℝ≥0∞)
    (R : Run C P) (proper : R.Proper) :
    (R.invariant (fun net => (∃ net₀ : NetAdversary hs C E, net = liftNet net₀) ∧ Bounded net)
        (R.CorrectUpTo real)).Keeps (hiddenHash real R.D) K mode Sym.start [] R.program
      (Program.emulationError E R.program + Program.sumFrom err Sym.start R.program) :=
  Run.correct_of_steps real K mode (inputContract (real := real) (K := K) mode)
    (andContract (real := real) (K := K) streams mode) (outContract (real := real) (K := K) mode)
    (rerandContract (real := real) (K := K) streams mode) check
    (openContract (real := real) (K := K) mode) (publicContract (real := real) (K := K) mode)
    Bounded err (fun i => by
      cases i with
      | input block select =>
        exact CorrectStep.upTo real K mode (correctStep_input real K mode Bounded err block select)
      | and => exact CorrectStep.upTo real K mode (correctStep_and real K mode Bounded err)
      | out => exact CorrectStep.upTo real K mode (correctStep_out real K mode Bounded err)
      | rerand => exact CorrectStep.upTo real K mode (correctStep_rerand real K mode Bounded err)
      | check =>
        exact CorrectStep.upTo real K mode (correctStep_check real K mode Bounded err)
      | «open» store => exact correctStepUpTo_open real K mode copies Bounded err store
      | «public» step =>
        exact CorrectStep.upTo real K mode (correctStep_public real K mode lanes Bounded err step))
    R proper

end Steps

end ThresholdLeanXmss.Mpc

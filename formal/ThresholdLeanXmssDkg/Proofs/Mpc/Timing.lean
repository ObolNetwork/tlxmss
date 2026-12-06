module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Open
public import ThresholdLeanXmssDkg.Proofs.Mpc.PhaseSequence

/-!
# The timing of the instructions

The run of an allowed instruction at an operator with the schedule of the symbolic state ends after
exactly the rounds of the instruction or aborts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-! ## The timing of the normal forms -/

/-- A value is a program of no round. -/
theorem timed_pure {α : Type} (a : α) : Timed 0 (pure a : PartyM hs C E RealSpec α) := by
  intro st hst
  have h : advance (pure a : PartyM hs C E RealSpec α).run = pure (Step.done (some a)) := rfl
  rw [h, support_pure, Set.mem_singleton_iff] at hst
  subst hst
  trivial

/-- Local steps and then a program of `n` rounds are a program of `n` rounds. -/
theorem timed_localStep_bind {α β : Type} (n : ℕ) (l : OracleComp (unifSpec + hs) β)
    (f : β → PartyM hs C E RealSpec α) (h : ∀ b, Timed n (f b)) :
    Timed n (localStep l >>= f) := by
  intro st hst
  rw [advance_localStep_bind] at hst
  simp only [support_bind, Set.mem_iUnion] at hst
  obtain ⟨b, -, hb⟩ := hst
  exact h b st hb

/-- A program with no round. -/
private theorem timed_zeroRound {α ρ : Type} (l : OracleComp (unifSpec + hs) ρ) (g : ρ → Option α) :
    Timed 0 (zeroRound (C := C) (E := E) l g) := by
  intro st hst
  rw [advance_zeroRound] at hst
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hst
  obtain ⟨r, -, rfl⟩ := hst
  cases g r <;> trivial

/-- A program of one round. -/
theorem timed_oneRound {α ρ : Type} (l : OracleComp (unifSpec + hs) ρ) (out : ρ → Mail C E)
    (post : ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    Timed 1 (oneRound l out post) := by
  intro st hst
  rw [advance_oneRound] at hst
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hst
  obtain ⟨r, -, rfl⟩ := hst
  intro inbox st' hst'
  rw [advance_resume] at hst'
  split_ifs at hst'
  · rw [support_pure, Set.mem_singleton_iff] at hst'
    subst hst'
    trivial
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hst'
    obtain ⟨o, -, rfl⟩ := hst'
    cases o <;> trivial

/-! ## The timing of each instruction -/

section Instrs

variable [indexDecEq : DecidableEq ι] [sampleRange : ∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode)

/-- The timing of one instruction `i` of a proper run, as `InstrTiming` has it. -/
def InstrTimed (i : Instr P) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (pre : Program P) (s s' : Sym),
    pre ++ [i] <+: R.program → pre.symFrom Sym.start = some s → i.next s = some s' →
    ∀ (em : Option (Emulation C)) (j : C.Party) (keys : Tsig.Keys C) (a : ExecState C P),
      Scheduled s (R.label pre) (contextOf j keys) a →
      Timed (i.rounds mode s) ((Program.exec (hiddenHash real R.D) K mode em [i]).runFrom a)

/-- Timing for each instruction gives timing for every allowed step of a run. -/
theorem instrTiming_of_timed
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (mode : ReshareMode) (h : ∀ i : Instr P, InstrTimed real K mode i) :
    InstrTiming real K mode P :=
  fun R proper pre i s s' hp hs hn em j keys a ha => h i R proper pre s s' hp hs hn em j keys a ha

/-- The output instruction needs no exchange. -/
theorem outTimed
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (mode : ReshareMode) : InstrTimed real K mode (.out : Instr P) := by
  intro R _ pre s s' _ _ _ em j keys a _
  rw [exec_out]
  exact timed_pure _

/-- Rerandomization uses the round count in the instruction schedule unless the operator aborts.
-/
theorem rerandTimed
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (mode : ReshareMode) : InstrTimed real K mode (.rerand : Instr P) := by
  intro R _ pre s s' _ _ _ em j keys a _
  rw [exec_rerand]
  exact timed_oneRound _ _ _

/-- Opening uses the round count in the instruction schedule unless the operator aborts. -/
theorem openTimed
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (mode : ReshareMode) (store : List (List Bit) → P → P) :
    InstrTimed real K mode (.open store : Instr P) := by
  intro R _ pre s s' _ _ _ em j keys a _
  rw [exec_open']
  exact timed_oneRound _ _ _

/-- A public step needs no exchange. -/
theorem publicTimed
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (mode : ReshareMode) (step : P → OracleComp PublicSpec (Option P)) :
    InstrTimed real K mode (.public step : Instr P) := by
  intro R _ pre s s' _ _ _ em j keys a _
  rw [exec_public]
  exact timed_zeroRound _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An input step runs the local PRF computations and installs the resulting state. -/
private theorem execTimed_input (hash : Hash C (OracleComp (unifSpec + hs))) (em : Option (Emulation C))
    (block : Block) (select : P → ℕ) (a : ExecState C P) :
    (Program.exec hash K mode em ([.input block select] : Program P)).runFrom a =
      inputShares hash a.ctx ⟨.randomizer, block.points⟩ >>= fun wires => pure { a with
        blocks := a.blocks ++ [wires]
        births := a.births ++ [(block.points, block.circuit (select a.pub))] } := by
  simp [Program.exec, Instr.exec, ExecM.runFrom, party]

/-- An input instruction needs no exchange. -/
theorem inputTimed
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (mode : ReshareMode) (block : Block) (select : P → ℕ) :
    InstrTimed real K mode (.input block select : Instr P) := by
  intro R _ pre s s' _ _ _ em j keys a _
  rw [execTimed_input]
  simp only [inputShares, bind_assoc, pure_bind]
  exact timed_localStep_bind 0 _ _ fun _ => timed_pure _

end Instrs

end ThresholdLeanXmss.Mpc

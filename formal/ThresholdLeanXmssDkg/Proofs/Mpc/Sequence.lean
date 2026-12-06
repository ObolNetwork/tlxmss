module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Out

/-!
# The sequence rule

The phase of `i :: p` is the phase of `[i]` for the exact rounds of `i` and then the phase of `p`
from the cut after it.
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
  {C : Committee} {E : Type} {P : Type}

/-! ## The timing of a program -/

/-- A step ends after exactly `n` rounds or aborts, on each path. -/
def StepTimed {ι' : Type} {hs' : OracleSpec ι'} {α : Type} :
    ℕ → Step hs' C E RealSpec α → Prop
  | _, .done none => True
  | 0, .done (some _) => True
  | _ + 1, .done (some _) => False
  | 0, .wait _ _ => False
  | n + 1, .wait _ resume => ∀ inbox, ∀ st ∈ support (advance (resume inbox)), StepTimed n st
  | _, .call _ _ => False

/-- **Timed program**. On every path the operator finishes after exactly the specified number of
rounds or aborts. -/
def Timed {ι' : Type} {hs' : OracleSpec ι'} {α : Type} (n : ℕ)
    (x : PartyM hs' C E RealSpec α) : Prop :=
  ∀ st ∈ support (advance x.run), StepTimed n st

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A program that aborts at once is timed for each count. -/
theorem timed_failure {α : Type} (n : ℕ) : Timed (C := C) (E := E) n
    (failure : PartyM hs C E RealSpec α) := by
  intro st hst
  have h : advance (failure : PartyM hs C E RealSpec α).run = pure (Step.done none) := rfl
  rw [h, support_pure, Set.mem_singleton_iff] at hst
  subst hst
  cases n <;> trivial

/-! ## The split of a phase -/

variable (hs) (C) (E) in
/-- The split of a phase in the proof world. When each honest first program ends after exactly
`a` rounds or aborts, the phase of `a + b` rounds of the programs in sequence has the law of the
phase of `a` rounds of the first programs and then the phase of `b` rounds of the second programs
on the outputs. -/
def PhaseSplit : Prop :=
  ∀ {α β : Type} (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (a b : ℕ)
    (state : net.State) (first : C.Party → PartyM (StreamWorld hs C) C E RealSpec α)
    (k : C.Party → α → PartyM (StreamWorld hs C) C E RealSpec β) (w : World hs C),
    (∀ i, i ∉ D.1 → Timed a (first i)) →
    (executePhase worldRoles D net (a + b) state fun i => first i >>= k i).run w =ᵈ
      (executePhase worldRoles D net a state first >>= fun r =>
        executePhase worldRoles D net b r.1 fun i => (r.2 i).elim failure (k i)).run w

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The last state of a list is the last state of its first instruction and then of the rest. -/
theorem runFrom_cons [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + hs)))
    (K : Constants C E) (mode : ReshareMode) (em : Option (Emulation C)) (i : Instr P)
    (p : Program P) (a : ExecState C P) :
    (Program.exec hash K mode em (i :: p)).runFrom a =
      (Program.exec hash K mode em [i]).runFrom a >>= fun a' =>
        (Program.exec hash K mode em p).runFrom a' := by
  simp only [Program.exec, ExecM.runFrom, StateT.run_bind, StateT.run_pure, map_bind,
    bind_map_left, bind_assoc, pure_bind]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A phase of the frame is a phase of the executor on the programs of the cut. -/
theorem phase_eq_elim {W : Type} (Ro : Roles (StreamWorld hs C) (StateT W ProbComp))
    (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (x : ExecM (StreamWorld hs C) C E P Unit) (c : Cut C P W net.State) :
    phase Ro D net fuel x c =
      (executePhase Ro D net fuel c.1.1 fun i => (c.1.2 i).elim failure x.runFrom).run c.2 := by
  unfold phase
  congr 2
  funext i
  cases c.1.2 i <;> rfl

/-- If each honest prefix finishes on schedule, a phase for the concatenation splits at the
prefix's round count. -/
theorem phase_split (split : PhaseSplit hs C E) (D : Coalition C)
    (net : NetAdversary (StreamWorld hs C) C E) (a b : ℕ) (x y z : ExecM (StreamWorld hs C) C E P Unit)
    (hz : ∀ s, z.runFrom s = x.runFrom s >>= y.runFrom) (c : Cut C P (World hs C) net.State)
    (timed : ∀ i, i ∉ D.1 → Timed a ((c.1.2 i).elim failure x.runFrom)) :
    phase worldRoles D net (a + b) z c =ᵈ
      (phase worldRoles D net a x c >>= phase worldRoles D net b y) := by
  have prog : (fun i => (c.1.2 i).elim failure z.runFrom) =
      fun i => (c.1.2 i).elim failure x.runFrom >>= y.runFrom := by
    funext i
    cases c.1.2 i with
    | some s => exact hz s
    | none => exact (OptionT.ext (by simp) : _).symm
  rw [phase_eq_elim, prog]
  refine (split D net a b c.1.1 _ (fun _ => y.runFrom) c.2 timed).trans ?_
  rw [StateT.run_bind]
  refine EvalDistEq.of_eq ?_
  rw [phase_eq_elim worldRoles D net a x c]
  exact bind_congr fun r => (phase_eq_elim worldRoles D net b y r).symm

/-! ## The rule -/

/-- `Transports` is stable under equal laws. -/
theorem transports_of_evalDistEq {α β : Type} {ε : ℝ≥0∞} {R : α → β → Prop} {x x' : ProbComp α}
    {y y' : ProbComp β} (hx : x =ᵈ x') (hy : y =ᵈ y') (h : Transports ε R x' y') :
    Transports ε R x y := by
  intro p q hpq
  rw [hx.prEvent_eq p, hy.prEvent_eq q]
  exact h p q hpq

section Rule

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

/-- The timing of each instruction of a proper run. At each operator with the schedule of the
symbolic state `s` after the prefix `pre`, the run of an allowed instruction `i` ends after exactly
`i.rounds mode s` rounds or aborts, in the real run and in the emulated run. -/
def InstrTiming (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (pre : Program P) (i : Instr P) (s s' : Sym),
    pre ++ [i] <+: R.program → pre.symFrom Sym.start = some s → i.next s = some s' →
    ∀ (em : Option (Emulation C)) (j : C.Party) (keys : Tsig.Keys C) (a : ExecState C P),
      Scheduled s (R.label pre) (contextOf j keys) a →
      Timed (i.rounds mode s) ((Program.exec (hiddenHash real R.D) K mode em [i]).runFrom a)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rounds of a list are the rounds of its first instruction and the rounds of the rest. -/
theorem Program.rounds_cons {i : Instr P} {s s' : Sym} (p : Program P) (next : i.next s = some s') :
    Program.rounds mode s (i :: p) = i.rounds mode s + p.rounds mode s' := by
  simp [Program.rounds, Program.sumFrom, next]

/-- The sequence rule for the frame of a proper run, from the split of a phase and the timing of
each instruction. -/
theorem Run.seqRule_of_timing (split : PhaseSplit hs C E) (timing : InstrTiming real K mode P)
    (R : Run C P) (proper : R.Proper) :
    (R.frame real (E := E)).SeqRule (hiddenHash real R.D) K mode := by
  intro s s' pre i p ε ε' next first rest isPrefix symPre net admits
    (cL : Cut C P (World hs C) net.State) (cR : Cut C P (World hs C) net.State) rel fuel hfuel
  obtain ⟨s₀, hs₀, related⟩ := rel
  have same : s = s₀ := Option.some_injective _ (symPre.symm.trans hs₀)
  subst same
  rw [Program.rounds_cons mode p next] at hfuel
  have prefixI : pre ++ [i] <+: R.program :=
    List.IsPrefix.trans ⟨p, by simp⟩ isPrefix
  have symI : Program.symFrom Sym.start (pre ++ [i]) = some s' :=
    symFrom_append_single symPre next
  have timedOf : ∀ (em : Option (Emulation C)) (c : Cut C P (World hs C) net.State),
      (∀ j a, c.1.2 j = some a → ∃ keys, Scheduled s (R.label pre) (contextOf j keys) a) →
      ∀ j, j ∉ R.D.1 → Timed (i.rounds mode s)
        ((c.1.2 j).elim failure (Program.exec (hiddenHash real R.D) K mode em [i]).runFrom) := by
    intro em c sched j _
    cases h : c.1.2 j with
    | none => exact timed_failure _
    | some a =>
      obtain ⟨keys, hk⟩ := sched j a h
      exact timing R proper pre i s s' prefixI symPre next em j keys a hk
  have timedL := timedOf none cL fun j a h => ⟨_, related.scheduleL j a h⟩
  have timedR := timedOf (some ⟨R.D, R.shifts⟩) cR fun j a h => ⟨_, related.scheduleR j a h⟩
  have e : fuel = i.rounds mode s + (fuel - i.rounds mode s) := by omega
  show Transports (ε + ε') (R.Rel real net.State (pre ++ i :: p))
    (phase worldRoles R.D net fuel (Program.exec (hiddenHash real R.D) K mode none (i :: p)) cL)
    (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) (i :: p)) cR)
  rw [e]
  refine transports_of_evalDistEq
    (phase_split split R.D net _ _ _ _ _ (runFrom_cons _ K mode none i p) cL timedL)
    (phase_split split R.D net _ _ _ _ _ (runFrom_cons _ K mode _ i p) cR timedR) ?_
  have hI := first (prefixI) symPre net admits cL cR ⟨s, symPre, related⟩ (i.rounds mode s)
    (by simp [Program.rounds, Program.sumFrom, next])
  refine Mpc.transports_bind ε ε' _ _ _ _ _ _ hI fun c₁ c₂ h₁₂ => ?_
  have hP := rest (by simpa using isPrefix) symI net admits c₁ c₂ h₁₂
    (fuel - i.rounds mode s) (by omega)
  simp only [List.append_assoc, List.singleton_append] at hP
  exact hP

end Rule

/-! ## The closed game in the proof world -/

/-- The roles of the public games through the oracles of the world are the roles of the proof
world. -/
theorem publicRoles_through :
    (publicRoles : Roles (StreamWorld hs C) _).through worldImpl = worldRoles (hs := hs) (C := C) :=
  rfl

/-! ## The use of the rule -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation meets each query bound whose test always holds. -/
private theorem isQueryBound_of_forall {ι' α B : Type} {spec : OracleSpec ι'} (oa : OracleComp spec α)
    (b : B) (canQuery : ι' → B → Prop) (cost : ι' → B → B) (h : ∀ t b, canQuery t b) :
    IsQueryBound oa b canQuery cost := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure x => exact isQueryBound_pure x b canQuery cost
  | query_bind t mx ih =>
    exact (isQueryBound_query_bind_iff t mx b canQuery cost).2 ⟨h t b, fun u => ih u _⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each instruction is admissible for the lane inputs of the frame of a run. -/
theorem Instr.admissible_true (i : Instr P) : i.Admissible (fun _ => True) := by
  cases i with
  | «public» step => exact fun pub => isQueryBound_of_forall _ _ _ _ fun _ _ => trivial
  | _ => trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of a proper run is allowed from the start. -/
theorem Run.Proper.allowed {R : Run C P} (proper : R.Proper) :
    (Program.symFrom Sym.start R.program).isSome := by
  have h := proper.2.1
  unfold Program.wellFormed Program.wellFormedFrom at h
  cases hs : Program.symFrom Sym.start R.program <;> simp_all

end ThresholdLeanXmss.Mpc

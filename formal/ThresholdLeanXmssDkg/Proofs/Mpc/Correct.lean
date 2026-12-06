module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckTiming

/-!
# The generic correctness

The real part of the relation is an invariant of the real run, with the error of the emulation.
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

/-! ## The left run of a transport -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The left run of a transport ends in a result that `R` relates to a possible right result,
except with the error. -/
theorem transports_left {α β : Type} {ε : ℝ≥0∞} {R : α → β → Prop} {x : ProbComp α}
    {y : ProbComp β} (h : Transports ε R x y) :
    Pr{let a ← x}[¬ ∃ b ∈ support y, R a b] ≤ ε := by
  have key := h (fun a => ¬ ∃ b ∈ support y, R a b) (fun b => b ∉ support y)
    (fun a b hab hp hb => hp ⟨b, hb, hab⟩)
  rwa [prEvent_eq_zero_of_forall_mem_support y _ (fun b hb h => h hb), zero_add] at key

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A bound on the loss of `Q` is a transport to a unit computation. -/
theorem transports_unit {α : Type} {ε : ℝ≥0∞} {Q : α → Prop} {x : ProbComp α}
    (h : Pr{let a ← x}[¬ Q a] ≤ ε) :
    Transports ε (fun a (_ : Unit) => Q a) x (pure ()) := by
  intro p q hpq
  by_cases hq : q ()
  · calc Pr{let a ← x}[p a] ≤ 1 := prEvent_le_one _
      _ = Pr{let b ← (pure () : ProbComp Unit)}[q b] := by simp [hq]
      _ ≤ _ := le_self_add
  · calc Pr{let a ← x}[p a] ≤ Pr{let a ← x}[¬ Q a] :=
          prEvent_mono x p _ fun a hp hQ => hq (hpq a () hQ hp)
      _ ≤ ε := h
      _ ≤ _ := le_add_self

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A transport to a unit computation bounds the loss of `Q`. -/
theorem le_of_transports_unit {α : Type} {ε : ℝ≥0∞} {Q : α → Prop} {x : ProbComp α}
    {y : ProbComp Unit} (h : Transports ε (fun a (_ : Unit) => Q a) x y) :
    Pr{let a ← x}[¬ Q a] ≤ ε := by
  have key := h (fun a => ¬ Q a) (fun _ => False) (fun a _ hQ hn => hn hQ)
  simpa using key

/-! ## An invariant of the real run -/

section Rules

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

/-- The frame of an invariant `Inv` of the real run of `R` in the proof world, for the adversaries
`Admits`. -/
def Run.invariant (R : Run C P) (Admits : NetAdversary (StreamWorld hs C) C E → Prop)
    (Inv : (σ : Type) → Program P → Cut C P (World hs C) σ → Prop) :
    Invariant (StreamWorld hs C) C E P where
  W := World hs C
  roles := worldRoles
  D := R.D
  program := R.program
  start := Sym.start
  Admits := Admits
  ok := fun _ => True
  Inv := Inv

/-- A corrupt operator has no state in a cut with the invariant, and each state has the schedule
of the prefix. -/
def Run.Shaped (R : Run C P) (Inv : (σ : Type) → Program P → Cut C P (World hs C) σ → Prop) :
    Prop :=
  ∀ σ pre (c : Cut C P (World hs C) σ), Inv σ pre c →
    (∀ i ∈ R.D.1, c.1.2 i = none) ∧
    ∀ s, pre.symFrom Sym.start = some s → ∀ j a, c.1.2 j = some a →
      ∃ keys, Scheduled s (R.label pre) (contextOf j keys) a

/-- The rule of the empty program for an invariant of a run. -/
theorem Run.invariantNilRule (R : Run C P) (Admits : NetAdversary (StreamWorld hs C) C E → Prop)
    (Inv : (σ : Type) → Program P → Cut C P (World hs C) σ → Prop) (shaped : R.Shaped Inv) :
    (R.invariant Admits Inv).NilRule (hiddenHash real R.D) K mode := by
  intro s pre _ _ net _ (c : Cut C P (World hs C) net.State) inv fuel _
  have run : ∀ a : ExecState C P,
      (Program.exec (hiddenHash real R.D) K mode none ([] : Program P)).runFrom a = pure a := by
    intro a
    simp [Program.exec, ExecM.runFrom]
  show Pr{let c' ← (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K mode none []) c)}[¬ Inv net.State (pre ++ []) c'] ≤ 0
  rw [phase_local R.D net fuel _ id run c, mapCut_id R.D c (shaped _ pre c inv).1, List.append_nil]
  have inv' : Inv net.State pre c := inv
  simp [inv']

/-- The sequence rule for an invariant of a proper run, from the split of a phase and the timing
of each instruction. -/
theorem Run.invariantSeqRule (R : Run C P) (proper : R.Proper)
    (Admits : NetAdversary (StreamWorld hs C) C E → Prop)
    (Inv : (σ : Type) → Program P → Cut C P (World hs C) σ → Prop) (shaped : R.Shaped Inv) :
    (R.invariant Admits Inv).SeqRule (hiddenHash real R.D) K mode := by
  intro s s' pre i p ε ε' next first rest isPrefix symPre net admits
    (c : Cut C P (World hs C) net.State) inv fuel hfuel
  rw [Program.rounds_cons mode p next] at hfuel
  have prefixI : pre ++ [i] <+: R.program :=
    List.IsPrefix.trans ⟨p, by simp⟩ isPrefix
  have symI : Program.symFrom Sym.start (pre ++ [i]) = some s' :=
    symFrom_append_single symPre next
  have timed : ∀ j, j ∉ R.D.1 → Timed (i.rounds mode s)
      ((c.1.2 j).elim failure (Program.exec (hiddenHash real R.D) K mode none [i]).runFrom) := by
    intro j _
    cases h : c.1.2 j with
    | none => exact timed_failure _
    | some a =>
      obtain ⟨keys, hk⟩ := (shaped _ pre c inv).2 s symPre j a h
      exact instrTiming real K mode R proper pre i s s' prefixI symPre next none j keys a hk
  have e : fuel = i.rounds mode s + (fuel - i.rounds mode s) := by omega
  show Pr{let c' ← (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K mode none (i :: p)) c)}[
        ¬ Inv net.State (pre ++ i :: p) c'] ≤ ε + ε'
  rw [e, (phase_split phaseSplit R.D net _ _ _ _ _ (runFrom_cons _ K mode none i p) c
    timed).prEvent_eq]
  have hI := transports_unit (first prefixI symPre net admits c inv (i.rounds mode s)
    (by simp [Program.rounds, Program.sumFrom, next]))
  refine le_of_transports_unit (y := (pure () : ProbComp Unit) >>= fun _ => pure ())
    (Mpc.transports_bind ε ε' _ _ _ _ _ (fun _ => pure ()) hI fun c₁ _ h₁ => ?_)
  have hP := rest (by simpa using isPrefix) symI net admits c₁ h₁ (fuel - i.rounds mode s)
    (by omega)
  simp only [List.append_assoc, List.singleton_append] at hP
  exact transports_unit hP

end Rules

/-! ## The real part of the relation -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The loss of a conjunction is at most the sum of the losses of its parts. -/
private theorem prEvent_not_and_le {α : Type} (x : ProbComp α) (A B : α → Prop) :
    Pr{let a ← x}[¬ (A a ∧ B a)] ≤ Pr{let a ← x}[¬ A a] + Pr{let a ← x}[¬ B a] :=
  (prEvent_le_prEvent_add_prEvent_and_not x _ (fun a => ¬ A a)).trans
    (add_le_add le_rfl (prEvent_mono x _ _ fun _ h hB => h.1 ⟨not_not.1 h.2, hB⟩))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The sum of two measures over a program is the sum of the two sums. -/
private theorem Program.sumFrom_add {M : Type} [AddCommMonoid M] (f g : Sym → Instr P → M) :
    ∀ (s : Sym) (p : Program P),
      Program.sumFrom (fun s i => f s i + g s i) s p = Program.sumFrom f s p + Program.sumFrom g s p
  | _, [] => by simp [Program.sumFrom]
  | s, i :: p => by
    cases h : i.next s with
    | none => simp [Program.sumFrom, h]
    | some s' =>
      simp only [Program.sumFrom, h, Program.sumFrom_add f g s' p]
      exact add_add_add_comm _ _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The sum of the zero measure over a program is zero. -/
theorem Program.sumFrom_zero {M : Type} [AddMonoid M] :
    ∀ (s : Sym) (p : Program P), Program.sumFrom (fun _ _ => (0 : M)) s p = 0
  | _, [] => rfl
  | s, i :: p => by
    cases h : i.next s with
    | none => simp [Program.sumFrom, h]
    | some s' => simp [Program.sumFrom, h, Program.sumFrom_zero s' p]

section Correctness

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

/-- **Real cut relation**. Some emulated cut is related to the real cut. -/
def Run.RelLeft (R : Run C P) (σ : Type) (pre : Program P) (c : Cut C P (World hs C) σ) : Prop :=
  ∃ c', R.Rel real σ pre c c'

omit [Field E] [Algebra Bit E] in
/-- A cut with the real part of the relation has no corrupt state and has the schedule. -/
private theorem Run.shaped_relLeft (R : Run C P) : R.Shaped (R.RelLeft real) := by
  intro σ pre c ⟨c', s₀, hs₀, rel⟩
  refine ⟨fun i hi => (rel.corrupt i hi).1, fun s hs j a h => ?_⟩
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hs)
  exact ⟨_, rel.scheduleL j a h⟩

/-- An emulation claim gives the claim of the real part of the relation, with the same error. -/
private theorem Run.keeps_of_emulates (R : Run C P) {s : Sym} {pre p : Program P} {ε : ℝ≥0∞}
    (h : (R.frame real (E := E)).Emulates (hiddenHash real R.D) K mode s pre p ε) :
    (R.invariant (R.frame real (E := E)).Admits (R.RelLeft real)).Keeps (hiddenHash real R.D) K
      mode s pre p ε := by
  intro isPrefix symPre net admits c ⟨c', rel⟩ fuel hfuel
  have t := transports_left (h isPrefix symPre net admits c c' rel fuel hfuel)
  refine le_trans (prEvent_mono _ _ _ fun a ha => ?_) t
  rintro ⟨b, _, hb⟩
  exact ha ⟨b, hb⟩

/-- The facts of correctness of a cut after the prefix `pre`. Each operator with a state has the
registers of the clear evaluation of the prefix, and that evaluation did not abort. The clean cut
after a passed check is a clause of the relation (`Related.cleanChecked`). -/
def Run.CorrectFacts (R : Run C P) {σ : Type} (pre : Program P) (c : Cut C P (World hs C) σ) :
    Prop :=
  ∀ cs, Settled c.2 (R.clear real pre) cs → ∀ i a, c.1.2 i = some a →
    cs.failed = false ∧ a.pub = cs.pub

/-- **Correctness invariant**. The real cut has a related emulated cut and satisfies the
correctness conditions. -/
def Run.CorrectInv (R : Run C P) (σ : Type) (pre : Program P) (c : Cut C P (World hs C) σ) :
    Prop :=
  R.RelLeft real σ pre c ∧ R.CorrectFacts real pre c

/-- The step of instruction `i` for the facts of correctness, with the error `err`, for the
adversaries of the frame with the bound `Bounded`. From a cut with the correctness invariant, the
phase of `i` loses the facts of correctness with probability at most `err s i`. -/
def CorrectStep (Bounded : NetAdversary (StreamWorld hs C) C E → Prop)
    (err : Sym → Instr P → ℝ≥0∞) (i : Instr P) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ s s' pre, i.next s = some s' → pre ++ [i] <+: R.program →
    pre.symFrom Sym.start = some s → ∀ net, (∃ net₀ : NetAdversary hs C E, net = liftNet net₀) →
      Bounded net → ∀ c : Cut C P (World hs C) net.State, R.CorrectInv real net.State pre c →
        ∀ fuel, i.rounds mode s ≤ fuel →
          Pr{let c' ← (phase worldRoles R.D net fuel
              (Program.exec (hiddenHash real R.D) K mode none [i]) c)}[
            ¬ R.CorrectFacts real (pre ++ [i]) c'] ≤ err s i

/-- **Copy hash collision freedom**. Equal cached hashes of copies of equal length imply equal
copies. -/
def NoCopyCollision (w : World hs C) : Prop :=
  ∀ x y d, x.length = y.length → Settled w (Dkg.liftStreams (C := C) (real.copy x)) d →
    Settled w (Dkg.liftStreams (C := C) (real.copy y)) d → x = y

/-- **Correctness up to a collision**. The real cut has a related emulated cut. Collision
freedom also implies the correctness conditions. -/
def Run.CorrectUpTo (R : Run C P) (σ : Type) (pre : Program P) (c : Cut C P (World hs C) σ) :
    Prop :=
  R.RelLeft real σ pre c ∧ (NoCopyCollision real c.2 → R.CorrectFacts real pre c)

/-- The step of instruction `i` up to a collision of the copy hash. From a cut with the invariant
up to a collision, the phase of `i` ends with no collision and without the facts of correctness
with probability at most `err s i`. -/
def CorrectStepUpTo (Bounded : NetAdversary (StreamWorld hs C) C E → Prop)
    (err : Sym → Instr P → ℝ≥0∞) (i : Instr P) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ s s' pre, i.next s = some s' → pre ++ [i] <+: R.program →
    pre.symFrom Sym.start = some s → ∀ net, (∃ net₀ : NetAdversary hs C E, net = liftNet net₀) →
      Bounded net → ∀ c : Cut C P (World hs C) net.State, R.CorrectUpTo real net.State pre c →
        ∀ fuel, i.rounds mode s ≤ fuel →
          Pr{let c' ← (phase worldRoles R.D net fuel
              (Program.exec (hiddenHash real R.D) K mode none [i]) c)}[
            ¬ (NoCopyCollision real c'.2 → R.CorrectFacts real (pre ++ [i]) c')] ≤ err s i

/-- The emulation contracts and the correctness step for each instruction preserve correctness
up to a copy hash collision, with the program's emulation error. -/
theorem Run.correct_of_steps [Fintype E] (input : InputContract real K mode P)
    (and : AndContract real K mode P) (out : OutContract real K mode P)
    (rerand : RerandContract real K mode P) (check : CheckContract real K mode P)
    («open» : OpenContract real K mode P) («public» : PublicContract real K mode P)
    (Bounded : NetAdversary (StreamWorld hs C) C E → Prop) (err : Sym → Instr P → ℝ≥0∞)
    (steps : ∀ i, CorrectStepUpTo real K mode Bounded err i) (R : Run C P) (proper : R.Proper) :
    (R.invariant (fun net => (∃ net₀ : NetAdversary hs C E, net = liftNet net₀) ∧ Bounded net)
        (R.CorrectUpTo real)).Keeps (hiddenHash real R.D) K mode Sym.start [] R.program
      (Program.emulationError E R.program + Program.sumFrom err Sym.start R.program) := by
  have shaped : R.Shaped (R.CorrectUpTo real) := fun σ pre c inv =>
    R.shaped_relLeft real σ pre c inv.1
  rw [Program.emulationError, ← Program.sumFrom_add]
  refine Invariant.keeps_of_contracts _ K mode _ (fun s i => i.emulationError E s + err s i)
    (R.invariantNilRule real K mode _ _ shaped) (R.invariantSeqRule real K mode proper _ _ shaped)
    (fun i => ?_) R.program Sym.start [] (fun i _ => i.admissible_true) proper.allowed
  intro s s' pre _ next isPrefix symPre net admits (c : Cut C P (World hs C) net.State) inv fuel
    hfuel
  have hA := R.keeps_of_emulates real K mode
    (Run.contract_of_contracts real K mode input and out rerand check «open» «public» R proper i
      s s' pre i.admissible_true next) isPrefix symPre net admits.1 c inv.1 fuel hfuel
  have hB := steps i R proper s s' pre next isPrefix symPre net admits.1 admits.2 c inv fuel
    (by simpa [Program.rounds, Program.sumFrom, next] using hfuel)
  exact (prEvent_not_and_le _ _ _).trans (add_le_add hA hB)

/-- The step of `out` for the facts of correctness, with each error. -/
theorem correctStep_out (Bounded : NetAdversary (StreamWorld hs C) C E → Prop)
    (err : Sym → Instr P → ℝ≥0∞) : CorrectStep real K mode Bounded err (.out : Instr P) := by
  intro R _ s s' pre next _ hsym net _ _ (c : Cut C P (World hs C) net.State)
    ⟨⟨c', s₀, hs₀, rel⟩, facts⟩ fuel _
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : (s₀.stage = .inputs ∨ s₀.stage = .layers) ∧
      ({ s₀ with stage := Stage.selected } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨_, rfl⟩ := hn
  rw [phase_local R.D net fuel _ (outStep K) (exec_out K _ _ _) c]
  suffices h : R.CorrectFacts real (pre ++ [.out]) (mapCut R.D (outStep K) c) by simp [h]
  intro cs' hcs' i a' ha'
  obtain ⟨_, a, ha, rfl⟩ := mapCut_some ha'
  have hcs'' : Settled c.2 (R.clear real (pre ++ [.out])) cs' := hcs'
  rw [Run.clear_append] at hcs''
  obtain ⟨cs, hcs, hstep⟩ := hcs''.bind_inv
  obtain ⟨hf, hp⟩ := facts cs hcs i a ha
  have step : Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds)
      cs (.out : Instr P) = pure (outClear cs) := by
    simp [Instr.clearStep, hf, Instr.clear, outClear]
  rw [step] at hstep
  obtain rfl := Settled.unique hstep (Settled.of_pure _ _)
  exact ⟨hf, hp⟩

end Correctness

end ThresholdLeanXmss.Mpc

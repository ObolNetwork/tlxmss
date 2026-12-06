module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.Complete

/-!
# The outputs of a phase

Each live state after a phase is an output of the program of its operator from its state before, for
some inbox in each round.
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

section Outputs

variable {α : Type}

/-- Each output of a step, after each inbox, has `Q`. -/
def StepOut (Q : α → Prop) : Step hs C E RealSpec α → Prop
  | .done out => ∀ a, out = some a → Q a
  | .wait _ resume => ∀ inbox, ∀ o ∈ support (resume inbox), ∀ a, o = some a → Q a
  | .call _ _ => True

/-- An operator that finishes without a result satisfies any condition on its successful output.
-/
theorem stepOut_done_none (Q : α → Prop) : StepOut (hs := hs) (C := C) (E := E) Q (.done none) := by
  simp [StepOut]

private theorem StepOut.output {Q : α → Prop} {st : Step hs C E RealSpec α} (h : StepOut Q st) :
    ∀ a, st.output = some a → Q a := by
  cases st with
  | done out => exact h
  | wait _ _ => intro a ha; simp [Step.output] at ha
  | call _ _ => intro a ha; simp [Step.output] at ha

/-- The local steps of a program keep `StepOut` of its outputs. -/
theorem advance_stepOut (Q : α → Prop) (oa : OracleComp (PartySpec hs C E RealSpec) (Option α))
    (h : ∀ o ∈ support oa, ∀ a, o = some a → Q a) :
    ∀ st ∈ support (advance oa), StepOut Q st := by
  induction oa using OracleComp.inductionOn with
  | pure out =>
    intro st hst
    change st ∈ support (pure (Step.done out) :
      OracleComp (unifSpec + hs) (Step hs C E RealSpec α)) at hst
    simp only [support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact h out (by simp)
  | query_bind t mx ih =>
    have up : ∀ r, ∀ o ∈ support (mx r), ∀ a, o = some a → Q a := fun r o ho =>
      h o ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ho⟩)
    rcases t with (t | outbox) | input
    · intro st hst
      change st ∈ support (OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) t) >>=
        fun r => advance (mx r)) at hst
      obtain ⟨r, _, hr⟩ := (mem_support_bind_iff _ _ _).1 hst
      exact ih r (up r) st hr
    · intro st hst
      change st ∈ support (pure (Step.wait outbox mx) :
        OracleComp (unifSpec + hs) (Step hs C E RealSpec α)) at hst
      simp only [support_pure, Set.mem_singleton_iff] at hst
      subst hst
      exact up
    · intro st hst
      change st ∈ support (pure (Step.call input mx) :
        OracleComp (unifSpec + hs) (Step hs C E RealSpec α)) at hst
      simp only [support_pure, Set.mem_singleton_iff] at hst
      subst hst
      trivial

/-- The results of computations in order, each with `Q`. -/
theorem mem_support_sequenceFin {ι' : Type} {spec : OracleSpec ι'} {β : Type} :
    ∀ {n : ℕ} (Q : Fin n → β → Prop) (X : Fin n → OracleComp spec β),
      (∀ i, ∀ b ∈ support (X i), Q i b) →
      ∀ z ∈ support (OverPermutation.sequenceFin X), ∀ i, Q i (z i)
  | 0, _, _, _, _, _, i => i.elim0
  | n + 1, Q, X, hX, z, hz, i => by
      simp only [OverPermutation.sequenceFin, support_bind, Set.mem_iUnion, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨b, hb, rest, hrest, rfl⟩ := hz
      cases i using Fin.cases with
      | zero => simpa using hX 0 b hb
      | succ j =>
        simpa using mem_support_sequenceFin (fun i => Q i.succ) (fun i => X i.succ)
          (fun i => hX i.succ) rest hrest j

/-- A round of the public roles keeps `StepOut`. -/
private theorem stepRound_stepOut (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (steps : C.Party → Step hs C E RealSpec α) (Q : C.Party → α → Prop)
    (h : ∀ j, StepOut (Q j) (steps j)) :
    ∀ z ∈ support (stepRound publicRoles D A state steps), ∀ j, StepOut (Q j) (z.2.1 j) := by
  intro z hz
  rw [stepRound_eq] at hz
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨x, _, steps', hsteps', rfl⟩ := hz
  refine mem_support_sequenceFin (fun j => StepOut (Q j)) _ (fun j st hst => ?_) steps' hsteps'
  have hj := h j
  rcases hsj : steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩ <;>
    rw [hsj] at hst hj <;> simp only [resumeStep] at hst
  · simp only [support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact hj
  · split_ifs at hst
    · simp only [support_pure, Set.mem_singleton_iff] at hst
      subst hst
      exact stepOut_done_none _
    · exact advance_stepOut (Q j) _ (hj _) st hst
  · simp only [support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact stepOut_done_none _

/-- Each output of the rounds of the public roles has `Q`. -/
private theorem executeRounds_out (D : Coalition C) (A : NetAdversary hs C E) (Q : C.Party → α → Prop) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E RealSpec α),
      (∀ j, StepOut (Q j) (steps j)) →
      ∀ z ∈ support (executeRounds publicRoles D A fuel state steps), ∀ j a, z.2 j = some a →
        Q j a
  | 0, state, steps, h, z, hz => by
      simp only [executeRounds, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact fun j a ha => (h j).output a ha
  | fuel + 1, state, steps, h, z, hz => by
      simp only [executeRounds] at hz
      split_ifs at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact fun j a ha => (h j).output a ha
      · simp only [support_bind, Set.mem_iUnion] at hz
        obtain ⟨⟨st, stps, snt⟩, hy, hz⟩ := hz
        exact executeRounds_out D A Q fuel st stps
          (stepRound_stepOut D A state steps Q h _ hy) z hz

/-- Each output of a phase of the public roles has `Q`, when the first steps of each honest
program keep `StepOut`. -/
theorem executePhase_out (D : Coalition C) (A : NetAdversary hs C E) (fuel : ℕ) (state : A.State)
    (program : C.Party → PartyM hs C E RealSpec α) (Q : C.Party → α → Prop)
    (h : ∀ j, j ∉ D.1 → ∀ st ∈ support (advance (program j).run), StepOut (Q j) st) :
    ∀ z ∈ support (executePhase publicRoles D A fuel state program), ∀ j a, z.2 j = some a →
      Q j a := by
  intro z hz
  simp only [executePhase, support_bind, Set.mem_iUnion] at hz
  obtain ⟨steps, hsteps, hz⟩ := hz
  refine executeRounds_out D A Q fuel state steps (fun j => ?_) z hz
  unfold startSteps at hsteps
  refine mem_support_sequenceFin (fun j => StepOut (Q j)) _ (fun j st hst => ?_) steps hsteps j
  by_cases hj : j ∈ D.1
  · simp only [hj, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact stepOut_done_none _
  · simp only [hj, ↓reduceIte] at hst
    exact h j hj st hst

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- The cuts after a phase of the proof world. The world grows, and each live state has `Q` when
the first steps of the program of each honest operator with a state keep `StepOut`. -/
theorem phase_out (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (x : ExecM (StreamWorld hs C) C E P Unit) (c : Cut C P (World hs C) net.State)
    (Q : C.Party → ExecState C P → Prop)
    (h : ∀ j a, j ∉ D.1 → c.1.2 j = some a →
      ∀ st ∈ support (advance (x.runFrom a).run), StepOut (Q j) st)
    (z : Cut C P (World hs C) net.State) (hz : z ∈ support (phase worldRoles D net fuel x c)) :
    c.2 ≤ z.2 ∧ ∀ j a, z.1.2 j = some a → Q j a := by
  rw [phase_eq_elim, ← publicRoles_through, ← ThresholdLeanXmss.Dkg.simulateQ_executePhase] at hz
  refine ⟨run_support_le _ c.2 z hz, ?_⟩
  refine executePhase_out D net fuel c.1.1 _ Q (fun j hj st hst => ?_) z.1
    (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
  cases hc : c.1.2 j with
  | none =>
    rw [hc] at hst
    change st ∈ support (pure (Step.done none) :
      OracleComp (unifSpec + StreamWorld hs C) (Step (StreamWorld hs C) C E RealSpec _)) at hst
    simp only [support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact stepOut_done_none _
  | some a =>
    rw [hc] at hst
    exact h j a hj hc st hst

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The first steps of a program of one round keep `StepOut` when each last step does. -/
private theorem stepOut_oneRound {ρ : Type} (l : OracleComp (unifSpec + hs) ρ) (out : ρ → Mail C E)
    (post : ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) (Q : α → Prop)
    (h : ∀ r inbox, ∀ o ∈ support (post r inbox), ∀ a, o = some a → Q a) :
    ∀ st ∈ support (advance (oneRound (C := C) l out post).run), StepOut Q st := by
  intro st hst
  rw [advance_oneRound] at hst
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hst
  obtain ⟨r, _, rfl⟩ := hst
  intro inbox o ho
  unfold exchangeResume at ho
  split_ifs at ho
  · simp only [support_pure, Set.mem_singleton_iff] at ho
    subst ho
    intro a ha
    cases ha
  · rw [OptionT.run_mk] at ho
    exact h r inbox o (mem_support_of_mem_support_liftComp (PartySpec hs C E RealSpec) (post r inbox) o ho)

end Outputs

section Steps

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The run of `and` at one operator keeps the public value. -/
private theorem runFrom_and_pub (hash : Hash C (OracleComp (unifSpec + hs))) (em : Option (Emulation C))
    (a : ExecState C P) :
    ∀ o ∈ support ((Program.exec hash K mode em ([.and] : Program P)).runFrom a).run,
      ∀ a', o = some a' → a'.pub = a.pub := by
  intro o ho a' hoa
  subst hoa
  by_cases h : a.layer < depth a.circuits
  · simp [Program.exec, Instr.exec, ExecM.runFrom, party, h] at ho
    obtain ⟨_, _, _, rfl⟩ := ho
    rfl
  · simp [Program.exec, Instr.exec, ExecM.runFrom, party, h] at ho
    subst ho
    rfl

/-- The step of `and` for the facts of correctness, with each error. -/
theorem correctStep_and (Bounded : NetAdversary (StreamWorld hs C) C E → Prop)
    (err : Sym → Instr P → ℝ≥0∞) : CorrectStep real K mode Bounded err (.and : Instr P) := by
  intro R _ s s' pre next _ hsym net _ _ (c : Cut C P (World hs C) net.State)
    ⟨⟨c', s₀, hs₀, rel⟩, facts⟩ fuel _
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : (s₀.stage = .inputs ∨ s₀.stage = .layers) ∧
      ({ s₀ with stage := .layers, layers := s₀.layers + 1 } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨_, rfl⟩ := hn
  refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_).trans_le zero_le
  obtain ⟨le, hzi⟩ := phase_out R.D net fuel _ c
    (fun j a' => ∃ a, c.1.2 j = some a ∧ a'.pub = a.pub)
    (fun j a _ ha st hst => advance_stepOut _ _
      (fun o ho a' hoa => ⟨a, ha, runFrom_and_pub K mode _ _ a o ho a' hoa⟩) st hst) z hz
  obtain ⟨cs, hcs, _⟩ := rel.correct
  refine fun cs' hcs' i a' ha' => ?_
  · obtain ⟨a, ha, hpub'⟩ := hzi i a' ha'
    obtain ⟨hfail, hpub⟩ := facts cs hcs i a ha
    have h := hcs'
    rw [Run.clear_append] at h
    obtain ⟨cs₀, h0, h1⟩ := h.bind_inv
    obtain rfl := Settled.unique h0 (hcs.mono le)
    simp only [Instr.clearStep, hfail, Bool.false_eq_true, ↓reduceIte, Instr.clear,
      pure_bind] at h1
    obtain rfl := Settled.unique h1 (Settled.of_pure _ _)
    split_ifs <;> exact ⟨rfl, hpub'.trans hpub⟩

/-- The step of `rerand` for the facts of correctness, with each error. -/
theorem correctStep_rerand (Bounded : NetAdversary (StreamWorld hs C) C E → Prop)
    (err : Sym → Instr P → ℝ≥0∞) : CorrectStep real K mode Bounded err (.rerand : Instr P) := by
  intro R _ s s' pre next _ hsym net _ _ (c : Cut C P (World hs C) net.State)
    ⟨⟨c', s₀, hs₀, rel⟩, facts⟩ fuel _
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : s₀.stage = .selected ∧ ({ s₀ with stage := .rerandomized } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨_, rfl⟩ := hn
  refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_).trans_le zero_le
  obtain ⟨le, hzi⟩ := phase_out R.D net fuel _ c
    (fun j a' => ∃ a, c.1.2 j = some a ∧ a'.pub = a.pub)
    (fun j a _ ha st hst => by
      rw [exec_rerand] at hst
      exact stepOut_oneRound _ _ _ _ (fun r inbox o ho a' hoa => by
        simp only [support_pure, Set.mem_singleton_iff] at ho
        subst ho
        cases hoa
        exact ⟨a, ha, rfl⟩) st hst) z hz
  obtain ⟨cs, hcs, _⟩ := rel.correct
  refine fun cs' hcs' i a' ha' => ?_
  · obtain ⟨a, ha, hpub'⟩ := hzi i a' ha'
    obtain ⟨hfail, hpub⟩ := facts cs hcs i a ha
    have h := hcs'
    rw [Run.clear_append] at h
    obtain ⟨cs₀, h0, h1⟩ := h.bind_inv
    obtain rfl := Settled.unique h0 (hcs.mono le)
    simp only [Instr.clearStep, hfail, Bool.false_eq_true, ↓reduceIte, Instr.clear,
      pure_bind] at h1
    obtain rfl := Settled.unique h1 (Settled.of_pure _ _)
    exact ⟨hfail, hpub'.trans hpub⟩

end Steps

end ThresholdLeanXmss.Mpc

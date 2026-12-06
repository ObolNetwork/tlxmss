module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Correct
public import ThresholdLeanXmssDkg.Proofs.Mpc.InputRel

/-!
# The generic completeness

The completeness invariant of an honest run, with the empty coalition and the adversary that sends
nothing.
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

section Completeness

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

/-- The clear evaluation of the prefix `p` on the seeds of the dealer only. An honest run calls no
PRF at the seeds of the emulation, so their values are not cached. -/
def Run.clearReal (R : Run C P) (p : Program P) :
    OracleComp (unifSpec + StreamWorld hs C) (ClearState P) :=
  p.clearFrom (hiddenHash real R.D).toHash R.dealing.seed none (ClearState.start R.pub)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Appending one instruction to a prefix continues its clear evaluation from the resulting
state. -/
theorem Run.clearReal_append (R : Run C P) (pre : Program P) (i : Instr P) :
    R.clearReal real (pre ++ [i]) = R.clearReal real pre >>= fun cs =>
      Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed none cs i := by
  simp [Run.clearReal, Program.clearFrom, List.foldlM_append]

/-- **Completeness invariant**. The operator schedules and fresh stream inputs match the prefix.
Its clear evaluation reads cached values. Until that evaluation aborts, the cut is clean and its
registers and sharings give the clear values. -/
def Run.CompleteInv (R : Run C P) (σ : Type) (pre : Program P) (c : Cut C P (World hs C) σ) :
    Prop :=
  (∀ i ∈ R.D.1, c.1.2 i = none) ∧
  ∃ s, pre.symFrom Sym.start = some s ∧
    (∀ j a, c.1.2 j = some a →
      Scheduled s (R.label pre) (contextOf j (keysOn R.param R.dealing.seed R.dealing.pair j)) a) ∧
    FreshFrom R (R.label pre) c.2 ∧
    ∃ cs, Settled c.2 (R.clearReal real pre) cs ∧ (cs.failed = false →
      Clean R.D c.1.2 ∧ cs.circuits = s.circuits ∧ Correct R.D c.1.2 s cs.wires cs.pending.1 ∧
      ∀ j a, c.1.2 j = some a → a.pub = cs.pub)

omit [Field E] [Algebra Bit E] in
/-- A cut with the completeness invariant has no corrupt state and has the schedule. -/
private theorem Run.shaped_completeInv (R : Run C P) : R.Shaped (R.CompleteInv real) := by
  intro σ pre c ⟨corrupt, s₀, hs₀, sched, _⟩
  refine ⟨corrupt, fun s hs j a h => ?_⟩
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hs)
  exact ⟨_, sched j a h⟩

/-- The frame of the completeness invariant, for the adversary that sends nothing. -/
def Run.completeFrame (R : Run C P) : Invariant (StreamWorld hs C) C E P :=
  R.invariant (fun net => net = liftNet honestNet) (R.CompleteInv real)

/-- The lemma of instruction `i` for completeness with the abort error `ε`, for each proper run
with the empty coalition. -/
def CompleteStep (i : Instr P) (ε : Sym → ℝ≥0∞) : Prop :=
  ∀ R : Run C P, R.Proper → R.D = noCoalition → ∀ s s' pre, i.next s = some s' →
    (R.completeFrame real (E := E)).Keeps (hiddenHash real R.D) K mode s pre [i] (ε s)

/-- The abort error of one instruction in an honest run, with the abort error `checkAbort` of the
check. -/
def Instr.completeError (checkAbort : Sym → ℝ≥0∞) (s : Sym) : Instr P → ℝ≥0∞
  | .check => checkAbort s
  | _ => 0

/-- The generic completeness theorem. The lemma of each instruction gives the completeness
invariant of the real run of the program of a proper run with the empty coalition, with the sum of
the abort errors of its checks. -/
theorem Run.complete_of_steps (checkAbort : Sym → ℝ≥0∞)
    (input : ∀ block select, CompleteStep real K mode (P := P) (.input block select) fun _ => 0)
    (and : CompleteStep real K mode (P := P) .and fun _ => 0)
    (out : CompleteStep real K mode (P := P) .out fun _ => 0)
    (rerand : CompleteStep real K mode (P := P) .rerand fun _ => 0)
    (check : CompleteStep real K mode (P := P) .check checkAbort)
    («open» : ∀ store, CompleteStep real K mode (P := P) (.open store) fun _ => 0)
    («public» : ∀ step, CompleteStep real K mode (P := P) (.public step) fun _ => 0)
    (R : Run C P) (proper : R.Proper) (empty : R.D = noCoalition) :
    (R.completeFrame real (E := E)).Keeps (hiddenHash real R.D) K mode Sym.start [] R.program
      (Program.sumFrom (fun s i => i.completeError checkAbort s) Sym.start R.program) := by
  have shaped := R.shaped_completeInv real
  refine Invariant.keeps_of_contracts _ K mode _ _
    (R.invariantNilRule real K mode _ _ shaped) (R.invariantSeqRule real K mode proper _ _ shaped)
    (fun i => ?_) R.program Sym.start [] (fun i _ => i.admissible_true) proper.allowed
  intro s s' pre _ next
  cases i with
  | input block select => exact input block select R proper empty s s' pre next
  | and => exact and R proper empty s s' pre next
  | out => exact out R proper empty s s' pre next
  | rerand => exact rerand R proper empty s s' pre next
  | check => exact check R proper empty s s' pre next
  | «open» store => exact «open» store R proper empty s s' pre next
  | «public» step => exact «public» step R proper empty s s' pre next

omit [Field E] [Algebra Bit E] in
/-- The start cut of a run with the empty coalition has the completeness invariant, when the stream
inputs of the session are new. -/
theorem Run.completeInv_startCut (R : Run C P) (empty : R.D = noCoalition) {σ : Type} (state : σ)
    (w : World hs C) (fresh : FreshFrom R (R.session * labelSpace) w) :
    R.CompleteInv real σ [] (R.startCut R.dealing.seed state w) := by
  have label : R.label ([] : Program P) = R.session * labelSpace := by
    simp [Run.label, Program.labels, Program.sumFrom]
  have honest : ∀ i : C.Party, i ∉ R.D.1 := fun i => by simp [empty, noCoalition]
  have zero : ∀ f : ExecState C P → C.Term → Bit,
      (∀ ctx T, f (ExecState.start ctx R.pub R.session) T = 0) →
      total R.D (R.startCut R.dealing.seed state w).1.2 f = 0 := by
    intro f h
    refine total_eq_zero _ _ fun i a ha T => ?_
    rw [Run.startCut_some ha]
    exact h _ T
  have start : Settled w (R.clearReal real ([] : Program P)) (ClearState.start R.pub) := by
    simpa [Run.clearReal, Program.clearFrom] using Settled.of_pure w (ClearState.start R.pub)
  refine ⟨fun i hi => absurd hi (honest i), Sym.start, rfl, fun j a h => ?_,
    by rw [label]; exact fresh, ClearState.start R.pub, start, fun _ => ⟨⟨fun i _ => ?_,
    fun T => ?_, fun i j a b ha hb T _ _ => ?_, fun k g => ?_⟩, rfl, fun _ => ⟨fun k v => ?_,
    fun h => by simp [Sym.start] at h, by simp [ClearState.start, Sym.start],
    fun k _ _ hk _ => by simp [Sym.start] at hk⟩, fun j a h => ?_⟩⟩
  · rw [Run.startCut_some h]
    exact scheduled_start R _
  · simp [Run.startCut, honest i]
  · have hT : ∃ i ∈ C.parties, (i ∉ R.D.1 ∧ i ∈ C.holders T) := by
      have card : T.1.card < (Finset.univ : Finset C.Party).card := by
        rw [Finset.card_univ, Fintype.card_fin, T.2]
        have := C.one_le_t
        unfold Committee.n
        omega
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card card
      exact ⟨i, List.mem_finRange i, honest i, by simpa [Committee.holders] using hi⟩
    obtain ⟨i₀, mem, h₀⟩ := hT
    have some : (supplier R.D T).isSome := by
      unfold supplier
      exact List.find?_isSome.2 ⟨i₀, mem, decide_eq_true h₀⟩
    obtain ⟨i, hsup⟩ := Option.isSome_iff_exists.1 some
    rw [hsup]
    simp [Run.startCut, honest i]
  · rw [Run.startCut_some ha, Run.startCut_some hb]
    exact sameAt_start T _ _ _ _
  · unfold deviation
    rw [zero _ fun ctx T => by simp [ExecState.start],
      zero _ fun ctx T => by simp [ExecState.start],
      zero _ fun ctx T => by simp [ExecState.start]]
    simp
  · rw [zero _ fun ctx T => by simp [ExecState.start]]
    simp [ClearState.start]
  · rw [Run.startCut_some h]
    rfl

/-- The lemma of `out` for completeness, with no error. -/
theorem completeStep_out : CompleteStep real K mode (P := P) .out fun _ => 0 := by
  intro R _ _ s s' pre next _ hsym net _ (c : Cut C P (World hs C) net.State)
    ⟨_, s₀, hs₀, sched, fresh, cs, hcs, good⟩ fuel _
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : (s₀.stage = .inputs ∨ s₀.stage = .layers) ∧
      ({ s₀ with stage := Stage.selected } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  show Pr{let c' ← (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K mode none [.out]) c)}[
        ¬ R.CompleteInv real net.State (pre ++ [.out]) c'] ≤ 0
  rw [phase_local R.D net fuel _ (outStep K) (exec_out K _ _ _) c]
  suffices h : R.CompleteInv real net.State (pre ++ [.out]) (mapCut R.D (outStep K) c) by simp [h]
  have label : R.label (pre ++ [Instr.out]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hs₀, Instr.labels]
  have settled : ∀ cs', Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed
      none cs (.out : Instr P) = pure cs' →
      Settled (mapCut R.D (outStep K) c).2 (R.clearReal real (pre ++ [.out])) cs' := by
    intro cs' step
    show Settled c.2 _ _
    rw [Run.clearReal_append]
    exact hcs.bind (step ▸ Settled.of_pure _ _)
  refine ⟨fun i hi => by simp [mapCut, hi], _, symFrom_append_single hs₀ next,
    fun j a' h => ?_, by rw [label]; exact fresh, ?_⟩
  · obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
    rw [label]
    exact (sched j a ha).out K hst
  by_cases hfail : cs.failed = false
  · obtain ⟨clean, hcirc, hcorr, hpub⟩ := good hfail
    have circ : ∀ i a, c.1.2 i = some a → a.circuits = cs.circuits := fun i a ha =>
      (sched i a ha).circuits.trans hcirc.symm
    have clean' : Clean R.D (mapCut R.D (outStep K) c).1.2 := by
      refine ⟨fun i hi => by simpa [mapCut, hi] using clean.1 i hi, fun T => ?_,
        fun i j a' b' ha' hb' T hi hj => ?_, fun k g => ?_⟩
      · rw [supplied_mapCut, Option.isSome_map]
        exact clean.2.1 T
      · obtain ⟨_, a, ha, rfl⟩ := mapCut_some ha'
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hb'
        exact (clean.2.2.1 i j a b ha hb T hi hj).out K ((circ i a ha).trans (circ j b hb).symm)
      · have h := clean.2.2.2 k g
        simp only [deviation, total_mapCut] at h ⊢
        exact h
    refine ⟨outClear cs, settled _ (by simp [Instr.clearStep, hfail, Instr.clear, outClear]),
      fun _ => ⟨clean', hcirc, fun _ => ?_, fun j a' h => ?_⟩⟩
    · obtain ⟨hw, _, hlen, hcopy⟩ := hcorr clean
      refine ⟨fun k w => by rw [total_mapCut]; exact hw k w, fun _ g => ?_, hlen,
        fun k T a hk ha => ?_⟩
      swap
      · rw [supplied_mapCut] at ha
        obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.1 ha
        exact hcopy k T a₀ hk ha₀
      rw [total_mapCut]
      show total R.D c.1.2 (fun a T =>
        operandShares K a.blocks (circuitOutputs a.circuits) T g) = _
      rw [total_congr R.D c.1.2
        (f' := fun a T => operandShares K a.blocks (circuitOutputs cs.circuits) T g)
        (fun i a ha T => by rw [circ i a ha])]
      exact total_operand K clean.2.1 hw _ g
    · obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
      exact hpub j a ha
  · exact ⟨cs, settled _ (by simp [Instr.clearStep, hfail]), fun h => absurd h hfail⟩

/-! ## Computations with a cached result -/

/-- **Settling computation**. From the world at the end of any run, the computation returns the
same result and leaves the world unchanged. -/
def Settles {α : Type} (X : OracleComp (unifSpec + StreamWorld hs C) α) : Prop :=
  ∀ w z, z ∈ support ((simulateQ worldImpl X).run w) → Settled z.2 X z.1

/-- A value is cached. -/
private theorem settles_pure {α : Type} (a : α) : Settles (hs := hs) (C := C) (pure a) := by
  intro w z h
  rw [simulateQ_pure, StateT.run_pure] at h
  simp only [support_pure, Set.mem_singleton_iff] at h
  subst h
  exact Settled.of_pure _ _

/-- Two computations with cached results, one after the other. -/
private theorem Settles.bind {α β : Type} {X : OracleComp (unifSpec + StreamWorld hs C) α}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) β} (hX : Settles X)
    (hf : ∀ a, Settles (f a)) : Settles (X >>= f) := by
  intro w z h
  rw [simulateQ_bind, StateT.run_bind] at h
  simp only [support_bind, Set.mem_iUnion] at h
  obtain ⟨p, hp, hz⟩ := h
  exact Settled.bind ((hX w p hp).mono (run_support_le _ p.2 z hz)) (hf p.1 p.2 z hz)

/-- A public step has a cached result when each call of `H` has one. -/
private theorem settles_publicStep (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (lanes : ∀ input, Settles (Dkg.liftStreams (C := C) (real.lanes input))) {β : Type}
    (oa : OracleComp PublicSpec β) :
    Settles (simulateQ (publicImpl (hiddenHash real D).toHash) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simpa using settles_pure b
  | query_bind t k ih =>
    have head : simulateQ (publicImpl (hiddenHash real D).toHash)
        (liftM (OracleSpec.query t) >>= k) =
        Dkg.liftStreams (C := C) (real.lanes t) >>= fun u =>
          simulateQ (publicImpl (hiddenHash real D).toHash) (k u) := by
      simp [publicImpl, hiddenHash]
    rw [head]
    exact Settles.bind (lanes t) ih

/-- A computation with no stream call keeps the cache of the streams. -/
theorem liftStreams_support_snd {β : Type} (oa : OracleComp (unifSpec + hs) β) (w : World hs C)
    (z : β × World hs C) (h : z ∈ support ((simulateQ worldImpl (Dkg.liftStreams (C := C) oa)).run w)) :
    z.2.2 = w.2 := by
  rw [simulateQ_liftStreams, support_map] at h
  obtain ⟨r, _, rfl⟩ := h
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The steps of the operators, one after the other. When the step of each operator gives a result
with `Q` and moves the world along `Le`, the steps of all operators give results with `Q` in the
last world. -/
theorem support_sequenceFin {α : Type} (Le : World hs C → World hs C → Prop)
    (refl : ∀ w, Le w w) (trans : ∀ a b c, Le a b → Le b c → Le a c) :
    ∀ {n : ℕ} (Q : Fin n → α → World hs C → Prop),
      (∀ i a w w', Q i a w → Le w w' → Q i a w') →
      ∀ (X : Fin n → StateT (World hs C) ProbComp α),
        (∀ i w z, z ∈ support ((X i).run w) → Le w z.2 ∧ Q i z.1 z.2) →
        ∀ w z, z ∈ support ((OverPermutation.sequenceFin X).run w) →
          Le w z.2 ∧ ∀ i, Q i (z.1 i) z.2
  | 0, Q, _, X, _, w, z, h => by
      simp only [OverPermutation.sequenceFin, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at h
      subst h
      exact ⟨refl w, fun i => i.elim0⟩
  | n + 1, Q, mono, X, hX, w, z, h => by
      simp only [OverPermutation.sequenceFin, StateT.run_bind, StateT.run_pure, support_bind,
        Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨p, hp, q, hq, hz⟩ := h
      subst hz
      have h0 := hX 0 w p hp
      have rest := support_sequenceFin Le refl trans (fun i => Q i.succ) (fun i => mono i.succ)
        (fun i => X i.succ) (fun i => hX i.succ) p.2 q hq
      refine ⟨trans _ _ _ h0.1 rest.1, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simpa using mono 0 _ _ _ h0.2 rest.1
      | succ j => simpa using rest.2 j

/-- The lemma of a public step for completeness, with no error, when each call of `H` has a cached
result. -/
theorem completeStep_public (lanes : ∀ input, Settles (Dkg.liftStreams (C := C) (real.lanes input)))
    (step : P → OracleComp PublicSpec (Option P)) :
    CompleteStep real K mode (.public step) fun _ => 0 := by
  intro R _ empty s s' pre next _ hsym net _ (c : Cut C P (World hs C) net.State)
    ⟨corrupt, s₀, hs₀, sched, fresh, cs, hcs, good⟩ fuel _
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : s₀.stage = .idle ∧ s₀ = s' := by simpa [Instr.next] using next
  obtain ⟨idle, rfl⟩ := hn
  show Pr{let c' ← (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K mode none [.public step]) c)}[
        ¬ R.CompleteInv real net.State (pre ++ [.public step]) c'] ≤ 0
  rw [phase_zeroRound R.D net fuel _ _ _ (exec_public K (hiddenHash real R.D) mode none step) c]
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_)
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  let loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) (Option P) := fun x =>
    simulateQ (publicImpl (hiddenHash real R.D).toHash) (step x.pub)
  have facts := support_sequenceFin (fun w w' : World hs C => w ≤ w' ∧ w'.2 = w.2)
    (fun w => ⟨le_rfl, rfl⟩) (fun a b c h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩)
    (fun (i : C.Party) (o : Option (ExecState C P)) (w : World hs C) => ∃ r : Option P,
      o = (c.1.2 i).bind (fun a => r.map (withPub a)) ∧
        ∀ a, c.1.2 i = some a → Settled w (loc a) r)
    (fun i o w w' h hle => h.elim fun r hr => ⟨r, hr.1, fun a ha => (hr.2 a ha).mono hle.1⟩) _
    (fun i w z hz => ?_) c.2 y hy
  rotate_left
  · by_cases hi : i ∈ R.D.1
    · simp only [hi, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨⟨le_rfl, rfl⟩, none, by rw [corrupt i hi]; rfl, fun a ha => by
        simp [corrupt i hi] at ha⟩
    · simp only [hi, ↓reduceIte] at hz
      unfold localResult at hz
      cases ha : c.1.2 i with
      | none =>
        rw [ha, StateT.run_pure] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨⟨le_rfl, rfl⟩, none, rfl, fun a h => by simp at h⟩
      | some a =>
        rw [ha, StateT.run_map, support_map] at hz
        obtain ⟨p, hp, rfl⟩ := hz
        have snd : p.2.2 = w.2 := by
          have hp' : p ∈ support ((simulateQ worldImpl (Dkg.liftStreams (C := C)
              (simulateQ (publicImpl real.toHash) (step a.pub)))).run w) := by
            rw [← publicImpl_hiddenHash real R.D]
            exact hp
          exact liftStreams_support_snd _ w p hp'
        refine ⟨⟨run_support_le _ w p hp, snd⟩, p.1, by simp, fun a' ha' => ?_⟩
        obtain rfl : a = a' := Option.some.inj ha'
        exact settles_publicStep real R.D lanes _ w p hp
  obtain ⟨⟨le, snd⟩, hyi⟩ := facts
  have label : R.label (pre ++ [Instr.public step]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hs₀, Instr.labels]
  have inY : ∀ i a', y.1 i = some a' → ∃ a pub, c.1.2 i = some a ∧ a' = withPub a pub := by
    intro i a' h
    obtain ⟨r, hr, _⟩ := hyi i
    rw [hr] at h
    cases ha : c.1.2 i with
    | none => simp [ha] at h
    | some a =>
      cases r with
      | none => simp [ha] at h
      | some pub => exact ⟨a, pub, rfl, by simpa [ha] using h.symm⟩
  refine ⟨fun i hi => ?_, _, symFrom_append_single hs₀ next, fun j a' h => ?_, ?_, ?_⟩
  · obtain ⟨r, hr, _⟩ := hyi i
    show y.1 i = none
    rw [hr, corrupt i hi]
    rfl
  · obtain ⟨a, pub, ha, rfl⟩ := inY j a' h
    rw [label]
    exact sched j a ha
  · rw [label]
    intro x hx
    exact fresh x (by rw [← snd]; exact hx)
  have settledPre : Settled y.2 (R.clearReal real pre) cs := hcs.mono le
  by_cases hfail : cs.failed = false
  · obtain ⟨clean, hcirc, hcorr, hpub⟩ := good hfail
    have party : C.Party := ⟨0, by have := C.one_le_t; unfold Committee.n; omega⟩
    have honest : ∀ i : C.Party, i ∉ R.D.1 := fun i => by simp [empty, noCoalition]
    obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 (clean.1 party (honest party))
    obtain ⟨r₀, _, hr₀⟩ := hyi party
    have set₀ : Settled y.2 (simulateQ (publicImpl (hiddenHash real R.D).toHash) (step cs.pub))
        r₀ := by
      have h := hr₀ a₀ ha₀
      rw [show cs.pub = a₀.pub from (hpub party a₀ ha₀).symm]
      exact h
    have same : ∀ i a, c.1.2 i = some a → y.1 i = r₀.map (withPub a) := by
      intro i a ha
      obtain ⟨r, hr, hset⟩ := hyi i
      have h := hset a ha
      have e : loc a = simulateQ (publicImpl (hiddenHash real R.D).toHash) (step cs.pub) := by
        show simulateQ _ (step a.pub) = _
        rw [hpub i a ha]
      rw [e] at h
      obtain rfl := Settled.unique h set₀
      rw [hr, ha]
      rfl
    have clearStep : Settled y.2 (R.clearReal real (pre ++ [.public step]))
        (match r₀ with
          | some pub => { cs with pub := pub }
          | none => { cs with failed := true }) := by
      rw [Run.clearReal_append]
      refine settledPre.bind ?_
      simp only [Instr.clearStep, hfail, Bool.false_eq_true, ↓reduceIte, Instr.clear, bind_assoc]
      refine Settled.bind set₀ ?_
      cases r₀ <;> simp [Settled.of_pure]
    cases r₀ with
    | none => exact ⟨_, clearStep, fun h => by simp at h⟩
    | some pub =>
      refine ⟨_, clearStep, fun _ => ?_⟩
      obtain ⟨tot, _, _⟩ := withPub_facts R.D c.1.2 y.1 inY corrupt
      have liveY : AllLive R.D y.1 := by
        intro i hi
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (clean.1 i hi)
        rw [same i a ha]
        rfl
      have cleanY : Clean R.D y.1 := by
        refine ⟨liveY, fun T => ?_, fun i j a' b' ha' hb' T hi hj => ?_, fun k g => ?_⟩
        · cases hsup : supplier R.D T with
          | none => have := clean.2.1 T; simp [hsup] at this
          | some i => exact liveY i (supplier_honest hsup)
        · obtain ⟨a, pa, ha, rfl⟩ := inY i a' ha'
          obtain ⟨b, pb, hb, rfl⟩ := inY j b' hb'
          exact clean.2.2.1 i j a b ha hb T hi hj
        · have e : deviation R.D y.1 k g = deviation R.D c.1.2 k g := by
            unfold deviation
            congr 1
            · exact tot liveY _ fun _ _ _ => rfl
            · congr 1 <;> exact tot liveY _ fun _ _ _ => rfl
          rw [e]
          exact clean.2.2.2 k g
      refine ⟨cleanY, hcirc, fun _ => ⟨fun k v => ?_, fun h => by simp [idle] at h,
        (hcorr clean).2.2.1, fun k T a hk ha => ?_⟩, fun j a' h => ?_⟩
      · rw [tot liveY _ fun _ _ _ => rfl]
        exact (hcorr clean).1 k v
      · cases hi : supplier R.D T with
        | none => simp [hi] at ha
        | some i =>
          simp only [hi, Option.bind_some] at ha
          obtain ⟨a₀, pa, ha₀, rfl⟩ := inY i a ha
          exact (hcorr clean).2.2.2 k T a₀ hk (by simp only [hi, Option.bind_some]; exact ha₀)
      · obtain ⟨a, pa, ha, rfl⟩ := inY j a' h
        have h' : y.1 j = some (withPub a pa) := h
        have e := same j a ha
        rw [h'] at e
        simp only [Option.map_some, Option.some.injEq] at e
        rw [e]
        rfl
  · refine ⟨cs, ?_, fun h => absurd h hfail⟩
    rw [Run.clearReal_append]
    refine settledPre.bind ?_
    have hf : cs.failed = true := by simpa using hfail
    simp only [Instr.clearStep, hf, ↓reduceIte]
    exact Settled.of_pure _ _

/-! ## The steps with no round for correctness -/

omit [Field E] [Algebra Bit E] in
/-- The cuts after a phase with no round. Each operator with a state is honest and has the output
of its local steps from its state before, with `Good` in the last world. -/
private theorem phase_zeroRound_support {ρ : Type} (D : Coalition C)
    (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ) (x : ExecM (StreamWorld hs C) C E P Unit)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (g : ExecState C P → ρ → Option (ExecState C P))
    (hx : ∀ s, x.runFrom s = zeroRound (loc s) (g s)) (c : Cut C P (World hs C) net.State)
    (Good : ExecState C P → ρ → World hs C → Prop)
    (mono : ∀ a r w w', Good a r w → w ≤ w' → Good a r w')
    (good : ∀ a w p, p ∈ support ((simulateQ worldImpl (loc a)).run w) → Good a p.1 p.2)
    (z : Cut C P (World hs C) net.State) (hz : z ∈ support (phase worldRoles D net fuel x c)) :
    z.1.1 = c.1.1 ∧ c.2 ≤ z.2 ∧ ∀ i a', z.1.2 i = some a' →
      i ∉ D.1 ∧ ∃ a r, c.1.2 i = some a ∧ g a r = some a' ∧ Good a r z.2 := by
  rw [phase_zeroRound D net fuel x loc g hx c, StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have facts := support_sequenceFin (fun w w' : World hs C => w ≤ w') (fun w => le_rfl)
    (fun a b c h1 h2 => h1.trans h2)
    (fun (i : C.Party) (o : Option (ExecState C P)) (w : World hs C) => ∀ a', o = some a' →
      i ∉ D.1 ∧ ∃ a r, c.1.2 i = some a ∧ g a r = some a' ∧ Good a r w)
    (fun i o w w' h hle a' ho => (h a' ho).imp id fun ⟨a, r, h1, h2, h3⟩ =>
      ⟨a, r, h1, h2, mono a r w w' h3 hle⟩) _
    (fun i w z hz => ?_) c.2 y hy
  · exact ⟨rfl, facts.1, fun i a' h => facts.2 i a' h⟩
  · by_cases hi : i ∈ D.1
    · simp only [hi, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨le_rfl, fun a' h => by simp at h⟩
    · simp only [hi, ↓reduceIte] at hz
      unfold localResult at hz
      cases ha : c.1.2 i with
      | none =>
        rw [ha, StateT.run_pure] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨le_rfl, fun a' h => by simp at h⟩
      | some a =>
        rw [ha, StateT.run_map, support_map] at hz
        obtain ⟨p, hp, rfl⟩ := hz
        exact ⟨run_support_le _ w p hp, fun a' h => ⟨hi, a, p.1, rfl, h, good a w p hp⟩⟩

/-- The step of a public step for the facts of correctness, with each error, when each call of
`H` has a cached result. -/
theorem correctStep_public
    (lanes : ∀ input, Settles (Dkg.liftStreams (C := C) (real.lanes input)))
    (Bounded : NetAdversary (StreamWorld hs C) C E → Prop) (err : Sym → Instr P → ℝ≥0∞)
    (step : P → OracleComp PublicSpec (Option P)) :
    CorrectStep real K mode Bounded err (.public step) := by
  intro R _ s s' pre next _ hsym net _ _ (c : Cut C P (World hs C) net.State)
    ⟨⟨c', s₀, hs₀, rel⟩, facts⟩ fuel _
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : s₀.stage = .idle ∧ s₀ = s' := by simpa [Instr.next] using next
  obtain ⟨_, rfl⟩ := hn
  refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_).trans_le
    zero_le
  obtain ⟨_, le, hzi⟩ := phase_zeroRound_support R.D net fuel _ _ _
    (exec_public K (hiddenHash real R.D) mode none step) c
    (fun a r w => Settled w (simulateQ (publicImpl (hiddenHash real R.D).toHash) (step a.pub)) r)
    (fun a r w w' h hle => h.mono hle) (fun a w p hp => settles_publicStep real R.D lanes _ w p hp)
    z hz
  obtain ⟨cs, hcs, _⟩ := rel.correct
  refine fun cs' hcs' i a' ha' => ?_
  · obtain ⟨_, a, r, ha, hg, hr⟩ := hzi i a' ha'
    obtain ⟨hfail, hpub⟩ := facts cs hcs i a ha
    cases r with
    | none => simp at hg
    | some pub =>
      obtain rfl : withPub a pub = a' := by simpa using hg
      have set₀ : Settled z.2
          (simulateQ (publicImpl (hiddenHash real R.D).toHash) (step cs.pub)) (some pub) := by
        rw [← hpub]
        exact hr
      have expected : Settled z.2 (R.clear real (pre ++ [.public step])) { cs with pub := pub } := by
        rw [Run.clear_append]
        refine (hcs.mono le).bind ?_
        simp only [Instr.clearStep, hfail, Bool.false_eq_true, ↓reduceIte, Instr.clear, bind_assoc]
        refine Settled.bind set₀ ?_
        simp [Settled.of_pure]
      obtain rfl := Settled.unique hcs' expected
      exact ⟨hfail, rfl⟩

/-- The step of `input` for the facts of correctness, with each error. -/
theorem correctStep_input (Bounded : NetAdversary (StreamWorld hs C) C E → Prop)
    (err : Sym → Instr P → ℝ≥0∞) (block : Block) (select : P → ℕ) :
    CorrectStep real K mode Bounded err (.input block select) := by
  intro R _ s _ pre _ _ hsym net _ _ (c : Cut C P (World hs C) net.State)
    ⟨⟨c', s₀, hs₀, rel⟩, facts⟩ fuel _
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_).trans_le
    zero_le
  obtain ⟨_, le, hzi⟩ := phase_zeroRound_support R.D net fuel _ _ _
    (exec_input K (hiddenHash real R.D) mode none block select) c
    (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) z hz
  obtain ⟨cs, hcs, _⟩ := rel.correct
  refine fun cs' hcs' i a' ha' => ?_
  · obtain ⟨_, a, r, ha, hg, _⟩ := hzi i a' ha'
    obtain rfl := Option.some.inj hg
    obtain ⟨hfail, hpub⟩ := facts cs hcs i a ha
    have h := hcs'
    rw [Run.clear_append] at h
    obtain ⟨cs₀, h0, h1⟩ := h.bind_inv
    obtain rfl := Settled.unique h0 (hcs.mono le)
    simp only [Instr.clearStep, hfail, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨o, ho, hm⟩ := h1.bind_inv
    simp only [Instr.clear] at ho
    obtain ⟨v, _, h2⟩ := ho.bind_inv
    obtain ⟨v', _, h3⟩ := h2.bind_inv
    obtain rfl := Settled.unique h3 (Settled.of_pure _ _)
    obtain rfl := Settled.unique hm (Settled.of_pure _ _)
    exact ⟨hfail, hpub⟩

end Completeness

end ThresholdLeanXmss.Mpc

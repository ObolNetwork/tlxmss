module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckPhase

/-!
# The contract of `check` from its two parts

The phase of `check` is the phase of its head and then the phase of its tail.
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

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-- **Head cut.** Each live entry holds the operator state, the folded vectors, the claim and the
run state. -/
abbrev HeadCut (C : Committee) (P E W σ : Type) :=
  (σ × (C.Party → Option (ExecState C P × ((ℕ → E) × (ℕ → E) × E) × RunState C))) × W

section Phases

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E]
  (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (K : Constants C E) (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (N : ℕ)

/-- The head opens the first coin and uses a reshare round and a coin round for every fold. -/
def headPhase (c : Cut C P (World hs C) net.State) :
    ProbComp (HeadCut C P E (World hs C) net.State) :=
  (executePhase worldRoles D net (2 * halvings N + 1) c.1.1 fun i => (c.1.2 i).elim failure
    fun s => (fun x => (s, x)) <$>
      (checkHead hash K s.ctx (realCheckBuildingBlocks hash K s.ctx) s.tuples).run s.run).run c.2

/-- The phase of the tail of the check, with `b` rounds. -/
def tailPhase (b : ℕ) (h : HeadCut C P E (World hs C) net.State) :
    ProbComp (Cut C P (World hs C) net.State) :=
  (executePhase worldRoles D net b h.1.1 fun i => (h.1.2 i).elim failure fun x =>
    (fun y => { x.1 with run := y.2 }) <$>
      (tailStep K x.1.ctx (realCheckBuildingBlocks hash K x.1.ctx) N x.2.1).run x.2.2).run h.2

/-- **Front cut.** Each live entry holds its head entry, masks, reshared products, final coin and
run state. -/
abbrev FrontCut (C : Committee) (P E W σ : Type) :=
  (σ × (C.Party → Option ((ExecState C P × ((ℕ → E) × (ℕ → E) × E) × RunState C) ×
    ((E × E × E × E) × List E) × RunState C))) × W

/-- The front uses one round for the masks and reshare and one for the final coin. -/
def frontPhase (h : HeadCut C P E (World hs C) net.State) :
    ProbComp (FrontCut C P E (World hs C) net.State) :=
  (executePhase worldRoles D net 2 h.1.1 fun i => (h.1.2 i).elim failure fun x =>
    (fun y => (x, y)) <$>
      (tailFront K x.1.ctx (realCheckBuildingBlocks hash K x.1.ctx) N x.2.1.1
        x.2.1.2.1).run x.2.2).run h.2

/-- The back tests the challenge and runs the final opening within the given round budget. -/
def backPhase (b : ℕ) (f : FrontCut C P E (World hs C) net.State) :
    ProbComp (Cut C P (World hs C) net.State) :=
  (executePhase worldRoles D net b f.1.1 fun i => (f.1.2 i).elim failure fun z =>
    (fun y => { z.1.1 with run := y.2 }) <$>
      (tailBack K z.1.1.ctx N z.1.2.1.1 z.1.2.1.2.1 z.1.2.1.2.2 z.2.1.1 z.2.1.2).run
        z.2.2).run f.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem timedS_tailFront (count : ℕ) (A B : ℕ → E) (ctx : Context C) :
    TimedS 2 (tailFront K ctx (realCheckBuildingBlocks hash K ctx) count A B) := by
  dsimp only [tailFront]
  exact ((timedS_randElements hash K ctx _).seq fun _ =>
    (timedS_extendMult hash K ctx _).seq fun _ =>
      (timedS_coin hash K ctx _).seq fun _ => timedS_pure _).cast rfl

/-- The tail has the law of its front followed by its back. The masks and reshare share a round,
and the final coin has its own round. -/
private theorem tailPhase_split (b : ℕ) (h : HeadCut C P E (World hs C) net.State) :
    tailPhase hash K D net N (2 + b) h =ᵈ
      (executePhase worldRoles D net 2 h.1.1
          (fun i => (h.1.2 i).elim failure fun x => (fun y => (x, y)) <$>
            (tailFront K x.1.ctx (realCheckBuildingBlocks hash K x.1.ctx) N x.2.1.1
              x.2.1.2.1).run x.2.2) >>= fun r =>
        executePhase worldRoles D net b r.1 fun i => (r.2 i).elim failure fun z =>
          (fun y => { z.1.1 with run := y.2 }) <$>
            (tailBack K z.1.1.ctx N z.1.2.1.1 z.1.2.1.2.1 z.1.2.1.2.2 z.2.1.1 z.2.1.2).run
              z.2.2).run h.2 := by
  unfold tailPhase
  have form : (fun i => (h.1.2 i).elim failure fun x =>
      (fun y => { x.1 with run := y.2 }) <$>
        (tailStep K x.1.ctx (realCheckBuildingBlocks hash K x.1.ctx) N x.2.1).run x.2.2) =
      fun i => ((h.1.2 i).elim failure fun x => (fun y => (x, y)) <$>
          (tailFront K x.1.ctx (realCheckBuildingBlocks hash K x.1.ctx) N x.2.1.1
            x.2.1.2.1).run x.2.2) >>= fun z =>
        (fun y => { z.1.1 with run := y.2 }) <$>
          (tailBack K z.1.1.ctx N z.1.2.1.1 z.1.2.1.2.1 z.1.2.1.2.2 z.2.1.1 z.2.1.2).run
            z.2.2 := by
    funext i
    cases hc : h.1.2 i with
    | none => simp only [Option.elim, failure_bind]
    | some x =>
      obtain ⟨s, ⟨A, B, D'⟩, run⟩ := x
      simp only [Option.elim]
      rw [tailStep_eq]
      simp only [StateT.run_bind, map_bind, bind_map_left]
  rw [form]
  refine phaseSplit D net 2 b h.1.1 _ _ h.2 fun i _ => ?_
  cases hc : h.1.2 i with
  | none => exact timed_failure _
  | some x => exact timed_map _ (timedS_tailFront hash K N _ _ _ _)

/-- Running the tail has the law of running `frontPhase` followed by `backPhase`. -/
theorem tailPhase_front_back (b : ℕ) (h : HeadCut C P E (World hs C) net.State) :
    tailPhase hash K D net N (2 + b) h =ᵈ
      (frontPhase hash K D net N h >>= backPhase K D net N b) := by
  refine (tailPhase_split hash K D net N b h).trans ?_
  rw [StateT.run_bind]
  rfl

end Phases

section Split

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode)

/-- At a cut of a proper run before `check`, each scheduled operator has `s.tupleBits` tuple bits,
and the batch has a tuple bit. -/
theorem check_counts (R : Run C P) (proper : R.Proper) (pre : Program P) (s : Sym)
    (isPrefix : pre ++ [.check] <+: R.program) (symPre : pre.symFrom Sym.start = some s)
    (stage : s.stage = .rerandomized) :
    s.tupleBits ≠ 0 ∧ ∀ (label : ℕ) (ctx : Context C) (a : ExecState C P),
      Scheduled s label ctx a → (a.tuples.map (·.count)).sum = s.tupleBits := by
  have static : ∀ b ∈ s.blocks, b.static = true := by
    obtain ⟨t, ht⟩ := isPrefix
    have hp := proper.1
    rw [← ht] at hp
    simp only [Program.static, List.all_append, Bool.and_eq_true] at hp
    exact blocks_static pre Sym.start s (by simp [Sym.start]) hp.1.1 symPre
  obtain ⟨wf, ne⟩ := symFrom_wellFormed pre Sym.start s (by simp [Sym.start])
    (by simp [Sym.start]) symPre
  refine ⟨tupleBits_ne_zero s wf (ne (by rw [stage]; exact fun h => Stage.noConfusion h)),
    fun label ctx a sched => ?_⟩
  rw [sched.2.2.2.2.1]
  exact tupleCounts_sum s static stage

/-- Two live holders of one term have views of one length, at most the tuple bits of `s`. -/
def ViewLengths (s : Sym) (st : C.Party → Option (ExecState C P)) : Prop :=
  ∀ i j a b, st i = some a → st j = some b → ∀ T, i ∈ C.holders T → j ∈ C.holders T →
    (a.run.history T).length = (b.run.history T).length ∧ (a.run.history T).length ≤ s.tupleBits

/-- At each pair of related cuts before `check`, the views have the lengths of `ViewLengths` in
both runs. -/
def ViewLengthsBeforeCheck (P : Type) : Prop :=
  ∀ (R : Run C P) (pre : Program P) (s : Sym) {σ : Type} (cL cR : Cut C P (World hs C) σ),
    Related real R pre s cL cR → s.stage = .rerandomized →
      ViewLengths s cL.1.2 ∧ ViewLengths s cR.1.2

variable [Fintype E]

/-- **Error of the head.** Add the errors of the first coin, the weighted view comparison and the
challenge of each slice and halving step. The challenge bounds follow Goyal and Song, Lemmas 7 to
9. -/
def headError (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((coins N + 2 * halvings N : ℕ) : ℝ) / (Fintype.card E - 2) +
    (Nat.clog 2 (viewBitsOf N) : ℝ) / Fintype.card E)

/-- **Error of the tail.** Bound the roots of the final product test among the admissible
challenges as in Goyal and Song, Lemma 10. -/
def tailError : ℝ≥0∞ :=
  ENNReal.ofReal (2 / (Fintype.card E - 2))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- Zero and one are distinct elements of the check field. -/
theorem two_le_card : (2 : ℝ) ≤ Fintype.card E := by
  exact_mod_cast Fintype.one_lt_card (α := E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- The errors of the head and of the tail add up to the error of `check`. -/
private theorem headError_add_tailError (s : Sym) :
    headError (E := E) s.tupleBits + tailError (E := E) =
      ENNReal.ofReal (checkErrorOf (E := E) (coins s.tupleBits) (halvings s.tupleBits) 0 +
        (Nat.clog 2 s.viewBits : ℝ) / Fintype.card E) := by
  have h0 : (0 : ℝ) ≤ Fintype.card E - 2 := by linarith [two_le_card (E := E)]
  unfold headError tailError
  rw [← ENNReal.ofReal_add (add_nonneg (div_nonneg (Nat.cast_nonneg _) h0)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (div_nonneg zero_le_two h0)]
  congr 1
  unfold checkErrorOf Sym.viewBits
  push_cast
  ring

/-- The two parts of the contract of `check`. For each proper run before `check` and each
admitted adversary there is a relation `HeadRel` of the cuts after the head. The head transports
`Related` to it with `headError`, and the tail transports it to the relation after `check` with
`tailError`. -/
private def CheckSplit (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∃ HeadRel : HeadCut C P E (World hs C) net₀.State →
          HeadCut C P E (World hs C) net₀.State → Prop,
        (∀ cL cR, Related real R pre s cL cR → ViewLengths s cL.1.2 → ViewLengths s cR.1.2 →
          Transports (headError (E := E) s.tupleBits) HeadRel
            (headPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits cL)
            (headPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits cR)) ∧
        ∀ b, 3 ≤ b → ∀ hL hR, HeadRel hL hR →
          Transports (tailError (E := E))
            (R.Rel real net₀.State (pre ++ [.check]))
            (tailPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits b hL)
            (tailPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits b hR)

/-- The three parts of the contract of `check`. The head transports `Related` to `HeadRel` with
`headError`, the front of the tail transports `HeadRel` to `FrontRel` with `tailError`, and the
back of the tail transports `FrontRel` to the relation after `check` with no error. -/
def CheckParts (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∃ (HeadRel : HeadCut C P E (World hs C) net₀.State →
          HeadCut C P E (World hs C) net₀.State → Prop)
        (FrontRel : FrontCut C P E (World hs C) net₀.State →
          FrontCut C P E (World hs C) net₀.State → Prop),
        (∀ cL cR, Related real R pre s cL cR → ViewLengths s cL.1.2 → ViewLengths s cR.1.2 →
          Transports (headError (E := E) s.tupleBits) HeadRel
            (headPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits cL)
            (headPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits cR)) ∧
        (∀ hL hR, HeadRel hL hR →
          Transports (tailError (E := E)) FrontRel
            (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hL)
            (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hR)) ∧
        ∀ b, 1 ≤ b → ∀ fL fR, FrontRel fL fR →
          Transports 0 (R.Rel real net₀.State (pre ++ [.check]))
            (backPhase K R.D (liftNet net₀) s.tupleBits b fL)
            (backPhase K R.D (liftNet net₀) s.tupleBits b fR)

/-- The three parts give the two parts. -/
private theorem checkSplit_of_parts (parts : CheckParts real K (P := P)) : CheckSplit real K (P := P) := by
  intro R proper s pre isPrefix symPre stage net₀
  obtain ⟨HeadRel, FrontRel, head, front, back⟩ := parts R proper s pre isPrefix symPre stage net₀
  refine ⟨HeadRel, head, fun b hb hL hR hrel => ?_⟩
  have e : b = 2 + (b - 2) := by omega
  rw [e]
  refine transports_of_evalDistEq
    (tailPhase_front_back (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits (b - 2) hL)
    (tailPhase_front_back (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits (b - 2) hR) ?_
  rw [← add_zero (tailError (E := E))]
  exact Mpc.transports_bind _ 0 FrontRel _ _ _ _ _ (front hL hR hrel) fun fL fR hf =>
    back (b - 2) (by omega) fL fR hf

/-- The two parts and the lengths of the views give the contract of `check`. -/
private theorem checkContract_of_split (lengths : ViewLengthsBeforeCheck real (P := P))
    (split : CheckSplit real K (P := P)) :
    CheckContract real K mode P := by
  intro R proper s s' pre next isPrefix symPre net admits
  obtain ⟨net₀, rfl⟩ := admits
  intro (cL : Cut C P (World hs C) net₀.State) (cR : Cut C P (World hs C) net₀.State) h fuel
    hfuel
  obtain ⟨s₀, hs₀, rel⟩ := h
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans symPre)
  have stage : s₀.stage = .rerandomized := by
    simp only [Instr.next] at next
    split_ifs at next with hc
    exact hc
  obtain ⟨hN, counts⟩ := check_counts R proper pre s₀ isPrefix symPre stage
  have rounds : 2 * halvings s₀.tupleBits + 4 ≤ fuel := by
    simpa [Program.rounds, Program.sumFrom, Instr.rounds, next] using hfuel
  obtain ⟨HeadRel, head, tail⟩ := split R proper s₀ pre isPrefix symPre stage net₀
  have e : fuel = 2 * halvings s₀.tupleBits + 1 + (fuel - (2 * halvings s₀.tupleBits + 1)) := by
    omega
  show Transports _ (R.Rel real net₀.State (pre ++ [.check]))
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K mode none [.check]) cL)
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) [.check]) cR)
  rw [e]
  refine transports_of_evalDistEq
    (phase_check_split real K mode none R.D (liftNet net₀) hN _ cL
      fun i a ha => counts _ _ a (rel.scheduleL i a ha))
    (phase_check_split real K mode _ R.D (liftNet net₀) hN _ cR
      fun i a ha => counts _ _ a (rel.scheduleR i a ha)) ?_
  rw [StateT.run_bind, StateT.run_bind]
  beta_reduce
  rw [← headError_add_tailError]
  obtain ⟨lengthsL, lengthsR⟩ := lengths R pre s₀ cL cR rel stage
  exact Mpc.transports_bind _ _ HeadRel _ _ _ _ _ (head cL cR rel lengthsL lengthsR)
    fun hL hR hrel => tail _ (by omega) hL hR hrel

/-- The three parts and the lengths of the views give the contract of `check`. -/
theorem checkContract_of_parts (lengths : ViewLengthsBeforeCheck real (P := P))
    (parts : CheckParts real K (P := P)) : CheckContract real K mode P :=
  checkContract_of_split real K mode lengths (checkSplit_of_parts real K parts)

end Split

end ThresholdLeanXmss.Mpc

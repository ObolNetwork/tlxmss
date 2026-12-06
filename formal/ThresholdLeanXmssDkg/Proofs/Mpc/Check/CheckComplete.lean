module

public import ThresholdLeanXmssDkg.Proofs.Mpc.RunSteps
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckStepForms

/-!
# The completeness step of `check` from its phases

The phase of `check` in an honest run is the first coin, the slice steps, the local `Conv`, the
halving steps, the front and the back of the tail.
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

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A bound on the loss of `P` before a bind and on the loss of `Q` after each result with `P`
bound the loss of `Q` after the bind. -/
theorem prEvent_bind_not_le {α β : Type} {ε ε' : ℝ≥0∞} {Pa : α → Prop} {Q : β → Prop}
    {x : ProbComp α} {f : α → ProbComp β} (hx : Pr{let a ← x}[¬ Pa a] ≤ ε)
    (hf : ∀ a, Pa a → Pr{let b ← (f a)}[¬ Q b] ≤ ε') :
    Pr{let b ← (x >>= f)}[¬ Q b] ≤ ε + ε' :=
  le_of_transports_unit (y := (pure () : ProbComp Unit) >>= fun _ => pure ())
    (Mpc.transports_bind ε ε' _ _ _ _ _ (fun _ => pure ()) (transports_unit hx)
      fun a _ h => transports_unit (hf a h))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A fold of steps that each keep the invariant of their index with no error keeps the invariant
of the last index with no error. -/
private theorem prEvent_foldlM_not_le {α : Type} (Inv : ℕ → α → Prop) (f : ℕ → α → ProbComp α) :
    ∀ (n : ℕ), (∀ j < n, ∀ x, Inv j x → Pr{let y ← (f j x)}[¬ Inv (j + 1) y] ≤ 0) →
      ∀ x, Inv 0 x → Pr{let y ← ((List.range n).foldlM (fun c j => f j c) x)}[¬ Inv n y] ≤ 0
  | 0, _, x, h => by simp [h]
  | n + 1, step, x, h => by
    simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
    rw [← add_zero (0 : ℝ≥0∞)]
    exact prEvent_bind_not_le
      (prEvent_foldlM_not_le Inv f n (fun j hj => step j (by omega)) x h)
      fun y hy => step n (by omega) y hy

section Steps

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode) [Fintype E]

variable (E) in
/-- **Completeness of the check phases.** Slice steps, conversion, halving steps and the final
opening preserve the honest invariant. Only the first coin test and the final challenge test
contribute an error. -/
def CheckCompleteSteps (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → R.D = noCoalition → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized →
      ∃ (SliceInv : ℕ → ((liftNet (honestNet : NetAdversary hs C E)).State ×
            (C.Party → Option (SliceEntry C P E))) × World hs C → Prop)
        (HalvingInv : ℕ → HeadCut C P E (World hs C)
          (liftNet (honestNet : NetAdversary hs C E)).State → Prop)
        (FrontInv : FrontCut C P E (World hs C)
          (liftNet (honestNet : NetAdversary hs C E)).State → Prop),
        (∀ c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State,
          R.CompleteInv real _ pre c →
          Pr{let x ← (cutPhase R.D (liftNet honestNet) 1
              (firstCoinAt (hiddenHash real R.D) K s.tupleBits) c)}[¬ SliceInv 0 x] ≤
            ENNReal.ofReal (coinFailure (E := E) (halvings s.tupleBits))) ∧
        (∀ j < sliceBits, ∀ x, SliceInv j x →
          Pr{let y ← (cutPhase R.D (liftNet honestNet) 2
              (sliceStepAt (hiddenHash real R.D) K s.tupleBits j) x)}[¬ SliceInv (j + 1) y] ≤ 0) ∧
        (∀ x, SliceInv sliceBits x → HalvingInv 0 (mapEntries R.D (liftNet honestNet) (convAt K) x)) ∧
        (∀ j < halvings s.tupleBits - sliceBits, ∀ x, HalvingInv j x →
          Pr{let y ← (cutPhase R.D (liftNet honestNet) 2
              (halvingStepAt (hiddenHash real R.D) K s.tupleBits j) x)}[¬ HalvingInv (j + 1) y] ≤
            0) ∧
        (∀ h, HalvingInv (halvings s.tupleBits - sliceBits) h →
          Pr{let f ← (frontPhase (hiddenHash real R.D) K R.D (liftNet honestNet) s.tupleBits h)}[
            ¬ FrontInv f] ≤ ENNReal.ofReal (2 / Fintype.card E)) ∧
        ∀ b, 1 ≤ b → ∀ f, FrontInv f →
          Pr{let c' ← (backPhase K R.D (liftNet honestNet) s.tupleBits b f)}[
            ¬ R.CompleteInv real _ (pre ++ [.check]) c'] ≤ 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The abort error of `check` is the failure of the first coin and the last challenge. -/
private theorem abortError_check_eq (s : Sym) :
    Instr.abortError (P := P) E s .check =
      ENNReal.ofReal (coinFailure (E := E) (halvings s.tupleBits)) +
        ENNReal.ofReal (2 / Fintype.card E) := by
  unfold Instr.abortError
  rw [ENNReal.ofReal_add (by unfold coinFailure; positivity) (by positivity)]

/-- The steps of the completeness of `check` give the completeness step of `check`. -/
private theorem checkCompleteStep_of_steps (steps : CheckCompleteSteps E real K (P := P)) :
    CheckCompleteStep real K mode (P := P) := by
  intro R proper empty s s' pre next isPrefix symPre net admits
    (c : Cut C P (World hs C) net.State) inv fuel hfuel
  subst admits
  have stage : s.stage = .rerandomized := by
    simp only [Instr.next] at next
    split_ifs at next with hc
    exact hc
  obtain ⟨hN, counts⟩ := check_counts R proper pre s isPrefix symPre stage
  have rounds : 2 * halvings s.tupleBits + 4 ≤ fuel := by
    simpa [Program.rounds, Program.sumFrom, Instr.rounds, next] using hfuel
  obtain ⟨SliceInv, HalvingInv, FrontInv, first, slice, conv, halving, front, back⟩ :=
    steps R proper empty s pre isPrefix symPre stage
  have countsC : ∀ i a, c.1.2 i = some a → (a.tuples.map (·.count)).sum = s.tupleBits := by
    obtain ⟨_, s₁, hs₁, sched, _⟩ := inv
    obtain rfl : s₁ = s := Option.some.inj (hs₁.symm.trans symPre)
    exact fun i a ha => counts _ _ a (sched i a ha)
  have e : fuel = 2 * halvings s.tupleBits + 1 + (2 + (fuel - (2 * halvings s.tupleBits + 3))) := by
    omega
  show Pr{let c' ← (phase worldRoles R.D (liftNet honestNet) fuel
      (Program.exec (hiddenHash real R.D) K mode none [.check]) c)}[
        ¬ R.CompleteInv real _ (pre ++ [.check]) c'] ≤ Instr.abortError (P := P) E s .check
  rw [e, (phase_check_split real K mode none R.D (liftNet honestNet) hN _ c countsC).prEvent_eq,
    StateT.run_bind, abortError_check_eq]
  refine prEvent_bind_not_le (Pa := HalvingInv (halvings s.tupleBits - sliceBits)) ?_ fun h hh => ?_
  · show Pr{let h ← (headPhase (hiddenHash real R.D) K R.D (liftNet honestNet) s.tupleBits c)}[
        ¬ HalvingInv (halvings s.tupleBits - sliceBits) h] ≤ _
    rw [(headPhase_eq (hiddenHash real R.D) K s.tupleBits R.D (liftNet honestNet) c countsC).prEvent_eq]
    rw [← add_zero (ENNReal.ofReal (coinFailure (E := E) (halvings s.tupleBits)))]
    refine prEvent_bind_not_le (first c inv) fun x hx => ?_
    rw [← add_zero (0 : ℝ≥0∞)]
    refine prEvent_bind_not_le (prEvent_foldlM_not_le SliceInv _ sliceBits slice x hx)
      fun y hy => ?_
    rw [← add_zero (0 : ℝ≥0∞), cutPhase_pure]
    refine prEvent_bind_not_le (Pa := HalvingInv 0) (by simp [conv y hy]) fun z hz => ?_
    exact prEvent_foldlM_not_le HalvingInv _ _ halving z hz
  · show Pr{let c' ← (tailPhase (hiddenHash real R.D) K R.D (liftNet honestNet) s.tupleBits
        (2 + (fuel - (2 * halvings s.tupleBits + 3))) h)}[¬ R.CompleteInv real _ (pre ++ [.check]) c'] ≤ _
    rw [(tailPhase_front_back (hiddenHash real R.D) K R.D (liftNet honestNet) s.tupleBits _ h).prEvent_eq,
      ← add_zero (ENNReal.ofReal (2 / Fintype.card E))]
    exact prEvent_bind_not_le (front h hh) fun f hf => back _ (by omega) f hf

/-- The completeness of the real run of the program of a proper run with the empty coalition,
from the steps of the completeness of `check`. -/
theorem Run.complete_of_checkSteps
    (prfs : ∀ seed x, Settles (Dkg.liftStreams (C := C) (real.prf seed x)))
    (lanes : ∀ input, Settles (Dkg.liftStreams (C := C) (real.lanes input)))
    (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (steps : CheckCompleteSteps E real K (P := P)) (R : Run C P) (proper : R.Proper)
    (empty : R.D = noCoalition) :
    (R.completeFrame real (E := E)).Keeps (hiddenHash real R.D) K mode Sym.start [] R.program
      (Program.sumFrom (fun s i => i.completeError (fun s => Instr.abortError (P := P) E s .check) s)
        Sym.start R.program) :=
  Run.complete real K mode prfs lanes copies (checkCompleteStep_of_steps real K mode steps) R proper
    empty

end Steps

end ThresholdLeanXmss.Mpc

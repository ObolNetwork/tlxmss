module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckEarly

/-!
# The contract of the check from its phases

The early view comparison, the slice and halving challenges of Goyal and Song, and the final
product test give the contract of the check.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode) [Fintype E]

/-- Each slice step after the first transports the slice invariant to the next index with the
error of one challenge. -/
def SliceSteps (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ j < sliceBits, j ≠ 0 → ∀ x y, SliceInv real K R pre s s.tupleBits j x y →
        Transports (ENNReal.ofReal (2 / (Fintype.card E - 2)))
          (SliceInv real K R pre s s.tupleBits (j + 1))
          (cutPhase R.D (liftNet net₀) 2 (sliceStepAt (hiddenHash real R.D) K s.tupleBits j) x)
          (cutPhase R.D (liftNet net₀) 2 (sliceStepAt (hiddenHash real R.D) K s.tupleBits j) y)

/-- Each halving step transports the halving invariant to the next index with the error of one
challenge. -/
def HalvingSteps (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ j < halvings s.tupleBits - sliceBits, ∀ x y, HalvingInv real K R pre s s.tupleBits j x y →
        Transports (ENNReal.ofReal (2 / (Fintype.card E - 2)))
          (HalvingInv real K R pre s s.tupleBits (j + 1))
          (cutPhase R.D (liftNet net₀) 2 (halvingStepAt (hiddenHash real R.D) K s.tupleBits j) x)
          (cutPhase R.D (liftNet net₀) 2 (halvingStepAt (hiddenHash real R.D) K s.tupleBits j) y)

/-- The front transports the last halving invariant with `SplitFree` to `FrontRel` with error
`tailError`. -/
def FrontStep (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ hL hR, HalvingInv real K R pre s s.tupleBits (halvings s.tupleBits - sliceBits) hL hR →
        SplitFree R (fun e : HeadEntry C P E => e.1) hL →
        Transports (tailError (E := E)) (FrontRel real K R pre s s.tupleBits)
          (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hL)
          (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hR)

/-- The slice, halving, front and early comparison contracts give `CheckSteps` when the field
admits a challenge other than zero and one. -/
private theorem checkSteps_of [SampleableType E] (slice : SliceSteps real K P)
    (halving : HalvingSteps real K P) (front : FrontStep real K P) (early : EarlySteps real K P) :
    CheckSteps real K (P := P) := by
  intro R proper s pre path hsym hst net₀
  obtain ⟨first, zero⟩ := early
  obtain ⟨keepSlice, keepHalving, keepFront⟩ := splitFreeKeeps real K (P := P) R net₀ s.tupleBits
  have hs : sliceBits ≠ 0 := by decide
  refine ⟨fun j x y => if j = 0 then SliceInv real K R pre s s.tupleBits 0 x y ∧ ViewSound R s.tupleBits y
      else SliceInv real K R pre s s.tupleBits j x y ∧
        SplitFree R (fun e : SliceEntry C P E => e.1) x,
    fun j x y => HalvingInv real K R pre s s.tupleBits j x y ∧
      SplitFree R (fun e : HeadEntry C P E => e.1) x,
    fun x y => FrontRel real K R pre s s.tupleBits x y ∧
      SplitFree R (fun e : FrontEntry C P E => e.1.1) x,
    fun cL cR rel _ _ => ThresholdLeanXmss.Mpc.transports_mono le_rfl
      (fun a b h => by
        show if (0 : ℕ) = 0 then _ else _
        simp only [↓reduceIte]
        exact h) (first R proper s pre path hsym hst net₀ cL cR rel),
    fun j hj x y h => ?_, fun x y h => by
      simp only [hs, ↓reduceIte] at h
      exact ⟨sliceInv_conv real K R pre s (liftNet net₀) s.tupleBits x y h.1,
        splitFree_conv K R (liftNet net₀) x h.2⟩, fun j hj x y h => ?_, fun hL hR h => ?_,
    fun b _ fL fR h => backPhase_rel real K R proper hsym hst path net₀ b fL fR h.1 h.2⟩
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h0 : j = 0
    · subst h0
      simp only [↓reduceIte] at h
      exact zero R proper s pre path hsym hst net₀ x y h.1 h.2
    · simp only [h0, ↓reduceIte] at h
      exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun _ _ h => ⟨h.1, h.2.1⟩)
        (transports_support (slice R proper s pre path hsym hst net₀ j hj h0 x y h.1) _
          (fun _ => True) (keepSlice j x h.2) fun _ _ => trivial)
  · exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun _ _ h => ⟨h.1, h.2.1⟩)
      (transports_support (halving R proper s pre path hsym hst net₀ j hj x y h.1) _ (fun _ => True)
        (keepHalving j x h.2) fun _ _ => trivial)
  · exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun _ _ h => ⟨h.1, h.2.1⟩)
      (transports_support (front R proper s pre path hsym hst net₀ hL hR h.1 h.2) _ (fun _ => True)
        (keepFront hL h.2) fun _ _ => trivial)

/-- The slice, halving, front and early comparison contracts give the check contract when the
field admits a challenge other than zero and one. -/
theorem checkContract_of [SampleableType E] (slice : SliceSteps real K P)
    (halving : HalvingSteps real K P) (front : FrontStep real K P) (early : EarlySteps real K P) :
    CheckContract real K mode P :=
  checkContract_of_steps real K mode (checkSteps_of real K slice halving front early)

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckTails
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckBackRel
public import ThresholdLeanXmssDkg.Proofs.Mpc.Outputs

/-!
# The steps of the early comparison of the views

The check compares the views in the frame of the reshare of the first slice step, right after the first coin
(BGIN20, Section 4.2).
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

/-- **View soundness at the first coin.** The slice and claim coins establish the initial slice
invariant. The comparison weights establish view soundness in the emulated run, with the coin
errors of Goyal and Song, Lemmas 7 and 10. -/
def FirstViews [Fintype E] (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E, ∀ cL cR, Related real R pre s cL cR →
      Transports (ENNReal.ofReal ((coins s.tupleBits : ℝ) / (Fintype.card E - 2) +
          (Nat.clog 2 (viewBitsOf s.tupleBits) : ℝ) / Fintype.card E))
        (fun x y => SliceInv real K R pre s s.tupleBits 0 x y ∧ ViewSound R s.tupleBits y)
        (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cL)
        (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cR)

/-- **First slice step.** Its reshare compares views and establishes `SplitFree` in the real run.
Its challenge advances the initial slice invariant with the error of one challenge. -/
def SliceZeroStep [Fintype E] (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E, ∀ x y,
      SliceInv real K R pre s s.tupleBits 0 x y → ViewSound R s.tupleBits y →
      Transports (ENNReal.ofReal (2 / (Fintype.card E - 2)))
        (fun a b => SliceInv real K R pre s s.tupleBits 1 a b ∧
          SplitFree R (fun e : SliceEntry C P E => e.1) a)
        (cutPhase R.D (liftNet net₀) 2 (sliceStepAt (hiddenHash real R.D) K s.tupleBits 0) x)
        (cutPhase R.D (liftNet net₀) 2 (sliceStepAt (hiddenHash real R.D) K s.tupleBits 0) y)

/-- **The steps keep `SplitFree`.** A slice step, a halving step and the front end with a cut that
has `SplitFree` when they start from such a cut. -/
def SplitFreeKeeps (P : Type) : Prop :=
  ∀ (R : Run C P) (net₀ : NetAdversary hs C E) (N : ℕ),
    (∀ j x, SplitFree R (fun e : SliceEntry C P E => e.1) x →
      ∀ z ∈ support (cutPhase R.D (liftNet net₀) 2 (sliceStepAt (hiddenHash real R.D) K N j) x),
        SplitFree R (fun e : SliceEntry C P E => e.1) z) ∧
    (∀ j x, SplitFree R (fun e : HeadEntry C P E => e.1) x →
      ∀ z ∈ support (cutPhase R.D (liftNet net₀) 2 (halvingStepAt (hiddenHash real R.D) K N j) x),
        SplitFree R (fun e : HeadEntry C P E => e.1) z) ∧
    ∀ x : HeadCut C P E (World hs C) net₀.State, SplitFree R (fun e : HeadEntry C P E => e.1) x →
      ∀ z ∈ support (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) N x),
        SplitFree R (fun e : FrontEntry C P E => e.1.1) z

/-- The two steps of the early comparison. -/
def EarlySteps [Fintype E] (P : Type) : Prop :=
  FirstViews real K P ∧ SliceZeroStep real K P

omit [Field E] [Algebra Bit E] in
/-- Each live entry after a phase of the proof world is an output of the program of its operator
from its entry before, when each output of each program of an honest entry has `Q`. -/
theorem cutPhase_out {ρ ρ' : Type} (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)
    (k : ℕ) (prog : ρ → PartyM (StreamWorld hs C) C E RealSpec ρ')
    (x : (net.State × (C.Party → Option ρ)) × World hs C) (Q : C.Party → ρ' → Prop)
    (h : ∀ j e, j ∉ D.1 → x.1.2 j = some e → ∀ o ∈ support (prog e).run, ∀ a, o = some a → Q j a)
    (z : (net.State × (C.Party → Option ρ')) × World hs C)
    (hz : z ∈ support (cutPhase D net k prog x)) : ∀ j a, z.1.2 j = some a → Q j a := by
  unfold cutPhase at hz
  rw [← publicRoles_through, ← ThresholdLeanXmss.Dkg.simulateQ_executePhase] at hz
  refine executePhase_out D net k x.1.1 _ Q (fun j hj st hst => ?_) z.1
    (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
  cases hc : x.1.2 j with
  | none =>
    rw [hc] at hst
    change st ∈ support (pure (Step.done none) :
      OracleComp (unifSpec + StreamWorld hs C) (Step (StreamWorld hs C) C E RealSpec _)) at hst
    simp only [support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact stepOut_done_none _
  | some e =>
    rw [hc] at hst
    exact advance_stepOut (Q j) _ (h j e hj hc) st hst

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Each output of a mapped program is an image of the map. -/
theorem out_map {β ρ' : Type} (f : β → ρ') (m : PartyM (StreamWorld hs C) C E RealSpec β) :
    ∀ o ∈ support (f <$> m).run, ∀ a, o = some a → ∃ y, a = f y := by
  intro o ho a hoa
  subst hoa
  rw [OptionT.run_map, support_map] at ho
  obtain ⟨o', -, h⟩ := ho
  cases o' with
  | none => cases h
  | some y => exact ⟨y, (Option.some.inj h).symm⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A step whose live entries come from live entries with the same state before the check keeps
`SplitFree`. -/
theorem splitFree_of_out {σ ρ ρ' : Type} (R : Run C P) (st : ρ → ExecState C P)
    (st' : ρ' → ExecState C P) (x : (σ × (C.Party → Option ρ)) × World hs C)
    (z : (σ × (C.Party → Option ρ')) × World hs C)
    (out : ∀ j a, z.1.2 j = some a → ∃ e, x.1.2 j = some e ∧ st' a = st e)
    (h : SplitFree R st x) : SplitFree R st' z := fun all => by
  have allX : ∀ i, i ∉ R.D.1 → (x.1.2 i).isSome := fun i hi => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all i hi)
    obtain ⟨e, he, -⟩ := out i a ha
    rw [he]
    rfl
  intro i j a b ha hb T hi hj
  obtain ⟨a₁, ha₁, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨e, he, hea⟩ := out i a₁ ha₁
  obtain ⟨f, hf, hfb⟩ := out j b₁ hb₁
  rw [hea, hfb]
  exact h allX i j (st e) (st f) (by simp [he]) (by simp [hf]) T hi hj

/-- **The steps keep `SplitFree`.** A slice step, a halving step and the front end with a cut that
has `SplitFree` when they start from such a cut. -/
theorem splitFreeKeeps : SplitFreeKeeps real K P := by
  intro R net₀ N
  refine ⟨fun j x h z hz => ?_, fun j x h z hz => ?_, fun x h z hz => ?_⟩
  · refine splitFree_of_out R _ _ x z (cutPhase_out R.D (liftNet net₀) 2 _ x _
      (fun j' e _ he o ho a hoa => ?_) z hz) h
    obtain ⟨y, rfl⟩ := out_map _ _ o ho a hoa
    exact ⟨e, he, rfl⟩
  · refine splitFree_of_out R _ _ x z (cutPhase_out R.D (liftNet net₀) 2 _ x _
      (fun j' e _ he o ho a hoa => ?_) z hz) h
    obtain ⟨y, rfl⟩ := out_map _ _ o ho a hoa
    exact ⟨e, he, rfl⟩
  · refine splitFree_of_out R _ _ x z (cutPhase_out R.D (liftNet net₀) 2
      (fun e : HeadEntry C P E => (fun y => (e, y)) <$>
        (tailFront K e.1.ctx (realCheckBuildingBlocks (hiddenHash real R.D) K e.1.ctx) N e.2.1.1
          e.2.1.2.1).run e.2.2) x _ (fun j' e _ he o ho a hoa => ?_) z hz) h
    obtain ⟨y, rfl⟩ := out_map _ _ o ho a hoa
    exact ⟨e, he, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `Conv` keeps `SplitFree`. -/
theorem splitFree_conv (R : Run C P) (net : NetAdversary (StreamWorld hs C) C E)
    (x : (net.State × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (h : SplitFree R (fun e : SliceEntry C P E => e.1) x) :
    SplitFree R (fun e : HeadEntry C P E => e.1) (mapEntries R.D net (convAt K) x) := fun all => by
  have allX : ∀ i, i ∉ R.D.1 → (x.1.2 i).isSome := fun i hi => by
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all i hi)
    obtain ⟨e, he, -⟩ := mapEntries_some R net (convAt K) x he'
    rw [he]
    rfl
  intro i j a b ha hb T hi hj
  obtain ⟨e₁, he₁, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨e₂, he₂, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨f₁, hf₁, rfl⟩ := mapEntries_some R net (convAt K) x he₁
  obtain ⟨f₂, hf₂, rfl⟩ := mapEntries_some R net (convAt K) x he₂
  exact h allX i j f₁.1 f₂.1 (by dsimp only; rw [hf₁]; rfl) (by dsimp only; rw [hf₂]; rfl) T hi hj

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepShift
public import ThresholdLeanXmssDkg.Proofs.Mpc.BlockLaw

/-!
# The shift of the hidden draws of a reshare round

Each hidden term and each hidden pair stream has fresh blocks at the label `ρ` in the two runs.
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
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (real : Hash C (OracleComp (unifSpec + hs)))

/-- In the element draws of the check of one operator, the real draw of each name is the emulated
draw plus the shift `δ` of the name, for a shift that is zero at the known keys. -/
theorem checkDraws_shift (R : Run C P) (ρ idx : ℕ) (δ : KeyName C → ℕ → E)
    (hδ : ∀ n, ¬ Hidden R.D n → δ n = fun _ => 0) (cL cR : World hs C) (i : C.Party) (count : ℕ)
    (wL wR : World hs C) (inv : BlockInv K R.D R.keyL R.keyR ρ idx δ cL cR wL wR) :
    Transports 0
      (fun a b : PrssOutput C E × World hs C =>
        ((∀ T, ∀ g < count, a.1.1 T g = b.1.1 T g + if i ∈ C.holders T then δ (.term T) g else 0) ∧
          ∀ j (h : i ≠ j), ∀ g < count, a.1.2 j g = b.1.2 j g + δ (.pair (C.pairOf i j h)) g) ∧
        BlockInv K R.D R.keyL R.keyR ρ idx δ cL cR a.2 b.2)
      ((simulateQ worldImpl (checkDraws (hiddenHash real R.D) K
        (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)) idx count ρ)).run wL)
      ((simulateQ worldImpl (checkDraws (hiddenHash real R.D) K
        (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)) idx count ρ)).run wR) := by
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (prssDraws_transports_of R ρ idx (BlockInv K R.D R.keyL R.keyR ρ idx δ cL cR) i count
      (elementCodec (hiddenHash real R.D) K) (fun n x y => ∀ g < count, x g = y g + δ n g)
      (fun n kL kR hidden known wL' wR' inv' =>
        ThresholdLeanXmss.Mpc.transports_mono le_rfl
          (fun a b h => ⟨fun g hg => by
            rw [h.1 g hg]
            by_cases hn : Hidden R.D n
            · simp only [hn, ite_true]
            · simp only [hn, ite_false, hδ n hn], h.2⟩)
          (elementDraw_shift K real R.D R.keyL R.keyR ρ idx δ cL cR n kL kR count hidden known
            wL' wR' inv'))
      wL wR inv)
  rintro a b ⟨⟨hT, hP⟩, h2⟩
  refine ⟨⟨fun T g hg => ?_, fun j hij g hg => ?_⟩, h2⟩
  · have hT := hT T
    by_cases hi : i ∈ C.holders T
    · simp only [hi, ite_true] at hT ⊢
      exact hT g hg
    · simp only [hi, ite_false] at hT ⊢
      rw [hT.1, hT.2, add_zero]
  · have hP := hP j
    rw [dite_eq_right (Ne.symm hij)] at hP
    exact hP g hg

/-- Coupling the local reshare draws by the hidden shift preserves `ShiftCore` without error. -/
theorem shiftDraws : ShiftDraws K real P := by
  intro R _ σ ρ₀ xL xR ctx lbl ρ count live _ freshL freshR window keysL keysR δ hδ
  have start : BlockInv K R.D R.keyL R.keyR ρ 0 δ xL.2 xR.2 xL.2 xR.2 :=
    { hash := by assumption
      leL := le_rfl
      leR := le_rfl
      newL := fun x hx => Or.inl hx
      newR := fun x hx => Or.inl hx
      blocks := fun n g _ => Or.inl fun b => ⟨by
          by_contra no
          exact lt_irrefl _ (freshL _ (Option.isSome_iff_ne_none.2 no) window), by
          by_contra no
          exact lt_irrefl _ (freshR _ (Option.isSome_iff_ne_none.2 no) window)⟩ }
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (transports_sequenceFin (BlockInv K R.D R.keyL R.keyR ρ 0 δ xL.2 xR.2) _ _
      (fun i (x y : Option (PrssOutput C E)) =>
        (x = none ↔ (i ∈ R.D.1 ∨ xL.1.2 i = none)) ∧ (y = none ↔ x = none) ∧
          ∀ rL rR, i ∉ R.D.1 → x = some rL → y = some rR →
            (∀ T, ∀ g < count, rL.1 T g = rR.1 T g + if i ∈ C.holders T then δ (.term T) g else 0) ∧
            ∀ j (h : i ≠ j), ∀ g < count, rL.2 j g = rR.2 j g + δ (.pair (C.pairOf i j h)) g)
      (fun i wL wR inv => ?_) xL.2 xR.2 start)
  · rintro a b ⟨hQ, inv⟩
    exact ⟨fun i => ⟨(hQ i).1, (hQ i).2.1⟩, fun i rL rR hi hx hy => (hQ i).2.2 rL rR hi hx hy,
      inv.hash, inv.leL, inv.leR, inv.newL, inv.newR⟩
  · unfold roundLocal
    by_cases hi : i ∈ R.D.1
    · simp only [hi, ite_true, StateT.run_pure]
      exact transports_pure _ _ _ ⟨⟨by simp, Iff.rfl, fun _ _ h => (h trivial).elim⟩, inv⟩
    · simp only [hi, ite_false]
      have hlive := live i
      cases ha : xL.1.2 i with
      | none =>
        rw [ha] at hlive
        cases hb : xR.1.2 i with
        | none =>
          simp only [Option.map_none, StateT.run_pure]
          exact transports_pure _ _ _ ⟨⟨by simp, Iff.rfl, fun _ _ _ h => by cases h⟩, inv⟩
        | some b => rw [hb] at hlive; cases hlive
      | some a =>
        rw [ha] at hlive
        cases hb : xR.1.2 i with
        | none => rw [hb] at hlive; cases hlive
        | some b =>
          obtain ⟨ca, la⟩ := keysL i a hi ha
          obtain ⟨cb, lb⟩ := keysR i b hi hb
          simp only [Option.map_some, worldRoles, StateT.run_map, reshareLoc, ca, la, cb, lb]
          refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
            (transports_map_map (checkDraws_shift K real R ρ 0 δ hδ xL.2 xR.2 i count wL wR inv)
              _ _)
          rintro x y ⟨x₀, y₀, ⟨h1, h2⟩, rfl, rfl⟩
          exact ⟨⟨by simp, by simp, fun rL rR _ hL hR => by
            obtain rfl : x₀.1 = rL := Option.some.inj hL
            obtain rfl : y₀.1 = rR := Option.some.inj hR
            exact h1⟩, h2⟩

section Steps

variable [Fintype E]

/-- The front and early comparison contracts give the check contract when the field admits a
challenge other than zero and one. -/
theorem checkContract_of_front [SampleableType E] (hE : 2 < Fintype.card E) (mode : ReshareMode)
    (front : FrontStepRight real K P) (early : EarlySteps real K P) : CheckContract real K mode P :=
  checkContract_of_shift K real hE mode (shiftDraws K real) front early

end Steps

end ThresholdLeanXmss.Mpc

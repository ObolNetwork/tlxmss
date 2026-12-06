module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepClaims

/-!
# Soundness of the front of the tail

Agreement on the openings transfers soundness of the final product test from the emulated run to
the real run.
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
  (R : Run C P) (pre : Program P) (s : Sym) {σ : Type}

/-- The soundness of the last product in the real run from the soundness in the emulated run. -/
private theorem frontSound_left {cL₀ cR₀ : Cut C P (World hs C) σ} (rel : Related real R pre s cL₀ cR₀)
    (xL xR : FrontCut C P E (World hs C) σ) (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (coins : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.2.1.2 = b.2.1.2)
    (opened : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.2.1.2.getD 0 0 ≠ 0 →
      a.2.1.2.getD 0 0 ≠ 1 → tailOpened a = tailOpened b)
    (soundR : FrontSound K R cR₀ xR) : FrontSound K R cL₀ xL := by
  intro allL hl hn ⟨k, g, hd⟩ last hlast h0 h1
  have allR : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by
    rw [← live i]
    exact allL i hi
  have hlR : AllLive R.D cR₀.1.2 := fun i hi => by
    rw [← rel.live i]
    exact hl i hi
  have hdR : deviation R.D cR₀.1.2 k g ≠ 0 := by rwa [← rel.deviations hl hn k g]
  have hlastR : ∀ i e, xR.1.2 i = some e → e.2.1.2 = last := fun i e he => by
    have li := live i
    rw [he] at li
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 li
    rw [← coins i a e ha he]
    exact hlast i a ha
  have same : ∀ m, honestValue K R (fun i => (xL.1.2 i).map (tailOpened · m)) =
      honestValue K R (fun i => (xR.1.2 i).map (tailOpened · m)) := fun m =>
    interpolate_honest_congr K R.D.1 _ _ 0 fun i hi => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allR i hi)
      have hla := hlast i a ha
      dsimp only
      rw [ha, hb, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some,
        opened i a b ha hb (by rw [hla]; exact h0) (by rw [hla]; exact h1)]
  rw [same 0, same 1, same 2]
  exact soundR allR hlR (noSplit_right R real rel hn) ⟨k, g, hdR⟩ last hlastR h0 h1

/-- `FrontRel` with no soundness clause for the real run. -/
def FrontRelRight (N : ℕ) (xL xR : FrontCut C P E (World hs C) σ) : Prop :=
  ∃ cL₀ cR₀ : Cut C P (World hs C) σ,
    CheckFrame real R pre s (·.1.1) (·.2.2) (R.label pre + (2 * halvings N + 4))
      (viewBitsOf s.tupleCounts.sum) cL₀ cR₀ xL xR ∧
    (∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.2.1.2 = b.2.1.2) ∧
    FrontCoins R xL ∧ FrontCoins R xR ∧
    (∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.2.1.2.getD 0 0 ≠ 0 →
      a.2.1.2.getD 0 0 ≠ 1 → tailOpened a = tailOpened b) ∧
    FrontSound K R cR₀ xR

/-- `FrontRelRight` gives `FrontRel`. -/
private theorem frontRel_of_right (N : ℕ) (xL xR : FrontCut C P E (World hs C) σ)
    (h : FrontRelRight real K R pre s N xL xR) : FrontRel real K R pre s N xL xR := by
  obtain ⟨cL₀, cR₀, frame, coins, coinsL, coinsR, opened, soundR⟩ := h
  exact ⟨cL₀, cR₀, frame, coins, coinsL, coinsR, opened,
    frontSound_left real K R pre s frame.before xL xR frame.live coins opened soundR, soundR⟩

variable [Fintype E]

/-- **Front step.** The front transports the final halving invariant with `SplitFree` to
`FrontRelRight` with error `tailError`. -/
def FrontStepRight (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ hL hR, HalvingInv real K R pre s s.tupleBits (halvings s.tupleBits - sliceBits) hL hR →
        SplitFree R (fun e : HeadEntry C P E => e.1) hL →
        Transports (tailError (E := E)) (FrontRelRight real K R pre s s.tupleBits)
          (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hL)
          (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hR)

/-- `FrontStep` from `FrontStepRight`. -/
theorem frontStep_of_right (h : FrontStepRight real K P) : FrontStep real K P :=
  fun R proper s pre path hsym hst net₀ hL hR inv split =>
    ThresholdLeanXmss.Mpc.transports_mono le_rfl
      (fun a b => frontRel_of_right real K R pre s s.tupleBits a b)
      (h R proper s pre path hsym hst net₀ hL hR inv split)

end ThresholdLeanXmss.Mpc

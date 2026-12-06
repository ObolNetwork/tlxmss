module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.FrontBad
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.FrontOpenedTwo
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepSliceZero
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckEarlyViews

/-!
# The contract of `check` from the front

`frontStepRight` gives `FrontStepRight` from the transport of the front with the equal shares of the
three opened values (`frontOpened`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] [Fintype E] (K : Constants C E)
  (real : Hash C (OracleComp (unifSpec + hs)))

variable [SampleableType E]

/-- **The front step.** `frontOpened` and the bad event of the front give `FrontStepRight`, for a
field with more than two elements. -/
private theorem frontStepRight (hE : 2 < Fintype.card E) : FrontStepRight real K P := by
  intro R proper s pre path hsym stage net₀ hL hR inv split
  have static : ∀ b ∈ s.blocks, b.static = true := by
    obtain ⟨t, ht⟩ := path
    have hp := proper.1
    rw [← ht] at hp
    simp only [Program.static, List.all_append, Bool.and_eq_true] at hp
    exact blocks_static pre Sym.start s (by simp [Sym.start]) hp.1.1 hsym
  have sum := tupleCounts_sum s static stage
  have hle : sliceBits ≤ halvings s.tupleBits := Nat.le_add_right _ _
  have hlabel : R.label pre + 1 + 2 * (sliceBits + (halvings s.tupleBits - sliceBits)) + 3 =
      R.label pre + (2 * halvings s.tupleBits + 4) := by omega
  have hbound : s.tupleCounts.sum + elementBits * (2 * (sliceBits + (halvings s.tupleBits - sliceBits))) +
      2 * elementBits = viewBitsOf s.tupleCounts.sum := by
    rw [viewBitsOf, sum, Nat.add_sub_cancel' hle]
    ring
  obtain ⟨cL₀, cR₀, frame, soundR, h⟩ :=
    frontOpened K real R proper s pre path hsym stage net₀ hL hR inv split
  refine transports_of_bad (fun b => ¬ FrontSound K R cR₀ b) h
    (front_bad_le K real hE R proper s pre path hsym stage net₀ hL hR frame soundR)
    fun a b hab good => ?_
  obtain ⟨fr, coins, agree, opened⟩ := hab
  obtain ⟨coinsL, coinsR⟩ := frontCoins_of_agree R a b fr.live coins agree
  rw [hlabel, hbound] at fr
  exact ⟨cL₀, cR₀, fr, coins, coinsL, coinsR, opened, not_not.1 good⟩

/-- **The first slice step** with the comparison in the round of its reshare, for a field with more than
two elements. -/
private theorem sliceZeroStep (hE : 2 < Fintype.card E) : SliceZeroStep real K P :=
  sliceZeroStep_of_compare real K
    (sliceCompareStep_of_draws real K (sliceReshareDraws_of_shift K real (shiftDraws K real)))
    (sliceCoinBound_of_uniform K real hE (coinUniform K real))

/-- **The contract of `check`** for a field with more than two elements. -/
theorem checkContract (hE : 2 < Fintype.card E) (mode : ReshareMode) : CheckContract real K mode P :=
  checkContract_of_front K real hE mode (frontStepRight K real hE)
    ⟨firstViews K real hE, sliceZeroStep K real hE⟩

end ThresholdLeanXmss.Mpc

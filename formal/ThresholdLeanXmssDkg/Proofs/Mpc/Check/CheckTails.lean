module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckCoinAgree

/-!
# The errors past the counts

When each tuple of each live state has `x = 0` and `z = 0` past its count, each nonzero additive
error is inside the counts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the zero tail and the counts of the schedule, each nonzero additive error is inside the
counts. -/
private theorem deviation_inside (D : Coalition C) (counts : List ℕ) (st : C.Party → Option (ExecState C P))
    (hcounts : ∀ i a, st i = some a → a.tuples.map (·.count) = counts) (tails : TuplesTail st)
    (k g : ℕ) (hd : deviation D st k g ≠ 0) : k < counts.length ∧ g < counts.getD k 0 := by
  by_contra hno
  apply hd
  have zx : ∀ i a, st i = some a → ∀ T, ((a.tuples[k]?).map (·.x T g)).getD 0 = 0 ∧
      ((a.tuples[k]?).map (·.z T g)).getD 0 = 0 := by
    intro i a ha T
    cases ht : a.tuples[k]? with
    | none => simp
    | some t =>
      have hk : k < counts.length := by
        rw [← hcounts i a ha, List.length_map]
        exact (List.getElem?_eq_some_iff.1 ht).1
      have hc : t.count = counts.getD k 0 := by
        rw [← hcounts i a ha]
        simp [ht]
      obtain ⟨h1, h2⟩ := tails i a ha k t ht T g
        (hc ▸ Nat.le_of_not_lt fun h => hno ⟨hk, h⟩)
      simp [h1, h2]
  have tot : ∀ f : ExecState C P → C.Term → Bit, (∀ i a, st i = some a → ∀ T, f a T = 0) →
      total D st f = 0 := by
    intro f hf
    unfold total
    refine Finset.sum_eq_zero fun T _ => ?_
    cases hs : supplier D T with
    | none => simp
    | some j =>
      cases hj : st j with
      | none => simp [hj]
      | some a => simp [hj, hf j a hj T]
  unfold deviation
  rw [tot _ fun i a ha T => (zx i a ha T).2, tot _ fun i a ha T => (zx i a ha T).1]
  simp

/-- The zero tail of the tuples of the emulated cut at a check. -/
private def RelatedTails (real : Hash C (OracleComp (unifSpec + hs))) (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ {σ : Type} (cL cR : Cut C P (World hs C) σ),
      Related real R pre s cL cR → TuplesTail cR.1.2

/-- `CheckTails` from the zero tail of the tuples. -/
private theorem checkTails_of_relatedTails (real : Hash C (OracleComp (unifSpec + hs)))
    (tails : RelatedTails real P) : CheckTails real P :=
  fun R proper s pre path hsym hst _ cL cR rel =>
    deviation_inside R.D s.tupleCounts cR.1.2 (fun i a ha => (rel.scheduleR i a ha).2.2.2.2.1)
      (tails R proper s pre path hsym hst cL cR rel)

/-- For a field with an admissible challenge, `CheckTails` and the first-coin bound give the
initial slice invariant. -/
private theorem checkFirst_of_checkTails [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E)
    (real : Hash C (OracleComp (unifSpec + hs))) (tails : CheckTails real P) (R : Run C P)
    (proper : R.Proper) (s : Sym) (pre : Program P)
    (path : pre ++ [.check] <+: R.program) (hsym : pre.symFrom Sym.start = some s)
    (hst : s.stage = .rerandomized) (net₀ : NetAdversary hs C E)
    (cL cR : Cut C P (World hs C) net₀.State) (rel : Related real R pre s cL cR) :
    Transports (ENNReal.ofReal ((coins s.tupleBits : ℝ) / (Fintype.card E - 2)))
      (SliceInv real K R pre s s.tupleBits 0)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cL)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cR) :=
  checkFirst_of_firstBound K real (firstBound_of_card hE real K) tails R proper s pre path hsym hst
    net₀ cL cR rel

/-- The field `tailsR` of `Related` gives the zero tail at a check. -/
private theorem relatedTails (real : Hash C (OracleComp (unifSpec + hs))) : RelatedTails real P :=
  fun _ _ _ _ _ _ _ _ _ _ rel => rel.tailsR

/-- Each nonzero additive error of the emulated run at a check is inside the counts. -/
private theorem checkTails (real : Hash C (OracleComp (unifSpec + hs))) : CheckTails real P :=
  checkTails_of_relatedTails real (relatedTails real)

/-- For a field with an admissible challenge, the first coin establishes the initial slice
invariant with the error in `CheckSteps`. -/
theorem checkFirst [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E)
    (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P)
    (proper : R.Proper) (s : Sym) (pre : Program P)
    (path : pre ++ [.check] <+: R.program) (hsym : pre.symFrom Sym.start = some s)
    (hst : s.stage = .rerandomized) (net₀ : NetAdversary hs C E)
    (cL cR : Cut C P (World hs C) net₀.State) (rel : Related real R pre s cL cR) :
    Transports (ENNReal.ofReal ((coins s.tupleBits : ℝ) / (Fintype.card E - 2)))
      (SliceInv real K R pre s s.tupleBits 0)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cL)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cR) :=
  checkFirst_of_checkTails K hE real (checkTails real) R proper s pre path hsym hst net₀ cL cR rel

end ThresholdLeanXmss.Mpc

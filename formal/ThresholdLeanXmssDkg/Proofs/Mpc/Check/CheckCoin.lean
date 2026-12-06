module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckFirst

/-!
# The law of the first coin

The bad event of the first coin implies that the coin `firstCoin` of the draws makes the claim of
the first slice right.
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
  (R : Run C P)

/-- The draws of the first coin at the states of the cut `c`. -/
abbrev firstDraws (real : Hash C (OracleComp (unifSpec + hs))) (N : ℕ) {σ : Type}
    (c : Cut C P (World hs C) σ) :
    ProbComp ((C.Party → Option (PrssOutput C E)) × World hs C) :=
  (OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound (firstLoc K R real N)
    (firstOut K N) (fun a rz inbox => pure (firstPost K N a rz inbox)) c.1.2).1)).run c.2

/-- The bad event of the first coin implies the event of the draws that each honest operator is
live, no copy splits, an error inside the counts is nonzero, and `firstCoin` makes the claim of the
first slice right. -/
private theorem firstBadEvent_le_draws (real : Hash C (OracleComp (unifSpec + hs)))
    (net₀ : NetAdversary hs C E) (N : ℕ) (counts : List ℕ)
    (cR : Cut C P (World hs C) net₀.State) (hself : ∀ i a, cR.1.2 i = some a → a.ctx.self = i) :
    Pr{let b ← (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N)
      cR)}[firstBadEvent K R N counts cR b] ≤
    Pr{let x ← firstDraws K R real N cR}[AllLive R.D cR.1.2 ∧ NoSplit cR.1.2 ∧
      (∃ k g, k < counts.length ∧ g < counts.getD k 0 ∧ deviation R.D cR.1.2 k g ≠ 0) ∧
      firstBad K R N cR.1.2 (firstCoin K R N cR.1.2 x.1)] := by
  rw [cutPhase_oneRound R.D (liftNet net₀) 0 _ _ _ _
    (fun a => firstCoinAt_eq (hiddenHash real R.D) K N a) cR, StateT.run_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ fun x _ hp => ?_).trans (add_zero _).le
  refine le_of_eq ((prEvent_eq_zero_iff _ _).2 fun b hb hev => hp ?_)
  have e := roundRest_transports R.D net₀ (firstLoc K R real N) (firstOut K N) (firstPost K N)
    cR.1.1 cR.1.2 cR.1.2 x.1 x.1 x.2 x.2 Iff.rfl rfl rfl
    (fun a => ¬ (((∀ i, i ∉ R.D.1 → x.1 i = none) ∧ a = ((cR.1.1, fun _ => none), x.2)) ∨
      ∃ state' sent h', x.2.1 ≤ h' ∧
        a = ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cR.1.2
          x.1 sent), (h', x.2.2))))
    (fun _ => False) (fun a b hab hna => hna (hab.imp (fun h => ⟨h.1, h.2.1⟩)
      fun ⟨state', sent, h', hle, ha, _⟩ => ⟨state', sent, h', hle, ha⟩))
  have shape := (prEvent_eq_zero_iff _ _).1 (le_antisymm (e.trans (le_of_eq (by
    rw [add_zero]
    exact (prEvent_eq_zero_iff _ _).2 fun _ _ h => h))) zero_le) b hb
  obtain ⟨all, live, split, ⟨k, g, hk, hg, hd⟩, τ, hτ, hbad⟩ := hev
  refine ⟨live, split, ⟨k, g, hk, hg, hd⟩, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∉ R.D.1 := by
    by_contra none
    push Not at none
    exact hd (deviation_of_corrupt R.D cR.1.2 none k g)
  rcases not_not.1 shape with ⟨_, rfl⟩ | ⟨state', sent, h', _, rfl⟩
  · simpa using all i hi
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (all i hi)
    rw [← firstState_coin_eq K R real N cR.1.2 x.1 sent hself all i e he, hτ i e he]
    exact hbad

/-- **First coin uniformity.** When all honest operators are live, each first-coin event in the
emulated run has probability at most its probability under a uniform coin. -/
def FirstCoinUniform (real : Hash C (OracleComp (unifSpec + hs))) (P : Type) [Fintype E]
    [SampleableType E] : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ {σ : Type} (cL cR : Cut C P (World hs C) σ),
      Related real R pre s cL cR → AllLive R.D cR.1.2 → ∀ F : List E → Prop,
        Pr{let x ← firstDraws K R real s.tupleBits cR}[F (firstCoin K R s.tupleBits cR.1.2 x.1)] ≤
          Pr{let v ← $ᵗ (Fin ((coins s.tupleBits + Nat.clog 2 (viewBitsOf s.tupleBits))) → E)}[F (List.ofFn v)]

/-- `FirstBound` from the uniform law of the coin of the draws, for a field with more than two
elements. -/
theorem firstBound_of_uniform [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E)
    (real : Hash C (OracleComp (unifSpec + hs))) (uniform : FirstCoinUniform K real P) :
    FirstBound K real P := by
  intro R proper s pre path hsym hst net₀ cL cR rel
  have hself : ∀ i a, cR.1.2 i = some a → a.ctx.self = i := fun i a ha => by
    rw [(rel.scheduleR i a ha).1]
    rfl
  refine (firstBadEvent_le_draws K R real net₀ s.tupleBits s.tupleCounts cR hself).trans ?_
  rw [ofReal_coins_div s.tupleBits hE]
  by_cases pre' : AllLive R.D cR.1.2 ∧ NoSplit cR.1.2 ∧
    ∃ k g, k < s.tupleCounts.length ∧ g < s.tupleCounts.getD k 0 ∧ deviation R.D cR.1.2 k g ≠ 0
  · obtain ⟨live, split, k, g, hk, hg, hd⟩ := pre'
    refine (prEvent_mono _ _ _ fun x hx => hx.2.2.2).trans
      ((uniform R proper s pre path hsym hst cL cR rel live (firstBad K R s.tupleBits cR.1.2)).trans ?_)
    exact firstBad_uniform K R s.tupleBits (check_counts R proper pre s path hsym hst).1
      s.tupleCounts s.tupleCounts_sum_le cR.1.2 live split
      (fun i a ha => (rel.scheduleR i a ha).2.2.2.2.1) k g hk hg hd
  · exact le_of_eq_of_le ((prEvent_eq_zero_iff _ _).2 fun x _ hx => pre' ⟨hx.1, hx.2.1, hx.2.2.1⟩)
      zero_le

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningSchedule

/-!
# Late openings and echo collisions before the vote

A discrepancy with the dealer after the other failure events are excluded requires a late
opening or a failed echo comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- **Late opening error**. The late target query bound charges a uniform digest guess for each
eligible sender and receiver. -/
def coupleOpenLateHitError (D : Coalition C) (q : ℕ) : ℝ :=
  (((q + 2 * C.n * D.1.card) * (D.1.card * (C.n - D.1.card)) : ℕ) : ℝ) / 2 ^ 257

/-- **Echo comparison error** for a pre-vote discrepancy in the absence of a late opening hit. -/
def coupleOpenEchoError (D : Coalition C) (q : ℕ) : ℝ :=
  (((q + 2 * C.n * (C.n - D.1.card)) * (D.1.card * (C.n - D.1.card)) : ℕ) : ℝ) / 2 ^ 257

/-- The two errors add up to `coupleLateError`. -/
private theorem coupleOpenLateHitError_add_echo (D : Coalition C) (q : ℕ) :
    coupleOpenLateHitError D q + coupleOpenEchoError D q = coupleLateError D q := by
  have hd : D.1.card ≤ C.n := by
    simpa using Finset.card_le_univ D.1
  have hN : (q + 2 * C.n * D.1.card) * (D.1.card * (C.n - D.1.card)) +
      (q + 2 * C.n * (C.n - D.1.card)) * (D.1.card * (C.n - D.1.card)) =
      2 * (q + C.n ^ 2) * (D.1.card * (C.n - D.1.card)) := by
    have hsplit : C.n * D.1.card + C.n * (C.n - D.1.card) = C.n ^ 2 := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hd, sq]
    rw [← Nat.add_mul]
    congr 1
    rw [← hsplit]
    ring
  unfold coupleOpenLateHitError coupleOpenEchoError coupleLateError
  rw [← add_div, ← Nat.cast_add, hN]

/-- The bound of `coupleOpen_prEvent_lateHit` is at most `coupleOpenLateHitError` when the two
rounds of the adversary fit in a quarter of the budget. -/
private theorem coupleOpen_lateHit_le (D : Coalition C) (q step : ℕ) (hstep : 4 * step ≤ q) :
    (2 * step + C.n * D.1.card : ℝ≥0∞) *
        (((D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) ≤
      ENNReal.ofReal (coupleOpenLateHitError D q) := by
  generalize hM : D.1.card * (C.n - D.1.card) = M
  have hL : (2 * step + C.n * D.1.card : ℝ≥0∞) * ((M : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) =
      ENNReal.ofReal ((((2 * step + C.n * D.1.card) * M : ℕ) : ℝ) / 2 ^ 256) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
    push_cast
    ring
  rw [hL]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold coupleOpenLateHitError
  rw [hM, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 2 * (2 * step + C.n * D.1.card) ≤ q + 2 * C.n * D.1.card := by
    rw [Nat.mul_assoc 2 C.n]
    omega
  have hle : (2 * step + C.n * D.1.card) * M * 2 ≤ (q + 2 * C.n * D.1.card) * M := by
    calc (2 * step + C.n * D.1.card) * M * 2 = (2 * (2 * step + C.n * D.1.card)) * M := by ring
      _ ≤ (q + 2 * C.n * D.1.card) * M := Nat.mul_le_mul_right M h1
  have hle' : (((2 * step + C.n * D.1.card) * M : ℕ) : ℝ) * 2 ≤
      (((q + 2 * C.n * D.1.card) * M : ℕ) : ℝ) := by exact_mod_cast hle
  calc (((2 * step + C.n * D.1.card) * M : ℕ) : ℝ) * 2 ^ 257
      = ((((2 * step + C.n * D.1.card) * M : ℕ) : ℝ) * 2) * 2 ^ 256 := by rw [pow_succ]; ring
    _ ≤ (((q + 2 * C.n * D.1.card) * M : ℕ) : ℝ) * 2 ^ 256 := by gcongr

section Game

variable (aes : Aes) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **Echo bound without a late hit**. For each dealer and byte cache, `coupleOpenEchoError`
bounds the pre-vote discrepancy after excluding ambiguous openings, early or conflicting
writes and late hits. -/
def CoupleOpenEchoRunRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ (dealer : Tsig.Dealer C)
      (cache : HashSpec.QueryCache),
      Pr{let z ← (simulateQ HashSpec.romImpl ((setupPrefix aes D (liftNet A.net) >>=
        coupleOpenRest aes D dealer.publicParam (coalitionKeys D dealer) (liftNet A.net)).run'
          ⟨∅, ∅, ∅, [], []⟩)).run' cache}[
        coupleOpenLate D dealer.publicParam (coalitionKeys D dealer) z.1 = true ∧
          ¬ CoupleOpenLateHit D z.2.1 z.2.2.1 z.2.2.2] ≤
        ENNReal.ofReal (coupleOpenEchoError D q)

/-- When operator indices fit in a byte, the late opening and echo bounds together bound a
pre-vote discrepancy after excluding the other flagged failures. -/
private theorem coupleOpenLateRunRare_of_echo (hn : C.n ≤ 256)
    (h : CoupleOpenEchoRunRare aes circuits settings ceremonies (C := C) (E := E)) :
    CoupleOpenLateRunRare aes circuits settings ceremonies (C := C) (E := E) := by
  intro D A q hq dealer cache
  have hecho := h D A q hq dealer cache
  obtain ⟨start, step, main, hsum, -, hround, -⟩ := hq
  have hstep : 4 * step ≤ q := by
    have h4 : 4 ≤ ceremonyRounds C circuits settings ceremonies := by
      unfold ceremonyRounds
      exact Nat.le_add_right _ _
    calc 4 * step ≤ ceremonyRounds C circuits settings ceremonies * step :=
          Nat.mul_le_mul_right step h4
      _ ≤ q := by omega
  have hlate := coupleOpen_prEvent_lateHit aes D hn A.net step hround dealer.publicParam
    (coalitionKeys D dealer) ⟨∅, ∅, ∅, [], []⟩ cache
  have hrun : (fun z => coupleOpenLate D dealer.publicParam (coalitionKeys D dealer) z.1) <$>
      (rawCore aes D (liftNet A.net) dealer.publicParam (coalitionKeys D dealer)).run
        ⟨∅, ∅, ∅, [], []⟩ =
      (fun z => coupleOpenLate D dealer.publicParam (coalitionKeys D dealer) z.1) <$>
        (setupPrefix aes D (liftNet A.net) >>=
          coupleOpenRest aes D dealer.publicParam (coalitionKeys D dealer) (liftNet A.net)).run'
            ⟨∅, ∅, ∅, [], []⟩ := by
    rw [coupleOpen_rawCore_eq_rest, StateT.run_map, StateT.run'_eq, Functor.map_map,
      Functor.map_map]
  have hsame : ∀ {γ : Type} (y : SetupM C γ) (f : γ → Bool),
      Pr{let b ← (simulateQ HashSpec.romImpl (f <$> y.run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[
        b = true] =
      Pr{let z ← (simulateQ HashSpec.romImpl (y.run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[f z = true] := by
    intro γ y f
    simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [hrun, hsame]
  calc _ ≤ Pr{let z ← (simulateQ HashSpec.romImpl ((setupPrefix aes D (liftNet A.net) >>=
          coupleOpenRest aes D dealer.publicParam (coalitionKeys D dealer) (liftNet A.net)).run'
            ⟨∅, ∅, ∅, [], []⟩)).run' cache}[CoupleOpenLateHit D z.2.1 z.2.2.1 z.2.2.2 ∨
          (coupleOpenLate D dealer.publicParam (coalitionKeys D dealer) z.1 = true ∧
            ¬ CoupleOpenLateHit D z.2.1 z.2.2.1 z.2.2.2)] :=
        prEvent_mono _ _ _ fun z hz => by
          by_cases hh : CoupleOpenLateHit D z.2.1 z.2.2.1 z.2.2.2
          · exact .inl hh
          · exact .inr ⟨hz, hh⟩
    _ ≤ _ := prEvent_or_le _ _ _
    _ ≤ ENNReal.ofReal (coupleOpenLateHitError D q) + ENNReal.ofReal (coupleOpenEchoError D q) :=
        add_le_add (hlate.trans (coupleOpen_lateHit_le D q step hstep)) hecho
    _ = ENNReal.ofReal (coupleLateError D q) := by
        rw [← ENNReal.ofReal_add (by unfold coupleOpenLateHitError; positivity)
          (by unfold coupleOpenEchoError; positivity), coupleOpenLateHitError_add_echo]

variable [Field E] [Algebra Bit E] in
/-- When operator indices fit in a byte, the echo bound implies `LateOpeningRareRaw`. -/
theorem coupleOpen_lateOpeningRareRaw_of_echo (Th : HashInput → HashOutput) (K : Constants C E) (hn : C.n ≤ 256)
    (h : CoupleOpenEchoRunRare aes circuits settings ceremonies (C := C) (E := E)) :
    LateOpeningRareRaw aes Th K circuits settings ceremonies :=
  coupleOpen_lateOpeningRareRaw_of_run aes Th K circuits settings ceremonies
    (coupleOpenLateRunRare_of_echo aes circuits settings ceremonies hn h)

end Game

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

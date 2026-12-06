module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.SeedHideIdeal

/-!
# The resampling of the seed phase with the guess bound of each kind of hidden cell

The real seed phase and the ideal seed phase differ by at most `hiddenCellsError` and `hitBound`
(`seedPhaseIdeal_abs_le_hitBound`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

private theorem hitBound_toReal_le_seedHitTerm (D : Coalition C) (Q : ℕ) :
    (hitBound D Q).toReal ≤ seedHitTerm C Q := by
  have kc : kindCount D .commit = 2 * D.1.card + 1 := by simp [kindCount, kindWeight]
  have kt : kindCount D .term = termCount C := by simp [kindCount, kindWeight]
  have kp : kindCount D .pair = D.1.card := by simp [kindCount, kindWeight]
  have hd : D.1.card ≤ C.n := by
    have := D.2
    unfold Committee.n
    omega
  have c1 : Q + (C.n - D.1.card) * kindCount D .commit ≤ Q + C.n * (2 * C.n + 1) := by
    rw [kc]
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le _ _) (by omega)) Q
  have c2 : Q + (C.n - D.1.card) * kindCount D .term ≤ Q + C.n * termCount C := by
    rw [kt]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) Q
  have c3 : Q + (C.n - D.1.card) * kindCount D .pair ≤ Q + C.n * C.n := by
    rw [kp]
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le _ _) hd) Q
  have inv_ne : (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
  have r1 : ((Q + (C.n - D.1.card) * kindCount D .commit : ℕ) : ℝ) ≤
      ((Q + C.n * (2 * C.n + 1) : ℕ) : ℝ) := Nat.cast_le.2 c1
  have r2 : ((Q + (C.n - D.1.card) * kindCount D .term : ℕ) : ℝ) ≤
      ((Q + C.n * termCount C : ℕ) : ℝ) := Nat.cast_le.2 c2
  have r3 : ((Q + (C.n - D.1.card) * kindCount D .pair : ℕ) : ℝ) ≤
      ((Q + C.n * C.n : ℕ) : ℝ) := Nat.cast_le.2 c3
  unfold hitBound seedHitTerm
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2
      ⟨by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top, ENNReal.pow_ne_top],
        by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top, ENNReal.pow_ne_top]⟩)
      (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top, ENNReal.pow_ne_top]),
    ENNReal.toReal_add (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top,
      ENNReal.pow_ne_top]) (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top,
      ENNReal.pow_ne_top])]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  gcongr

private theorem seedHitTerm_mono {Q q : ℕ} (h : Q ≤ q) : seedHitTerm C Q ≤ seedHitTerm C q := by
  unfold seedHitTerm
  have r1 : ((Q + C.n * (2 * C.n + 1) : ℕ) : ℝ) ≤ ((q + C.n * (2 * C.n + 1) : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.add_le_add_right h _)
  have r2 : ((Q + C.n * termCount C : ℕ) : ℝ) ≤ ((q + C.n * termCount C : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.add_le_add_right h _)
  have r3 : ((Q + C.n * C.n : ℕ) : ℝ) ≤ ((q + C.n * C.n : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.add_le_add_right h _)
  gcongr

section Route

variable (aes : Aes) (Th : HashInput → HashOutput)

/-- The hidden-cell error and the bound on hits together bound the acceptance gap between the
real and ideal seed phases with the same continuation. -/
private theorem seedPhaseIdeal_abs_le_hitBound (D : Coalition C) (net : NetAdversary HashSpec C E)
    (start step tail : ℕ) (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hrest : ∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail) :
    |streamAccepts (baseCache Th) (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net) >>= rest) -
        streamAccepts (baseCache Th) (seedPhaseIdeal aes D net >>= rest)| ≤
      hiddenCellsError C + (hitBound D (start + (setupRounds + 1) * step + tail)).toReal := by
  rw [streamAccepts_seedPhase_eager (baseCache Th) (hiddenHash (romHash C aes) D) D (liftNet net)
    rest]
  rw [streamAccepts_seedPhase_presampled aes (seedPhaseCachedEq_of_rounds aes
    (seedPhaseCachedRounds aes)) Th D net rest, streamAccepts_seedPhaseIdeal aes Th D net rest]
  have pointwise : ∀ own : C.Party → Parts C, (idealHiddenCells D own).Nodup →
      |(Pr{let b ← presampleCells (idealHiddenCells D own).dedup (baseCache Th) >>= fun s =>
          Prod.fst <$> (simulateQ worldImpl (Prod.fst <$> seedPhaseIdealWith
            (hiddenHash (romHash C aes) D) D (cachedPriv own fun b => (s b).getD 0) (liftNet net)
              own >>= rest)).run (s, ∅)}[b = true]).toReal -
        (Pr{let b ← samplePriv >>= fun priv =>
          Prod.fst <$> idealRun aes Th D net rest priv own}[b = true]).toReal| ≤
        (Pr{let b ← samplePriv >>= fun priv =>
          (fun z => decide (∃ y, y ∈ (idealHiddenCells D own).dedup ∧ z.2.1 y ≠ none)) <$>
            idealRun aes Th D net rest priv own}[b = true]).toReal := fun own hgood => by
    have hp := presample_abs_sub_le_hit (idealHiddenCells D own).dedup (baseCache Th)
      (fun x hx => baseCache_seedGenCell Th
        (seedGenCell_of_mem_idealHiddenCells (List.mem_dedup.1 hx))) ∅
      (fun s => Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D) D
        (cachedPriv own fun b => (s b).getD 0) (liftNet net) own >>= rest)
    have lawA := presampledPrivLaw D own hgood (baseCache Th)
      (fun priv => Prod.fst <$> idealRun aes Th D net rest priv own)
      fun priv priv' h => by rw [idealRun_privAgree aes Th D net rest h]
    have lawB := presampledPrivLaw D own hgood (baseCache Th)
      (fun priv => (fun z => decide (∃ y, y ∈ (idealHiddenCells D own).dedup ∧ z.2.1 y ≠ none)) <$>
        idealRun aes Th D net rest priv own)
      fun priv priv' h => by rw [idealRun_privAgree aes Th D net rest h]
    rw [← lawA.prEvent_eq, ← lawB.prEvent_eq]
    exact hp
  have split := abs_prEvent_bind_sub_le_split allParts _ _ _ _ pointwise
  refine split.trans ?_
  have h1 := idealHiddenCellsDistinct D
  have h2 := ENNReal.toReal_mono (hitBound_ne_top D _)
    (prEvent_idealRun_hidden_le aes Th D net start step tail hstart hstep rest hrest)
  simp only [List.mem_dedup] at h2 ⊢
  linarith

private theorem le_add_of_three' {a b c d e1 e2 e : ℝ} (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2)
    (h3 : |d - c| ≤ e1) (h : 2 * e1 + e2 ≤ e) : a ≤ d + e := by
  rw [abs_le] at h1 h2 h3
  linarith [h1.2, h2.2, h3.1]

/-- Replacing hidden seed values by fresh values decreases acceptance by at most
`seedRouteTightTerm C q` under the query bounds. -/
private theorem streamAccepts_seedPhase_le_resampled_tight (D : Coalition C)
    (net : NetAdversary HashSpec C E) (start step tail q : ℕ)
    (hq : start + (setupRounds + 1) * step + tail ≤ q)
    (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hrest : ∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail) :
    streamAccepts (baseCache Th) (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net) >>= rest) ≤
      streamAccepts (baseCache Th)
        (resampledPhase D (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net)) >>= rest) +
        seedRouteTightTerm C q := by
  have h1 := seedPhaseIdeal_abs_le_hitBound aes Th D net start step tail hstart hstep rest hrest
  have h2 := seedPhaseIdealResamplesCounted aes Th D net start step hstart hstep rest
  have h3 := seedPhaseIdeal_abs_le_hitBound aes Th D net start step tail hstart hstep
    (resampleRest D rest) (resampleRest_bound D rest hrest fun _ => id)
  rw [resampledPhase_bind_eq] at h2
  rw [resampledPhase_bind_eq D (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net)) rest]
  have e1 := (hitBound_toReal_le_seedHitTerm D (start + (setupRounds + 1) * step + tail)).trans
    (seedHitTerm_mono (C := C) hq)
  have e2 := seedPhaseIdealCountedError_le_of_le (C := C)
    (qPhase := start + (setupRounds + 1) * step) (q := q) (by omega)
  unfold seedRouteTightTerm
  exact le_add_of_three' h1 h2 h3 (by linarith)

/-- The route through the ideal seed phase with the bound of each kind gives the resampling with
`seedRouteTightTerm`. -/
private theorem seedPhaseResamplesWith_tight [Field E] [Algebra Bit E] :
    SeedPhaseResamplesWith C E aes Th (seedRouteTightTerm C) :=
  fun _ D net start step tail q hq hstart hstep rest hrest =>
    streamAccepts_seedPhase_le_resampled_tight aes Th D net start step tail q hq hstart hstep rest
      hrest

end Route

section Claim

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes)
  (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)
  (sessions : ℕ)

include sep in
omit [Fintype E] [DecidableEq E] in
/-- **The hiding of the seed phase of the real game**, for a
monitor that calls no cell of the seed generation and has the monitor by name `namedMonitor`. -/
private theorem mpcSeedHides_of
    (monitor : Coalition C → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : Coalition C → (KeyName C → Seed) → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (NamedWorld C (KeyCell C)) Bool)
    (hmonitor : ∀ D (p v : KeyName C → Seed), (∀ n, p n ≠ zeroSeed) → ∀ keys tree outputs,
      simulateQ (namedImpl keyCell v) (namedMonitor D p keys tree outputs) =
        monitor D (fun i => (keys i).map (relabelKeys (placeMap p v Finset.univ))) tree outputs)
    (hcount : ∀ D keys tree outputs, IsQueryBoundP (monitor D keys tree outputs)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0) :
    MpcSeedHides aes Th K F mode sessions monitor namedMonitor := by
  intro hn D X A q budget pl hpl
  refine (mpcGuess_le_of_resamples aes Th K F sep mode sessions _
    (seedPhaseResamplesWith_tight aes Th) monitor namedMonitor hmonitor hcount hn D X A q budget pl
    hpl).trans ?_
  have h1 : 0 ≤ pairPartsTerm C := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have h2 : 0 ≤ termPartsTerm C := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have h3 : 0 ≤ deriveGuessTerm C q := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have h4 : 0 ≤ digestGuessTerm C q := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  unfold seedHideError
  linarith

include sep in
omit [Fintype E] [DecidableEq E] in
/-- **The hiding of the seed phase of the real game with no monitor**. -/
theorem mpcSeedHides_noMonitor :
    MpcSeedHides aes Th K F mode sessions (fun _ => noMonitor)
      fun _ _ => noMonitor :=
  mpcSeedHides_of aes Th K F sep mode sessions _ _
    (fun _ _ _ _ _ _ _ => by simp [noMonitor]) (fun _ _ _ _ => isQueryBoundP_pure _ _ _)

include sep in
omit [Fintype E] [DecidableEq E] in
/-- **The hiding of the seed phase of the game of wrong trees**. -/
theorem mpcSeedHides_wrongOutput :
    MpcSeedHides aes Th K F mode sessions
      (fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D))
      (fun D p => (wrongOutput (namedHash aes D p Finset.univ).toHash D)) :=
  mpcSeedHides_of aes Th K F sep mode sessions _ _
    (fun D p v hp => simulateQ_namedImpl_wrongOutput aes D p v _ (placeMap_of_ne fun n _ => hp n))
    fun _ _ _ _ => isQueryBoundP_bind_zero _ _ (evaluate_seedGenFree aes _ _ _ _) fun _ =>
      isQueryBoundP_pure _ _ _

include sep in
omit [Fintype E] [DecidableEq E] in
/-- **The hiding of the seed phase of the ideal game**. -/
theorem idealSeedHides : IdealSeedHides aes Th K F mode sessions := by
  intro hn D X A q budget pl hpl
  refine (idealGuess_le_of_resamples aes Th K F sep mode sessions _
    (seedPhaseResamplesWith_tight aes Th) hn D X A q budget pl hpl).trans ?_
  have h1 : 0 ≤ pairPartsTerm C := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have h2 : 0 ≤ termPartsTerm C := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have h3 : 0 ≤ deriveGuessTerm C q := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have h4 : 0 ≤ digestGuessTerm C q := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  unfold seedHideError
  linarith

end Claim

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.IdealProcess.DealerComparison

/-!
# Replacing seed generation in the ideal process

The query budget of the continuation bounds the cost of replacing real seed generation by the
ideal phase before the ceremonies.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

section Rest

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (D : Coalition C) (ceremonies : ℕ)

/-- The ideal continuation samples hidden dealer seeds and pair keys and runs the ceremonies
with the dealer's delivered trees. -/
def idealRest {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) : OracleComp (unifSpec + hs) Bool := do
  let (state, keys, ok) := z
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let dealt : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)
  (·.1) <$> (simulateQ (deliveredImpl publicRoles hash circuits settings D ceremonies
    (dealerCeremonyParties hash K circuits settings D
      (gameSeeds D (committed ok dealt)) (gameSeeds D (committed ok keys)) (committed ok keys))
    noBaseMonitor.tree A) A.main).run (ceremonySeedState D state dealt ok X.init)

private theorem idealCeremonyGame_eq_bind {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X) :
    idealCeremonyGame hash K circuits settings D ceremonies A =
      seedPhase hash D A.net >>= idealRest hash K circuits settings D ceremonies A := rfl

end Rest

section Steps

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- **Continuation query budget**. Only the forger queries seed generation cells. Its main
program and the adversary's ceremony rounds contribute their respective budgets. -/
def IdealRestSeedGenCounted : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (step main : ℕ),
    (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step) →
    IsQueryBoundP A.main (IsForgerHash HashSpec C A.net.State) main →
    ∀ z, IsQueryBoundP
      (idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        (A.toCeremony (romHash C aes).toHash D).liftStreams z)
      (WorldCounted (hs := HashSpec) (SeedGenCell C))
      (ceremonies * (baseTreeFuel C circuits settings + 1) * step + main)

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- `seedPhaseIdealError` grows with the count of the calls. -/
private theorem seedPhaseIdealError_mono {qPhase tail qPhase' tail' : ℕ}
    (h : qPhase + tail ≤ qPhase' + tail') :
    seedPhaseIdealError C qPhase tail ≤ seedPhaseIdealError C qPhase' tail' := by
  unfold seedPhaseIdealError
  have hc : (((qPhase + tail) * (C.n * C.n + seedHideCells C) : ℕ) : ℝ) ≤
      (((qPhase' + tail') * (C.n * C.n + seedHideCells C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right _ h)
  generalize hd : (2 : ℝ) ^ 256 = d
  generalize (2 : ℝ) ^ 257 = d'
  have hd0 : 0 ≤ d := by rw [← hd]; positivity
  have := div_le_div_of_nonneg_right hc hd0
  linarith

omit [Fintype E] [DecidableEq E] in
/-- The ideal process with the hidden streams is at most the ideal process on the ideal seed
phase, up to `seedPhaseIdealError` at the hash budget `q`. -/
private theorem idealHidden_le_seedPhaseIdeal (counted : IdealRestSeedGenCounted aes K circuits settings ceremonies)
    (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ)
    (hq : DkgForgerHashBounded circuits settings ceremonies A q) :
    streamAccepts (baseCache Th)
        (idealCeremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
          (A.toCeremony (romHash C aes).toHash D).liftStreams) ≤
      streamAccepts (baseCache Th)
          (seedPhaseIdeal aes D A.net >>=
            idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
              (A.toCeremony (romHash C aes).toHash D).liftStreams) +
        seedPhaseIdealError C q 0 := by
  obtain ⟨start, step, main, hsum, hstart, hstep, hmain⟩ := hq
  unfold IdealRestSeedGenCounted at counted
  have hc := counted D A step main hstep hmain
  set tail := ceremonies * (baseTreeFuel C circuits settings + 1) * step + main
  set rest := idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
    (A.toCeremony (romHash C aes).toHash D).liftStreams
  have h := seedPhaseIdealRest aes Th D A.net start step tail hstart hstep rest hc
  have hle : seedPhaseIdealError C (start + (setupRounds + 1) * step) tail ≤
      seedPhaseIdealError C q 0 := by
    refine seedPhaseIdealError_mono ?_
    have hsplit : (setupRounds + 1 + ceremonies * (baseTreeFuel C circuits settings + 1)) * step =
        (setupRounds + 1) * step + ceremonies * (baseTreeFuel C circuits settings + 1) * step := by
      ring
    unfold ceremonyRounds at hsum
    rw [hsplit] at hsum
    omega
  rw [idealCeremonyGame_eq_bind]
  change streamAccepts (baseCache Th)
      (seedPhase (hiddenHash (romHash C aes) D) D (Mpc.liftNet A.net) >>= rest) ≤ _
  have h₁ := le_abs_self (streamAccepts (baseCache Th)
      (seedPhase (hiddenHash (romHash C aes) D) D (Mpc.liftNet A.net) >>= rest) -
    streamAccepts (baseCache Th) (seedPhaseIdeal aes D A.net >>= rest))
  linarith

/-- **Forgery error after ideal seed generation**. The bound counts opening, programming and
echo failures in seed generation and failed searches when signing bottom roots. -/
def seedFreeForgeryError (C : Committee) (q : ℕ) : ℝ :=
  ((q ^ 2 + 2 * (q + C.n ^ 2) * (1 + termCount C + 2 * C.n ^ 2) + seedGenSecrets C ^ 2 : ℕ) : ℝ) /
      2 ^ 257 +
    2 ^ LAYER_HEIGHT * searchFailure

/-- **Forgery bound after ideal seed generation**. The ideal process accepts at most as often
as the top-session forgery game at `dkgReductionTop` plus `seedFreeForgeryError` at the
forger's hash budget. -/
def IdealSeedFreeForgeryIsTop : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      streamAccepts (baseCache Th)
          (seedPhaseIdeal aes D A.net >>=
            idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
              (A.toCeremony (romHash C aes).toHash D).liftStreams) ≤
        accepts (baseCache Th) (topForgeryGame (Tsig.romHash C) D
            (dkgReductionTop D K circuits settings ceremonies aes A)) +
          seedFreeForgeryError C q

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- The swap of the seed phase and the step from the ideal seed phase together cost at most
`idealSeedError`. -/
private theorem seedPhaseIdealError_add_seedFreeForgeryError_le (q : ℕ) :
    seedPhaseIdealError C q 0 + seedFreeForgeryError C q ≤ idealSeedError C q := by
  have hchoose : C.n.choose 2 ≤ C.n ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hX : C.n * C.n + seedHideCells C ≤ 1 + termCount C + 2 * C.n ^ 2 := by
    unfold seedHideCells
    rw [← sq]
    omega
  have hXS : C.n * C.n + seedHideCells C ≤ seedGenSecrets C := by
    unfold seedHideCells seedGenSecrets
    rw [← sq]
    omega
  have hN : 2 * ((q + 0) * (C.n * C.n + seedHideCells C)) + (C.n * C.n + seedHideCells C) ^ 2 +
      (q ^ 2 + 2 * (q + C.n ^ 2) * (1 + termCount C + 2 * C.n ^ 2) + seedGenSecrets C ^ 2) ≤
      q ^ 2 + 4 * (q + C.n ^ 2) * (1 + termCount C + 2 * C.n ^ 2) + 2 * seedGenSecrets C ^ 2 := by
    have h1 : (q + 0) * (C.n * C.n + seedHideCells C) ≤
        (q + C.n ^ 2) * (1 + termCount C + 2 * C.n ^ 2) :=
      Nat.mul_le_mul (by omega) hX
    have h2 : (C.n * C.n + seedHideCells C) ^ 2 ≤ seedGenSecrets C ^ 2 := Nat.pow_le_pow_left hXS 2
    nlinarith
  unfold seedPhaseIdealError seedFreeForgeryError idealSeedError
  generalize (q + 0) * (C.n * C.n + seedHideCells C) = a at hN ⊢
  generalize (C.n * C.n + seedHideCells C) ^ 2 = b at hN ⊢
  generalize q ^ 2 + 2 * (q + C.n ^ 2) * (1 + termCount C + 2 * C.n ^ 2) + seedGenSecrets C ^ 2 = c
    at hN ⊢
  generalize q ^ 2 + 4 * (q + C.n ^ 2) * (1 + termCount C + 2 * C.n ^ 2) +
    2 * seedGenSecrets C ^ 2 = e at hN ⊢
  generalize 2 ^ LAYER_HEIGHT * searchFailure = f
  rw [show (2 : ℝ) ^ 257 = 2 * 2 ^ 256 from pow_succ' 2 256]
  generalize hD : (2 : ℝ) ^ 256 = d
  have hd : 0 < d := by rw [← hD]; positivity
  have hR : (2 * (a : ℝ) + b + c) ≤ e := by exact_mod_cast hN
  have key : (a : ℝ) / d + b / (2 * d) + c / (2 * d) = (2 * a + b + c) / (2 * d) := by
    field_simp
  have hle := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ 2 * d)
  linarith

omit [Fintype E] [DecidableEq E] in
/-- The query budget for the ideal continuation and the comparison after ideal seed generation
together bound forgery in the hidden-stream ideal process. -/
private theorem idealHiddenForgeryIsTop_of_seedFree
    (counted : IdealRestSeedGenCounted aes K circuits settings ceremonies)
    (seedFree : IdealSeedFreeForgeryIsTop aes Th K circuits settings ceremonies) :
    IdealHiddenForgeryIsTop aes Th K circuits settings ceremonies := by
  intro D A q hq
  have h₁ := idealHidden_le_seedPhaseIdeal aes Th K circuits settings ceremonies counted D A q hq
  have h₂ := seedFree D A q hq
  have h₃ := seedPhaseIdealError_add_seedFreeForgeryError_le (C := C) q
  linarith

/-- The seed query bound, ideal-phase comparison, top-session emulation and hash bound for the
reduction imply security preservation. -/
theorem dkgSecurityPreservation_of_seedFree [SampleableType E]
    (counted : IdealRestSeedGenCounted aes K circuits settings ceremonies)
    (seedFree : IdealSeedFreeForgeryIsTop aes Th K circuits settings ceremonies)
    (top : C.n ≤ 32 → topSessionEmulation (C := C) Th)
    (hash : DkgReductionTopHash aes K circuits settings ceremonies) :
    DkgSecurityPreservation aes Th K circuits settings ceremonies :=
  dkgSecurityPreservation_of_hiddenSteps aes Th K circuits settings ceremonies
    (idealHiddenForgeryIsTop_of_seedFree aes Th K circuits settings ceremonies counted seedFree) top
    hash

end Steps

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

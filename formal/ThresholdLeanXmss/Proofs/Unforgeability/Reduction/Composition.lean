module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ShadowGame
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerComplete

/-!
# The composition

The named statements of `Statements.lean` give `ReductionContractRom C (simulator C)` and then
`ReductionContract C (simulator C)`. `OpenStatements C` collects the hypotheses of the
composition theorem, and `openStatements C` in `Proof.lean` supplies their proofs.
`ShadowIsGame C` is proved in `ShadowGame.lean`. With the simulation claim and the staged target
at 127 bits, it gives the end claim at 127 bits.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal PFunctor.FreeM
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec keccakImpl blockCost)
open EthLib.Cryptography.SufCma (randomOracleModel randomPermutationModel runIn hashCharge)
open EthLib.Cryptography.Hash.Keccak (State)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA maxRequestsA TargetJoint
  slackTarget)
open ThresholdLeanXmss.Tprf
open Tsig (OperatorSpec)

variable {C : Committee}

/-! ## Step 2: the simulation claim at `D A` -/

/-- In step 2, the simulation claim for `simulator C` and the budget of step 1 give
`RealLeIdeal C`. -/
theorem realLeIdeal (hB : SimulationPremise C (simulator C)) (hbudget : DistinguisherBudget C) : RealLeIdeal C :=
  fun hn q A hq => hB hn q (D A) (hbudget q A hq)

/-! ## Step 5: the staged win from the joint law and the invariants -/

/-- On a reachable run, an alternative opening or a result `true` of the shadow check is a win of
the staged game. -/
theorem shadowWins (hexposure : ExposureInvariant C) (hlogged : SignLogged C) (hleaf : SignLeaf C)
    (hcanonical : CanonicalInvariant C) (hadmissible : AdmissibleInvariant C) (halternative : AlternativeWins C)
    (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C) (hreach : Reachable A trace)
    (h : trace.state.alternative.isSome = true ∨ trace.shadow = true) : trace.win = true := by
  have hrule := hadmissible A trace hreach
  by_cases halt : trace.state.alternative.isSome = true
  · obtain ⟨hverified, hreturned⟩ := halternative A trace hreach halt
    simp [StagedTrace.win, hrule, hreturned, hverified]
  · have hshadow : trace.shadow = true := h.resolve_left halt
    have hnone : trace.state.alternative = none := by simpa using halt
    have hout : trace.output = ⟨trace.forgery.message, .signature trace.forgery.signature⟩ := by
      simp [StagedTrace.output, outputR, hnone]
    simp only [StagedTrace.shadow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hshadow
    obtain ⟨hverified, hfresh⟩ := hshadow
    have hreturned : ¬SufCma.Returned schemeA trace.stagedLog trace.output := by
      rintro ⟨entry, hmem, hmessage, hanswer⟩
      rw [hout] at hmessage hanswer
      obtain ⟨message, hrequest⟩ := hleaf A trace hreach entry hmem _ hanswer
      have hm : message = trace.forgery.message := by
        rw [hrequest] at hmessage
        exact hmessage
      subst hm
      obtain ⟨hbound, hsigns⟩ := hlogged A trace hreach entry hmem _ _ hrequest
      rw [hanswer] at hsigns
      obtain ⟨message', hbound', hcard⟩ := hexposure A trace hreach _ (by rw [hsigns]; rfl)
      rw [hbound] at hbound'
      cases hbound'
      rcases hfresh with hlt | hne
      · exact absurd hcard (not_le.2 hlt)
      · exact hne (hcanonical A trace hreach _ hbound hsigns)
    simp [StagedTrace.win, hrule, hreturned, hverified]

/-- In step 5, the joint law of step 3 and the invariants give the staged win inequality. -/
theorem stagedWin (hlaw : IdealLeShadow C) (hgame : ShadowIsGame C) (hexposure : ExposureInvariant C)
    (hlogged : SignLogged C) (hleaf : SignLeaf C) (hcanonical : CanonicalInvariant C)
    (hadmissible : AdmissibleInvariant C) (halternative : AlternativeWins C) : StagedWin C := by
  intro A
  rw [D_eq_DWith, ← hgame A]
  refine (hlaw A _).trans (prEvent_mono_of_support _ _ _ fun trace htrace h => ?_)
  exact shadowWins hexposure hlogged hleaf hcanonical hadmissible halternative A trace htrace h

/-! ## Step 7: the arithmetic -/

/-- At most `2^33` hidden keys for at most 32 operators. -/
theorem hiddenKeys_le (hn : C.n ≤ 32) : hiddenKeys C ≤ 2 ^ 33 := by
  have hchoose : C.n.choose (C.t - 1) ≤ 2 ^ 32 :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hn)
  have hsquare : C.n ^ 2 ≤ 32 ^ 2 := Nat.pow_le_pow_left hn 2
  unfold hiddenKeys
  omega

/-- The error of the simulation claim in units of `2^-127`, for at most `2^127` tagged hash
calls. -/
theorem simulationError_le (hn : C.n ≤ 32) {q : ℕ} (hq : q ≤ 2 ^ 127) :
    simulationError C q ≤ (((hiddenKeys C + 3) / 4 + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 127 := by
  have hN := hiddenKeys_le hn
  unfold simulationError
  generalize hiddenKeys C = N at hN ⊢
  have hnat : N * q + N ^ 2 ≤ ((N + 3) / 4 + 1) * 2 ^ 129 := by
    have h1 : N * q ≤ N * 2 ^ 127 := Nat.mul_le_mul_left N hq
    have h2 : N ^ 2 ≤ (2 ^ 33) ^ 2 := Nat.pow_le_pow_left hN 2
    have h3 : N * 2 ^ 127 ≤ ((N + 3) / 4) * 2 ^ 129 := by
      have : N ≤ (N + 3) / 4 * 4 := by omega
      calc N * 2 ^ 127 ≤ (N + 3) / 4 * 4 * 2 ^ 127 := Nat.mul_le_mul_right _ this
        _ = (N + 3) / 4 * 2 ^ 129 := by ring
    have h4 : (2 ^ 33) ^ 2 ≤ 2 ^ 129 := by norm_num
    calc N * q + N ^ 2 ≤ (N + 3) / 4 * 2 ^ 129 + 2 ^ 129 := by omega
      _ = ((N + 3) / 4 + 1) * 2 ^ 129 := by ring
  rw [SufCma.mul_inv_two_pow]
  have hpow : (2 : ℝ≥0∞) ^ 256 = ((2 ^ 127 : ℕ) : ℝ≥0∞) * ((2 ^ 129 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  calc ((N * q + N ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256
      ≤ ((((N + 3) / 4 + 1) * 2 ^ 129 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by gcongr
    _ = (((N + 3) / 4 + 1 : ℕ) : ℝ≥0∞) / ((2 ^ 127 : ℕ) : ℝ≥0∞) := by
        rw [hpow, Nat.cast_mul]
        exact ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)

/-- The slack of the random-oracle claim has three parts. They are the slack of the unforgeability
theorem of the staged signer, one unit for each query, and the units of the simulation claim. -/
theorem securitySlack_sub_one (r : ℕ) :
    securitySlack C r - 1 = slackTarget + r + ((hiddenKeys C + 3) / 4 + 1) := by
  unfold securitySlack slackTarget
  omega

/-- A chance is at most `(q + slack) * 2^-127` for more than `2^127` hash calls. -/
theorem one_le_bound {q : ℕ} (hq : 2 ^ 127 < q) (slack : ℕ) :
    (1 : ℝ≥0∞) ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ 127 := by
  have h2 : ((2 ^ 127 : ℕ) : ℝ≥0∞) ≤ q := by exact_mod_cast hq.le
  calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 127 * (2 : ℝ≥0∞)⁻¹ ^ 127 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    _ ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 127 := by
        gcongr
        exact_mod_cast h2
    _ ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ 127 := by
        gcongr
        exact le_self_add

/-- In step 7 in the random-oracle model, the statements of steps 1, 5 and 6 give
`ReductionContractRom`. -/
theorem reductionContractRom (hreal : RealIdentity C) (hbudget : DistinguisherBudget C) (hwin : StagedWin C)
    (hhash : ReductionHashBudget C) (hrequests : ReductionRequestBudget C) : ReductionContractRom C (simulator C) := by
  intro hA hB hn r _ q A hq hr
  rcases le_or_gt q (2 ^ 127) with hsmall | hlarge
  · have hstaged := hA (q + r) (R A) (hhash q r A hq hr) (hrequests A)
    calc Tsig.advantage (schemeRom C) (randomOracleModel HashSpec) A
        = realProb (D A) := hreal A
      _ ≤ idealProb (D A) + simulationError C q := realLeIdeal hB hbudget hn q A hq
      _ ≤ (((q + r : ℕ) : ℝ≥0∞) + slackTarget) * (2 : ℝ≥0∞)⁻¹ ^ 127 +
            (((hiddenKeys C + 3) / 4 + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 127 :=
          add_le_add ((hwin A).trans hstaged) (simulationError_le hn hsmall)
      _ = ((q : ℝ≥0∞) + (securitySlack C r - 1 : ℕ)) * (2 : ℝ≥0∞)⁻¹ ^ 127 := by
          rw [securitySlack_sub_one]
          push_cast
          ring
  · exact (prEvent_le_one _).trans (one_le_bound hlarge _)

/-- At most `2^32` terms for at most 32 operators. -/
theorem termCount_le (hn : C.n ≤ 32) : termCount C ≤ 2 ^ 32 :=
  (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hn)

/-- The blocks of the dealer, of `2^64` answers and of the check are at most `2^128`. -/
theorem transferCost_le (hn : C.n ≤ 32) {r : ℕ} (hr : r ≤ 2 ^ 64) :
    dealerBlocks C + r * replyBlocks C + replyBlocks C ≤ 2 ^ 128 := by
  have hM := termCount_le hn
  have hK : dealerBlocks C ≤ 2 ^ 55 := by
    unfold dealerBlocks
    simp only [LAYER_HEIGHT]
    omega
  have hU : replyBlocks C ≤ 2 ^ 57 := by
    unfold replyBlocks
    simp only [LAYER_HEIGHT]
    omega
  have hrU : r * replyBlocks C ≤ 2 ^ 64 * 2 ^ 57 := Nat.mul_le_mul hr hU
  have : (2 : ℕ) ^ 64 * 2 ^ 57 = 2 ^ 121 := by norm_num
  omega

/-- In step 7 in the random-permutation model, `ReductionContractRom` and the transfer statements
give `ReductionContract`. -/
theorem reductionContract (hrom : ReductionContractRom C (simulator C)) (hmapped : SchemeIsMapped C) (htransfer : GameTransfer)
    (hdealer : DealerCost C) (hreply : ReplyCost C) (hcheck : CheckCost C) : ReductionContract C (simulator C) := by
  intro hA hB hn r hr
  have h := htransfer C _ (schemeRom C) r (securitySlack C r - 1) 127 _ _ _ (by norm_num)
    (hrom hA hB hn r hr) (hdealer hn) (hreply hn) (hcheck hn) (transferCost_le hn hr)
  have hslack : securitySlack C r - 1 + 1 = securitySlack C r := by
    unfold securitySlack
    omega
  rw [hslack] at h
  show Tsig.StronglyUnforgeable (Tsig.schemeRpm C) (randomPermutationModel State) r
    (securitySlack C r) 127
  rw [hmapped]
  exact h

/-! ## The open statements -/

/-- The open statements of the reduction contract. Each field is a named statement of
`Statements.lean` for the fixed programs `D` and `R`. -/
structure OpenStatements (C : Committee) : Prop where
  realIdentity : RealIdentity C
  distinguisherBudget : DistinguisherBudget C
  idealLeShadow : IdealLeShadow C
  exposureInvariant : ExposureInvariant C
  signLogged : SignLogged C
  signLeaf : SignLeaf C
  canonicalInvariant : CanonicalInvariant C
  admissibleInvariant : AdmissibleInvariant C
  alternativeWins : AlternativeWins C
  reductionHashBudget : ReductionHashBudget C
  reductionRequestBudget : ReductionRequestBudget C
  schemeIsMapped : SchemeIsMapped C
  gameTransfer : GameTransfer
  dealerCost : DealerCost C
  replyCost : ReplyCost C
  checkCost : CheckCost C

/-- The open statements give `ReductionContractRom C (simulator C)`. -/
theorem OpenStatements.reductionContractRom (h : OpenStatements C) : ReductionContractRom C (simulator C) :=
  Reduction.reductionContractRom h.realIdentity h.distinguisherBudget
    (stagedWin h.idealLeShadow shadowIsGame h.exposureInvariant h.signLogged h.signLeaf h.canonicalInvariant
      h.admissibleInvariant h.alternativeWins)
    h.reductionHashBudget h.reductionRequestBudget

/-- The open statements give `ReductionContract C (simulator C)`. -/
theorem OpenStatements.reductionContract (h : OpenStatements C) : ReductionContract C (simulator C) :=
  Reduction.reductionContract h.reductionContractRom h.schemeIsMapped h.gameTransfer h.dealerCost h.replyCost h.checkCost

/-- The open statements of the reduction contract, the simulation claim and the staged target at
127 bits give the end claim. -/
theorem OpenStatements.stronglyUnforgeable (h : OpenStatements C) (hB : SimulationClaim C)
    (hA : TargetJoint) : ThresholdLeanXmssStronglyUnforgeable C 127 :=
  h.reductionContract hA hB.forSigning

end ThresholdLeanXmss.Reduction

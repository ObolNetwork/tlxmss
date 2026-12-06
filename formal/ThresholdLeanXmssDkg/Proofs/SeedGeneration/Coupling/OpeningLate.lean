module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RealMove
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RareSetup

/-!
# Pre-vote discrepancies in emulated seed generation

The forgery game and the setup experiment give the same probability for a discrepancy after
excluding the other flagged failures.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- **Pre-vote discrepancy**. The keys differ from the dealer's values despite unique openings,
empty target cells before programming and consistent writes. -/
def coupleOpenLate (D : Coalition C) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) {σ : Type}
    (z : σ × (C.Party → Option (Tsig.Keys C)) × Bool × Bool × Bool × Bool) : Bool :=
  decide (SetupMissesOf D param coalition z.2.1) && !z.2.2.2.1 && !z.2.2.2.2.1 && !z.2.2.2.2.2

section Game

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The emulated setup determines the pre-vote discrepancy in `dkgReductionTopRawMain`. -/
private theorem coupleOpen_rawMain_late (D : Coalition C) (A : DkgForger HashSpec C E)
    (pub : TopPublic C) :
    (fun r => r.2.2 && !r.2.1.twoOpenings && !r.2.1.early && !r.2.1.collide) <$>
        dkgReductionTopRawMain aes K circuits settings ceremonies D A pub =
      treeQuery >>= fun bottom =>
        simulateQ (setupLeft (X := Tsig.OperatorSpec C + TopSessionSpec C))
          ((rawCore aes D (liftNet A.net) pub.publicKey.publicParam pub.coalition).run
            ⟨∅, ∅, ∅, [], []⟩) >>= fun z =>
        (fun _ => coupleOpenLate D pub.publicKey.publicParam pub.coalition z.1) <$>
          ((simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies
            ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed z.1.2.2.1 z.1.2.1))
            (committed z.1.2.2.1 z.1.2.1) A) A.main).run'
              (ceremonySeedState D z.1.1 z.1.2.1 z.1.2.2.1 ())).run' z.2 := by
  unfold dkgReductionTopRawMain
  simp only [StateT.run'_eq, StateT.run_bind, run_liftTable_treePhase_query, bind_map_left,
    run_liftTable_liftSetup, forgerSetupTopRaw_eq, StateT.run_map, simulateQ_map, map_bind]
  refine bind_congr fun bottom => bind_congr fun z => ?_
  simp only [StateT.run_pure, map_pure, Functor.map_map, bind_pure_comp]
  erw [StateT.run'_eq, StateT.run_map]
  simp only [Functor.map_map]
  rfl

/-- The pre-vote discrepancy game with the dealer's coalition keys as the corruption output. -/
private def coupleOpenLateTop (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let (out, st) ← (Tsig.scheme C (Tsig.romHash C)).keyGen
  let top ← dealerTree (Tsig.romHash C) st.dealer.publicParam st.dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C Bool := do
    let _ ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators))
      ((fun r => r.2.2 && !r.2.1.twoOpenings && !r.2.1.early && !r.2.1.collide) <$>
        dkgReductionTopRawMain aes K circuits settings ceremonies D A
          ⟨out.publicKey, top, coalitionKeys D st.dealer⟩)
  let ((late, _), _) ← (run.run st).run
  pure late

/-- **Pre-vote discrepancy game**. Draw a uniform dealer and test its parameter and coalition
keys against the result of emulated seed generation. -/
private def coupleOpenLateGame (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let publicParam ← (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let seeds ← (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let pairKeys ← (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let dealer : Tsig.Dealer C := ⟨Tsig.lanes2 publicParam, fun T => Tsig.lanes4 (seeds T),
    fun p => Tsig.lanes4 (pairKeys p), zeroTop⟩
  let z ← (rawCore aes D (liftNet A.net) dealer.publicParam
    (coalitionKeys D dealer)).run ⟨∅, ∅, ∅, [], []⟩
  pure (coupleOpenLate D dealer.publicParam (coalitionKeys D dealer) z.1)

/-- The raw forgery game and `coupleOpenLateTop` give the same pre-vote discrepancy
probability. -/
private theorem coupleOpen_accepts_lateTop_eq (cache : HashSpec.QueryCache) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    accepts cache ((fun z => z.2.2 && !z.2.1.twoOpenings && !z.2.1.early && !z.2.1.collide) <$>
        topForgeryGameRaw aes K circuits settings ceremonies D A) =
      accepts cache (coupleOpenLateTop aes K circuits settings ceremonies D A) := by
  unfold topForgeryGameRaw coupleOpenLateTop
  simp only [Tsig.scheme, bind_assoc, pure_bind, map_bind, map_pure]
  refine accepts_bind_eq_of_eq _ _ _ _ fun dealer cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun top cache => ?_
  rw [accepts_run_corruptCoalition_bind cache _ D _ rfl]
  simp only [simulateQ_map]
  rw [run_bind_map_gameM, bind_map_left]
  refine accepts_bind_eq_of_eq _ _ _ _ fun r cache => ?_
  exact accepts_bind_pure_eq cache _ _ _ fun _ _ => rfl

/-- Running emulated setup first preserves the probability of the discrepancy. -/
private theorem coupleOpen_accepts_lateTop_eq_game (cache : HashSpec.QueryCache) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    accepts cache (coupleOpenLateTop aes K circuits settings ceremonies D A) =
      accepts cache (coupleOpenLateGame aes D A) := by
  unfold coupleOpenLateTop coupleOpenLateGame
  simp only [Tsig.scheme, Tsig.dealerKeyGen, bind_assoc, pure_bind, coupleOpen_rawMain_late,
    simulateQ_bind, simulateQ_map, coalitionKeys_eq_of]
  refine accepts_bind_eq_of_eq _ _ _ _ fun publicParam cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun seeds cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun pairKeys cache => ?_
  refine accepts_moveOut_const cache _ _
    ((rawCore aes D (liftNet A.net) (Tsig.lanes2 publicParam)
      (coalitionKeysOf D (Tsig.lanes2 publicParam) (fun T => Tsig.lanes4 (seeds T))
        fun p => Tsig.lanes4 (pairKeys p))).run ⟨∅, ∅, ∅, [], []⟩) _ _ _ ?_ _
    (fun z => coupleOpenLate D (Tsig.lanes2 publicParam)
      (coalitionKeysOf D (Tsig.lanes2 publicParam) (fun T => Tsig.lanes4 (seeds T))
        fun p => Tsig.lanes4 (pairKeys p)) z.1) _
  intro a b st
  exact run_simulateQ_game_setupLeft _ _ st

/-- Testing the emulated setup gives the same discrepancy probability as the raw forgery game. -/
private theorem coupleOpen_accepts_late_eq (cache : HashSpec.QueryCache) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    accepts cache ((fun z => z.2.2 && !z.2.1.twoOpenings && !z.2.1.early && !z.2.1.collide) <$>
        topForgeryGameRaw aes K circuits settings ceremonies D A) =
      accepts cache (coupleOpenLateGame aes D A) := by
  rw [coupleOpen_accepts_lateTop_eq, coupleOpen_accepts_lateTop_eq_game]

/-- **Pre-vote discrepancy bound**. For each dealer and initial byte cache, `coupleLateError`
bounds the probability of `coupleOpenLate` in emulated seed generation. -/
def CoupleOpenLateRunRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ (dealer : Tsig.Dealer C)
      (cache : HashSpec.QueryCache),
      Pr{let b ← (simulateQ HashSpec.romImpl
        ((fun z => coupleOpenLate D dealer.publicParam (coalitionKeys D dealer) z.1) <$>
          (rawCore aes D (liftNet A.net) dealer.publicParam (coalitionKeys D dealer)).run
            ⟨∅, ∅, ∅, [], []⟩)).run' cache}[b = true] ≤
        ENNReal.ofReal (coupleLateError D q)

/-- `LateOpeningRareRaw` follows from its bound on the run of the emulated setup. -/
theorem coupleOpen_lateOpeningRareRaw_of_run
    (h : CoupleOpenLateRunRare aes circuits settings ceremonies (C := C) (E := E)) :
    LateOpeningRareRaw aes Th K circuits settings ceremonies := fun D A q hq => by
  rw [coupleOpen_accepts_late_eq, accepts_eq_prEvent]
  have hle : Pr{let b ← (simulateQ HashSpec.romImpl
      (coupleOpenLateGame aes D A)).run' (baseCache Th)}[b = true] ≤
        ENNReal.ofReal (coupleLateError D q) := by
    unfold coupleOpenLateGame
    refine prEvent_run'_bind_le _ _ _ _ _ _ fun publicParam s₁ => ?_
    refine prEvent_run'_bind_le _ _ _ _ _ _ fun seeds s₂ => ?_
    refine prEvent_run'_bind_le _ _ _ _ _ _ fun pairKeys s₃ => ?_
    have hb := h D A q hq ⟨Tsig.lanes2 publicParam, fun T => Tsig.lanes4 (seeds T),
      fun p => Tsig.lanes4 (pairKeys p), zeroTop⟩ s₃
    simp only [bind_pure_comp]
    exact hb
  calc _ ≤ (ENNReal.ofReal (coupleLateError D q)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = coupleLateError D q := ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (by positivity))

end Game

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HonestCallsIdeal

/-!
# Ceremony hit bounds from seed hiding

For a family whose clear inputs avoid keyed cells, the honest query bounds and seed hiding give
the hit bounds used for correctness and security.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (aes : Aes) (K : Constants C E) (F : MpcFamily C) (unkeyed : F.KeyedCellsFree) (mode : ReshareMode) (sessions : ℕ)
  (Th : HashInput → HashOutput)

include unkeyed in
omit [DecidableEq E] in
/-- **The hit bound of the ceremony game** from the hiding of its seed phase. -/
theorem mpcHitBounded_noMonitor_of_mpcSeedHides
    (seed : MpcSeedHides aes Th K F mode sessions (fun _ => noMonitor)
      fun _ _ => noMonitor) :
    MpcHitBounded aes Th K F mode sessions fun _ => noMonitor :=
  mpcHitBounded_noMonitor_of_seedHides_honest aes K F unkeyed mode sessions Th seed
    fun D X _ answer hanswer x p hp =>
      ⟨heldKeySet x.2.1, card_heldKeySet_le_heldKeyCount _,
        sessionHonestCalls aes D K F unkeyed mode x p hp,
        fun held state z _ => auxHonestCalls aes D p X answer hanswer _ held state z⟩

include unkeyed in
omit [DecidableEq E] in
/-- **The hit bound of the game of wrong trees** from the hiding of its seed phase. -/
private theorem mpcHitBounded_wrongOutput_of_mpcSeedHides
    (seed : MpcSeedHides aes Th K F mode sessions
      (fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D))
      fun D p => (wrongOutput (namedHash aes D p Finset.univ).toHash D)) :
    MpcHitBounded aes Th K F mode sessions
      fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D) :=
  mpcHitBounded_wrongOutput_of_seedHides_honest aes K F unkeyed mode sessions Th seed
    fun D X _ answer hanswer x p hp =>
      ⟨heldKeySet x.2.1, card_heldKeySet_le_heldKeyCount _,
        sessionHonestCalls aes D K F unkeyed mode x p hp, wrongOutputHonestCalls aes D p unkeyed x,
        fun held state z _ => auxHonestCalls aes D p X answer hanswer _ held state z⟩

include unkeyed in
omit [DecidableEq E] in
/-- **The hit bound of the ideal game** from the hiding of its seed phase. -/
private theorem idealHitBounded_of_idealSeedHides (seed : IdealSeedHides aes Th K F mode sessions) :
    IdealHitBounded aes Th K F mode sessions :=
  idealHitBounded_of_seedHides_honest aes K F unkeyed mode sessions Th seed
    fun D X _ answer hanswer y p hp _ => by
      obtain ⟨hprograms, hparties, hdealer⟩ := dealerHonestCalls aes D p K F unkeyed mode y hp
      exact ⟨dealerKeySet y.1.2.1 y.2.1 y.2.2, card_dealerKeySet_le _ _ _, hprograms, hparties,
        hdealer, fun held state z _ => auxHonestCalls aes D p X answer hanswer _ held state z⟩

include unkeyed in
/-- `mpcCorrectness_keyedHit` with the hiding of the seed phase of the game of wrong trees as its
premise of the hash term. -/
theorem mpcCorrectness_keyedHit_of_seedHides [SampleableType E]
    (seed : MpcSeedHides aes Th K F mode sessions
      (fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D))
      fun D p => (wrongOutput (namedHash aes D p Finset.univ).toHash D))
    (sep : F.Separated) (operators : C.n ≤ 32) (D : Coalition C)
    (X : KeyedAux HashSpec F)
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q) :
    accepts (baseCache Th) (mpcFaultGame F (romHash C aes) K mode D sessions A) ≤
      mpcCorrectnessError F E sessions q + keyHitError C q +
        streamAdvantage aes (romHash C aes) (baseCache Th) D
          (fun h => mpcFaultGame F h K mode D sessions A.liftStreams) :=
  mpcCorrectness_keyedHit aes Th K F unkeyed.keyCellsFree mode sessions
    (mpcHitBounded_wrongOutput_of_mpcSeedHides aes K F unkeyed mode sessions Th seed)
      sep operators D X A q budget

include unkeyed in
/-- `mpcSecurity_keyedHit` with the hiding of the seed phase of the real game and of the ideal
game as its premises of the hash terms. -/
theorem mpcSecurity_keyedHit_of_seedHides [SampleableType E]
    (realSeed : MpcSeedHides aes Th K F mode sessions
      (fun _ => noMonitor) fun _ _ => noMonitor)
    (idealSeed : IdealSeedHides aes Th K F mode sessions)
    (sep : F.Separated) (opens : F.OpensOutput Th) (operators : C.n ≤ 32) (D : Coalition C)
    (X : KeyedAux HashSpec F)
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q) :
    |accepts (baseCache Th) (mpcGame F (romHash C aes) K mode D sessions A) -
        accepts (baseCache Th)
          (mpcIdealGame F (romHash C aes) K mode D sessions A)| ≤
      mpcSecurityError F E sessions q + keyHitError C q +
        idealKeyHitError C q +
        streamAdvantage aes (romHash C aes) (baseCache Th) D
          (fun h => mpcGame F h K mode D sessions A.liftStreams) +
        streamAdvantage aes (romHash C aes) (baseCache Th) D
          (fun h => mpcIdealGame F h K mode D sessions A.liftStreams) :=
  mpcSecurity_keyedHit aes Th K F unkeyed.keyCellsFree mode sessions
    (mpcHitBounded_noMonitor_of_mpcSeedHides aes K F unkeyed mode sessions Th realSeed)
    (idealHitBounded_of_idealSeedHides aes K F unkeyed mode sessions Th idealSeed)
      sep opens operators D X A q budget

end ThresholdLeanXmss.Mpc

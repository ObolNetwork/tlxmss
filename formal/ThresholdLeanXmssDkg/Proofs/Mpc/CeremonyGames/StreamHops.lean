module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Stream
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CompleteKeys

/-!
# The hops of the streams for the session games and for the honest run

`KeyedStreamHop` and `KeyedStreamHopIdeal` from a bound on the key gap of each game, and the stream
gap of each test of the outputs of the honest run.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-! ## The ceremony games -/

/-- A game of the sessions in each world of hash oracles, with its hash calls, its coalition and
its adversary. -/
abbrev MpcGameFamily (F : MpcFamily C) (E : Type) :=
  ∀ {ι : Type} {hs : OracleSpec ι}, Hash C (OracleComp (unifSpec + hs)) → Coalition C →
    ∀ {X : MpcAux hs F}, MpcAdversary hs F E X → OracleComp (unifSpec + hs) Bool

/-! ## The honest run -/

section Honest

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode)

/-- In the honest run, the difference for any output test between the byte and key worlds is
bounded by the probability of a stream key collision. The adversary makes no hash query. -/
def HonestKeyGapBounded : Prop :=
  ∀ (tree : F.Request) (test : SessionOutputs F → Bool),
    keyGap aes (baseCache Th) (test <$> honestSession F (romHash C aes) K mode tree)
        (test <$> honestSession F (hiddenHash (romHash C aes) noCoalition) K mode
          tree) ≤
      prssRandHashError C 0

omit [Fintype E] [DecidableEq E] in
/-- The acceptance of a test of the honest run on the byte oracle is the probability of the test
on `honestSessionOutputs`. -/
private theorem accepts_test_honestSession (tree : F.Request) (test : SessionOutputs F → Bool) :
    accepts (baseCache Th) (test <$> honestSession F (romHash C aes) K mode tree) =
      (Pr{let r ← honestSessionOutputs F aes Th K mode tree}[test r = true]).toReal := by
  show (Pr{let b ← (simulateQ HashSpec.romImpl
        (test <$> honestSession F (romHash C aes) K mode tree)).run' (baseCache Th)}[b =
        true]).toReal =
      (Pr{let r ← (simulateQ HashSpec.romImpl
        (honestSession F (romHash C aes) K mode tree)).run' (baseCache Th)}[test r =
        true]).toReal
  rw [simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map, prEvent_map,
    prEvent_map]

omit [Fintype E] [DecidableEq E] in
/-- The acceptance of a test of the honest run in the world with the hidden streams is the
probability of the test on `hiddenSessionOutputs`. -/
private theorem streamAccepts_test_honestSession (tree : F.Request) (test : SessionOutputs F → Bool) :
    streamAccepts (baseCache Th)
        (test <$> honestSession F (hiddenHash (romHash C aes) noCoalition) K mode
          tree) =
      (Pr{let r ← hiddenSessionOutputs aes Th K F mode tree}[test r = true]).toReal := by
  simp only [streamAccepts_eq_world, hiddenSessionOutputs, StateT.run'_eq, simulateQ_map,
    StateT.run_map, Functor.map_map]

omit [Fintype E] [DecidableEq E] in
/-- The stream gap of a test of the honest run from the bound on its key gap. -/
private theorem honest_streamGap_le (gap : HonestKeyGapBounded aes Th K F mode) (tree : F.Request)
    (test : SessionOutputs F → Bool) :
    |(Pr{let r ← honestSessionOutputs F aes Th K mode tree}[test r = true]).toReal -
        (Pr{let r ← hiddenSessionOutputs aes Th K F mode tree}[test r =
          true]).toReal| ≤
      prssRandHashError C 0 + streamAdvantage aes (romHash C aes) (baseCache Th) noCoalition
        (fun h => test <$> honestSession F h K mode tree) := by
  have h := streamGap_le_keyGap_add_streamAdvantage aes (baseCache Th) noCoalition
    (test <$> honestSession F (romHash C aes) K mode tree)
    (fun h => test <$> honestSession F h K mode tree)
  have h' := gap tree test
  unfold streamGap at h
  rw [accepts_test_honestSession, streamAccepts_test_honestSession] at h
  linarith

/-- **Completeness on the byte oracle.** For a separated family under the committee cap, the
hidden-stream error, key collision bound and AES PRF advantage bound missing keys or outputs. For
any output test they also bound its acceptance gap from the dealer, with the PRF advantage for
that test. -/
def MpcCompletenessByte : Prop :=
  F.Separated → C.n ≤ 32 →
    ∀ request : F.Request,
      (Pr{let r ← honestSessionOutputs F aes Th K mode request}[∃ i,
            (r i).1 = none ∨ (r i).2 = none]).toReal ≤
          mpcCompletenessError F E request + prssRandHashError C 0 +
            streamAdvantage aes (romHash C aes) (baseCache Th) noCoalition
              (fun h => (fun r => decide (∃ i, (r i).1 = none ∨ (r i).2 = none)) <$>
                honestSession F h K mode request) ∧
        ∀ test : SessionOutputs F → Bool,
          |(Pr{let r ← honestSessionOutputs F aes Th K mode request}[test r = true]).toReal -
              (Pr{let r ← dealerSessionOutputs F aes Th request}[test r = true]).toReal| ≤
            mpcCompletenessError F E request + prssRandHashError C 0 +
              streamAdvantage aes (romHash C aes) (baseCache Th) noCoalition
                (fun h => test <$> honestSession F h K mode request)

omit [DecidableEq E] in
/-- `MpcCompletenessByte` from the bound on the key gap of the honest run, with
`MpcCompletenessHidden` in the world with the hidden streams. -/
theorem mpcCompletenessByte_of_keyGap (gap : HonestKeyGapBounded aes Th K F mode) :
    MpcCompletenessByte aes Th K F mode := by
  intro sep operators request
  have hidden := mpcCompletenessHidden aes Th K F mode sep sep operators request
  refine ⟨?_, fun test => ?_⟩
  · have stream := honest_streamGap_le aes Th K F mode gap request
      fun r => decide (∃ i, (r i).1 = none ∨ (r i).2 = none)
    simp only [decide_eq_true_eq] at stream
    have h' := le_abs_self
      ((Pr{let r ← honestSessionOutputs F aes Th K mode request}[∃ i,
          (r i).1 = none ∨ (r i).2 = none]).toReal -
        (Pr{let r ← hiddenSessionOutputs aes Th K F mode request}[∃ i,
          (r i).1 = none ∨ (r i).2 = none]).toReal)
    linarith [hidden.1]
  · let : MeasurableSpace (SessionOutputs F) := ⊤
    have tv := abs_prEvent_toReal_sub_le_measureTVDist
      (hiddenSessionOutputs aes Th K F mode request)
      (dealerSessionOutputs F aes Th request) (fun r => test r = true) measurable_from_top
    have stream := honest_streamGap_le aes Th K F mode gap request test
    have tri := abs_sub_le
      (Pr{let r ← honestSessionOutputs F aes Th K mode request}[test r = true]).toReal
      (Pr{let r ← hiddenSessionOutputs aes Th K F mode request}[test r = true]).toReal
      (Pr{let r ← dealerSessionOutputs F aes Th request}[test r = true]).toReal
    linarith [hidden.2]

end Honest

end ThresholdLeanXmss.Mpc

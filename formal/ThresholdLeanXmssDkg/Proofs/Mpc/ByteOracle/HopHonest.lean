module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HopCount

/-!
# Hit bounds from honest query counts

Vote inputs avoid keyed cells because their encoding distinguishes lane inputs from tagged
inputs. The honest query counts and seed hiding then bound hits in each game.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance] Classical.propDecidable

variable {C : Committee} (aes : Aes) (D : Coalition C)

/-- A lane input of `Th` is no keyed cell. -/
theorem not_keyedCellInput_lanesBytes_thInput (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) :
    ¬ KeyedCellInput (C := C) (keyCell (C := C)) (lanesBytes (thInput publicParam address payload)) := by
  rintro ⟨k, o, h⟩
  rcases o with _ | x | ⟨x, message, J⟩
  · exact lanesBytes_thInput_ne_setupBytes (C := C) publicParam address payload (.streamKey k) h
  · exact lanesBytes_thInput_ne_prfInput publicParam address payload k x h
  · exact lanesBytes_thInput_ne_maskInput (C := C) publicParam address payload k x message J h

variable {F : MpcFamily C} in
/-- **The votes by name** make no byte call at a keyed cell. -/
private theorem runVote_namedHash_keyedFree (unkeyed : F.KeyedCellsFree) (p : KeyName C → Seed)
    (names : Finset (KeyName C))
    (Fs : Finset Seed) (publicParam : PublicParam) (tree : F.Request) (t : F.Out) :
    IsQueryBoundP (F.runVote (namedHash aes D p names) publicParam tree t)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) 0 := by
  have h : F.runVote (namedHash aes D p names) publicParam tree t =
      simulateQ (liftNamed (C := C) (Q := KeyCell C))
        (F.runVote (hiddenHash (romHash C aes) D) publicParam tree t) := by
    rw [MpcFamily.simulateQ_runVote]
    unfold MpcFamily.runVote
    congr 1
  rw [h]
  exact isQueryBoundP_liftNamed Fs _ 0 (unkeyed.runVote_keyedFree aes D publicParam tree t)

section Hit

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (K : Constants C E)
  (F : MpcFamily C) (unkeyed : F.KeyedCellsFree) (mode : ReshareMode) (sessions : ℕ) (Th : HashInput → HashOutput)

include unkeyed in
omit [DecidableEq E] in
/-- Seed hiding gives the ceremony hit bound if honest operators avoid keyed cells outside the
held keys and auxiliary answers respect their query budget. -/
theorem mpcHitBounded_noMonitor_of_seedHides_honest
    (seed : MpcSeedHides aes Th K F mode sessions (fun _ => noMonitor)
      fun _ _ => noMonitor)
    (honest : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (answer : ℕ),
      (∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
        (IsNetHash HashSpec) answer) →
      ∀ (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (p : KeyName C → Seed),
        Placeholders x.2.1 p → ∃ Fs : Finset Seed, Fs.card ≤ heldKeyCount C ∧
          (∀ session j tree, j ∉ D.1 →
            IsQueryBoundP (sessionParty F (namedHash aes D p Finset.univ) K mode session j
              (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) j) tree).run
              (AnySpec.PartyCounted (C := C) (E := E) (KeyedByte (C := C) (keyCell (C := C)) Fs)) 0) ∧
          ∀ held state z,
            held.keys = committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) →
            IsQueryBoundP (namedAnswer aes D Finset.univ p X held state z)
              (KeyedByte (C := C) (keyCell (C := C)) Fs) answer) :
    MpcHitBounded aes Th K F mode sessions fun _ => noMonitor :=
  mpcHitBounded_noMonitor_of_seedHides aes Th K F unkeyed.keyCellsFree mode sessions seed
    fun D X A step main asked answer hround hmain hasked hanswer x p hp => by
      obtain ⟨Fs, hF, hparties, hans⟩ := honest D X A answer hanswer x p hp
      exact ⟨Fs, hF, sessionNamedPhase_count aes D Finset.univ p K F mode sessions _ A Fs
        step main asked answer hround hmain hasked x.1 _ x.2.2 hparties
        (fun _ _ => isQueryBoundP_pure _ _ _) (runVote_namedHash_keyedFree aes D unkeyed p Finset.univ Fs) hans⟩

include unkeyed in
omit [DecidableEq E] in
/-- **The hit bound of the game of wrong trees** from the hiding of its seed phase and the count
of the honest calls by name, with the monitor of wrong trees by name among the honest calls. -/
theorem mpcHitBounded_wrongOutput_of_seedHides_honest
    (seed : MpcSeedHides aes Th K F mode sessions
      (fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D))
      fun D p => (wrongOutput (namedHash aes D p Finset.univ).toHash D))
    (honest : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (answer : ℕ),
      (∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
        (IsNetHash HashSpec) answer) →
      ∀ (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (p : KeyName C → Seed),
        Placeholders x.2.1 p → ∃ Fs : Finset Seed, Fs.card ≤ heldKeyCount C ∧
          (∀ session j tree, j ∉ D.1 →
            IsQueryBoundP (sessionParty F (namedHash aes D p Finset.univ) K mode session j
              (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) j) tree).run
              (AnySpec.PartyCounted (C := C) (E := E) (KeyedByte (C := C) (keyCell (C := C)) Fs)) 0) ∧
          (∀ tree outputs, IsQueryBoundP
            ((wrongOutput (F := F) (namedHash aes D p Finset.univ).toHash D)
              (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q)))) tree outputs)
            (KeyedByte (C := C) (keyCell (C := C)) Fs) 0) ∧
          ∀ held state z,
            held.keys = committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) →
            IsQueryBoundP (namedAnswer aes D Finset.univ p X held state z)
              (KeyedByte (C := C) (keyCell (C := C)) Fs) answer) :
    MpcHitBounded aes Th K F mode sessions
      fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D) :=
  mpcHitBounded_wrongOutput_of_seedHides aes Th K F unkeyed.keyCellsFree mode sessions seed
    fun D X A step main asked answer hround hmain hasked hanswer x p hp => by
      obtain ⟨Fs, hF, hparties, hmonitor, hans⟩ := honest D X A answer hanswer x p hp
      exact ⟨Fs, hF, sessionNamedPhase_count aes D Finset.univ p K F mode sessions _ A Fs
        step main asked answer hround hmain hasked x.1 _ x.2.2 hparties hmonitor
        (runVote_namedHash_keyedFree aes D unkeyed p Finset.univ Fs) hans⟩

include unkeyed in
omit [DecidableEq E] in
/-- Seed hiding gives the ideal hit bound if dealer programs and dealer trees avoid keyed cells
outside the held and dealer keys and auxiliary answers respect their budget. -/
theorem idealHitBounded_of_seedHides_honest
    (seed : IdealSeedHides aes Th K F mode sessions)
    (honest : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (answer : ℕ),
      (∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
        (IsNetHash HashSpec) answer) →
      ∀ (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
          (C.Term → Seed) × (C.Pair → Seed)) (p : KeyName C → Seed),
        Placeholders y.1.2.1 p → Placeholders (dealtOf D y) p →
        ∃ Fs : Finset Seed, Fs.card ≤ heldKeyCount C + prssKeyCount C ∧
          (∀ session tree, IsQueryBoundP (dealerSessionParties F (namedHash aes D p Finset.univ) K mode D (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
            (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
              fun q => p (.pair q)))))
            (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q))))
            session tree) (KeyedByte (C := C) (keyCell (C := C)) Fs) 0) ∧
          (∀ session tree, ∀ parties ∈ support (dealerSessionParties F (namedHash aes D p Finset.univ) K mode D (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
            (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
              fun q => p (.pair q)))))
            (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q))))
            session tree), ∀ j, j ∉ D.1 → IsQueryBoundP (parties j).run
              (AnySpec.PartyCounted (C := C) (E := E) (KeyedByte (C := C) (keyCell (C := C)) Fs)) 0) ∧
          (∀ tree, IsQueryBoundP (F.evaluate (namedHash aes D p Finset.univ).toHash
            (gameParam D (committed y.1.2.2 (dealtOf D y))) (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
            tree) (KeyedByte (C := C) (keyCell (C := C)) Fs) 0) ∧
          ∀ held state x, held.keys = committed y.1.2.2 (dealtOf D y) →
            IsQueryBoundP (namedAnswer aes D Finset.univ p X held state x)
              (KeyedByte (C := C) (keyCell (C := C)) Fs) answer) :
    IdealHitBounded aes Th K F mode sessions :=
  idealHitBounded_of_seedHides_count aes K F unkeyed.keyCellsFree mode sessions Th seed
    fun D X A step main asked answer hround hmain hasked hanswer y p hp hp' => by
      obtain ⟨Fs, hF, hprogram, hparties, hdealer, hans⟩ :=
        honest D X A answer hanswer y p hp hp'
      exact ⟨Fs, hF, idealKeysNamedPhase_count aes D Finset.univ p K F mode sessions A Fs
        step main asked answer hround hmain hasked _ _ _ _ _ _ hprogram hparties
        (runVote_namedHash_keyedFree aes D unkeyed p Finset.univ Fs) hdealer hans⟩
end Hit

end ThresholdLeanXmss.Mpc

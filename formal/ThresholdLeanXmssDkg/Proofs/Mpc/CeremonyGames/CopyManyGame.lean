module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CorrectGame
public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyManySeed

/-!
# The copy hash in the game with the read
The birthday bound gives `HybridCopyBound` from the copy-hash counts of seed generation and
the rest of the game with the read.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance 10] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- **The count of the copy calls of the game with the read.** For an adversary of the game with the
hash budget `q`, the seed generation and the rest of the game with the read call the copy hash at
most `q + MpcFamily.batches * termHashes` times. -/
private def HybridCopyCount [Field E] [Algebra Bit E] (aes : Aes) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ) : Prop :=
  ∀ (D : Coalition C) {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X) (q : ℕ),
    MpcHashBounded mode sessions A q →
      ∀ (fresh : C.Term → Seed) (pairs : C.Pair → Seed),
        IsQueryBoundP (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net >>= fun p =>
            (simulateQ (readSessionImpl (romHash C aes) K F mode D sessions
              (committed p.2.2 p.2.1) fresh pairs [] (wrongOutput (romHash C aes).toHash D) A)
              A.liftStreams.main).run (seedGenState (F := F) D p.1 p.2.1 p.2.2 X.liftStreams.init))
          (WorldCounted (hs := HashSpec) (C := C) CopyCell)
          (q + ( sessions * F.batches) * termHashes C)

/-- **The copy hash in the game with the read from the count.** The count of the copy calls gives
`HybridCopyBound` by the birthday bound from the table of the fixed function, which has no copy
cell. -/
private theorem hybridCopyBound_of_count [Field E] [Algebra Bit E] (aes : Aes)
    (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (sessions : ℕ) (count : HybridCopyCount aes K F mode sessions) :
    HybridCopyBound aes Th K F mode sessions := by
  intro D X A q budget fresh pairs
  have adds := adds_simulateQ_worldImpl copyCell_card _ _ (count D A q budget fresh pairs)
  have collision := collision_le_of_adds adds (baseCache Th, ∅) fun b hb => baseCache_copyCell Th b hb
  rw [simulateQ_bind, StateT.run_bind] at collision
  refine le_trans (prEvent_mono _ _ (fun r => ¬ NoCopyCollision (romHash C aes) r.2.2)
    fun r h => h.2) ?_
  refine le_trans (le_of_eq (prEvent_map _ Prod.snd
    (fun z : _ × World HashSpec C => ¬ NoCopyCollision (romHash C aes) z.2)).symm) ?_
  rw [map_bind]
  simp only [Functor.map_map, id_map']
  refine le_trans (prEvent_mono _ _ (fun z => CacheHasCollision (regionCache CopyCell z.2.1))
    fun z h => ?_) (le_trans collision (birthdaySum_zero_le_ofReal _))
  exact by_contra fun hno => h (noCopyCollision_of_region aes z.2 hno)

/-- **The count of the copy calls of `main` with the read.** With the hash bounds of the adversary,
`main` with the read calls the copy hash at most `sessions - kept` times the copy calls of one
ceremony, plus `main + asked * answer`. One ceremony has the rounds of the adversary and two copy
calls of each operator for each term at each opening of the program. -/
def ReadMainCopyCount [Field E] [Algebra Bit E] (aes : Aes) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ) : Prop :=
  ∀ (D : Coalition C) {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    (step main asked answer : ℕ),
    (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step) →
    IsQueryBoundP A.main (IsMpcMainHash HashSpec F X A.net.State) main →
    IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F X A.net.State) asked →
    (∀ held state x, IsQueryBoundP (X.answer held state x) (IsNetHash HashSpec) answer) →
    ∀ (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
      (s : SessionState F A.liftStreams.net.State X.liftStreams.State),
      IsQueryBoundP ((simulateQ (readSessionImpl (romHash C aes) K F mode D sessions
          keys fresh pairs [] (wrongOutput (romHash C aes).toHash D) A) A.liftStreams.main).run s)
        (WorldCounted (hs := HashSpec) (C := C) CopyCell)
        ((sessions - s.held.kept.length) * ((F.fuel mode + 1) * step +
          F.batches * termHashes C) +
          main + asked * answer)

/-- The seed phase adds the initial adversary queries and one query budget per round of seed
generation and its vote to the copy query count of `main`. -/
private theorem hybridCopyCount_of_main [Field E] [Algebra Bit E] (aes : Aes) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)
    (count : ReadMainCopyCount aes K F mode sessions) :
    HybridCopyCount aes K F mode sessions := by
  intro D X A q budget fresh pairs
  obtain ⟨start, step, main, asked, answer, hsum, hstart, hstep, hmain, hasked, hanswer⟩ := id budget
  have rounds : mpcRounds F mode sessions * step = (setupRounds + 1) * step +
      sessions * ((F.fuel mode + 1) * step) := by
    unfold mpcRounds
    ring
  have batches : ( sessions * F.batches) * termHashes C = sessions *
      (F.batches * termHashes C) := by
    unfold MpcFamily.batches
    ring
  refine (isQueryBoundP_bind (n := start + (setupRounds + 1) * step)
    (m := sessions * ((F.fuel mode + 1) * step +
      F.batches * termHashes C) +
      main + asked * answer)
    (seedPhase_copyBound aes D A.net start step hstart hstep) fun p _ =>
      count D A step main asked answer hstep hmain hasked hanswer (committed p.2.2 p.2.1) fresh
        pairs (seedGenState (F := F) D p.1 p.2.1 p.2.2 X.liftStreams.init)).mono ?_
  rw [rounds] at hsum
  rw [batches, Nat.mul_add]
  omega

/-- **The copy hash in the game with the read from the count of `main`.** -/
theorem hybridCopyBound_of_main [Field E] [Algebra Bit E] (aes : Aes)
    (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (sessions : ℕ) (count : ReadMainCopyCount aes K F mode sessions) :
    HybridCopyBound aes Th K F mode sessions :=
  hybridCopyBound_of_count aes Th K F mode sessions
    (hybridCopyCount_of_main aes K F mode sessions count)

end ThresholdLeanXmss.Mpc

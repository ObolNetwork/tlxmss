module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentRead
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentPairs

/-!
# Operations that preserve a claim on the seed run

The network operations, the read of the log, and the writes of derived cells suffice for the seed
run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys
variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

/-- The operator waits for commitments with its own commit outbox. -/
def commitStep (i : C.Party) (own : Parts C) (cs : List Seed) : LocalStep C E :=
  .wait (commitOutbox i cs) (exchangeResume fun committed =>
    exchange (revealOutbox .seedGen i own) >>= fun revealed =>
      ThresholdLeanXmss.Dkg.setupRest ((byteWorld (C := C) aes).emulatedHash D) .seedGen i own
        committed revealed >>= coupleOpenKeys)

/-- The initial seed steps, with an option to skip queries for self-commitments. -/
def initial (erase : Bool) (parts : C.Party → Parts C) : SetupM C (C.Party → LocalStep C E) :=
  OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure (.done none) else do
    let cs ← C.parties.mapM fun j =>
      if erase ∧ i = j then pure zeroSeed else
        seedOfOutput <$> (tableCall (commitBytes .seedGen i j (revealTo .seedGen (parts i) i j)) :
          SetupM C HashOutput)
    pure (commitStep aes D i (parts i) cs)

/-- The current log of byte queries. -/
def readLog : SetupM C Log := TableState.log <$> get

/-- The seed rounds and key programming after the initial commitments. -/
def tail (A : NetAdversary (StreamWorld HashSpec C) C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) (state : A.State)
    (parts : C.Party → Parts C) (steps : C.Party → LocalStep C E) : SetupM C Unit := do
  let (state, steps, sent) ← stepRound (byteWorld (C := C) aes).roles D A state steps
  let log ← readLog
  let view := fun (i j : C.Party) => if j ∈ D.1 then logView log sent i j else parts j
  let high ← (byteWorld (C := C) aes).roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
  modify (programKeys (byteWorld (C := C) aes) D param coalition (Tsig.lanes4 high) view)
  let _ ← executeRounds (byteWorld (C := C) aes).roles D A (setupRounds - 1) state steps
  pure ()

/-- **Seed run with optional self-commitments**. Start the adversary, sample the parts and run
the seed rounds. -/
def experiment (erase : Bool) (A : NetAdversary (StreamWorld HashSpec C) C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) : SetupM C Unit := do
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let parts ← (byteWorld (C := C) aes).roles.honest
    (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts : ProbComp (Parts C))) _)
  let steps ← initial aes D erase parts
  tail aes D A param coalition state parts steps

private theorem initial_eq_start (parts : C.Party → Parts C) :
    initial (E := E) aes D false parts = startSteps (byteWorld (C := C) aes).roles D fun i =>
      (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) := by
  unfold initial startSteps
  congr 1
  funext i
  split_ifs with hi
  · rfl
  · have hsg : (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) =
        commitRevealEcho ((byteWorld (C := C) aes).emulatedHash D) .seedGen i (parts i) >>=
          coupleOpenKeys := rfl
    dsimp only
    rw [hsg, advance_setup_start]
    simp only [ForgerWorld.roles, simulateQ_bind, simulateQ_pure, commitQueries,
      false_and, ite_false]
    congr 1
    generalize C.parties = l
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, ← ih]
      rw [← honest_commit_eq D aes]
      rfl

/-- Keeping the self-commitments recovers the original seed run. -/
theorem experiment_eq (A : NetAdversary (StreamWorld HashSpec C) C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) :
    experiment aes D false A param coalition = run aes D A param coalition := by
  unfold experiment run rounds tail
  simp only [initial_eq_start, readLog, bind_map_left]
  rfl

/-- **Closure under seed operations**. A property covers pure computations, sequencing, network
calls, log reads and programming the derived keys. -/
structure Consistent (P : {α : Type} → SetupM C α → Prop) : Prop where
  pure : ∀ {α} (a : α), P (pure a)
  bind : ∀ {α β} (m : SetupM C α) (f : α → SetupM C β), P m → (∀ a, P (f a)) → P (m >>= f)
  network : ∀ {α} (l : Bool) (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α),
    P (simulateQ ((byteWorld (C := C) aes).streamCall l) oa)
  read : P readLog
  program : ∀ param coalition high view,
    P (modify (programKeys (byteWorld (C := C) aes) D param coalition high view) : SetupM C PUnit)

namespace Consistent
variable {aes D} {P : {α : Type} → SetupM C α → Prop} (H : Consistent aes D @P)
include H

private theorem sequence {α : Type} : ∀ {n : ℕ} (f : Fin n → SetupM C α), (∀ j, P (f j)) →
    P (OverPermutation.sequenceFin f)
  | 0, _, _ => H.pure _
  | _+1, _, h => H.bind _ _ (h 0) fun _ => H.bind _ _ (sequence _ (fun j => h j.succ)) fun _ =>
    H.pure _

/-- Closure under sequencing extends a property from each list entry to the whole traversal. -/
theorem mapList {α β : Type} (f : α → SetupM C β) (h : ∀ a, P (f a)) :
    ∀ l : List α, P (l.mapM f)
  | [] => H.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact H.bind _ _ (h a) fun _ => H.bind _ _ (mapList f h l) fun _ => H.pure _

private theorem step (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (steps : C.Party → LocalStep C E) :
    P (stepRound (byteWorld (C := C) aes).roles D A state steps) := by
  unfold stepRound
  refine H.bind _ _ (H.network true _) fun _ => H.bind _ _ (H.sequence _ fun i => ?_) fun _ =>
    H.pure _
  split
  · exact H.pure _
  · split_ifs
    · exact H.pure _
    · exact H.network false _
  · exact H.pure _

private theorem exec (A : NetAdversary (StreamWorld HashSpec C) C E) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → LocalStep C E),
    P (executeRounds (byteWorld (C := C) aes).roles D A fuel state steps)
  | 0, _, _ => H.pure _
  | k+1, st, steps => by
    simp only [executeRounds]
    split_ifs
    · exact H.pure _
    · exact H.bind _ _ (H.step A st steps) fun z => exec A k z.1 z.2.1

/-- Closure under the seed operations gives the property for the remaining rounds. -/
theorem tail_ok (A : NetAdversary (StreamWorld HashSpec C) C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) (state : A.State)
    (parts : C.Party → Parts C) (steps : C.Party → LocalStep C E) :
    P (tail aes D A param coalition state parts steps) := by
  unfold tail
  exact H.bind _ _ (H.step A state steps) fun _ => H.bind _ _ H.read fun _ =>
    H.bind _ _ (H.network false _) fun _ => H.bind _ _ (H.program _ _ _ _) fun _ =>
    H.bind _ _ (H.exec _ _ _ _) fun _ => H.pure _

private theorem initial_ok (erase : Bool) (parts : C.Party → Parts C) :
    P (initial (E := E) aes D erase parts) := by
  unfold initial
  refine H.sequence _ fun i => ?_
  split_ifs
  · exact H.pure _
  · refine H.bind _ _ (H.mapList _ (fun j => ?_) _) fun _ => H.pure _
    split_ifs
    · exact H.pure _
    · rw [← honest_commit_eq D aes]
      exact H.network false _

/-- Closure under the seed operations gives the property for the whole experiment. -/
theorem experiment_ok (erase : Bool) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) :
    P (experiment aes D erase A param coalition) := by
  unfold experiment
  exact H.bind _ _ (H.network true _) fun _ => H.bind _ _ (H.network false _) fun _ =>
    H.bind _ _ (H.initial_ok _ _) fun _ => H.tail_ok _ _ _ _ _ _

end Consistent

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

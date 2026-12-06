module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableSupport

/-!
# The normal form of the setup prefix

In the commit round an honest operator makes only its commit calls, and the coalition reads only its
commit messages.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- A monadic vector of pure entries is pure. -/
private theorem sequenceFin_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ {k : ℕ} (x : Fin k → α),
      OverPermutation.sequenceFin (fun j => (pure (x j) : m α)) = pure x
  | 0, x => by
    simp only [OverPermutation.sequenceFin]
    congr 1
    funext j
    exact j.elim0
  | k + 1, x => by
    simp only [OverPermutation.sequenceFin, pure_bind]
    rw [sequenceFin_pure (fun j : Fin k => x j.succ), pure_bind]
    congr 1
    funext j
    cases j using Fin.cases <;> rfl

/-- A monadic vector of pure entries with an unused output can be left out. -/
private theorem sequenceFin_bind_of_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {k : ℕ}
    (g : Fin k → m α) (hg : ∀ j, ∃ x, g j = pure x) (b : m β) :
    (OverPermutation.sequenceFin g >>= fun _ => b) = b := by
  choose x hx using hg
  rw [show g = fun j => pure (x j) from funext hx, sequenceFin_pure, pure_bind]

section Normal

variable (aes : Aes) (D : Coalition C)

/-- The first step of an honest operator waits with its commit message, and its next local step
makes no call. -/
private theorem advance_seedGenWith (i : C.Party) (own : Parts C) :
    ∃ K, advance (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i own :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)).run =
      (fun commitments => Step.wait (commitOutbox i commitments) K) <$>
        commitQueries ((byteWorld (C := C) aes).emulatedHash D) .seedGen i own ∧
      ∀ inbox, ∃ st, advance (K inbox) = pure st := by
  have hsg : (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i own :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) =
      commitRevealEcho ((byteWorld (C := C) aes).emulatedHash D) .seedGen i own >>=
        fun keys => pure (⟨halfOf 0 keys.1, keys.2.1, keys.2.2⟩ : Tsig.Keys C) := rfl
  rw [hsg, advance_setup_start]
  refine ⟨_, by rw [map_eq_bind_pure_comp]; rfl, fun inbox => ?_⟩
  unfold exchangeResume
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, advance_exchange_bind _ _⟩

/-- **The normal form of the prefix**. The start of the adversary, the fresh parts, the commit
calls of the honest operators, and the round of the adversary on the commit messages to the
coalition. -/
def setupPrefixNormal (A : NetAdversary (StreamWorld HashSpec C) C E) :
    SetupM C ((C.Party → Parts C) × List (HashInput × HashOutput) ×
      (C.Party → C.Party → Option (Msg E))) := do
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let parts ← (byteWorld (C := C) aes).roles.honest
    (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts : ProbComp (Parts C))) _)
  let commitments ← OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure [] else
    (byteWorld (C := C) aes).roles.honest
      (commitQueries ((byteWorld (C := C) aes).emulatedHash D) .seedGen i (parts i))
  let r ← (byteWorld (C := C) aes).roles.adversary (A.round state fun c i =>
    if c ∈ D.1 ∧ i ∉ D.1 then commitOutbox i (commitments i) c else none)
  let s ← get
  pure (parts, s.log, r.2)

/-- The parts, the log and the messages of `setupPrefix` are the output of `setupPrefixNormal`. -/
theorem setupPrefix_map_eq_normal (A : NetAdversary (StreamWorld HashSpec C) C E) :
    (fun z => (z.1, z.2.2.log, z.2.1.2.2)) <$> setupPrefix aes D A = setupPrefixNormal aes D A := by
  unfold setupPrefix setupPrefixNormal
  simp only [map_bind, map_pure]
  refine bind_congr fun state => bind_congr fun parts => ?_
  choose K hK hquiet using fun i => advance_seedGenWith (E := E) aes D i (parts i)
  let f : C.Party → List Seed → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C) :=
    fun i commitments => if i ∈ D.1 then .done none else .wait (commitOutbox i commitments) (K i)
  have hstart : startSteps (byteWorld (C := C) aes).roles D (fun i =>
      (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))) =
      (fun v i => f i (v i)) <$> OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure [] else
        (byteWorld (C := C) aes).roles.honest
          (commitQueries ((byteWorld (C := C) aes).emulatedHash D) .seedGen i (parts i)) := by
    unfold startSteps
    rw [sequenceFin_map_pi]
    congr 1
    funext i
    by_cases hi : i ∈ D.1
    · simp only [hi, ↓reduceIte, map_pure, f]
    · simp only [hi, ↓reduceIte, f, hK i, ForgerWorld.roles, simulateQ_map]
  rw [hstart, bind_map_left]
  refine bind_congr fun commitments => ?_
  unfold stepRound
  have hround : (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then (f i (commitments i)).outbox c else none) =
      (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then commitOutbox (E := E) i (commitments i) c else none) := by
    funext c i
    by_cases h : c ∈ D.1 ∧ i ∉ D.1
    · simp only [h, ↓reduceIte, f, Step.outbox]
    · simp only [h, ↓reduceIte]
  rw [hround, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨state', sent⟩ := r
  simp only [bind_assoc, pure_bind]
  rw [sequenceFin_bind_of_pure]
  intro j
  by_cases hj : j ∈ D.1
  · exact ⟨Step.done none, by simp only [hj, ↓reduceIte, f]⟩
  · obtain ⟨st, hst⟩ := hquiet j fun k => if k ∈ D.1 then sent k j else (f k (commitments k)).delivered j
    exact ⟨st, by simp only [hj, ↓reduceIte, f, hst, ForgerWorld.roles, simulateQ_pure]⟩

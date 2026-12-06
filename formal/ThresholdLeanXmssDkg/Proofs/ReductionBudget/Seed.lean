module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.ForwardedCalls

/-!
# The forwarded byte calls of the emulated seed generation

The seed generation and its vote spend only the hash budget of the network adversary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec PFunctor.FreeM

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

/-- Lifting the real network adversary preserves its budget for byte queries. -/
private theorem network_cost {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) {n : ℕ}
    (h : IsQueryBoundP oa (IsNetHash HashSpec) n) :
    cost (fun t => (advCharge HashSpec C t : ℕ∞)) (Dkg.liftStreams (C := C) oa) ≤ n := by
  let P := WorldCounted (hs := HashSpec) (C := C) (fun _ => True)
  have hm : IsQueryBoundP (Dkg.liftStreams (C := C) oa) P n :=
    liftStreams_bound (h.of_imp fun t ht => by rcases t with _ | _; exact (ht : False).elim; trivial)
  have eq : (fun t => (advCharge HashSpec C t : ℕ∞)) =
      (fun t => ((if P t then 1 else 0 : ℕ) : ℕ∞)) := by
    funext t
    rcases t with _ | _ | _ <;> simp [P, advCharge, WorldCounted]
  rw [eq]
  exact (isQueryBoundP_iff_cost_le _ P n).1 hm

variable (net : NetAdversary HashSpec C E) (step : ℕ)
  (hr : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)

include hr in
private theorem emulationCost (param : PublicParam) (keys : C.Party → Option (Tsig.Keys C))
    (state : net.State) (R : ℕ∞) :
    SCost (seedGenEmulation (byteWorld aes) D param keys (liftNet net) state) (fun _ => R)
      (setupRounds * step + R) := by
  let fwd := fun x => if Forwarded C x then 1 else 0
  have hw : WorldCost (byteWorld aes) fwd := byteWorld_cost aes
  have hround := fun state sent => network_cost (C := C) _ (hr state sent)
  have hseed (i : C.Party) (parts : Parts C) :
      cost (partyCharge (E := E) (honestCharge HashSpec C fwd))
        (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i parts : PartyM _ C E RealSpec _).run ≤ 0 := by
    dsimp only [fwd]
    rw [honestCharge_eq_indicator]
    exact seedGenWith_cost (hashCost aes D) i parts
  unfold seedGenEmulation
  refine StCost.bind (K := fun _ => (setupRounds * step : ℕ∞) + R)
    ((stCost_of_cost (roles_honest_cost hw _) (cost_liftComp_honest fwd _)).mono (fun _ => le_rfl)
      (le_of_eq (zero_add _))) fun parts => ?_
  refine StCost.bind (K := fun st => ∑ j, rest (honestCharge HashSpec C fwd) (st j) +
      ((setupRounds * step : ℕ∞) + R))
    (((startSteps_cost (roles_honest_cost hw) D _).frame _).mono (fun _ => le_rfl) ?_)
    fun steps => ?_
  · refine (add_le_add (Finset.sum_le_sum (g := fun _ => (0 : ℕ∞)) fun j _ => ?_) le_rfl).trans
      (le_of_eq (by rw [Finset.sum_const_zero, zero_add]))
    split_ifs
    · exact le_rfl
    · exact hseed _ _
  refine StCost.bind (K := fun r => ∑ j, rest (honestCharge HashSpec C fwd) (r.2.1 j) +
      (((setupRounds - 1 : ℕ) * step : ℕ∞) + R))
    (((stepRound_cost (roles_adversary_cost hw) (roles_honest_cost hw) D (liftNet net) step hround _ _).frame
      _).mono (fun _ => le_rfl) (le_of_eq ?_)) fun r => ?_
  · simp only [setupRounds]
    push_cast
    ring
  obtain ⟨state', steps', sent⟩ := r
  dsimp only
  refine StCost.bind (StCost.get _ _ fun _ => le_rfl) fun s => ?_
  refine StCost.bind ((stCost_of_cost (roles_honest_cost hw _) ?_).mono (fun _ => le_rfl)
    (le_of_eq (zero_add _))) fun high => ?_
  · exact cost_liftComp_honest fwd ($ᵗ BitVec 256)
  refine StCost.bind (StCost.modify _ _) fun _ => ?_
  refine ((executeRounds_cost (roles_adversary_cost hw) (roles_honest_cost hw) D (liftNet net) step hround _
    _ _).frame R).mono (fun _ => le_of_eq (zero_add _).symm) (le_of_eq ?_)
  ring

include hr in
/-- The start and the seed generation, including its vote, use at most the network budget. -/
theorem forgerSetup_count (start : ℕ) (hs : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (pub : TopPublic C) (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest))
    (s : TableState C) :
    IsQueryBoundP ((forgerSetupTop (byteWorld aes) D (liftNet net) pub bottom).run s)
      (IsNetHash HashSpec) (start + (setupRounds + 1) * step) := by
  let fwd := fun x => if Forwarded C x then 1 else 0
  have hw : WorldCost (byteWorld aes) fwd := byteWorld_cost aes
  have hr' := fun state sent => network_cost (C := C) _ (hr state sent)
  have hsetup : SCost (forgerSetupTop (byteWorld aes) D (liftNet net) pub bottom)
      (fun _ => 0) (start + (setupRounds + 1) * step) := by
    unfold forgerSetupTop
    refine StCost.bind (K := fun _ => (setupRounds + 1) * step)
      ((stCost_of_cost (roles_adversary_cost hw _) (network_cost net.start hs)).mono
        (fun _ => le_rfl) le_rfl) fun state => ?_
    refine StCost.bind (K := fun _ => (step : ℕ∞))
      ((emulationCost aes D net step hr _ _ state step).mono (fun _ => le_rfl)
        (le_of_eq (by ring))) fun out => ?_
    obtain ⟨state, keys⟩ := out
    refine StCost.bind (K := fun _ => 0)
      ((voteRound_cost D hw (liftNet net) step hr' state _ ?_ 0).mono
        (fun _ => le_rfl) (by simp)) fun _ => StCost.pure _ _
    intro i v hv
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hv
    dsimp only [fwd]
    rw [honestCharge_eq_indicator]
    simpa only [Nat.cast_zero] using (isQueryBoundP_iff_cost_le _ _ _).1 ((hashCost aes D).voteSeed _)
  apply (isQueryBoundP_iff_cost_le _ _ _).2
  have eq : (fun t => ((if IsNetHash HashSpec t then 1 else 0 : ℕ) : ℕ∞)) =
      (fun t => (setupCharge t : ℕ∞)) := by
    funext t
    cases t <;> simp [IsNetHash, setupCharge]
  rw [eq]
  simpa using hsetup.cost_le s

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

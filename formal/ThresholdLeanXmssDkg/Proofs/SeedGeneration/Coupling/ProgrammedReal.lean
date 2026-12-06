module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedSplit

/-!
# The real seed phase at the end of the commit round

In the stream world, the real seed phase has the law of `coupleProgrammedPre` followed by
`coupleProgrammedPost` on the public roles (`coupleProgrammed_run_seedPhase_split`).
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

variable {C : Committee} {E : Type}

/-- Each coalition leaves an honest operator. -/
private theorem coupleProgrammed_exists_honest (D : Coalition C) : ∃ i : C.Party, i ∉ D.1 := by
  by_contra h
  have hu : D.1 = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => Classical.not_not.1 fun hi => h ⟨i, hi⟩
  have hc := D.2
  rw [hu, Finset.card_univ, Fintype.card_fin] at hc
  have := C.one_le_t
  unfold Committee.n at hc
  omega

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (D : Coalition C)
  (A : NetAdversary (StreamWorld HashSpec C) C E)

/-- The first step of an honest operator in the seed generation waits for its commit round. -/
private theorem coupleProgrammed_advance_seedGenWith (i : C.Party) (own : Parts C) :
    ∃ (commitments : OracleComp (unifSpec + StreamWorld HashSpec C) (List Seed))
      (outbox : List Seed → Mail C E)
      (resume : List Seed → Mail C E →
        OracleComp (PartySpec (StreamWorld HashSpec C) C E RealSpec) (Option (Tsig.Keys C))),
      advance (seedGenWith hash i own : PartyM (StreamWorld HashSpec C) C E RealSpec
          (Tsig.Keys C)).run =
        commitments >>= fun cs => pure (.wait (outbox cs) (resume cs)) := by
  unfold seedGenWith commitRevealEcho
  simp only [bind_assoc]
  rw [advance_localStep_bind]
  exact ⟨_, _, _, bind_congr fun cs => advance_exchange_bind _ _⟩

/-- The first round of the seed generation is a full round. -/
private theorem coupleProgrammed_startSteps_executeRounds (own : C.Party → Parts C) (state : A.State)
    (fuel : ℕ) {β : Type}
    (k : A.State × (C.Party → Option (Tsig.Keys C)) →
      OracleComp (unifSpec + StreamWorld HashSpec C) β) :
    (startSteps publicRoles D (fun i => (seedGenWith hash i (own i) :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))) >>= fun steps =>
        executeRounds publicRoles D A (fuel + 1) state steps >>= k) =
      (startSteps publicRoles D (fun i => (seedGenWith hash i (own i) :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))) >>= fun steps =>
        stepRound publicRoles D A state steps >>= fun x =>
          executeRounds publicRoles D A fuel x.1 x.2.1 >>= k) := by
  choose commitments outbox resume h using fun i => coupleProgrammed_advance_seedGenWith hash i (own i)
  have hstart : startSteps publicRoles D (fun i => (seedGenWith hash i (own i) :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))) =
      (fun cs j => if j ∈ D.1 then Step.done none else Step.wait (outbox j (cs j)) (resume j (cs j)))
        <$> OverPermutation.sequenceFin
          (fun j => if j ∈ D.1 then pure [] else commitments j) := by
    unfold startSteps
    refine Eq.trans ?_ (sequenceFin_map_pi (fun j c => if j ∈ D.1 then Step.done none else
      Step.wait (outbox j c) (resume j c)) _).symm
    congr 1
    funext i
    by_cases hi : i ∈ D.1
    · simp only [hi, ↓reduceIte, map_pure]
    · simp only [hi, ↓reduceIte, publicRoles, h, map_eq_bind_pure_comp]
      rfl
  rw [hstart, bind_map_left, bind_map_left]
  refine bind_congr fun cs => ?_
  obtain ⟨i, hi⟩ := coupleProgrammed_exists_honest D
  have hnot : ¬ ∀ j, j ∉ D.1 → ((fun j => if j ∈ D.1 then Step.done none else
      Step.wait (outbox j (cs j)) (resume j (cs j))) j :
        Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)).isDone := by
    intro hall
    have := hall i hi
    simp only [hi, ↓reduceIte, Step.isDone] at this
  rw [executeRounds.eq_2, ite_eq_right_iff.mpr (fun h => absurd h hnot)]
  simp only [bind_assoc]

/-- The seed generation with the parts drawn first. -/
private theorem coupleProgrammed_run_startSteps_seedGen (w : World HashSpec C) :
    (simulateQ worldImpl (startSteps publicRoles D fun i =>
        (seedGen hash i : PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))).run w =ᵈ
      (simulateQ worldImpl (liftComp allParts _ >>= fun own => startSteps publicRoles D fun i =>
        (seedGenWith hash i (own i) :
          PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))).run w := by
  have hgen : ∀ i, (seedGen hash i : PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) =
      localStep (liftComp sampleParts _) >>= seedGenWith hash i := fun _ => rfl
  simp only [startSteps, publicRoles, hgen, advance_localStep_bind]
  exact run_sequenceFin_coins (fun i => i ∈ D.1) (fun _ => sampleParts) (fun _ => pure (.done none))
    (fun i own => advance (seedGenWith hash i own :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)).run) w

/-- In the stream world, the real seed phase has the law of `coupleProgrammedPre` followed by
`coupleProgrammedPost` on the public roles. -/
theorem coupleProgrammed_run_seedPhase_split {β : Type}
    (rest : A.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) β) (w : World HashSpec C) :
    (simulateQ worldImpl (seedPhase hash D A >>= rest)).run w =ᵈ
      (simulateQ worldImpl (coupleProgrammedPre publicRoles hash D A >>= fun r =>
        coupleProgrammedPost publicRoles hash D A r.1 r.2.2.1 >>= rest)).run w := by
  unfold seedPhase executePhase coupleProgrammedPre coupleProgrammedPost
  simp only [bind_assoc]
  refine run_bind_congr_right A.start (fun state w => ?_) w
  refine (run_bind_congr_left (fun w => coupleProgrammed_run_startSteps_seedGen hash D w) _ w).trans ?_
  simp only [bind_assoc]
  refine run_bind_congr_right _ (fun own w => ?_) w
  rw [show setupRounds = 2 + 1 from rfl, coupleProgrammed_startSteps_executeRounds]
  exact EvalDistEq.rfl

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

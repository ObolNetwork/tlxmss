module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealCache

/-!
# The rounds of the real and of the ideal seed generation

Two seed generations that differ only in the openings and in the derivation run as one computation,
if the two agree on each reveal inbox where each honest sender sent its honest reveal.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

section Skeleton

variable (i : C.Party) (own : Parts C)
  (openings : Mail C E → OracleComp (unifSpec + hs) (List Seed))
  (derive : Mail C E → OracleComp (unifSpec + hs) (Seed × (C.Term → Seed) × (C.Party → Seed)))
  (share : Seed × (C.Term → Seed) × (C.Party → Seed) → OracleComp (unifSpec + hs) (List Seed))

/-- The seed generation of operator `i` after the reveal round, with the openings `openings` and
the derivation `derive` of the received reveals. -/
private def revealRest (committed revealed : Mail C E) :
    PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) := do
  let opens ← localStep (openings revealed)
  require (∀ j, j ≠ i →
    (Msg.hashesOf (revealed j)).length = (revealTo .seedGen own j i).length ∧
      [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j))
  let keys ← localStep (derive revealed)
  let shared ← localStep (share keys)
  let received ← exchange (echoOut i keys shared)
  require (∀ j, j ≠ i → Msg.hashesOf (received j) = echoOf .seedGen keys shared j)
  pure (keysOf keys, viewOf i own revealed)

/-- The seed generation of operator `i` after the commit round. -/
private def commitRest (committed : Mail C E) :
    PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) := do
  let revealed ← exchange (revealOut i own)
  revealRest i own openings derive share committed revealed

/-- **Seed generation skeleton** for operator `i`. The commit, reveal and echo rounds take the
commitments, opening queries and key derivation as parameters. -/
private def seedGenSkeleton (commitments : OracleComp (unifSpec + hs) (List Seed)) :
    PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) := do
  let cs ← localStep commitments
  let committed ← exchange (commitOut i cs)
  commitRest i own openings derive share committed

private theorem advance_seedGenSkeleton (commitments : OracleComp (unifSpec + hs) (List Seed)) :
    advance (seedGenSkeleton i own openings derive share commitments).run =
      commitments >>= fun cs =>
        pure (.wait (commitOut i cs) (exchangeResume (commitRest i own openings derive share))) := by
  unfold seedGenSkeleton
  rw [advance_localStep_bind]
  exact bind_congr fun cs => advance_exchange_bind _ _

private theorem advance_commitRest (inbox : Mail C E) :
    advance (exchangeResume (commitRest i own openings derive share) inbox) =
      if Aborts inbox then pure (.done none) else
        pure (.wait (revealOut i own)
          (exchangeResume (revealRest i own openings derive share inbox))) := by
  unfold exchangeResume Aborts
  split_ifs with ha
  · rfl
  · unfold commitRest
    rw [advance_exchange_bind]
    rfl

end Skeleton

section Stages

variable (D : Coalition C) (own : C.Party → Parts C)
  (openings : C.Party → Mail C E → OracleComp (unifSpec + hs) (List Seed))
  (derive : C.Party → Mail C E →
    OracleComp (unifSpec + hs) (Seed × (C.Term → Seed) × (C.Party → Seed)))
  (share : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) →
    OracleComp (unifSpec + hs) (List Seed))

/-- The steps of the skeleton operators before the commit round, with the commitments `cs`. -/
private def commitSkeletonSteps (cs : C.Party → List Seed) (j : C.Party) :
    Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  if j ∈ D.1 then .done none else
    .wait (commitOut j (cs j))
      (exchangeResume (commitRest j (own j) (openings j) (derive j) (share j)))

/-- The steps of the skeleton operators before the reveal round, after the commit inboxes `ib`. -/
private def revealSkeletonSteps (ib : C.Party → Mail C E) (j : C.Party) :
    Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  if j ∈ D.1 ∨ Aborts (ib j) then .done none else
    .wait (revealOut j (own j))
      (exchangeResume (revealRest j (own j) (openings j) (derive j) (share j) (ib j)))

/-- **Honest reveals** in a receiver's inbox agree with the parts that each other honest
operator sends. -/
private def HonestReveals (i : C.Party) (revealed : Mail C E) : Prop :=
  ∀ j, j ∉ D.1 → j ≠ i → Msg.hashesOf (revealed j) = revealTo .seedGen (own j) j i

private theorem startSteps_seedGenSkeleton (commitments : C.Party → OracleComp (unifSpec + hs) (List Seed)) :
    startSteps publicRoles D (fun i =>
        seedGenSkeleton i (own i) (openings i) (derive i) (share i) (commitments i)) =
      (fun cs => commitSkeletonSteps D own openings derive share cs) <$> OverPermutation.sequenceFin
        (fun i => if i ∈ D.1 then pure [] else commitments i) := by
  unfold startSteps
  refine Eq.trans ?_ (sequenceFin_map_pi (fun j c => if j ∈ D.1 then Step.done none else
    Step.wait (commitOut j c)
      (exchangeResume (commitRest j (own j) (openings j) (derive j) (share j)))) _).symm
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp only [hi, ↓reduceIte, map_pure]
  · simp only [hi, ↓reduceIte, publicRoles, advance_seedGenSkeleton, map_eq_bind_pure_comp]
    rfl

private theorem commitSkeletonSteps_output (cs : C.Party → List Seed) (j : C.Party) :
    (commitSkeletonSteps D own openings derive share cs j).output = none := by
  unfold commitSkeletonSteps
  split_ifs <;> rfl

private theorem commitSkeletonSteps_isDone (cs : C.Party → List Seed) (j : C.Party) :
    (commitSkeletonSteps D own openings derive share cs j).isDone ↔ j ∈ D.1 := by
  unfold commitSkeletonSteps
  split_ifs with h <;> simp [Step.isDone, h]

private theorem revealSkeletonSteps_output (ib : C.Party → Mail C E) (j : C.Party) :
    (revealSkeletonSteps D own openings derive share ib j).output = none := by
  unfold revealSkeletonSteps
  split_ifs <;> rfl

private theorem revealSkeletonSteps_isDone (ib : C.Party → Mail C E) (j : C.Party) :
    (revealSkeletonSteps D own openings derive share ib j).isDone ↔ j ∈ D.1 ∨ Aborts (ib j) := by
  unfold revealSkeletonSteps
  split_ifs with h <;> simp [Step.isDone, h]

variable {openings derive} in
private theorem commitSkeletonSteps_outbox (openings' : C.Party → Mail C E → OracleComp (unifSpec + hs) (List Seed))
    (derive' : C.Party → Mail C E →
      OracleComp (unifSpec + hs) (Seed × (C.Term → Seed) × (C.Party → Seed)))
    (cs : C.Party → List Seed) (j : C.Party) :
    (commitSkeletonSteps D own openings derive share cs j).outbox =
        (commitSkeletonSteps D own openings' derive' share cs j).outbox ∧
      (commitSkeletonSteps D own openings derive share cs j).delivered =
        (commitSkeletonSteps D own openings' derive' share cs j).delivered := by
  unfold commitSkeletonSteps
  split_ifs <;> exact ⟨rfl, rfl⟩

variable {openings derive} in
private theorem revealSkeletonSteps_outbox (openings' : C.Party → Mail C E → OracleComp (unifSpec + hs) (List Seed))
    (derive' : C.Party → Mail C E →
      OracleComp (unifSpec + hs) (Seed × (C.Term → Seed) × (C.Party → Seed)))
    (ib : C.Party → Mail C E) (j : C.Party) :
    (revealSkeletonSteps D own openings derive share ib j).outbox =
        (revealSkeletonSteps D own openings' derive' share ib j).outbox ∧
      (revealSkeletonSteps D own openings derive share ib j).delivered =
        (revealSkeletonSteps D own openings' derive' share ib j).delivered := by
  unfold revealSkeletonSteps
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem resumeStep_commitSkeletonSteps (cs : C.Party → List Seed) (ib : C.Party → Mail C E) (j : C.Party) :
    resumeStep (publicRoles (hs := hs)) D j (ib j) (commitSkeletonSteps D own openings derive share cs j) =
      pure (revealSkeletonSteps D own openings derive share ib j) := by
  unfold commitSkeletonSteps revealSkeletonSteps
  by_cases hj : j ∈ D.1
  · simp only [hj, ↓reduceIte, true_or, resumeStep]
  · simp only [hj, ↓reduceIte, false_or, resumeStep, publicRoles, advance_commitRest]
    split_ifs <;> rfl

/-- An inbox of the reveal round with no abort frame holds the honest reveals. -/
private theorem honestReveals_of_not_aborts (ib : C.Party → Mail C E)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party)
    (h : ¬ Aborts (roundInbox D sent (revealSkeletonSteps D own openings derive share ib) j)) :
    HonestReveals D own j (roundInbox D sent (revealSkeletonSteps D own openings derive share ib) j) := by
  intro k hk hkj
  have hk' : ¬ (k ∈ D.1 ∨ Aborts (ib k)) := by
    rintro (h' | h')
    · exact hk h'
    · refine h (List.any_eq_true.2 ⟨k, List.mem_finRange k, ?_⟩)
      simp only [roundInbox, hk, ↓reduceIte, revealSkeletonSteps, h', or_true, delivered_done_none]
      rfl
  have hs : revealSkeletonSteps D own openings derive share ib k = .wait (revealOut k (own k))
      (exchangeResume (revealRest k (own k) (openings k) (derive k) (share k) (ib k))) := by
    unfold revealSkeletonSteps; simp only [hk', ↓reduceIte]
  simp only [roundInbox, hk, ↓reduceIte, hs, delivered_wait, revealOut, Ne.symm hkj, Msg.hashesOf]

end Stages

section Coupling

variable (D : Coalition C) (own : C.Party → Parts C)
  (share : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) →
    OracleComp (unifSpec + hs) (List Seed))

/-- Two skeleton seed generations whose openings and derivations agree on each inbox with the
honest reveals give one computation of the phase. -/
private theorem executePhase_seedGenSkeleton (A : NetAdversary hs C E) (fuel : ℕ) (state : A.State)
    (commitments : C.Party → OracleComp (unifSpec + hs) (List Seed))
    (openings openings' : C.Party → Mail C E → OracleComp (unifSpec + hs) (List Seed))
    (derive derive' : C.Party → Mail C E →
      OracleComp (unifSpec + hs) (Seed × (C.Term → Seed) × (C.Party → Seed)))
    (hopen : ∀ i, i ∉ D.1 → ∀ revealed, HonestReveals D own i revealed →
      openings i revealed = openings' i revealed)
    (hderive : ∀ i, i ∉ D.1 → ∀ revealed, HonestReveals D own i revealed →
      derive i revealed = derive' i revealed) :
    executePhase publicRoles D A fuel state (fun i =>
        seedGenSkeleton i (own i) (openings i) (derive i) (share i) (commitments i)) =
      executePhase publicRoles D A fuel state (fun i =>
        seedGenSkeleton i (own i) (openings' i) (derive' i) (share i) (commitments i)) := by
  let Rel : (C.Party → Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C))) →
      (C.Party → Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C))) → Prop := fun s s' =>
    s = s' ∨ (∃ cs, s = commitSkeletonSteps D own openings derive share cs ∧
        s' = commitSkeletonSteps D own openings' derive' share cs) ∨
      (∃ ib, s = revealSkeletonSteps D own openings derive share ib ∧
        s' = revealSkeletonSteps D own openings' derive' share ib)
  have out : ∀ s s', Rel s s' → (∀ i, (s i).output = (s' i).output) ∧
      ((∀ i, i ∉ D.1 → (s i).isDone) ↔ (∀ i, i ∉ D.1 → (s' i).isDone)) := by
    rintro s s' (rfl | ⟨cs, rfl, rfl⟩ | ⟨ib, rfl, rfl⟩)
    · exact ⟨fun _ => rfl, Iff.rfl⟩
    · simp only [commitSkeletonSteps_output, commitSkeletonSteps_isDone, implies_true, true_and]
    · simp only [revealSkeletonSteps_output, revealSkeletonSteps_isDone, implies_true, true_and]
  have round : ∀ s s', Rel s s' → ∀ state, ∃ (X : Type) (m : OracleComp (unifSpec + hs) X)
      (g g' : X → A.State × (C.Party → Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C))) ×
        (C.Party → C.Party → Option (Msg E))),
      stepRound publicRoles D A state s = g <$> m ∧ stepRound publicRoles D A state s' = g' <$> m ∧
        ∀ x, (g x).1 = (g' x).1 ∧ Rel (g x).2.1 (g' x).2.1 := by
    rintro s s' (rfl | ⟨cs, rfl, rfl⟩ | ⟨ib, rfl, rfl⟩) state
    · exact ⟨_, stepRound publicRoles D A state s, id, id, (id_map _).symm, (id_map _).symm,
        fun _ => ⟨rfl, Or.inl rfl⟩⟩
    · have hout : (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
          (commitSkeletonSteps D own openings derive share cs i).outbox c else none) =
          fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
            (commitSkeletonSteps D own openings' derive' share cs i).outbox c else none := by
        funext c i
        rw [(commitSkeletonSteps_outbox D own share openings' derive' cs i).1]
      have hin : ∀ sent, roundInbox D sent (commitSkeletonSteps D own openings derive share cs) =
          roundInbox D sent (commitSkeletonSteps D own openings' derive' share cs) := fun sent => by
        funext j k
        simp only [roundInbox, (commitSkeletonSteps_outbox D own share openings' derive' cs k).2]
      refine ⟨_, publicRoles.adversary (A.round state fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
          (commitSkeletonSteps D own openings derive share cs i).outbox c else none),
        fun x => (x.1, revealSkeletonSteps D own openings derive share
          (roundInbox D x.2 (commitSkeletonSteps D own openings derive share cs)), x.2),
        fun x => (x.1, revealSkeletonSteps D own openings' derive' share
          (roundInbox D x.2 (commitSkeletonSteps D own openings derive share cs)), x.2), ?_, ?_,
        fun x => ⟨rfl, Or.inr (Or.inr ⟨_, rfl, rfl⟩)⟩⟩
      · rw [stepRound_eq, map_eq_bind_pure_comp]
        refine bind_congr fun x => ?_
        simp only [resumeStep_commitSkeletonSteps, sequenceFin_pure, pure_bind, Function.comp_apply]
      · rw [stepRound_eq, map_eq_bind_pure_comp, ← hout]
        refine bind_congr fun x => ?_
        simp only [resumeStep_commitSkeletonSteps, sequenceFin_pure, pure_bind, Function.comp_apply, hin]
    · refine ⟨_, stepRound publicRoles D A state (revealSkeletonSteps D own openings derive share ib),
        id, id, (id_map _).symm, ?_, fun _ => ⟨rfl, Or.inl rfl⟩⟩
      rw [id_map, stepRound_eq, stepRound_eq]
      have hout : (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
          (revealSkeletonSteps D own openings derive share ib i).outbox c else none) =
          fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
            (revealSkeletonSteps D own openings' derive' share ib i).outbox c else none := by
        funext c i
        rw [(revealSkeletonSteps_outbox D own share openings' derive' ib i).1]
      rw [hout]
      refine bind_congr fun x => ?_
      have hin : roundInbox D x.2 (revealSkeletonSteps D own openings derive share ib) =
          roundInbox D x.2 (revealSkeletonSteps D own openings' derive' share ib) := by
        funext j k
        simp only [roundInbox, (revealSkeletonSteps_outbox D own share openings' derive' ib k).2]
      have hstep : ∀ j, resumeStep publicRoles D j
          (roundInbox D x.2 (revealSkeletonSteps D own openings' derive' share ib) j)
          (revealSkeletonSteps D own openings' derive' share ib j) =
          resumeStep publicRoles D j
            (roundInbox D x.2 (revealSkeletonSteps D own openings derive share ib) j)
            (revealSkeletonSteps D own openings derive share ib j) := fun j => by
        rw [← hin]
        by_cases hd : j ∈ D.1 ∨ Aborts (ib j)
        · have hs : revealSkeletonSteps D own openings derive share ib j = .done none := by
            unfold revealSkeletonSteps; simp only [hd, ↓reduceIte]
          have hs' : revealSkeletonSteps D own openings' derive' share ib j = .done none := by
            unfold revealSkeletonSteps; simp only [hd, ↓reduceIte]
          rw [hs, hs']
        · have hj : j ∉ D.1 := fun h => hd (Or.inl h)
          have hs : revealSkeletonSteps D own openings derive share ib j = .wait (revealOut j (own j))
              (exchangeResume (revealRest j (own j) (openings j) (derive j) (share j) (ib j))) :=
            by unfold revealSkeletonSteps; simp only [hd, ↓reduceIte]
          have hs' : revealSkeletonSteps D own openings' derive' share ib j =
              .wait (revealOut j (own j))
                (exchangeResume (revealRest j (own j) (openings' j) (derive' j) (share j) (ib j))) :=
            by unfold revealSkeletonSteps; simp only [hd, ↓reduceIte]
          rw [hs, hs']
          simp only [resumeStep, hj, ↓reduceIte, publicRoles, exchangeResume]
          split_ifs with ha
          · rfl
          · have honest := honestReveals_of_not_aborts D own openings derive share ib x.2 j ha
            unfold revealRest
            rw [hopen j hj _ honest, hderive j hj _ honest]
      simp only [hstep]
  unfold executePhase
  rw [startSteps_seedGenSkeleton, startSteps_seedGenSkeleton, bind_map_left, bind_map_left]
  exact bind_congr fun cs => executeRounds_coupled publicRoles D A Rel out round fuel state _ _
    (Or.inr (Or.inl ⟨cs, rfl, rfl⟩))

end Coupling

section Cached

variable {E : Type} (aes : Aes)

/-- With the hidden answers fixed, the rounds of the real and of the ideal seed generation are
one computation. -/
theorem seedPhaseCachedRounds : SeedPhaseCachedRounds C E aes := by
  intro D A own v0 state
  let cI := cachedImpl (C := C) (· ∈ idealHiddenCells D own) v0
  let hash := hiddenHash (romHash C aes) D
  let share : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) →
      OracleComp (unifSpec + StreamWorld HashSpec C) (List Seed) := fun i keys =>
    simulateQ cI (C.parties.mapM fun j => hash.sharedKeys .seedGen ((sharedTerms i j).map keys.2.1))
  let commitments : C.Party → OracleComp (unifSpec + StreamWorld HashSpec C) (List Seed) := fun i =>
    simulateQ cI (idealCommitments hash D (cachedPriv own v0) i (own i))
  have real : ∀ i, i ∉ D.1 →
      mapParty cI (seedGenGhostWith (E := E) hash i (own i)) =
        seedGenSkeleton i (own i)
          (fun revealed => simulateQ cI (C.parties.mapM fun j =>
            hash.commit .seedGen j i (Msg.hashesOf (revealed j))))
          (fun revealed => simulateQ cI (deriveKeys hash .seedGen i (viewOf i (own i) revealed)))
          (share i) (commitments i) := fun i hi => by
    rw [mapParty_seedGenGhostWith aes D own v0 hi]
    rfl
  have ideal : ∀ i, i ∉ D.1 →
      mapParty cI (seedGenIdeal (G := RealSpec) (E := E) hash D (cachedPriv own v0) i (own i)) =
        seedGenSkeleton i (own i)
          (fun revealed => simulateQ cI (idealOpens hash D (cachedPriv own v0) i revealed))
          (fun revealed => simulateQ cI
            (deriveKeysIdeal hash D (cachedPriv own v0) i (viewOf i (own i) revealed)))
          (share i) (commitments i) := fun i _ => by
    rw [mapParty_seedGenIdeal aes D own v0 i]
    rfl
  rw [executePhase_congr_honest publicRoles D (A.mapImpl cI) setupRounds state _ _ real,
    executePhase_congr_honest publicRoles D (A.mapImpl cI) setupRounds state _ _ ideal]
  exact executePhase_seedGenSkeleton D own share (A.mapImpl cI) setupRounds state commitments _ _ _ _
    (fun i hi revealed honest => simulateQ_cachedImpl_opens aes D own v0 hi revealed honest)
    (fun i hi revealed honest =>
      simulateQ_cachedImpl_deriveKeys_viewOf aes D own v0 hi revealed honest)

end Cached

end ThresholdLeanXmss.Dkg.SeedGeneration

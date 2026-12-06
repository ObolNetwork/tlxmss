module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.TailSteps

/-!
# The hops of `mpcEmulationHidden` for each step after a ceremony

The games of `mpcEmulationHidden` with the oracles `postImpl` of `main`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The hop of the runs -/

section RunsHop

variable [Field E] [Fintype E] [Algebra Bit E] (aes : Aes) (Th : HashInput → HashOutput)
  (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)

/-- With an allowed step after each ceremony, the real game and the emulated game on shadow seeds
differ in acceptance by at most `mpcRunsError`. -/
private theorem postRunsEmulate (check : CheckContract (romHash C aes) K mode F.Pub)
 (D : Coalition C) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out))
    (lifts : PostLifts post) :
    |streamAccepts (baseCache Th) ((·.1) <$> postGameRun (hiddenHash (romHash C aes) D) F
        mode D sessions K A.liftStreams post) -
      streamAccepts (baseCache Th) ((·.1) <$> postShadowRunFrom (hiddenHash (romHash C aes) D)
        F mode D sessions A.liftStreams post
        (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
        (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D))| ≤
      mpcRunsError F E sessions q :=
  postRunsEmulate_of_consistent aes Th K F mode sessions
    (inputContract (real := romHash C aes) (K := K) mode)
    (andContract (real := romHash C aes) (K := K) (romHash_streamsSettle aes) mode)
    (outContract (real := romHash C aes) (K := K) mode)
    (rerandContract (real := romHash C aes) (K := K) (romHash_streamsSettle aes) mode)
    check (openContract (real := romHash C aes) (K := K) mode)
    (publicContract (real := romHash C aes) (K := K) mode)
    (seedPhaseConsistent (C := C) (E := E) aes Th) D A q budget post lifts

end RunsHop

/-! ## The swap of the held values and a second fresh draw -/

section Swap

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
variable (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (F : MpcFamily C)
  (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)

/-- `resampled_swap` with the step `post` after each ceremony. -/
private theorem postResampled_swap {X : MpcAux (StreamWorld hs C) F}
    (A : MpcAdversary (StreamWorld hs C) F E X)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) (OracleComp (unifSpec + StreamWorld hs C))
        (C.Party → Option F.Out))
    (phase : OracleComp (unifSpec + StreamWorld hs C)
      (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool))
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → F.Request →
      OracleComp (unifSpec + StreamWorld hs C)
        (C.Party → PartyM (StreamWorld hs C) C E RealSpec F.Out))
    (w : World hs C) :
    (simulateQ worldImpl (postShadowRunFrom hash F mode D sessions A post
      (resampledPhase D phase) program)).run w =ᵈ
    (simulateQ worldImpl (postDealtRunFrom hash F mode D sessions A post
      (resampledPhase D phase) program)).run w := by
  have shadow : postShadowRunFrom hash F mode D sessions A post
      (resampledPhase D phase) program = phase >>= fun z =>
        liftComp (sampleSeeds (C := C)) _ >>= fun r => liftComp (samplePairKeys (C := C)) _ >>=
          fun s => liftComp (sampleSeeds (C := C)) _ >>= fun f =>
            liftComp (samplePairKeys (C := C)) _ >>= fun p =>
              postSwapRest hash F mode D sessions A post program z r s f p := by
    simp only [postShadowRunFrom, resampledPhase, bind_assoc, pure_bind, map_hiddenKeys_hiddenKeys]
    rfl
  have dealt : postDealtRunFrom hash F mode D sessions A post
      (resampledPhase D phase) program = phase >>= fun z =>
        liftComp (sampleSeeds (C := C)) _ >>= fun r => liftComp (samplePairKeys (C := C)) _ >>=
          fun s => liftComp (sampleSeeds (C := C)) _ >>= fun f =>
            liftComp (samplePairKeys (C := C)) _ >>= fun p =>
              postSwapRest hash F mode D sessions A post program z f p r s := by
    simp only [postDealtRunFrom, resampledPhase, bind_assoc, pure_bind, map_hiddenKeys_hiddenKeys]
    rfl
  rw [shadow, dealt, simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
  exact EvalDistEq.bind_right _ fun z => run_coins_swap _ _ z.2 _

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- With a second fresh draw in place of the held values, the game on shadow seeds and the game
with the emulated runs accept with one probability, for each step `post`. -/
private theorem postResampled_streamAccepts (cache : hs.QueryCache) {X : MpcAux (StreamWorld hs C) F}
    (A : MpcAdversary (StreamWorld hs C) F E X)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) (OracleComp (unifSpec + StreamWorld hs C))
        (C.Party → Option F.Out)) :
    streamAccepts cache ((·.1) <$> postShadowRunFrom hash F mode D sessions A post
        (resampledPhase D (seedPhase hash D A.net)) (emulatedSessionParties F hash K mode D)) =
      streamAccepts cache ((·.1) <$> postDealtRunFrom hash F mode D sessions A post
        (resampledPhase D (seedPhase hash D A.net))
        (emulatedSessionParties F hash K mode D)) := by
  have law : (simulateQ worldImpl ((·.1) <$> postShadowRunFrom hash F mode D sessions
      A post (resampledPhase D (seedPhase hash D A.net))
      (emulatedSessionParties F hash K mode D))).run' (cache, ∅) =ᵈ
      (simulateQ worldImpl ((·.1) <$> postDealtRunFrom hash F mode D sessions A post
        (resampledPhase D (seedPhase hash D A.net))
        (emulatedSessionParties F hash K mode D))).run' (cache, ∅) := by
    simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
    exact (postResampled_swap hash F mode D sessions A post _ _ _).map _
  rw [streamAccepts_eq_world, streamAccepts_eq_world, law.prEvent_eq]

end Swap

/-! ## The count of the calls after the seed generation -/

section Count

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

variable {F} in
/-- **Counted step after a ceremony.** The step preserves the count of kept sessions and makes no
query to a seed generation cell. -/
def PostCounted {σ α : Type}
    (post : SessionState F σ α → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F σ α) (OracleComp (unifSpec + StreamWorld HashSpec C))
        (C.Party → Option F.Out)) : Prop :=
  ∀ s tree kept s', s'.held.kept = (tree, kept) :: s.held.kept →
    IsQueryBoundP ((post s tree kept).run s')
        (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 ∧
      ∀ out ∈ support ((post s tree kept).run s'), out.2.held.kept.length = s'.held.kept.length

/-- An allowed step preserves the count for a ceremony request and the corresponding decrease in
potential. -/
private theorem postRequest_seedGenStep {E α : Type} (sep : F.Separated) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C))
        0)
    (step : ℕ) (hr : ∀ state sent, IsQueryBoundP (A.round state sent)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) step)
    (post : SessionState F A.State α → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.State α) (OracleComp (unifSpec + StreamWorld HashSpec C))
        (C.Party → Option F.Out))
    (counted : PostCounted post) (tree : F.Request) (s : SessionState F A.State α) :
    ∃ c ≤ (sessions - s.held.kept.length) * ((F.fuel mode + 1) * step),
      IsQueryBoundP ((postRequest publicRoles (hiddenHash (romHash C aes) D) F mode D
          sessions program noMonitor A post tree).run s)
        (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) c ∧
      ∀ out ∈ support ((postRequest publicRoles (hiddenHash (romHash C aes) D) F mode D
          sessions program noMonitor A post tree).run s),
        (sessions - out.2.held.kept.length) * ((F.fuel mode + 1) * step) ≤
          (sessions - s.held.kept.length) * ((F.fuel mode + 1) * step) - c := by
  simp only [postRequest, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases h : s.held.kept.length < sessions
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, sessions - s.held.kept.length = k + 1 :=
      ⟨sessions - s.held.kept.length - 1, by omega⟩
    refine ⟨(F.fuel mode + 1) * step, ?_, ?_, fun out hout => ?_⟩
    · rw [hk]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    · refine (isQueryBoundP_bind (sessionRequest_seedGenCount aes D F sep mode sessions
        program hprogram hparties A step hr tree s) fun p hp => (counted s tree p.1 p.2
          (sessionRequest_keptCons _ F mode D sessions program _ A tree s h p hp)).1).mono
        (by omega)
    · rw [mem_support_bind_iff] at hout
      obtain ⟨p, hp, hout⟩ := hout
      have hlen := (counted s tree p.1 p.2
        (sessionRequest_keptCons _ F mode D sessions program _ A tree s h p hp)).2 out hout
      have hp' := sessionRequest_kept (hiddenHash (romHash C aes) D) F mode D sessions
        program noMonitor A tree s h p hp
      have hk' : sessions - (s.held.kept.length + 1) = k := by omega
      rw [hlen, hp', hk', hk, Nat.add_one_mul k, Nat.add_sub_cancel]
  · simp only [h, ↓reduceIte, StateT.run_pure, Prod.mk.eta, bind_pure]
    refine ⟨0, Nat.zero_le _, sessionRequest_bound_of_not_lt (hiddenHash (romHash C aes) D)
      F mode D sessions program noMonitor A tree s h _, fun out hout => ?_⟩
    rw [sessionRequest_state_of_not_lt (hiddenHash (romHash C aes) D) F mode D
      sessions program noMonitor A tree s h out hout]
    omega

/-- `mpcImpl_seedGenStep (sep := sep)` with an allowed step `post` after each ceremony. -/
private theorem postImpl_seedGenStep {X : MpcAux (StreamWorld HashSpec C) F} (sep : F.Separated)
    (A : MpcAdversary (StreamWorld HashSpec C) F E X)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C))
        0)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) (OracleComp (unifSpec + StreamWorld HashSpec C))
        (C.Party → Option F.Out))
    (counted : PostCounted post)
    (step answer : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.net.round state sent)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) step)
    (hanswer : ∀ held state x, IsQueryBoundP (X.answer held state x)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) answer)
    (Φ : SessionState F A.net.State X.State → ℕ)
    (hΦ : ∀ s, Φ s = (sessions - s.held.kept.length) * ((F.fuel mode + 1) * step))
    (t : ((unifSpec + StreamWorld HashSpec C) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State) :
    ∃ c ≤ Φ s + ((if IsMpcMainHash (StreamWorld HashSpec C) F X A.net.State t then 1 else 0) +
        if IsMpcAuxQuery (StreamWorld HashSpec C) F X A.net.State t then answer else 0),
      IsQueryBoundP ((postImpl publicRoles (hiddenHash (romHash C aes) D) F mode D
          sessions program noMonitor A post t).run s)
        (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) c ∧
      ∀ out ∈ support ((postImpl publicRoles (hiddenHash (romHash C aes) D) F mode D
          sessions program noMonitor A post t).run s),
        Φ out.2 ≤ Φ s + ((if IsMpcMainHash (StreamWorld HashSpec C) F X A.net.State t then 1 else 0) +
          if IsMpcAuxQuery (StreamWorld HashSpec C) F X A.net.State t then answer else 0) - c := by
  have old := mpcImpl_seedGenStep (sep := sep) aes D F mode sessions A program hprogram hparties
    step answer hr hanswer Φ hΦ
  rcases t with t | ((tree | x) | t)
  · exact old (.inl t) s
  · obtain ⟨c, hc, h₁, h₂⟩ := postRequest_seedGenStep (sep := sep) aes D F mode sessions A.net
      program hprogram hparties step hr post counted tree s
    refine ⟨c, ?_, h₁, fun out hout => ?_⟩
    · simp only [IsMpcMainHash, IsMpcAuxQuery, hΦ]
      simpa using hc
    · simp only [IsMpcMainHash, IsMpcAuxQuery, hΦ]
      simpa using h₂ out hout
  · exact old (.inr (.inl (.inr x))) s
  · exact old (.inr (.inr t)) s

end Count

section Tails

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (aes : Aes) (K : Constants C E)
  (D : Coalition C) (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)

/-- `emulatedMain_seedGenCount` with an allowed step `post` after each ceremony. -/
private theorem postMain_seedGenCount {X : MpcAux HashSpec F} (sep : F.Separated) (A : MpcAdversary HashSpec F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out))
    (counted : PostCounted post) (step main asked answer : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hmain : IsQueryBoundP A.main (IsMpcMainHash HashSpec F X A.net.State) main)
    (hasked : IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F X A.net.State) asked)
    (hanswer : ∀ held state x, IsQueryBoundP (X.answer held state x) (IsNetHash HashSpec) answer)
    (dealer seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (s : SessionState F A.liftStreams.net.State X.liftStreams.State) :
    IsQueryBoundP ((simulateQ (postImpl publicRoles (hiddenHash (romHash C aes) D) F
        mode D sessions (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D dealer seeds keys) noMonitor A.liftStreams post) A.liftStreams.main).run s)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      ((sessions - s.held.kept.length) * ((F.fuel mode + 1) * step) + main +
        asked * answer) :=
  isQueryBoundP_simulateQ_run_potential _ _ _ _ answer
    (fun s => (sessions - s.held.kept.length) * ((F.fuel mode + 1) * step))
    (postImpl_seedGenStep (sep := sep) aes D F mode sessions A.liftStreams _
      (fun session tree => emulatedSessionParties_seedGenFree aes D K F mode dealer seeds
        keys session tree)
      (fun session tree => emulatedSessionParties_parties_seedGenFree K aes D F mode
        dealer seeds keys session tree) post counted step answer
      (fun state sent => liftStreams_netHash_bound (hround state sent))
      (fun held state x => liftStreams_netHash_bound (hanswer held state x)) _ fun _ => rfl)
    A.liftStreams.main main asked s (liftStreams_mainHash_bound A hmain)
    (liftStreams_auxQuery_bound A hasked)

/-- The rest of the game on shadow seeds with the step `post` after the result `z` of the seed
generation. -/
private def postShadowRest {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out))
    (z : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  (·.1) <$> postShadowRunFrom (hiddenHash (romHash C aes) D) F mode D sessions
    A.liftStreams post (pure z) (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D)

/-- The rest of the game with the emulated runs with the step `post` after the result `z` of the
seed generation. -/
private def postDealtRest {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out))
    (z : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  (·.1) <$> postDealtRunFrom (hiddenHash (romHash C aes) D) F mode D sessions
    A.liftStreams post (pure z) (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D)

attribute [local irreducible] sampleSeeds samplePairKeys in
/-- The count of `postShadowRest`. -/
private theorem postShadowRest_seedGenCount {X : MpcAux HashSpec F} (sep : F.Separated) (A : MpcAdversary HashSpec F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out))
    (counted : PostCounted post) (step main asked answer : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hmain : IsQueryBoundP A.main (IsMpcMainHash HashSpec F X A.net.State) main)
    (hasked : IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F X A.net.State) asked)
    (hanswer : ∀ held state x, IsQueryBoundP (X.answer held state x) (IsNetHash HashSpec) answer)
    (z : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    IsQueryBoundP (postShadowRest aes K D F mode sessions A post z)
      (WorldCounted (hs := HashSpec) (SeedGenCell C))
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) := by
  obtain ⟨state, keys, ok⟩ := z
  unfold postShadowRest postShadowRunFrom
  rw [isQueryBoundP_map_iff, pure_bind]
  refine (isQueryBoundP_bind (n := 0)
    (m := sessions * (F.fuel mode + 1) * step + main + asked * answer)
    (liftComp_seedGenFree _) fun fresh _ => (isQueryBoundP_bind (n := 0)
      (m := sessions * (F.fuel mode + 1) * step + main + asked * answer)
      (liftComp_seedGenFree _) fun pairs _ => ?_).mono (by omega)).mono (by omega)
  exact (postMain_seedGenCount (sep := sep) aes K D F mode sessions A post counted step main asked
    answer hround hmain hasked hanswer _ _ _ _).mono
      (le_of_eq (by simp [seedGenState, Nat.mul_assoc]))

attribute [local irreducible] sampleSeeds samplePairKeys in
/-- The count of `postDealtRest`. -/
private theorem postDealtRest_seedGenCount {X : MpcAux HashSpec F} (sep : F.Separated) (A : MpcAdversary HashSpec F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out))
    (counted : PostCounted post) (step main asked answer : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hmain : IsQueryBoundP A.main (IsMpcMainHash HashSpec F X A.net.State) main)
    (hasked : IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F X A.net.State) asked)
    (hanswer : ∀ held state x, IsQueryBoundP (X.answer held state x) (IsNetHash HashSpec) answer)
    (z : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    IsQueryBoundP (postDealtRest aes K D F mode sessions A post z)
      (WorldCounted (hs := HashSpec) (SeedGenCell C))
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) := by
  obtain ⟨state, keys, ok⟩ := z
  unfold postDealtRest postDealtRunFrom
  rw [isQueryBoundP_map_iff, pure_bind]
  refine (isQueryBoundP_bind (n := 0)
    (m := sessions * (F.fuel mode + 1) * step + main + asked * answer)
    (liftComp_seedGenFree _) fun fresh _ => (isQueryBoundP_bind (n := 0)
      (m := sessions * (F.fuel mode + 1) * step + main + asked * answer)
      (liftComp_seedGenFree _) fun pairs _ => ?_).mono (by omega)).mono (by omega)
  exact (postMain_seedGenCount (sep := sep) aes K D F mode sessions A post counted step main asked
    answer hround hmain hasked hanswer _ _ _ _).mono
      (le_of_eq (by simp [seedGenState, Nat.mul_assoc]))

end Tails

/-! ## The hop of the seeds and the emulation -/

section Emulation

variable {C : Committee} {E : Type} [Field E] [Fintype E] [Algebra Bit E] (aes : Aes)
  (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
  (sessions : ℕ)

-- Keeping the continuations folded avoids evaluating seed samplers during definitional equality checks.
attribute [local irreducible] postShadowRest postDealtRest in
omit [Fintype E] in
/-- With an allowed step after each ceremony, the shadow seed game and the emulated game differ in
acceptance by at most `seedSwapError`. -/
private theorem postSeedsHop (sep : F.Separated) (phase : SeedPhaseResamples C E aes Th) (D : Coalition C)
    {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out))
    (counted : PostCounted post) :
    |streamAccepts (baseCache Th) ((·.1) <$> postShadowRunFrom (hiddenHash (romHash C aes) D)
        F mode D sessions A.liftStreams post
        (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
        (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D)) -
      streamAccepts (baseCache Th) ((·.1) <$> postDealtRunFrom (hiddenHash (romHash C aes) D)
        F mode D sessions A.liftStreams post
        (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
        (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D))| ≤
      seedSwapError C q := by
  obtain ⟨start, step, main, asked, answer, hsum, hstart, hstep, hmain, hasked, hanswer⟩ := budget
  have rounds : mpcRounds F mode sessions * step =
      (setupRounds + 1) * step + sessions * (F.fuel mode + 1) * step := by
    unfold mpcRounds
    ring
  have hq : start + (setupRounds + 1) * step +
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) ≤ q := by
    omega
  have shadowBind : ∀ phase', (·.1) <$> postShadowRunFrom (hiddenHash (romHash C aes) D) F
      mode D sessions A.liftStreams post phase'
      (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D) =
      phase' >>= postShadowRest aes K D F mode sessions A post := fun phase' => by
    unfold postShadowRest
    rw [postShadowRunFrom_eq_bind, map_bind]
  have dealtBind : ∀ phase', (·.1) <$> postDealtRunFrom (hiddenHash (romHash C aes) D) F
      mode D sessions A.liftStreams post phase'
      (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D) =
      phase' >>= postDealtRest aes K D F mode sessions A post := fun phase' => by
    unfold postDealtRest
    rw [postDealtRunFrom_eq_bind, map_bind]
  have shadow : |streamAccepts (baseCache Th)
        (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net >>=
          postShadowRest aes K D F mode sessions A post) -
      streamAccepts (baseCache Th)
        (resampledPhase D (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net) >>=
          postShadowRest aes K D F mode sessions A post)| ≤ seedGenHashError C q :=
    phase D A.net start step _ q hq hstart hstep _
      (postShadowRest_seedGenCount (sep := sep) aes K D F mode sessions A post counted step main
        asked answer hstep hmain hasked hanswer)
  have dealt : |streamAccepts (baseCache Th)
        (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net >>=
          postDealtRest aes K D F mode sessions A post) -
      streamAccepts (baseCache Th)
        (resampledPhase D (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net) >>=
          postDealtRest aes K D F mode sessions A post)| ≤ seedGenHashError C q :=
    phase D A.net start step _ q hq hstart hstep _
      (postDealtRest_seedGenCount (sep := sep) aes K D F mode sessions A post counted step main
        asked answer hstep hmain hasked hanswer)
  have swap := postResampled_streamAccepts (hiddenHash (romHash C aes) D) F mode D
    sessions K (baseCache Th) A.liftStreams post
  rw [shadowBind, dealtBind] at swap
  rw [shadowBind, dealtBind]
  unfold seedSwapError
  rw [abs_le] at shadow dealt ⊢
  constructor <;> linarith [shadow.1, shadow.2, dealt.1, dealt.2]

/-- With an allowed step after each ceremony, the real and emulated games differ in acceptance by
at most `mpcEmulationError`. -/
theorem postEmulation (sep : F.Separated) (check : CheckContract (romHash C aes) K mode F.Pub)
    (phase : SeedPhaseResamples C E aes Th)
    (D : Coalition C) {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out))
    (lifts : PostLifts post) (counted : PostCounted post) :
    |streamAccepts (baseCache Th) ((·.1) <$> postGameRun (hiddenHash (romHash C aes) D) F
        mode D sessions K A.liftStreams post) -
      streamAccepts (baseCache Th) ((·.1) <$> postDealtRunFrom (hiddenHash (romHash C aes) D)
        F mode D sessions A.liftStreams post
        (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
        (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D))| ≤
      mpcEmulationError F E sessions q := by
  have h₁ := postRunsEmulate aes Th K F mode sessions check D A q budget post
    lifts
  have h₂ := postSeedsHop (sep := sep) aes Th K F mode sessions phase D A q budget post counted
  unfold mpcEmulationError
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end Emulation

end ThresholdLeanXmss.Mpc

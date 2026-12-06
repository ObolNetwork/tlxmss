module

public import ThresholdLeanXmssTest.Dkg.SoloVote

/-!
# The singleton completes seed generation

All three exchanges deliver the operator's own message.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {E : Type} (aes : Aes)
abbrev SeedLiveQueries.H := (byteWorld (C := single) aes).emulatedHash noCoalition

open SeedLiveQueries (H)
abbrev SeedLiveQueries.net (E : Type) := liftNet (honestNet : NetAdversary HashSpec single E)

open SeedLiveQueries (net)

theorem uncharged {ι α : Type} {hs : OracleSpec ι} (oa : OracleComp hs α) :
    ExactCalls (fun _ => 0) oa 0 := PFunctor.FreeM.Path.charge_const_zero oa

private theorem localOK {ι α : Type} {hs : OracleSpec ι} (oa : OracleComp (unifSpec + hs) α) :
    Solo (fun _ => 0) (localStep (E := E) (C := single) oa) 0 0 (fun _ => True) :=
  solo_local oa (uncharged _) (fun _ _ => trivial)

private theorem singleOthers (P : single.Party → Prop) : ∀ j, j ≠ onlyOperator → P j :=
  fun j h => False.elim (h (only_eq j))

private theorem commit_live (own : Parts single) :
    Solo (fun _ => 0) (commitRevealEcho (E := E) (G := RealSpec) (H aes) .seedGen onlyOperator own)
      0 3 (fun _ => True) := by
  unfold commitRevealEcho
  refine (localOK _).bind (m := 0) (s := 3) fun commitments _ => ?_
  refine (solo_exchange _ (by simp [Msg.isAbort])).bind (m := 0) (s := 2) fun committed _ => ?_
  refine (solo_exchange _ (by simp [Msg.isAbort])).bind (m := 0) (s := 1) fun revealed _ => ?_
  refine (localOK _).bind (m := 0) (s := 1) fun opens _ => ?_
  unfold require
  rw [ite_eq_left (singleOthers _), pure_bind]
  refine (localOK _).bind (m := 0) (s := 1) fun keys _ => ?_
  refine (localOK _).bind (m := 0) (s := 1) fun shared _ => ?_
  refine (solo_exchange _ (by simp [Msg.isAbort])).bind (m := 0) (s := 0) fun received _ => ?_
  rw [ite_eq_left (singleOthers _), pure_bind]
  exact solo_pure _ trivial

/-- The actual seed operator returns keys after three exchanges on every singleton trace. -/
theorem seedParty_live (own : Parts single) :
    Solo (fun _ => 0) (seedGenWith (E := E) (G := RealSpec) (H aes) onlyOperator own)
      0 3 (fun _ => True) := by
  unfold seedGenWith
  exact (commit_live aes own).bind (m := 0) (s := 0) fun _ _ => solo_pure _ trivial

private theorem honestZero : HonestTracks (fun _ => 0) (fun _ => 0) (byteWorld (C := single) aes).roles := by
  intro β oa P h s
  refine (tracks_state_simulate _ (fun _ _ => uncharged _) oa s).weaken ?_
  rintro z _ ⟨p,ho,rfl⟩
  rw [← ho]
  exact h p

abbrev SeedLiveQueries.St (E : Type) := Step (StreamWorld HashSpec single) single E RealSpec (Tsig.Keys single)

open SeedLiveQueries (St)
abbrev SeedLiveQueries.P0 (r : ℕ) (o : Option (Tsig.Keys single)) (_ : ℕ) (t : ℕ) : Prop :=
  o.isSome = true ∧ t = r

open SeedLiveQueries (P0)

private theorem initialSteps (parts : single.Party → Parts single) (s : TableState single) :
    Tracks (fun _ => 0) ((startSteps (byteWorld aes).roles noCoalition fun i =>
      seedGenWith (E := E) (G := RealSpec) (H aes) i (parts i)).run s)
      fun z _ => stopPost (fun _ => 0) (P0 3) (z.1 onlyOperator) 0 := by
  simp only [startSteps, sequence_single, noCoalition, Finset.notMem_empty, ite_false,
    StateT.run_bind, StateT.run_pure]
  refine Tracks.bind (honestZero aes _ _ (advancePost _ _ (seedParty_live (E := E) aes _)) _) ?_
  rintro ⟨st,u⟩ k hk
  refine tracks_pure _ (stop_shift hk ?_)
  rintro _ _ _ ⟨a,rfl,_,hr,_⟩
  exact ⟨rfl,hr⟩

private theorem firstRound (steps : single.Party → St E) (state : Unit) (s : TableState single)
    (h : stopPost (fun _ => 0) (P0 3) (steps onlyOperator) 0) :
    Tracks (fun _ => 0) ((stepRound (byteWorld aes).roles noCoalition (net E) state steps).run s)
      fun z _ => stopPost (fun _ => 0) (P0 2) (z.1.2.1 onlyOperator) 0 := by
  cases hw : steps onlyOperator with
  | done a =>
    rw [hw] at h
    exact False.elim (by have := h.2; contradiction)
  | call t => exact t.elim
  | wait out f =>
    rw [hw] at h
    refine (nextRound (byteWorld aes).roles (honestZero aes) (net E) (fun _ _ _ => uncharged _)
      state s steps hw _ (advancePost _ _ h)).weaken ?_
    intro z k hk
    refine stop_shift hk ?_
    intro o n r ⟨ho,hr⟩
    exact ⟨ho,by omega⟩

/-- Programming the table after the first exchange still yields a live seed key on every path. -/
theorem seedGen_live (p : PublicParam) (keys : single.Party → Option (Tsig.Keys single))
    (state : Unit) (s : TableState single) :
    Tracks (fun _ => 0) ((seedGenEmulation (byteWorld aes) noCoalition p keys (net E) state).run s)
      fun z _ => (z.1.2 onlyOperator).isSome = true := by
  simp only [seedGenEmulation, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind]
  refine Tracks.bind (uncharged _) ?_
  rintro ⟨parts,st⟩ _ _
  refine Tracks.bind (initialSteps aes parts st) ?_
  rintro ⟨steps,st'⟩ _ hi
  refine Tracks.bind (firstRound aes steps state st' hi) ?_
  rintro ⟨⟨stNet,steps',sent⟩,st''⟩ _ h1
  refine Tracks.bind (uncharged _) ?_
  rintro ⟨high,sth⟩ _ _
  refine executeRounds_single (byteWorld aes).roles (honestZero aes) (net E) (fun _ _ _ => uncharged _)
    stream_answers (setupRounds - 1) stNet steps' _ (fun o _ => o.isSome = true) ?_
  refine stop_shift h1 ?_
  rintro _ _ _ ⟨ho,rfl⟩
  exact ⟨ho, by decide⟩

/-- The singleton enters its first ceremony with a committed operator key and an empty history. -/
theorem setup_live (pub : TopPublic single) (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest))
    (s : TableState single) :
    Tracks (fun _ => 0) ((forgerSetupTop (byteWorld aes) noCoalition (net E) pub bottom).run s)
      fun z _ => ∃ key, z.1.2.2.1 onlyOperator = some key ∧
        z.1.2.2.2.held.keys onlyOperator = some key ∧ z.1.2.2.2.held.kept = [] := by
  simp only [forgerSetupTop, StateT.run_bind, StateT.run_pure]
  refine Tracks.bind (uncharged _) ?_
  rintro ⟨state,st⟩ _ _
  refine Tracks.bind (seedGen_live aes _ _ state st) ?_
  rintro ⟨⟨state',keys⟩,st'⟩ _ hk
  obtain ⟨key,he⟩ := Option.isSome_iff_exists.mp hk
  refine Tracks.bind (vote_single (byteWorld aes).roles (honestZero aes) (net E)
    (fun _ _ _ => uncharged _) st' state' _ _ (by rw [he]; rfl) 0 (uncharged _)) ?_
  rintro ⟨⟨_,ok⟩,_⟩ _ ⟨rfl,_⟩
  exact tracks_pure _ ⟨key,by simpa only [committed,ite_true] using he,
    by simpa only [ceremonySeedState,committed,ite_true] using he,rfl⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

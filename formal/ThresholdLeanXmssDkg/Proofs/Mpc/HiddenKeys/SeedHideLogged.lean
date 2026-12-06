module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.SeedHideRoute

/-!
# The log of the network adversary holds the answered stream cells

An invariant of the state of the network adversary and of the byte table holds after a phase and a
vote in the byte world, when each round of the adversary and each honest computation keeps it.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} (aes : Aes)

section Walk

variable (Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop) (D : Coalition C)
  (net : NetAdversary (StreamWorld HashSpec C) C E) (Inv : net.State → KeyState C → Prop)
  (hadv : ∀ st sent (s : KeyState C), Inv st s →
    ∀ z ∈ support ((simulateQ (byteKeyImpl aes) (net.round st sent)).run s), Inv z.1.1 z.2)
  (hhon : ∀ {α : Type} (Q : α → Prop) (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α),
    Reach Pl Q oa → ∀ st (s : KeyState C), Inv st s →
      ∀ z ∈ support ((simulateQ (byteKeyImpl aes) oa).run s), Inv st z.2 ∧ Q z.1)

include hadv hhon

private theorem stepRound_inv {β : Type} (st : net.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec β) (h : ∀ j, StepOk Pl (steps j))
    (s : KeyState C) (hs : Inv st s) :
    ∀ z ∈ support ((simulateQ (byteKeyImpl aes) (stepRound publicRoles D net st steps)).run s),
      Inv z.1.1 z.2 ∧ ∀ j, StepOk Pl (z.1.2.1 j) := by
  intro z hz
  unfold stepRound at hz
  simp only [publicRoles, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion,
    exists_prop, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨z1, hz1, z2, hz2, rfl⟩ := hz
  have h1 := hadv st _ s hs z1 hz1
  refine hhon (fun steps' => ∀ j, StepOk Pl (steps' j)) _ ?_ z1.1.1 z1.2 h1 z2 hz2
  refine sequenceFin_reach (fun _ => StepOk Pl) _ fun j => ?_
  rcases hj : steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · exact reach_pure trivial
  · by_cases hD : j ∈ D.1
    · simp only [hD, ite_true]
      exact reach_pure trivial
    · simp only [hD, ite_false]
      have hr := h j
      rw [hj] at hr
      exact advance_reach _ (hr _)
  · exact reach_pure trivial

private theorem executeRounds_inv {β : Type} :
    ∀ (fuel : ℕ) (st : net.State) (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec β),
      (∀ j, StepOk Pl (steps j)) → ∀ (s : KeyState C), Inv st s →
        ∀ z ∈ support ((simulateQ (byteKeyImpl aes) (executeRounds publicRoles D net fuel st steps)).run s),
          Inv z.1.1 z.2
  | 0, st, steps, _, s, hs, z, hz => by
      simp only [executeRounds, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact hs
  | fuel + 1, st, steps, h, s, hs, z, hz => by
      simp only [executeRounds] at hz
      split_ifs at hz
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hs
      · simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
        obtain ⟨z1, hz1, hz⟩ := hz
        obtain ⟨hi, hok⟩ := stepRound_inv aes Pl D net Inv hadv hhon st steps h s hs z1 hz1
        exact executeRounds_inv fuel z1.1.1 z1.1.2.1 hok z1.2 hi z hz

private theorem executePhase_inv {β : Type} (fuel : ℕ) (st : net.State)
    (program : C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec β)
    (hp : ∀ i, i ∉ D.1 → POk Pl (program i)) (s : KeyState C) (hs : Inv st s) :
    ∀ z ∈ support ((simulateQ (byteKeyImpl aes) (executePhase publicRoles D net fuel st program)).run s),
      Inv z.1.1 z.2 := by
  intro z hz
  unfold executePhase startSteps at hz
  simp only [publicRoles, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion,
    exists_prop] at hz
  obtain ⟨z1, hz1, hz⟩ := hz
  obtain ⟨hi, hok⟩ := hhon (fun steps => ∀ j, StepOk Pl (steps j)) _
    (sequenceFin_reach (fun _ => StepOk Pl) _ fun i => by
      by_cases hD : i ∈ D.1
      · simp only [hD, ite_true]
        exact reach_pure trivial
      · simp only [hD, ite_false]
        exact advance_reach _ (hp i hD)) st s hs z1 hz1
  exact executeRounds_inv aes Pl D net Inv hadv hhon fuel st z1.1 hok z1.2 hi z hz

private theorem voteRound_inv (st : net.State)
    (vote : C.Party → Option (OracleComp (unifSpec + StreamWorld HashSpec C) Seed))
    (hv : ∀ j x, vote j = some x → Reach Pl (fun _ => True) x) (s : KeyState C) (hs : Inv st s) :
    ∀ z ∈ support ((simulateQ (byteKeyImpl aes) (voteRound publicRoles D net st vote)).run s),
      Inv z.1.1 z.2 := by
  intro z hz
  unfold voteRound at hz
  simp only [publicRoles, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion,
    exists_prop, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨z1, hz1, z2, hz2, rfl⟩ := hz
  refine hadv st _ z1.2 (hhon (fun _ => True) _ ?_ st s hs z1 hz1).1 z2 hz2
  refine reach_mono (fun _ h => h) (fun _ _ => trivial) _
    (sequenceFin_reach (fun _ _ => True) _ fun j => ?_)
  rcases hj : vote j with _ | x
  · exact reach_pure trivial
  · dsimp only
    split_ifs
    · exact reach_pure trivial
    · exact reach_map _ (hv j x hj) fun _ _ => trivial

end Walk

section Logged

/-- A log accounts for the answered stream cells when membership in the log agrees with presence
in the cache. -/
private def StreamLogged (l : List HashInput) (h : HashSpec.QueryCache) : Prop :=
  ∀ k, h (streamCell (C := C) k) ≠ none ↔ streamCell (C := C) k ∈ l

private theorem streamLogged_query {l : List HashInput} {c : HashSpec.QueryCache} (x : HashInput)
    (z : HashSpec.Range x × HashSpec.QueryCache) (hz : z ∈ support ((HashSpec.randomOracle x).run c))
    (h : StreamLogged (C := C) l c) : StreamLogged (C := C) (x :: l) z.2 := fun k => by
  constructor
  · intro hk
    rcases randomOracle_run_new x c z hz _ hk with e | e
    · rw [e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((h k).1 e)
  · intro hk
    rcases List.mem_cons.1 hk with e | e
    · rw [e, (randomOracle_run_support x c z hz).1]
      simp
    · rw [(randomOracle_run_support x c z hz).2 _ ((h k).2 e)]
      exact (h k).2 e

private theorem streamLogged_query_of_ne {l : List HashInput} {c : HashSpec.QueryCache} (x : HashInput)
    (z : HashSpec.Range x × HashSpec.QueryCache) (hz : z ∈ support ((HashSpec.randomOracle x).run c))
    (hx : ∀ k, x ≠ streamCell (C := C) k) (h : StreamLogged (C := C) l c) :
    StreamLogged (C := C) l z.2 := fun k => by
  constructor
  · intro hk
    rcases randomOracle_run_new x c z hz _ hk with e | e
    · exact absurd e.symm (hx k)
    · exact (h k).1 e
  · intro hk
    rw [(randomOracle_run_support x c z hz).2 _ ((h k).2 hk)]
    exact (h k).2 hk

/-- An honest computation keeps the answered stream cells. -/
private theorem streamLogged_honest {α : Type} (Q : α → Prop)
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : Reach (KeyQuery (fun _ => False) (fun _ => zeroSeed)) Q oa) (l : List HashInput)
    (s : KeyState C) (hs : StreamLogged (C := C) l s.hash) :
    ∀ z ∈ support ((simulateQ (byteKeyImpl aes) oa).run s), StreamLogged (C := C) l z.2.hash ∧ Q z.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, h⟩
  | query_bind t k ih =>
    obtain ⟨ht, hk⟩ := h
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨z1, hz1, hz⟩ := hz
    rcases t with m | x | x
    · have hs1 : z1.2 = s := by
        simp only [byteKeyImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff, exists_prop] at hz1
        obtain ⟨_, _, rfl⟩ := hz1
        rfl
      exact ih z1.1 (hk z1.1) z1.2 (hs1 ▸ hs) z hz
    · simp only [byteKeyImpl, keyHashStep, StateT.run_mk, support_map, Set.mem_image] at hz1
      obtain ⟨r, hr, rfl⟩ := hz1
      exact ih r.1 (hk r.1) _ (streamLogged_query_of_ne x r hr ht hs) z hz
    · exact (ht.1 : False).elim

/-- A round of the network adversary with the log keeps the answered stream cells, with the new
log. -/
private theorem streamLogged_adversary {β : Type} (oa : OracleComp (unifSpec + HashSpec) β) :
    ∀ (l : List HashInput) (s : KeyState C), StreamLogged (C := C) l s.hash →
      ∀ z ∈ support ((simulateQ (byteKeyImpl aes)
          (Dkg.liftStreams (C := C) ((simulateQ logImpl oa).run l))).run s),
        StreamLogged (C := C) z.1.2 z.2.hash := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro l s hs z hz
    simp only [simulateQ_pure, StateT.run_pure, Dkg.liftStreams, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact hs
  | query_bind t k ih =>
    intro l s hs z hz
    rcases t with m | x
    · simp only [Dkg.liftStreams, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
        OracleQuery.input_query, id_map, StateT.run_bind, logImpl, StateT.run_lift, bind_assoc,
        pure_bind, simulateQ_HasQuery_query, support_bind, Set.mem_iUnion,
        exists_prop] at hz
      obtain ⟨z1, hz1, hz⟩ := hz
      have hs1 : z1.2 = s := by
        simp only [byteKeyImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff, exists_prop] at hz1
        obtain ⟨_, _, rfl⟩ := hz1
        rfl
      exact ih z1.1 l z1.2 (hs1 ▸ hs) z hz
    · simp only [Dkg.liftStreams, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
        OracleQuery.input_query, id_map, StateT.run_bind, logImpl, StateT.run_mk, bind_map_left,
        simulateQ_HasQuery_query, support_bind, Set.mem_iUnion,
        exists_prop] at hz
      obtain ⟨z1, hz1, hz⟩ := hz
      simp only [byteKeyImpl, keyHashStep, StateT.run_mk, support_map, Set.mem_image] at hz1
      obtain ⟨r, hr, rfl⟩ := hz1
      exact ih r.1 (x :: l) _ (streamLogged_query x r hr hs) z hz

variable (Th : HashInput → HashOutput)

private theorem support_run_map {α β : Type} (f : α → β)
    (m : OracleComp (unifSpec + StreamWorld HashSpec C) α) (s : KeyState C) (w : β × KeyState C)
    (hw : w ∈ support ((simulateQ (byteKeyImpl aes) (f <$> m)).run s)) :
    ∃ w' ∈ support ((simulateQ (byteKeyImpl aes) m).run s), w = (f w'.1, w'.2) := by
  rw [simulateQ_map, StateT.run_map, support_map] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  exact ⟨w', hw', rfl⟩

/-- After seed generation, the adversary's byte query log accounts for all answered stream
cells. -/
theorem seedPhaseLogged (D : Coalition C) (net : NetAdversary HashSpec C E) :
    SeedPhaseLogged aes Th D net := by
  intro z hz
  have hadv : ∀ (st : (liftNet (logNet net)).State) sent (s : KeyState C),
      StreamLogged (C := C) st.2 s.hash →
      ∀ w ∈ support ((simulateQ (byteKeyImpl aes) ((liftNet (logNet net)).round st sent)).run s),
        StreamLogged (C := C) w.1.1.2 w.2.hash := by
    intro st sent s hs w hw
    have e : (liftNet (logNet net)).round st sent = (fun r => ((r.1.1, r.2), r.1.2)) <$>
        Dkg.liftStreams (C := C) ((simulateQ logImpl (net.round st.1 sent)).run st.2) := by
      simp only [liftNet, logNet, Dkg.liftStreams, simulateQ_map]
    rw [e] at hw
    obtain ⟨w', hw', rfl⟩ := support_run_map aes _ _ s w hw
    exact streamLogged_adversary aes _ st.2 s hs w' hw'
  have hhon : ∀ {α : Type} (Q : α → Prop) (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α),
      Reach (KeyQuery (fun _ => False) (fun _ => zeroSeed)) Q oa →
      ∀ (st : (liftNet (logNet net)).State) (s : KeyState C), StreamLogged (C := C) st.2 s.hash →
        ∀ w ∈ support ((simulateQ (byteKeyImpl aes) oa).run s),
          StreamLogged (C := C) st.2 w.2.hash ∧ Q w.1 :=
    fun Q oa h st s hs w hw => streamLogged_honest aes Q oa h st.2 s hs w hw
  have h0 : StreamLogged (C := C) [] (KeyState.init (baseCache Th) : KeyState C).hash := fun k =>
    ⟨fun h => absurd (baseCache_streamKeyInput Th k) h, fun h => absurd h List.not_mem_nil⟩
  unfold seedPhase at hz
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop,
    simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨z1, hz1, z2, hz2, z3, hz3, rfl⟩ := hz
  have h1 := streamLogged_adversary aes net.start [] _ h0 z1 hz1
  have h2 := executePhase_inv aes (KeyQuery (fun _ => False) (fun _ => zeroSeed)) D
    (liftNet (logNet net)) (fun st s => StreamLogged (C := C) st.2 s.hash) hadv hhon setupRounds
    z1.1 _ (fun i _ => seedGen_ok aes (fun _ => False) (fun _ => zeroSeed) D i) z1.2 h1 z2 hz2
  exact voteRound_inv aes (KeyQuery (fun _ => False) (fun _ => zeroSeed)) D
    (liftNet (logNet net)) (fun st s => StreamLogged (C := C) st.2 s.hash) hadv hhon z2.1.1 _
    (fun j x hx => by
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact reach_setupCall aes (fun _ => False) (fun _ => zeroSeed) (.voteSeed _) _ rfl)
    z2.2 h2 z3 hz3

end Logged

end ThresholdLeanXmss.Mpc

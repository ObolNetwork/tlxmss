module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningRounds

/-!
# Honest query budgets after commitment

The reveal round checks openings from corrupt senders. The echo round makes no late target call.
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

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C) (before : HashSpec.QueryCache)

/-- A call of the base world at a target input. -/
def CoupleOpenBaseQuery (target : HashInput → Prop) : (unifSpec + HashSpec).Domain → Prop
  | .inr x => target x
  | .inl _ => False

/-- A call of the base world at a target input stays a call at a target input. -/
theorem coupleOpen_isQueryBoundP_liftStreams_base (target : HashInput → Prop) {α : Type}
    (oa : OracleComp (unifSpec + HashSpec) α) (k : ℕ)
    (h : IsQueryBoundP oa (CoupleOpenBaseQuery target) k) :
    IsQueryBoundP (liftStreams (C := C) oa) (CoupleOpenTargetQuery target) k := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure a => simp [liftStreams]
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold liftStreams at ih ⊢
    rw [simulateQ_query_bind]
    rcases t with n | x
    · simp only [CoupleOpenBaseQuery, ↓reduceIte] at h
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨.inl id, fun u => by
        simpa [CoupleOpenTargetQuery] using ih u k (h.2 u)⟩
    · by_cases hx : target x
      · simp only [CoupleOpenBaseQuery, hx, ↓reduceIte] at h
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨.inr (h.1.resolve_left (not_not.2 trivial)),
          fun u => by simpa [CoupleOpenTargetQuery, hx] using ih u (k - 1) (h.2 u)⟩
      · simp only [CoupleOpenBaseQuery, hx, ↓reduceIte] at h
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨.inl hx, fun u => by
          simpa [CoupleOpenTargetQuery, hx] using ih u k (h.2 u)⟩

/-- One call of the base world at a target input only if its input is one. -/
theorem coupleOpen_isQueryBoundP_base_query (target : HashInput → Prop) (x : HashInput) (k : ℕ)
    (hk : target x → 0 < k) :
    IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + HashSpec)
      (Sum.inr x : (unifSpec + HashSpec).Domain)) : OracleComp (unifSpec + HashSpec) _)
      (CoupleOpenBaseQuery target) k := by
  rw [isQueryBoundP_query_iff]
  exact hk

/-- An honest commit call is one hash call. -/
private theorem coupleOpen_isQueryBoundP_commit (target : HashInput → Prop) (phase : Phase) (j i : C.Party)
    (r : List Seed) :
    IsQueryBoundP (((byteWorld (C := C) aes).emulatedHash D).commit phase j i r)
      (CoupleOpenTargetQuery target) 1 := by
  show IsQueryBoundP ((hiddenHash (romHash C aes) D).commit phase j i r) _ _
  refine coupleOpen_isQueryBoundP_liftStreams_base target _ 1 ?_
  simp only [romHash, Hash.ofBytes, isQueryBoundP_map_iff]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  exact coupleOpen_isQueryBoundP_base_query target _ 1 fun _ => Nat.one_pos

/-- An honest commit call with an honest sender is no call at a late target. -/
theorem coupleOpen_isQueryBoundP_commit_honest (hn : C.n ≤ 256) (j i : C.Party) (hj : j ∉ D.1)
    (r : List Seed) :
    IsQueryBoundP (((byteWorld (C := C) aes).emulatedHash D).commit .seedGen j i r)
      (CoupleOpenTargetQuery (CoupleOpenLateTarget D before)) 0 := by
  show IsQueryBoundP ((hiddenHash (romHash C aes) D).commit .seedGen j i r) _ _
  refine coupleOpen_isQueryBoundP_liftStreams_base _ _ 0 ?_
  simp only [romHash, Hash.ofBytes, isQueryBoundP_map_iff]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  refine coupleOpen_isQueryBoundP_base_query _ _ 0 fun h => ?_
  obtain ⟨⟨j', hj', i', -, r', hr⟩, -⟩ := h
  rw [decodeCommit_eq_none .seedGen j' i' _ fun r'' e => ?_] at hr
  · cases hr
  · have he := setupBytes_injective (C := C) hn (show setupBytes (.commit .seedGen j i r) =
      setupBytes (.commit .seedGen j' i' r'') from e)
    injection he with _ hjj
    exact hj (hjj ▸ hj')

/-- No input of a derive call is a late target. -/
private theorem coupleOpen_isQueryBoundP_derive (kind : KeyKind) (parts : List Seed) :
    IsQueryBoundP (((byteWorld (C := C) aes).emulatedHash D).derive .seedGen kind parts)
      (CoupleOpenTargetQuery (CoupleOpenLateTarget D before)) 0 :=
  by
  show IsQueryBoundP ((hiddenHash (romHash C aes) D).derive .seedGen kind parts) _ _
  refine coupleOpen_isQueryBoundP_liftStreams_base _ _ 0 ?_
  simp only [romHash, Hash.ofBytes, isQueryBoundP_map_iff]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  refine coupleOpen_isQueryBoundP_base_query _ _ 0 fun h => ?_
  obtain ⟨⟨j, -, i, -, r, hr⟩, -⟩ := h
  rw [decodeCommit_eq_none .seedGen j i _ fun r' e => ?_] at hr
  · cases hr
  · exact commitBytes_ne_deriveBytes j i r' kind parts e.symm

/-- No input of a call on shared keys is a late target. -/
private theorem coupleOpen_isQueryBoundP_sharedKeys (hn : C.n ≤ 256) (keys : List Seed) :
    IsQueryBoundP (((byteWorld (C := C) aes).emulatedHash D).sharedKeys .seedGen keys)
      (CoupleOpenTargetQuery (CoupleOpenLateTarget D before)) 0 :=
  by
  show IsQueryBoundP ((hiddenHash (romHash C aes) D).sharedKeys .seedGen keys) _ _
  refine coupleOpen_isQueryBoundP_liftStreams_base _ _ 0 ?_
  simp only [romHash, Hash.ofBytes, isQueryBoundP_map_iff]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  refine coupleOpen_isQueryBoundP_base_query _ _ 0 fun h => ?_
  obtain ⟨⟨j, -, i, -, r, hr⟩, -⟩ := h
  rw [decodeCommit_eq_none .seedGen j i _ fun r' e => ?_] at hr
  · cases hr
  · cases setupBytes_injective (C := C) hn (show setupBytes (.sharedKeys .seedGen keys) =
      setupBytes (.commit .seedGen j i r') from e)

/-- The derivation of the keys makes no call at a late target. -/
private theorem coupleOpen_isQueryBoundP_deriveKeys (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeys ((byteWorld (C := C) aes).emulatedHash D) .seedGen i view)
      (CoupleOpenTargetQuery (CoupleOpenLateTarget D before)) 0 := by
  unfold deriveKeys
  refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_bind_zero _ _
    (isQueryBoundP_mapM_zero _ (fun T => ?_) _) fun _ => isQueryBoundP_bind_zero _ _
      (isQueryBoundP_mapM_zero _ (fun j => ?_) _) fun _ => isQueryBoundP_pure _ _ _
  · exact coupleOpen_isQueryBoundP_derive aes D before _ _
  · split_ifs
    · exact coupleOpen_isQueryBoundP_derive aes D before _ _
    · exact isQueryBoundP_pure _ _ _
  · split
    · exact isQueryBoundP_pure _ _ _
    · exact coupleOpen_isQueryBoundP_derive aes D before _ _

/-- The computation of the hashes of the shared keys makes no call at a late target. -/
private theorem coupleOpen_isQueryBoundP_sharedQueries (hn : C.n ≤ 256) (i : C.Party)
    (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    IsQueryBoundP (sharedQueries ((byteWorld (C := C) aes).emulatedHash D) .seedGen i keys)
      (CoupleOpenTargetQuery (CoupleOpenLateTarget D before)) 0 :=
  isQueryBoundP_mapM_zero _ (fun _ => coupleOpen_isQueryBoundP_sharedKeys aes D before hn _) _

/-- Advancing a pure local result gives a finished step. -/
theorem coupleOpen_advance_pure {α : Type} (a : Option α) :
    advance (pure a : OracleComp (PartySpec (StreamWorld HashSpec C) C E RealSpec) _) =
      pure (.done a) := rfl

private theorem coupleOpen_sum_parties_mem :
    (C.parties.map fun j => if j ∈ D.1 then 1 else 0).sum = D.1.card := by
  rw [Committee.parties, ← Fin.sum_univ_def, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_id]

/-- The honest operator's final step stores its keys after the echo check. -/
def coupleOpenKeys (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C) :=
  pure ⟨halfOf 0 keys.1, keys.2.1, keys.2.2⟩

/-- Each corrupt sender contributes at most one late target call in the reveal round. The echo
round makes none. -/
private theorem coupleOpenBudget_reveal (hn : C.n ≤ 256) (i : C.Party) (own : Parts C)
    (committed : Mail C E) (outbox : Mail C E) :
    CoupleOpenBudget (CoupleOpenLateTarget D before) [D.1.card, 0]
      (.wait outbox (exchangeResume fun revealed =>
        ThresholdLeanXmss.Dkg.setupRest ((byteWorld (C := C) aes).emulatedHash D) .seedGen i own
          committed revealed >>= coupleOpenKeys)) := by
  intro inbox
  unfold exchangeResume
  split_ifs
  · exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by
      rw [coupleOpen_advance_pure, support_pure, Set.mem_singleton_iff] at hst
      subst hst
      exact coupleOpenBudget_done _ _ _⟩
  rw [advance_setupRest]
  refine ⟨?_, fun st hst => ?_⟩
  · rw [← Nat.add_zero D.1.card]
    refine isQueryBoundP_bind ?_ fun opens _ => ?_
    · have h := isQueryBoundP_mapM_sum (p := CoupleOpenTargetQuery (CoupleOpenLateTarget D before))
        (fun j =>
        ((byteWorld (C := C) aes).emulatedHash D).commit .seedGen j i (Msg.hashesOf (inbox j)))
        (fun j => if j ∈ D.1 then 1 else 0) (fun j => by
          split_ifs with hj
          · exact coupleOpen_isQueryBoundP_commit aes D (CoupleOpenLateTarget D before) .seedGen j i _
          · exact coupleOpen_isQueryBoundP_commit_honest aes D before hn j i hj _) C.parties
      rw [coupleOpen_sum_parties_mem] at h
      exact h
    · split_ifs
      · exact isQueryBoundP_bind_zero _ _ (coupleOpen_isQueryBoundP_deriveKeys aes D before i _)
          fun keys => isQueryBoundP_bind_zero _ _
            (coupleOpen_isQueryBoundP_sharedQueries aes D before hn i keys)
            fun _ => isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
  · simp only [mem_support_bind_iff] at hst
    obtain ⟨opens, -, hst⟩ := hst
    split_ifs at hst
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hst
      obtain ⟨keys, -, shared, -, rfl⟩ := hst
      intro received
      refine ⟨?_, fun _ _ => trivial⟩
      unfold exchangeResume
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · rw [advance_require_bind]
        split_ifs
        · exact isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_pure _ _ _
    · simp only [support_pure, Set.mem_singleton_iff] at hst
      subst hst
      exact coupleOpenBudget_done _ _ _

/-- The commit round makes no late target call and leaves the reveal budget for the next round. -/
private theorem coupleOpenBudget_startSteps (hn : C.n ≤ 256) (parts : C.Party → Parts C)
    (s : TableState C) :
    ∀ z ∈ support ((startSteps (byteWorld (C := C) aes).roles D fun i =>
      (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))).run s),
      ∀ j, CoupleOpenBudget (CoupleOpenLateTarget D before) [0, D.1.card, 0] (z.1 j) := by
  intro z hz
  refine (sequenceFin_post (Inv := fun _ => True) _ (fun i s _ z hz => ⟨trivial, ?_⟩) s trivial
    z hz).2
  split_ifs at hz with hi
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact coupleOpenBudget_done _ _ _
  have hsg : (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) =
      commitRevealEcho ((byteWorld (C := C) aes).emulatedHash D) .seedGen i (parts i) >>=
        coupleOpenKeys := rfl
  simp only [] at hz
  rw [hsg, advance_setup_start] at hz
  simp only [ForgerWorld.roles, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, -, rfl⟩ := hz
  intro committed
  unfold exchangeResume
  split_ifs
  · exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by
      rw [coupleOpen_advance_pure, support_pure, Set.mem_singleton_iff] at hst
      subst hst
      exact coupleOpenBudget_done _ _ _⟩
  rw [advance_setup_reveal]
  refine ⟨isQueryBoundP_pure _ _ _, fun st hst => ?_⟩
  rw [support_pure, Set.mem_singleton_iff] at hst
  subst hst
  exact coupleOpenBudget_reveal aes D before hn i (parts i) committed _

/-- Each step of an honest operator at the end of `setupPrefix` makes at most `d` calls at a
late target in the round of the reveals and none in the round of the echoes. -/
theorem coupleOpenBudget_setupPrefix (hn : C.n ≤ 256)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (s : TableState C) :
    ∀ z ∈ support ((setupPrefix aes D A).run s),
      ∀ j, CoupleOpenBudget (CoupleOpenLateTarget D before) [D.1.card, 0] (z.1.2.1.2.1 j) := by
  intro z hz
  unfold setupPrefix at hz
  simp only [byteWorld_honest_liftComp, StateT.run_bind, mem_support_bind_iff, StateT.run_lift,
    StateT.run_get, StateT.run_pure, support_pure, Set.mem_singleton_iff, bind_assoc, pure_bind]
    at hz
  obtain ⟨x, -, x1, -, x2, hx2, x3, hx3, rfl⟩ := hz
  exact coupleOpenBudget_stepRound aes D _ A 0 [D.1.card, 0] x.1 x2.1
    (coupleOpenBudget_startSteps aes D before hn x1 x.2 x2 hx2) x2.2 x3 hx3

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

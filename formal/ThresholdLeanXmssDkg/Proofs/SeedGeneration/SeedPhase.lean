module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.MainOracleRelation

/-!
# The seed phase in the proof world

The seed generation and its vote with the hidden streams call no stream oracle, so they keep the
cache of the streams.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## Calls and results of the seed generation -/

section Reach

variable {κ : Type} {spec : OracleSpec κ} {Pq : κ → Prop}

/-- Each result of a computation with `Reach` has its property. -/
theorem reach_support {Pl : (PartySpec (StreamWorld hs C) C E RealSpec).Domain → Prop} {α : Type}
    {Q : α → Prop} (oa : OracleComp (PartySpec (StreamWorld hs C) C E RealSpec) α)
    (h : Reach Pl Q oa) : ∀ a ∈ support oa, Q a := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro a ha
    simp only [support_pure, Set.mem_singleton_iff] at ha
    subst ha
    exact h
  | query_bind t k ih =>
    intro a ha
    obtain ⟨_, hk⟩ := h
    obtain ⟨u, _, hu⟩ := (mem_support_bind_iff _ _ _).1 ha
    exact ih u (hk u) a hu

/-- The results of `mapM` are related to the list at each position. -/
theorem reach_mapM_forall₂ {α β : Type} {R : α → β → Prop} (f : α → OracleComp spec β)
    (hf : ∀ a, Reach Pq (R a) (f a)) : ∀ l : List α, Reach Pq (List.Forall₂ R l) (l.mapM f)
  | [] => by
    rw [List.mapM_nil]
    exact reach_pure List.Forall₂.nil
  | a :: l => by
    rw [List.mapM_cons]
    exact reach_bind _ _ (hf a) fun b hb => reach_bind _ _ (reach_mapM_forall₂ f hf l)
      fun bs hbs => reach_pure (List.Forall₂.cons hb hbs)

end Reach

/-- Related lists have related entries at each index within the first list. -/
theorem forall₂_getD {α β : Type} {R : α → β → Prop} {d : β} :
    ∀ {l : List α} {z : List β}, List.Forall₂ R l z → ∀ k (h : k < l.length), R l[k] (z.getD k d)
  | _, _, .nil, k, h => absurd h (by simp)
  | _ :: _, _ :: _, .cons hab _, 0, _ => by simpa using hab
  | _ :: _, _ :: _, .cons _ h, k + 1, hk => by
    simpa using forall₂_getD h k (by simpa using hk)

/-- Coins call no stream oracle. -/
private theorem reach_liftComp_coins (win : ℕ → Prop) {β : Type} (x : ProbComp β) :
    Reach (StreamIn hs win) (fun _ => True) (liftComp x (unifSpec + StreamWorld hs C)) := by
  induction x using OracleComp.inductionOn with
  | pure b =>
    rw [liftComp_pure]
    exact reach_pure trivial
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query]
    have hq : ((OracleSpec.query t).cont <$> liftM (OracleSpec.query (OracleSpec.query t).input) :
        OracleComp (unifSpec + StreamWorld hs C) _) =
        OracleComp.lift (OracleSpec.query (spec := unifSpec + StreamWorld hs C) (Sum.inl t)) :=
      rfl
    rw [hq]
    exact ⟨fun x e => (by cases e), fun u => ih u⟩

section PartyReach

variable {Pl : (unifSpec + hs).Domain → Prop}

/-- A guard preserves a reachability property if the property covers both failure and the
continuation. -/
theorem reach_require_bind {α : Type} {Q : Option α → Prop} (c : Prop)
    (f : Unit → PartyM hs C E RealSpec α) (hnone : Q none)
    (hf : Reach (PartyQuery C E Pl) Q (f ()).run) :
    Reach (PartyQuery C E Pl) Q (require c >>= f).run := by
  refine reach_optionT_bind (Q := fun _ => True) _ _ ?_ hnone fun _ _ => hf
  unfold require
  split_ifs
  · exact reach_pure fun _ _ => trivial
  · exact reach_pure fun _ e => by cases e

end PartyReach

/-- **Shape of derived keys**. Operator `i` has the zero seed at each term it does not hold and
the zero pair key at itself. -/
def DerivedShaped (i : C.Party) (k : Seed × (C.Term → Seed) × (C.Party → Seed)) : Prop :=
  (∀ T, i ∉ C.holders T → k.2.1 T = zeroSeed) ∧ k.2.2 i = zeroSeed

variable (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (win : ℕ → Prop)

/-- `deriveKeys` with the hidden streams calls no stream oracle, and its keys have the shape. -/
private theorem reach_deriveKeys (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    Reach (StreamIn hs win) (DerivedShaped i) (deriveKeys (hiddenHash real D) phase i view) := by
  unfold deriveKeys
  dsimp only
  split_ifs <;> refine reach_bind (Q := fun _ => True) _ _
    (by first | exact reach_liftStreams win _ | exact reach_pure trivial) fun parameter _ => ?_
  all_goals
    refine reach_bind _ _ (reach_mapM_forall₂ (R := fun T s => i ∉ C.holders T → s = zeroSeed) _
      (fun T => ?_) C.terms) fun term hterm => ?_
    · split_ifs with h
      · exact reach_mono (fun _ h => h) (fun _ _ h' => absurd h h') _ (reach_liftStreams win _)
      · exact reach_pure fun _ => rfl
    refine reach_bind _ _ (reach_mapM_forall₂ (R := fun j s => j = i → s = zeroSeed) _
      (fun j => ?_) C.parties) fun pair hpair => ?_
    · split_ifs with h
      · exact reach_pure fun _ => rfl
      · exact reach_mono (fun _ h => h) (fun _ _ e => absurd e h) _ (reach_liftStreams win _)
    refine reach_pure ⟨fun T hT => ?_, ?_⟩
    · have mem : T ∈ C.terms := by simp [Committee.terms]
      have hk := forall₂_getD (d := zeroSeed) hterm (C.terms.idxOf T) (List.idxOf_lt_length_of_mem mem)
      rw [List.getElem_idxOf] at hk
      exact hk hT
    · have hk := forall₂_getD (d := zeroSeed) hpair i.val (by simp [Committee.parties])
      exact hk (by simp [Committee.parties])

/-- The setup with commit, reveal and echo calls no stream oracle, and its keys have the shape. -/
private theorem reach_commitRevealEcho (phase : Phase) (i : C.Party) (own : Parts C) :
    Reach (PartyQuery C E (StreamIn hs win)) (fun o => ∀ k, o = some k → DerivedShaped i k)
      (commitRevealEcho (E := E) (G := RealSpec) (hiddenHash real D) phase i own).run := by
  unfold commitRevealEcho
  refine reach_localStep_bind _ _ (reach_mapM _ (fun j => reach_liftStreams win _) _)
    fun commitments _ => ?_
  refine reach_exchange_bind _ _ (fun _ h => by cases h) fun committed => ?_
  refine reach_exchange_bind _ _ (fun _ h => by cases h) fun revealed => ?_
  refine reach_localStep_bind _ _ (reach_mapM _ (fun j => reach_liftStreams win _) _)
    fun opens _ => ?_
  refine reach_require_bind _ _ (fun _ h => by cases h) ?_
  refine reach_localStep_bind _ _ (reach_deriveKeys real D win phase i _) fun keys hkeys => ?_
  refine reach_localStep_bind _ _ (reach_mapM _ (fun j => reach_liftStreams win _) _)
    fun shared _ => ?_
  refine reach_exchange_bind _ _ (fun _ h => by cases h) fun received => ?_
  refine reach_require_bind _ _ (fun _ h => by cases h) ?_
  exact reach_pure fun k e => by cases e; exact hkeys

/-- **Shape of stored keys**. Operator `i` has the zero seed at each term it does not hold and
the zero pair key at itself. -/
def KeyShaped (i : C.Party) (k : Tsig.Keys C) : Prop :=
  (∀ T, i ∉ C.holders T → k.seed T = zeroSeed) ∧ k.pairKey i = zeroSeed

/-- The seed generation with the hidden streams calls no stream oracle, and its keys have the
shape. -/
theorem reach_seedGen (i : C.Party) :
    Reach (PartyQuery C E (StreamIn hs win)) (fun o => ∀ k, o = some k → KeyShaped i k)
      (seedGen (E := E) (G := RealSpec) (hiddenHash real D) i).run := by
  unfold seedGen seedGenWith
  refine reach_localStep_bind _ _ (reach_liftComp_coins win _) fun own _ => ?_
  refine reach_optionT_bind _ _ (reach_commitRevealEcho real D win .seedGen i own)
    (fun _ h => by cases h) fun k hk => ?_
  obtain ⟨parameter, seed, pairKey⟩ := k
  exact reach_pure fun k' e => by cases e; exact hk

/-! ## The seed phase in the proof world -/

section World

variable [∀ t, SampleableType (hs.Range t)]

/-- A map keeps each cached stream input that its computation keeps. -/
private theorem keepsOutside_map {α β : Type} {x : OracleComp (unifSpec + StreamWorld hs C) α}
    (h : KeepsOutside win x) (f : α → β) : KeepsOutside win (f <$> x) := by
  intro w z hz
  rw [map_eq_bind_pure_comp] at hz
  exact keepsOutside_bind win h (fun a => keepsOutside_pure win _) w z hz

/-- A phase keeps each cached stream input outside `win` when the program of each honest
operator keeps them. -/
theorem executePhase_keeps {α : Type} (net₀ : NetAdversary hs C E) (fuel : ℕ)
    (state : net₀.State) (program : C.Party → PartyM (StreamWorld hs C) C E RealSpec α)
    (h : ∀ i, i ∉ D.1 → PartyKeeps win (program i).run) :
    StateKeeps win (executePhase worldRoles D (liftNet net₀) fuel state program)
      fun _ => True := by
  unfold executePhase startSteps
  refine stateKeeps_bind (sequenceFin_keeps win (fun _ => StepKeeps win) _ fun i => ?_)
    fun steps hs => executeRounds_keeps win D net₀ fuel state steps hs
  by_cases hD : i ∈ D.1
  · simp only [hD, ite_true]
    exact stateKeeps_pure trivial
  · simp only [hD, ite_false]
    exact advance_keeps win _ (h i hD)

/-- A vote round keeps each cached stream input outside `win` when each vote keeps them. -/
private theorem voteRound_keeps (net₀ : NetAdversary hs C E) (state : net₀.State)
    (vote : C.Party → Option (OracleComp (unifSpec + StreamWorld hs C) Seed))
    (h : ∀ j hashed, vote j = some hashed → KeepsOutside win hashed) :
    StateKeeps win (voteRound worldRoles D (liftNet net₀) state vote) fun _ => True := by
  unfold voteRound
  refine stateKeeps_bind (sequenceFin_keeps win (fun _ _ => True) _ fun j => ?_)
    fun honest _ => ?_
  · rcases hj : vote j with _ | hashed
    · exact stateKeeps_pure trivial
    · dsimp only
      split_ifs
      · exact stateKeeps_pure trivial
      · exact fun w z hz => ⟨keepsOutside_map win (h j hashed hj) _ w z hz, trivial⟩
  · refine stateKeeps_bind (stateKeeps_liftStreams win _) fun out _ => ?_
    obtain ⟨_, _⟩ := out
    exact stateKeeps_pure trivial

/-- The seed generation and its vote with the hidden streams keep each cached stream input. -/
private theorem seedPhase_keeps (A : NetAdversary hs C E) :
    KeepsOutside win (seedPhase (E := E) (hiddenHash real D) D (liftNet A)) := by
  unfold seedPhase
  refine keepsOutside_bind win (keepsOutside_liftStreams win _) fun state => ?_
  refine keepsOutside_bind win ?_ fun r => ?_
  · intro w z hz
    rw [ThresholdLeanXmss.Dkg.simulateQ_executePhase, publicRoles_through] at hz
    exact (executePhase_keeps D win A setupRounds state _
      (fun i _ => partyKeeps_of_reach _ (reach_seedGen real D win i)) w z hz).1
  · obtain ⟨state, keys⟩ := r
    refine keepsOutside_bind win ?_ fun r => ?_
    · intro w z hz
      rw [ThresholdLeanXmss.Dkg.simulateQ_voteRound, publicRoles_through] at hz
      refine (voteRound_keeps D win A state _ (fun j hashed hj => ?_) w z hz).1
      obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 hj
      exact keepsOutside_liftStreams win _
    · obtain ⟨state, ok⟩ := r
      exact keepsOutside_pure win _

/-- The seed phase keeps the cache of the streams. So the world after the seed phase has no
cached stream input when the start world has none. -/
theorem seedPhase_streams (A : NetAdversary hs C E) (w : World hs C)
    (z : (A.State × (C.Party → Option (Tsig.Keys C)) × Bool) × World hs C)
    (hz : z ∈ support ((simulateQ worldImpl
      (seedPhase (E := E) (hiddenHash real D) D (liftNet A))).run w)) :
    z.2.2 = w.2 := by
  refine QueryCache.ext fun x => ?_
  exact seedPhase_keeps real D (fun _ => False) A w z hz x id

omit [∀ t, SampleableType (hs.Range t)] in
/-- Each output of the seed phase with the hidden streams has the shape of `deriveKeys`, and so
have its kept keys. -/
theorem seedPhase_shaped (A : NetAdversary hs C E)
    (z : A.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hz : z ∈ support (seedPhase (E := E) (hiddenHash real D) D (liftNet A))) :
    KeysShaped D (committed z.2.2 z.2.1) := by
  unfold seedPhase at hz
  obtain ⟨state, _, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨⟨state', keys⟩, hkeys, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨⟨state'', ok⟩, _, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  have e : z ∈ support (pure (state'', keys, ok) :
      OracleComp (unifSpec + StreamWorld hs C) (A.State × (C.Party → Option (Tsig.Keys C)) × Bool)) :=
    hz
  simp only [support_pure, Set.mem_singleton_iff] at e
  subst e
  intro i k hi hk
  have hk' : keys i = some k := by
    unfold committed at hk
    split_ifs at hk
    exact hk
  exact executePhase_out D (liftNet A) setupRounds state _ (fun i k => KeyShaped i k)
    (fun j _ st hst => advance_stepOut _ _ (reach_support _ (reach_seedGen real D (fun _ => False) j))
      st hst) _ hkeys i k hk'

end World

end ThresholdLeanXmss.Dkg.SeedGeneration

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CompleteSeed
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CorrectDealer

/-!
# The honest ceremony and the dealer tree

On each path with the completeness invariant, the kept tree of the honest ceremony is the dealer
tree on the game keys, read after the ceremony.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes digestEquiv Lanes4)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-! ## Distances from the laws of events -/

section Distance

/-- Two computations with one probability of each event are at distance 0. -/
private theorem measureTVDist_eq_zero_of_prEvent {β : Type} [MeasurableSpace β] (mx my : ProbComp β)
    (h : ∀ p : β → Prop, Pr{let x ← mx}[p x] = Pr{let y ← my}[p y]) : measureTVDist mx my = 0 := by
  have e := measureETVDist_map_le_prEvent_of_agree mx my id (fun _ => False)
    (fun p => by simpa using h p) (by simp)
  simp only [id_map] at e
  rw [measureTVDist_eq_toReal_measureETVDist, nonpos_iff_eq_zero.1 (e.trans (by simp))]
  rfl

/-- The two parts of the result of one computation are within the probability that they differ. -/
private theorem measureTVDist_fst_snd_le {β : Type} [MeasurableSpace β] (mx : ProbComp (β × β)) :
    measureTVDist (Prod.fst <$> mx) (Prod.snd <$> mx) ≤ (Pr{let z ← mx}[z.1 ≠ z.2]).toReal := by
  have e := measureETVDist_map_le_prEvent_of_agree mx (Prod.swap <$> mx) Prod.fst
    (fun z => z.1 ≠ z.2)
    (fun p => by
      rw [prEvent_map]
      have hf : (fun z : β × β => p z ∧ ¬z.1 ≠ z.2) =
          fun z => p z.swap ∧ ¬z.swap.1 ≠ z.swap.2 := by
        funext z
        apply propext
        obtain ⟨a, b⟩ := z
        simp only [Prod.swap_prod_mk, ne_eq, not_not]
        constructor
        · rintro ⟨hp, rfl⟩
          exact ⟨hp, rfl⟩
        · rintro ⟨hp, rfl⟩
          exact ⟨hp, rfl⟩
      exact congrArg (fun f => Pr{let z ← mx}[f z]) hf)
    (by
      rw [prEvent_map]
      have hf : (fun z : β × β => z.swap.1 ≠ z.swap.2) = fun z => z.1 ≠ z.2 := by
        funext z
        exact propext ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
      exact le_of_eq (congrArg (fun f => Pr{let z ← mx}[f z]) hf))
  rw [Functor.map_map] at e
  rw [measureTVDist_eq_toReal_measureETVDist]
  exact ENNReal.toReal_mono (prEvent_ne_top _) e

end Distance

/-! ## Laws that read only some cells -/

section Cells

/-- A coin, or a hash call at a cell outside `P`. -/
private def QueryOutside (P : HashInput → Prop) : (unifSpec + StreamWorld HashSpec C).Domain → Prop
  | .inl _ => True
  | .inr (.inl x) => ¬ P x
  | .inr (.inr _) => False

private theorem coin_run_eq (n : ℕ) (w : World HashSpec C) :
    (worldImpl (hs := HashSpec) (C := C) (.inl n)).run w =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun r => pure (r, w) := rfl

/-- A computation with only coins and hash calls outside `P` has one law from two worlds that agree
outside `P`. -/
private theorem law_congr_outside (P : HashInput → Prop) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hq : AllQueriesSatisfy oa (QueryOutside (C := C) P)) :
    ∀ w w' : World HashSpec C, (∀ x, ¬ P x → w.1 x = w'.1 x) → law oa w = law oa w' := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro w w' _
    rw [law_pure, law_pure]
  | query_bind t k ih =>
    intro w w' hw
    rw [allQueriesSatisfy_query_bind_iff] at hq
    rw [law_query_bind, law_query_bind]
    rcases t with n | x | y
    · rw [coin_run_eq, coin_run_eq, bind_assoc, bind_assoc]
      simp only [pure_bind]
      exact bind_congr fun r => ih r (hq.2 r) w w' hw
    · have hx : ¬ P x := hq.1
      rcases hc : w.1 x with _ | v
      · have hc' : w'.1 x = none := (hw x hx).symm.trans hc
        rw [hash_run_fresh hc, hash_run_fresh hc', bind_assoc, bind_assoc]
        simp only [pure_bind]
        refine bind_congr fun u => ih u (hq.2 u) _ _ fun y hy => ?_
        by_cases hxy : y = x
        · subst hxy
          simp only [QueryCache.cacheQuery_self]
        · rw [QueryCache.cacheQuery_of_ne (h := hxy), QueryCache.cacheQuery_of_ne (h := hxy), hw y hy]
      · have hc' : w'.1 x = some v := (hw x hx).symm.trans hc
        rw [hash_run_cached hc, hash_run_cached hc', pure_bind, pure_bind]
        exact ih v (hq.2 v) w w' hw
    · exact (hq.1 : False).elim

/-- One step of the proof world keeps each hash cell that it does not call. -/
private theorem worldImpl_run_keeps (t : (unifSpec + StreamWorld HashSpec C).Domain) (w : World HashSpec C)
    (p) (hp : p ∈ support ((worldImpl (hs := HashSpec) (C := C) t).run w)) (x : HashInput)
    (hx : t ≠ .inr (.inl x)) : p.2.1 x = w.1 x := by
  rcases t with n | y | y
  · rw [coin_run_eq] at hp
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hp
    obtain ⟨_, -, rfl⟩ := hp
    rfl
  · have hxy : x ≠ y := fun e => hx (e ▸ rfl)
    rcases hc : w.1 y with _ | v
    · rw [hash_run_fresh hc] at hp
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hp
      obtain ⟨u, -, rfl⟩ := hp
      exact QueryCache.cacheQuery_of_ne _ _ hxy
    · rw [hash_run_cached hc] at hp
      rw [Set.mem_singleton_iff.1 hp]
  · rcases hc : w.2 y with _ | v
    · rw [stream_run_fresh hc] at hp
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hp
      obtain ⟨u, -, rfl⟩ := hp
      rfl
    · rw [stream_run_cached hc] at hp
      rw [Set.mem_singleton_iff.1 hp]

/-- A run with no hash call at a cell of `P` keeps each cell of `P`. -/
private theorem run_keeps_of_bound (P : HashInput → Prop) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : IsQueryBoundP oa (WorldCounted (hs := HashSpec) (C := C) P) 0) :
    ∀ (w : World HashSpec C) z, z ∈ support ((simulateQ worldImpl oa).run w) →
      ∀ x, P x → z.2.1 x = w.1 x := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro w z hz x _
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    intro w z hz x hx
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    have hk : IsQueryBoundP (k p.1) (WorldCounted (hs := HashSpec) (C := C) P) 0 := by
      have := h.2 p.1
      split_ifs at this <;> simpa using this
    have ht : t ≠ .inr (.inl x) := by
      rintro rfl
      exact (h.1.resolve_right (lt_irrefl 0)) hx
    rw [ih p.1 hk p.2 z hz x hx, worldImpl_run_keeps t w p hp x ht]

/-- Hash calls of the world and no call at a cell of `P` give calls outside `P`. -/
private theorem allQueries_outside_of_bound (P : HashInput → Prop) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h₁ : AllQueriesSatisfy oa (IsWorldHash HashSpec C))
    (h₂ : IsQueryBoundP oa (WorldCounted (hs := HashSpec) (C := C) P) 0) :
    AllQueriesSatisfy oa (QueryOutside (C := C) P) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h₁ ⊢
    rw [isQueryBoundP_query_bind_iff] at h₂
    refine ⟨?_, fun u => ih u (h₁.2 u) ?_⟩
    · rcases t with n | x | y
      · exact h₁.1.elim
      · exact h₂.1.resolve_right (lt_irrefl 0)
      · exact h₁.1.elim
    · have := h₂.2 u
      split_ifs at this <;> simpa using this

/-! ## The seed generation calls only its own cells -/

section SeedCount

variable (aes : Aes)

private theorem seedHash_query_bound {α : Type} (b : HashInput) (f : HashOutput → α) (hb : SeedGenCell C b) :
    IsQueryBoundP (Dkg.liftStreams (C := C) (f <$> (query (spec := unifSpec + HashSpec) (.inr b) :
      OracleComp (unifSpec + HashSpec) _)))
      (WorldCounted (hs := HashSpec) (C := C) fun b => ¬ SeedGenCell C b) 0 :=
  liftStreams_bound ((isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2
    fun h => absurd hb h))

private theorem liftComp_coins_bound' {Pd : HashInput → Prop} {β : Type} (x : ProbComp β) :
    IsQueryBoundP (liftComp x (unifSpec + StreamWorld HashSpec C))
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0 := by
  induction x using OracleComp.inductionOn with
  | pure b =>
    rw [liftComp_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query]
    have hq : ((OracleSpec.query t).cont <$> liftM (OracleSpec.query (OracleSpec.query t).input) :
        OracleComp (unifSpec + StreamWorld HashSpec C) _) =
        liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (Sum.inl t)) :=
      rfl
    rw [hq, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl id, fun u => by simpa [WorldCounted] using ih u⟩

/-- `deriveKeys` of the seed generation calls only cells of the seed generation. -/
private theorem deriveKeys_seedCount (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeys (hiddenHash (romHash C aes) noCoalition) .seedGen i view)
      (WorldCounted (hs := HashSpec) (C := C) fun b => ¬ SeedGenCell C b) 0 := by
  have derive : ∀ kind parts, IsQueryBoundP
      ((hiddenHash (romHash C aes) noCoalition).derive .seedGen kind parts)
      (WorldCounted (hs := HashSpec) (C := C) fun b => ¬ SeedGenCell C b) 0 := fun kind parts =>
    seedHash_query_bound (deriveBytes .seedGen kind parts)
      (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) (Or.inr (Or.inl ⟨kind, parts, rfl⟩))
  unfold deriveKeys
  dsimp only
  split_ifs <;> refine isQueryBoundP_bind_zero _ _
    (by first | exact derive _ _ | exact isQueryBoundP_pure _ _ _) fun parameter => ?_
  all_goals
    refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun T => ?_) C.terms)
      fun term => ?_
    · split_ifs
      · exact derive _ _
      · exact isQueryBoundP_pure _ _ _
    refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun j => ?_) C.parties)
      fun pair => isQueryBoundP_pure _ _ _
    · split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact derive _ _

/-- The seed generation of one operator calls only cells of the seed generation. -/
private theorem seedGen_seedCount (i : C.Party) :
    IsQueryBoundP (seedGen (E := E) (G := RealSpec) (hiddenHash (romHash C aes) noCoalition) i).run
      (PartyCounted (hs := HashSpec) (C := C) (E := E) fun b => ¬ SeedGenCell C b) 0 := by
  have commit : ∀ i j reveal, IsQueryBoundP
      ((hiddenHash (romHash C aes) noCoalition).commit .seedGen i j reveal)
      (WorldCounted (hs := HashSpec) (C := C) fun b => ¬ SeedGenCell C b) 0 := fun i j reveal =>
    seedHash_query_bound (commitBytes .seedGen i j reveal)
      (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) (Or.inl ⟨i, j, reveal, rfl⟩)
  have shared : ∀ keys, IsQueryBoundP
      ((hiddenHash (romHash C aes) noCoalition).sharedKeys .seedGen keys)
      (WorldCounted (hs := HashSpec) (C := C) fun b => ¬ SeedGenCell C b) 0 := fun keys =>
    seedHash_query_bound (sharedKeysBytes .seedGen keys)
      (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) (Or.inr (Or.inr ⟨keys, rfl⟩))
  unfold seedGen seedGenWith commitRevealEcho
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound (liftComp_coins_bound' _))
    (fun own => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) ?_ (fun _ => isQueryBoundP_pure _ _ _) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound
    (isQueryBoundP_mapM_zero _ (fun j => commit _ _ _) _)) (fun commitments => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun committed => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun revealed => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound
    (isQueryBoundP_mapM_zero _ (fun j => commit _ _ _) _)) (fun opens => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (require_bound _) (fun _ => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound (deriveKeys_seedCount aes _ _))
    (fun keys => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound
    (isQueryBoundP_mapM_zero _ (fun j => shared _) _)) (fun shared => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun received => ?_) (by omega)
  exact optionT_bind_bound (n := 0) (m := 0) (require_bound _)
    (fun _ => isQueryBoundP_pure _ _ _) (by omega)

/-- The three rounds of the honest seed generation call only cells of the seed generation. -/
private theorem seedRounds_seedCount
    (state : (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State) :
    IsQueryBoundP (executePhase publicRoles noCoalition
        (honestNet : NetAdversary (StreamWorld HashSpec C) C E) setupRounds state fun i =>
          (seedGen (hiddenHash (romHash C aes) noCoalition) i :
            PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))
      (WorldCounted (hs := HashSpec) (C := C) fun b => ¬ SeedGenCell C b) 0 := by
  simpa using AnySpec.executePhase_bound_steps (WorldCounted (fun b => ¬ SeedGenCell C b)) noCoalition
    (honestNet : NetAdversary (StreamWorld HashSpec C) C E) 0
    (fun _ _ => isQueryBoundP_pure _ _ _) setupRounds state _ (fun _ => 0)
    fun j _ => seedGen_seedCount aes j

variable {F : MpcFamily C} in
/-- The dealer tree on the byte oracle calls only hash cells outside the seed generation. -/
private theorem dealerTree_outside (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : F.Request) :
    AllQueriesSatisfy (F.evaluate (liftedHash aes) publicParam seeds tree)
      (QueryOutside (C := C) (SeedGenCell C)) :=
  MpcFamily.evaluate_allQueries F _ _
    (fun x => allQueries_outside_of_bound _ _ (liftedHash_lanesQ aes x)
      ((lanes_seedGenFree aes noCoalition x).of_imp fun _ ht => ht))
    (fun seed x => allQueries_outside_of_bound _ _ (liftedHash_prfQ aes seed x)
      ((prf_seedGenFree aes noCoalition seed x).of_imp fun _ ht => ht))
    publicParam seeds tree

end SeedCount

end Cells

/-! ## The honest ceremony with the dealer tree read after it -/

section Hidden

variable [Field E] [Algebra Bit E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode)

variable {F} in
/-- A map after a computation in the proof world is the map of its law. -/
private theorem law_bind_pure {α β : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (f : α → β) (w : World HashSpec C) : law (oa >>= fun a => pure (f a)) w = f <$> law oa w := by
  simp only [law, StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

variable {F} in
variable (E) in
/-- The honest seed generation and then the dealer tree on the game keys, in the world with the
hidden streams. -/
def hiddenSeedDealerOutputs (tree : F.Request) : ProbComp (SessionOutputs F) :=
  (simulateQ worldImpl (seedPhase (hiddenHash (romHash C aes) noCoalition) noCoalition
      (honestNet : NetAdversary (StreamWorld HashSpec C) C E) >>= fun z =>
    F.evaluate (liftedHash aes) (gameParam noCoalition z.2.1) (gameSeeds noCoalition z.2.1) tree >>=
      fun t => pure fun i => (committed z.2.2 z.2.1 i, some t))).run' (baseCache Th, ∅)

/-- The honest run of the seed generation and of one ceremony, with the dealer tree on the game
keys read after it. The result is the honest outputs and the outputs with the dealer tree. -/
private def hiddenSessionPair (tree : F.Request) :
    OracleComp (unifSpec + StreamWorld HashSpec C) (SessionOutputs F × SessionOutputs F) :=
  seedPhase (hiddenHash (romHash C aes) noCoalition) noCoalition
      (honestNet : NetAdversary (StreamWorld HashSpec C) C E) >>= fun z =>
    (sessionRequest (α := Unit) publicRoles (hiddenHash (romHash C aes) noCoalition) mode noCoalition 1 (localSessionParties fun session i =>
        sessionParty F (hiddenHash (romHash C aes) noCoalition) K mode session i
          (committed z.2.2 z.2.1 i))
      noMonitor (honestNet : NetAdversary (StreamWorld HashSpec C) C E) tree).run
        (seedGenState noCoalition z.1 z.2.1 z.2.2 ()) >>= fun y =>
    F.evaluate (liftedHash aes) (gameParam noCoalition z.2.1) (gameSeeds noCoalition z.2.1) tree >>=
      fun t => pure (fun i => (committed z.2.2 z.2.1 i, y.1 i), fun i => (committed z.2.2 z.2.1 i, some t))

/-- The first component of `hiddenSessionPair` has the law of the honest outputs because the final
dealer tree read cannot affect them. -/
private theorem hiddenSessionPair_fst (tree : F.Request) (q : SessionOutputs F → Prop) :
    Pr{let z ← law (hiddenSessionPair aes K F mode tree)
        ((baseCache Th, ∅) : World HashSpec C)}[q z.1] =
      Pr{let r ← hiddenSessionOutputs aes Th K F mode tree}[q r] := by
  have L : LawEq (fun _ => True) (hiddenSessionPair aes K F mode tree >>= fun z => pure z.1)
      (honestSession F (hiddenHash (romHash C aes) noCoalition) K mode tree) := by
    simp only [hiddenSessionPair, honestSession, bind_assoc, pure_bind]
    refine LawEq.bind (fun _ _ _ _ => trivial) (LawEq.refl _ _) fun z => ?_
    obtain ⟨state, keys, ok⟩ := z
    refine LawEq.bind (fun _ _ _ _ => trivial) (LawEq.refl _ _) fun y => ?_
    obtain ⟨kept, s⟩ := y
    exact LawEq.drop _ _ _
  have h := L _ pure ((baseCache Th, ∅) : World HashSpec C) q trivial
  simp only [bind_pure] at h
  rw [law_bind_pure] at h
  exact (congrArg prEvent (Functor.map_map Prod.fst q _)).symm.trans h

/-- The second component of `hiddenSessionPair` has the law of seed generation followed by the
dealer tree. The intervening ceremony does not affect that tree. -/
private theorem hiddenSessionPair_snd (tree : F.Request) (q : SessionOutputs F → Prop) :
    Pr{let z ← law (hiddenSessionPair aes K F mode tree)
        ((baseCache Th, ∅) : World HashSpec C)}[q z.2] =
      Pr{let r ← hiddenSeedDealerOutputs E aes Th tree}[q r] := by
  have L : LawEq (fun _ => True) (hiddenSessionPair aes K F mode tree >>= fun z => pure z.2)
      (seedPhase (hiddenHash (romHash C aes) noCoalition) noCoalition
        (honestNet : NetAdversary (StreamWorld HashSpec C) C E) >>= fun z =>
      F.evaluate (liftedHash aes) (gameParam noCoalition z.2.1) (gameSeeds noCoalition z.2.1) tree >>=
        fun t => pure fun i => (committed z.2.2 z.2.1 i, some t)) := by
    simp only [hiddenSessionPair, bind_assoc, pure_bind]
    exact LawEq.bind (fun _ _ _ _ => trivial) (LawEq.refl _ _) fun z => LawEq.drop _ _ _
  have h := L _ pure ((baseCache Th, ∅) : World HashSpec C) q trivial
  simp only [bind_pure] at h
  rw [law_bind_pure] at h
  exact (congrArg prEvent (Functor.map_map Prod.snd q _)).symm.trans h

omit [Field E] [Algebra Bit E] in
/-- At the end of the phase of an honest ceremony with the completeness invariant, each operator
keeps the dealer tree on the game keys, read after the vote in a world with the table of `Th`. -/
private theorem sessionEnd_kept_eq (sep : F.Separated)
 (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed)
    (pairs : C.Pair → Seed) (tree : F.Request) (session : ℕ) (shifts : List (List Bit))
    (s : SessionState F (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State Unit)
    (hkeys : ∀ i, ∃ k, s.held.keys i = some k ∧ k.publicParam = gameParam noCoalition keys)
    (c : Cut C F.Pub (World HashSpec C) (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State)
    (inv : (sessionRunOf F noCoalition keys fresh pairs tree session shifts).CompleteInv
      (romHash C aes) _ (sessionRunOf F noCoalition keys fresh pairs tree session
        shifts).program c) :
    ∀ y ∈ support ((simulateQ worldImpl ((sessionVote publicRoles
        (hiddenHash (romHash C aes) noCoalition) noCoalition noMonitor
        (honestNet : NetAdversary (StreamWorld HashSpec C) C E) tree s c.1.1
        fun i => (c.1.2 i).map F.outOf).run s)).run c.2), baseCache Th ≤ y.2.1 →
      ∀ p ∈ support ((simulateQ worldImpl (F.evaluate (liftedHash aes) (gameParam noCoalition keys)
        (gameSeeds noCoalition keys) tree)).run y.2), ∀ i, y.1.1 i = some p.1 := by
  set R := sessionRunOf F noCoalition keys fresh pairs tree session shifts with hR
  intro y hy hbase p hp i
  obtain ⟨-, sym, -, -, -, cs, settled, hcs⟩ := inv
  have hcy := run_support_le _ _ _ hy
  have hyp := run_support_le _ _ _ hp
  have hclear : R.clearReal (romHash C aes) R.program = Program.clear (liftedHash aes)
      (gameSeeds noCoalition keys) (F.program (gameParam noCoalition keys) tree) F.start := by
    simp only [hR, sessionRunOf, Run.clearReal, Program.clear, hiddenHash_toHash_eq]
  rw [hclear] at settled
  have sT := (replays_of_allQueries (MpcFamily.evaluate_allQueries F _ _ (liftedHash_lanesQ aes)
    (liftedHash_prfQ aes) _ _ tree) _ p hp).2
  obtain ⟨failed, out⟩ := clear_output_eq_of_reads F sep (liftedHash aes) (liftedHash_lanesQ aes)
    (liftedHash_prfQ aes) _ _ tree (settled.mono (hcy.trans hyp)) sT
  obtain ⟨⟨live, -⟩, -, -, pubs⟩ := hcs failed
  have houtputs : ∀ j, (c.1.2 j).map F.outOf = some (F.output cs.pub) := by
    intro j
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (live j (by simp [hR, sessionRunOf, noCoalition]))
    simp [ha, MpcFamily.outOf, pubs j a ha]
  rw [sessionVote_honest aes tree s c.1.1 _ _ _ houtputs hkeys c.2 y hy]
  show (c.1.2 i).map F.outOf = some p.1
  rw [houtputs i, out]

/-- In `hiddenSessionPair`, the honest outputs differ from the outputs with the dealer tree with
probability at most `MpcFamily.abortError`. -/
private theorem hiddenSessionPair_differ_le [CharP E 2] [Fintype E] (sep : F.Separated)

 (tree : F.Request) :
    Pr{let z ← law (hiddenSessionPair aes K F mode tree)
        ((baseCache Th, ∅) : World HashSpec C)}[z.1 ≠ z.2] ≤
      MpcFamily.abortError F E tree := by
  set hash := hiddenHash (romHash C aes) noCoalition with hhash
  let net : NetAdversary (StreamWorld HashSpec C) C E := honestNet
  unfold hiddenSessionPair
  rw [law_bind']
  refine (prEvent_bind_not_le (ε := 0) (ε' := MpcFamily.abortError F E tree)
    (Q := fun z : SessionOutputs F × SessionOutputs F => z.1 = z.2)
    (Pa := fun zs => zs.1.2.2 = true ∧ (∀ i, (zs.1.2.1 i).isSome) ∧
      seedsDiffer noCoalition zs.1.2.1 = false ∧ KeysShaped noCoalition zs.1.2.1 ∧
      zs.2.2 = (∅ : (StreamInput C →ₒ Bit).QueryCache) ∧ baseCache Th ≤ zs.2.1) ?_ ?_).trans
    (le_of_eq (zero_add _))
  · refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun zs hzs => not_not.2 ?_)
    obtain ⟨h1, h2, h3, h4, h5⟩ := honestSeedPhase aes _ zs hzs
    exact ⟨h1, h2, h3, h4, h5, (run_support_le _ _ _ hzs).1⟩
  · rintro ⟨⟨state, keys, ok⟩, w⟩ ⟨hok, hsome, hdiffer, hshaped, hw, hbase⟩
    dsimp only at hok hsome hdiffer hshaped hw hbase ⊢
    subst hok
    have hc : committed true keys = keys := funext fun i => by simp [committed]
    simp only [hc]
    rw [law_bind']
    refine (prEvent_bind_not_le (ε := MpcFamily.abortError F E tree) (ε' := 0)
      (Pa := fun ys => ∀ p ∈ support ((simulateQ worldImpl (F.evaluate (liftedHash aes)
        (gameParam noCoalition keys) (gameSeeds noCoalition keys) tree)).run ys.2),
          ∀ i, ys.1.1 i = some p.1) ?_ ?_).trans (le_of_eq (add_zero _))
    · have param := publicParam_of_keysAgree hdiffer hshaped
      have hkeys : ∀ i, ∃ k, (seedGenState (F := F) (C := C) noCoalition state keys true ()).held.keys i
          = some k ∧ k.publicParam = gameParam noCoalition keys := by
        intro i
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hsome i)
        exact ⟨k, by simp [seedGenState, hk], param i k (by simp [noCoalition]) hk⟩
      rw [prEvent_congr_of_support _ _ (fun ys => ¬ (w ≤ ys.2 → ∀ p ∈ support ((simulateQ worldImpl
        (F.evaluate (liftedHash aes) (gameParam noCoalition keys) (gameSeeds noCoalition keys)
          tree)).run ys.2), ∀ i, ys.1.1 i = some p.1))
        fun ys hys => by simp only [run_support_le _ _ _ hys, true_imp_iff]]
      rw [heldSession_run hash K F mode noCoalition 1 noMonitor net tree
        (seedGenState (F := F) (C := C) noCoalition state keys true ()) Nat.zero_lt_one w keys hdiffer
        hshaped (fun _ => zeroSeed) (fun _ => zeroSeed) []]
      refine (prEvent_bind_not_le (ε := MpcFamily.abortError F E tree) (ε' := 0)
        (Pa := fun c => (sessionRunOf F noCoalition keys (fun _ => zeroSeed)
          (fun _ => zeroSeed) tree (F.session tree 0) []).CompleteInv (romHash C aes) _
          (sessionRunOf F noCoalition keys (fun _ => zeroSeed) (fun _ => zeroSeed)
            tree (F.session tree 0) []).program c) ?_ ?_).trans (le_of_eq (add_zero _))
      · exact sessionPhase_completeInv_le aes K F mode keys hsome hdiffer
          hshaped _ _ tree _ [] state w hw
      · intro c inv
        refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy => not_not.2 ?_)
        intro hle
        exact sessionEnd_kept_eq (sep := sep) aes Th F keys _ _ tree _ [] _ hkeys c
          inv y hy (hbase.trans hle.1)
    · intro ys hys
      rw [law_bind']
      refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_)
      simp only [law_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      funext i
      dsimp only
      rw [hys p hp i]

/-- The honest outputs are within `MpcFamily.abortError` of the seed generation followed by the dealer
tree on the game keys. -/
private theorem hiddenSession_near_seedDealer [Fintype E] (sep : F.Separated)

 (tree : F.Request) :
    letI : MeasurableSpace (SessionOutputs F) := ⊤
    measureTVDist (hiddenSessionOutputs aes Th K F mode tree)
        (hiddenSeedDealerOutputs E aes Th tree) ≤
      (MpcFamily.abortError F E tree).toReal := by
  let : MeasurableSpace (SessionOutputs F) := ⊤
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap Bit E).injective 2
  set mx := law (hiddenSessionPair aes K F mode tree)
    ((baseCache Th, ∅) : World HashSpec C) with hmx
  have h1 : measureTVDist (hiddenSessionOutputs aes Th K F mode tree) (Prod.fst <$> mx) =
      0 := measureTVDist_eq_zero_of_prEvent _ _ fun q =>
    ((hiddenSessionPair_fst aes Th K F mode tree q).symm.trans
      (congrArg prEvent (Functor.map_map Prod.fst q _)).symm)
  have h3 : measureTVDist (Prod.snd <$> mx) (hiddenSeedDealerOutputs E aes Th tree) = 0 :=
    measureTVDist_eq_zero_of_prEvent _ _ fun q =>
      ((congrArg prEvent (Functor.map_map Prod.snd q _)).trans
        (hiddenSessionPair_snd aes Th K F mode tree q))
  have h2 := measureTVDist_fst_snd_le mx
  have hb := ENNReal.toReal_mono (MpcFamily.abortError_ne_top F tree)
    (hiddenSessionPair_differ_le (sep := sep) aes Th K F mode tree)
  have t1 := measureTVDist_triangle (hiddenSessionOutputs aes Th K F mode tree)
    (Prod.fst <$> mx) (hiddenSeedDealerOutputs E aes Th tree)
  have t2 := measureTVDist_triangle (Prod.fst <$> mx) (Prod.snd <$> mx)
    (hiddenSeedDealerOutputs E aes Th tree)
  linarith

variable {F} in
variable (E) in
/-- The honest seed generation followed by the dealer tree on the game keys is within
`derivedKeyCollision` of the dealer. -/
private def HiddenSeedNearDealer : Prop :=
  ∀ tree : F.Request,
    letI : MeasurableSpace (SessionOutputs F) := ⊤
    measureTVDist (hiddenSeedDealerOutputs E aes Th tree) (dealerSessionOutputs F (C := C) aes Th tree) ≤
      derivedKeyCollision C

/-- `HiddenSessionNearDealer` from the distance of the seed generation to the dealer. -/
private theorem hiddenSessionNearDealer_of_seed [Fintype E] (sep : F.Separated) (seed : HiddenSeedNearDealer (C := C) (F := F) E aes Th) :
    HiddenSessionNearDealer aes Th K F mode := by
  intro _ tree
  let : MeasurableSpace (SessionOutputs F) := ⊤
  have h1 := hiddenSession_near_seedDealer (sep := sep) aes Th K F mode tree
  have h2 := seed tree
  have t := measureTVDist_triangle (hiddenSessionOutputs aes Th K F mode tree)
    (hiddenSeedDealerOutputs E aes Th tree) (dealerSessionOutputs F (C := C) aes Th tree)
  unfold mpcCompletenessError
  linarith

/-- `MpcCompletenessHidden` from the distance of the seed generation to the dealer. -/
private theorem mpcCompletenessHidden_of_seed [Fintype E] (sep : F.Separated) (seed : HiddenSeedNearDealer (C := C) (F := F) E aes Th) :
    MpcCompletenessHidden aes Th K F mode :=
  mpcCompletenessHidden_of_near (sep := sep) aes Th K F mode
    (hiddenSessionNearDealer_of_seed (sep := sep) aes Th K F mode seed)

end Hidden

/-! ## The seed generation and the dealer tree as a law of keys -/

section SeedLaw

variable [Field E] [Algebra Bit E] (aes : Aes) (Th : HashInput → HashOutput)

/-- Two continuations with one probability of an event after each result of a computation. -/
private theorem prEvent_bind_congr_support' {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (q : β → Prop) (h : ∀ a ∈ support mx, Pr{let z ← f a}[q z] = Pr{let z ← g a}[q z]) :
    Pr{let z ← mx >>= f}[q z] = Pr{let z ← mx >>= g}[q z] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [h a ha]
  · rw [prEvent_eq_zero_of_not_mem_support _ ha, zero_mul, zero_mul]

variable {F : MpcFamily C} in
omit [Field E] [Algebra Bit E] in
/-- The dealer tree on the game keys `kv` with the outputs, in the first world of the claims. -/
private def seedKernel (tree : F.Request) (kv : C.Party → Option (Tsig.Keys C)) : ProbComp (SessionOutputs F) :=
  law (F.evaluate (liftedHash aes) (gameParam noCoalition kv) (gameSeeds noCoalition kv) tree >>=
    fun t => pure fun i => (kv i, some t)) ((baseCache Th, ∅) : World HashSpec C)

variable (E) in
/-- The keys of the three rounds of the honest seed generation, in the world with the hidden
streams. -/
def honestSeedKeys : ProbComp (C.Party → Option (Tsig.Keys C)) :=
  Prod.snd <$> law (executePhase publicRoles noCoalition
    (honestNet : NetAdversary (StreamWorld HashSpec C) C E) setupRounds () fun i =>
      (seedGen (hiddenHash (romHash C aes) noCoalition) i :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))
    ((baseCache Th, ∅) : World HashSpec C)

variable {F : MpcFamily C} in
omit [Field E] [Algebra Bit E] in
/-- The seed vote does not affect the dealer tree, and the rounds read no tree cells. Applying
`seedKernel` to the keys of the seed rounds therefore gives the same tree law. -/
private theorem hiddenSeedDealer_prEvent (tree : F.Request) (q : SessionOutputs F → Prop) :
    Pr{let r ← hiddenSeedDealerOutputs E aes Th tree}[q r] =
      Pr{let r ← honestSeedKeys E aes Th >>= seedKernel aes Th tree}[q r] := by
  set hash := hiddenHash (romHash C aes) noCoalition with hhash
  let net : NetAdversary (StreamWorld HashSpec C) C E := honestNet
  let w0 : World HashSpec C := (baseCache Th, ∅)
  let S := executePhase publicRoles noCoalition net setupRounds () fun i =>
    (seedGen hash i : PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
  let T : (C.Party → Option (Tsig.Keys C)) → OracleComp (unifSpec + StreamWorld HashSpec C)
      (SessionOutputs F) := fun kv =>
    F.evaluate (liftedHash aes) (gameParam noCoalition kv) (gameSeeds noCoalition kv) tree >>=
      fun t => pure fun i => (kv i, some t)
  have unfoldPhase : (seedPhase hash noCoalition net >>= fun z =>
      F.evaluate (liftedHash aes) (gameParam noCoalition z.2.1) (gameSeeds noCoalition z.2.1) tree >>=
        fun t => pure fun i => (committed z.2.2 z.2.1 i, some t)) =
      S >>= fun r => voteRound publicRoles noCoalition net r.1
        (fun i => (r.2 i).map fun k => hash.voteSeed k.publicParam) >>= fun r' =>
          F.evaluate (liftedHash aes) (gameParam noCoalition r.2) (gameSeeds noCoalition r.2) tree >>=
            fun t => pure fun i => (committed r'.2 r.2 i, some t) := by
    simp only [seedPhase, bind_assoc, pure_bind]
    rfl
  -- The vote passes on each path, so it is a read with no use.
  have dropVote : Pr{let r ← hiddenSeedDealerOutputs E aes Th tree}[q r] =
      Pr{let r ← law (S >>= fun p => T p.2) w0}[q r] := by
    change Pr{let r ← law (seedPhase hash noCoalition net >>= fun z =>
      F.evaluate (liftedHash aes) (gameParam noCoalition z.2.1) (gameSeeds noCoalition z.2.1) tree >>=
        fun t => pure fun i => (committed z.2.2 z.2.1 i, some t)) w0}[q r] = _
    rw [unfoldPhase]
    refine prEvent_law_bind_congr_support _ _ _ w0 q fun p hp => ?_
    obtain ⟨hsome, hdiffer, hshaped, -⟩ := honestSeedGen (E := E) aes _ _ p hp
    have param := publicParam_of_keysAgree hdiffer hshaped
    have hvotes : (fun i => (p.1.2 i).map fun k => hash.voteSeed k.publicParam) =
        fun _ => some (Dkg.liftStreams (C := C)
          ((romHash C aes).voteSeed (gameParam noCoalition p.1.2))) := by
      funext i
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hsome i)
      rw [hk, Option.map_some, param i k (by simp [noCoalition]) hk]
      rfl
    rw [hvotes, prEvent_law_bind_congr_support _ _ (fun _ => T p.1.2) p.2 q fun r hr => ?_]
    · have h := LawEq.drop (fun _ => True) (voteRound publicRoles noCoalition net p.1.1
        fun _ => some (Dkg.liftStreams (C := C)
          ((romHash C aes).voteSeed (gameParam noCoalition p.1.2)))) (T p.1.2) _ pure p.2 q trivial
      simpa only [bind_pure] using h
    · have ok := voteRound_honest_ok _ (allQueries_liftStreams (voteSeed_romHash_hashOnly aes _))
        _ _ r hr
      have hc : committed r.1.2 p.1.2 = p.1.2 := funext fun i => by simp [committed, ok]
      simp only [hc]
      rfl
  rw [dropVote, law_bind']
  -- The rounds keep each cell outside the seed generation, and the dealer tree reads no other.
  have kernel : ∀ p ∈ support ((simulateQ worldImpl S).run w0),
      Pr{let r ← law (T p.1.2) p.2}[q r] = Pr{let r ← seedKernel aes Th tree p.1.2}[q r] := by
    intro p hp
    have keeps := run_keeps_of_bound _ S (seedRounds_seedCount (E := E) aes ()) w0 p hp
    have outside : AllQueriesSatisfy (T p.1.2) (QueryOutside (C := C) (SeedGenCell C)) :=
      allQueriesSatisfy_bind (dealerTree_outside aes _ _ tree) fun _ => allQueriesSatisfy_pure _ _
    rw [law_congr_outside _ (T p.1.2) outside p.2 w0 keeps]
    rfl
  rw [prEvent_bind_congr_support' _ _ _ q kernel]
  unfold honestSeedKeys
  rw [law, StateT.run'_eq, Functor.map_map, bind_map_left]

end SeedLaw

/-! ## The dealer as a law of keys -/

section DealerLaw

variable (aes : Aes) (Th : HashInput → HashOutput)

/-- The three draws of `Tsig.dealerKeyGen`. -/
def dealerDraws : OracleComp (unifSpec + HashSpec)
    (BitVec 128 × (C.Term → BitVec 256) × (C.Pair → BitVec 256)) := do
  let publicParam ← (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let seeds ← (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let pairKeys ← (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  pure (publicParam, seeds, pairKeys)

/-- The dealer of three draws and a top tree. -/
def dealerOf (x : BitVec 128 × (C.Term → BitVec 256) × (C.Pair → BitVec 256)) (top : Tsig.TopTree) :
    Tsig.Dealer C :=
  ⟨Tsig.lanes2 x.1, fun T => Tsig.lanes4 (x.2.1 T), fun p => Tsig.lanes4 (x.2.2 p), top⟩

/-- A top tree with zero values. -/
def zeroTop : Tsig.TopTree := ⟨Vector.replicate _ (Vector.replicate V ⟨0, 0⟩), ⟨0, 0⟩⟩

/-- **Dealer keys.** The draws of `Tsig.dealerKeyGen` determine the keys independently of the top
tree. -/
def dealerSeedKeys : ProbComp (C.Party → Option (Tsig.Keys C)) :=
  (fun x => fun i => some ((dealerOf x zeroTop).keys i)) <$>
    runIn (lazyFrom (baseCache Th)) (dealerDraws (C := C))

private theorem dealerKeyGen_eq : Tsig.dealerKeyGen (C := C) (romHash C aes).toHash =
    dealerDraws >>= fun x => Tsig.topTree (romHash C aes).toHash (Tsig.lanes2 x.1)
      (fun T => Tsig.lanes4 (x.2.1 T)) >>= fun top => pure (dealerOf x top) := by
  simp only [Tsig.dealerKeyGen, dealerDraws, dealerOf, bind_assoc, pure_bind]

/-- On the keys of the dealer, the seeds of the game are the dealt seeds. -/
private theorem gameSeeds_dealer (dealer : Tsig.Dealer C) :
    gameSeeds noCoalition (fun i => some (dealer.keys i)) = dealer.seeds := by
  funext T
  unfold gameSeeds
  split
  · rename_i i hi
    have h := List.find?_some hi
    simp only [decide_eq_true_eq] at h
    simp [Tsig.Dealer.keys, h.1]
  · rename_i hnone
    obtain ⟨j, hj⟩ := ThresholdLeanXmss.Dkg.exists_holder T
    rw [List.find?_eq_none] at hnone
    exact absurd (hnone j (by simp [Committee.parties])) (by simp [hj, noCoalition])

/-- On the keys of the dealer, the parameter of the game is the dealt parameter. -/
private theorem gameParam_dealer (dealer : Tsig.Dealer C) :
    gameParam noCoalition (fun i => some (dealer.keys i)) = dealer.publicParam := by
  unfold gameParam
  split
  · simp [Tsig.Dealer.keys]
  · rename_i hnone
    rw [List.find?_eq_none] at hnone
    have j : C.Party := ⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩
    exact absurd (hnone j (by simp [Committee.parties])) (by simp [noCoalition])

private theorem coins_hashBound {Pd : HashInput → Prop} {β : Type} (x : ProbComp β) :
    IsQueryBoundP (liftComp x (unifSpec + HashSpec)) (HashCounted Pd) 0 := by
  induction x using OracleComp.inductionOn with
  | pure b =>
    rw [liftComp_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query]
    have hq : ((OracleSpec.query t).cont <$> liftM (OracleSpec.query (OracleSpec.query t).input) :
        OracleComp (unifSpec + HashSpec) _) =
        liftM (OracleSpec.query (spec := unifSpec + HashSpec) (Sum.inl t)) := rfl
    rw [hq, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl id, fun u => by simpa [HashCounted] using ih u⟩

private theorem coins_hashBound' {Pd : HashInput → Prop} {β : Type} (x : ProbComp β) :
    IsQueryBoundP (liftM x : OracleComp (unifSpec + HashSpec) β) (HashCounted Pd) 0 := by
  rw [← liftComp_eq_liftM]
  exact coins_hashBound x

private theorem liftM_three_bound {Pd : HashInput → Prop} {α β γ : Type} (a : ProbComp α) (b : ProbComp β)
    (c : ProbComp γ) :
    IsQueryBoundP ((liftM a : OracleComp (unifSpec + HashSpec) α) >>= fun x =>
      (liftM b : OracleComp (unifSpec + HashSpec) β) >>= fun y =>
        (liftM c : OracleComp (unifSpec + HashSpec) γ) >>= fun z => pure (x, y, z))
      (HashCounted Pd) 0 :=
  isQueryBoundP_bind_zero _ _ (coins_hashBound' a) fun _ =>
    isQueryBoundP_bind_zero _ _ (coins_hashBound' b) fun _ =>
      isQueryBoundP_bind_zero _ _ (coins_hashBound' c) fun _ => isQueryBoundP_pure _ _ _

private theorem dealerDraws_bound (Pd : HashInput → Prop) :
    IsQueryBoundP (Dkg.liftStreams (C := C) (dealerDraws (C := C)))
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0 :=
  liftStreams_bound (liftM_three_bound _ _ _)

/-- A computation of the byte oracle in the lazy model from a table is its lift in the world with
the streams. -/
theorem runIn_eq_law {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) :
    runIn (lazyFrom (baseCache Th)) oa =
      law (Dkg.liftStreams (C := C) oa) ((baseCache Th, ∅) : World HashSpec C) := by
  simp only [runIn, lazyFrom, pure_bind, law, StateT.run'_eq, run_liftStreams, Functor.map_map]
  rfl

variable {F : MpcFamily C} in
/-- Applying `seedKernel` to the dealer keys gives the dealer tree law because the key draws
preserve the world and do not use the top tree. -/
private theorem dealerSession_prEvent (tree : F.Request) (q : SessionOutputs F → Prop) :
    Pr{let r ← dealerSessionOutputs F (C := C) aes Th tree}[q r] =
      Pr{let r ← dealerSeedKeys (C := C) Th >>= seedKernel aes Th tree}[q r] := by
  let A := Dkg.liftStreams (C := C) (dealerDraws (C := C))
  let D := fun x : BitVec 128 × (C.Term → BitVec 256) × (C.Pair → BitVec 256) =>
    F.evaluate (liftedHash aes) (Tsig.lanes2 x.1) (fun T => Tsig.lanes4 (x.2.1 T)) tree >>=
      fun t => pure fun i => (some ((dealerOf x zeroTop).keys i), some t)
  have lift : Dkg.liftStreams (C := C) (dealerSession F (romHash C aes).toHash tree) =
      A >>= fun x => Dkg.liftStreams (C := C) (Tsig.topTree (romHash C aes).toHash (Tsig.lanes2 x.1)
        (fun T => Tsig.lanes4 (x.2.1 T))) >>= fun _ => D x := by
    simp only [dealerSession, dealerKeyGen_eq, bind_assoc, pure_bind, liftStreams_isMonadHom.map_bind,
      liftStreams_isMonadHom.map_pure, liftStreams_evaluate aes F]
    rfl
  -- The top tree is a read with no use.
  have dropTop : Pr{let r ← (law (Dkg.liftStreams (C := C) (dealerSession F (romHash C aes).toHash tree))
      ((baseCache Th, ∅) : World HashSpec C))}[q r] =
      Pr{let r ← law (A >>= D) ((baseCache Th, ∅) : World HashSpec C)}[q r] := by
    rw [lift]
    have h := LawEq.bind (good := fun _ => True) (fun _ _ _ _ => trivial) (LawEq.refl _ A)
      (fun x => LawEq.drop (fun _ => True) (Dkg.liftStreams (C := C) (Tsig.topTree (romHash C aes).toHash
        (Tsig.lanes2 x.1) (fun T => Tsig.lanes4 (x.2.1 T)))) (D x)) _ pure
      ((baseCache Th, ∅) : World HashSpec C) q trivial
    simpa only [bind_pure] using h
  -- The draws call no oracle of the world, so they keep it.
  have keep : ∀ p ∈ support ((simulateQ worldImpl A).run ((baseCache Th, ∅) : World HashSpec C)),
      p.2 = ((baseCache Th, ∅) : World HashSpec C) := by
    intro p hp
    have hk := run_keeps_of_bound (fun _ => True) A (dealerDraws_bound (C := C) fun _ => True) _ p hp
    simp only [A, run_liftStreams, support_map, Set.mem_image] at hp
    obtain ⟨p', -, rfl⟩ := hp
    exact Prod.ext (QueryCache.ext fun x => hk x trivial) rfl
  have draws : Pr{let r ← law (A >>= D) ((baseCache Th, ∅) : World HashSpec C)}[q r] =
      Pr{let r ← (law A ((baseCache Th, ∅) : World HashSpec C) >>= fun x =>
        law (D x) ((baseCache Th, ∅) : World HashSpec C))}[q r] := by
    rw [law_bind', prEvent_bind_congr_support' _ _
      (fun p => law (D p.1) ((baseCache Th, ∅) : World HashSpec C)) q fun p hp => by rw [keep p hp]]
    simp only [law, StateT.run'_eq, bind_map_left]
  have kernel : ∀ x, law (D x) ((baseCache Th, ∅) : World HashSpec C) =
      seedKernel aes Th tree (fun i => some ((dealerOf x zeroTop).keys i)) := by
    intro x
    unfold seedKernel
    rw [gameParam_dealer, gameSeeds_dealer]
    rfl
  rw [dealerSessionOutputs, runIn_eq_law Th, dropTop, draws, dealerSeedKeys, runIn_eq_law Th,
    bind_map_left]
  exact prEvent_bind_congr_support' _ _ _ q fun x _ => by rw [kernel x]

end DealerLaw

/-! ## The seed generation against the dealer as a law of keys -/

section KeysLaw

variable [Field E] [Algebra Bit E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode)

variable {F} in
variable (E) in
/-- The keys of the honest seed generation are within `derivedKeyCollision` of the keys of the
dealer. -/
def SeedKeysNearDealer : Prop :=
  letI : MeasurableSpace (C.Party → Option (Tsig.Keys C)) := ⊤
  measureTVDist (honestSeedKeys E aes Th) (dealerSeedKeys (C := C) Th) ≤ derivedKeyCollision C

variable {F} in
omit [Field E] [Algebra Bit E] in
/-- The same tree computation acts on both key distributions, so their statistical distance bounds
the distance between the outputs. -/
private theorem hiddenSeedNearDealer_of_keys (keys : SeedKeysNearDealer (C := C) E aes Th) :
    HiddenSeedNearDealer (C := C) (F := F) E aes Th := by
  intro tree
  let : MeasurableSpace (SessionOutputs F) := ⊤
  let : MeasurableSpace (C.Party → Option (Tsig.Keys C)) := ⊤
  have h1 : measureTVDist (hiddenSeedDealerOutputs E aes Th tree)
      (honestSeedKeys E aes Th >>= seedKernel aes Th tree) = 0 :=
    measureTVDist_eq_zero_of_prEvent _ _ (hiddenSeedDealer_prEvent (C := C) (E := E) aes Th tree)
  have h3 : measureTVDist (dealerSeedKeys (C := C) Th >>= seedKernel aes Th tree)
      (dealerSessionOutputs F (C := C) aes Th tree) = 0 :=
    measureTVDist_eq_zero_of_prEvent _ _ fun q => (dealerSession_prEvent (C := C) aes Th tree q).symm
  have h2 := measureTVDist_bind_right_le (honestSeedKeys E aes Th) (dealerSeedKeys (C := C) Th)
    (seedKernel aes Th tree)
  have hk : measureTVDist (honestSeedKeys E aes Th) (dealerSeedKeys (C := C) Th) ≤
      derivedKeyCollision C := keys
  have t1 := measureTVDist_triangle (hiddenSeedDealerOutputs E aes Th tree)
    (honestSeedKeys E aes Th >>= seedKernel aes Th tree) (dealerSessionOutputs F (C := C) aes Th tree)
  have t2 := measureTVDist_triangle (honestSeedKeys E aes Th >>= seedKernel aes Th tree)
    (dealerSeedKeys (C := C) Th >>= seedKernel aes Th tree) (dealerSessionOutputs F (C := C) aes Th tree)
  linarith

/-- `MpcCompletenessHidden` from the distance of the keys of the seed generation. -/
theorem mpcCompletenessHidden_of_keys [Fintype E] (sep : F.Separated) (keys : SeedKeysNearDealer (C := C) E aes Th) :
    MpcCompletenessHidden aes Th K F mode :=
  mpcCompletenessHidden_of_seed (sep := sep) aes Th K F mode
    (hiddenSeedNearDealer_of_keys (C := C) (F := F) aes Th keys)

end KeysLaw

end ThresholdLeanXmss.Mpc

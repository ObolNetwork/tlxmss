module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.CommitRevealEcho
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableBound

/-!
# The table at the programming

Before the programming, a cell of the table at a derive input holds a logged call
(`tableLogged_setupPrefix`).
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

/-- A derive input of the seed generation. -/
def IsDeriveInput (x : HashInput) : Prop := ∃ (k : KeyKind) (L : List Seed), x = deriveBytes .seedGen k L

/-- Each cell of the table at a derive input holds a logged call. -/
def TableLogged (s : TableState C) : Prop :=
  ∀ x, (s.table x).isSome → IsDeriveInput x → ∃ e ∈ s.log, e.1 = x

/-- A hash call at a derive input. -/
private def IsDeriveQuery : (unifSpec + StreamWorld HashSpec C).Domain → Prop
  | .inr (.inl x) => IsDeriveInput x
  | _ => False

/-- Sequencing preserves a state invariant when both stages preserve it. -/
theorem StateT.PreservesInv.bind' {ι σ α β : Type} {spec : OracleSpec ι}
    {x : StateT σ (OracleComp spec) α} {g : α → StateT σ (OracleComp spec) β} {Inv : σ → Prop}
    (hx : StateT.PreservesInv x Inv) (hg : ∀ a, StateT.PreservesInv (g a) Inv) :
    StateT.PreservesInv (x >>= g) Inv := by
  intro s hs z hz
  simp only [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  exact hg w.1 w.2 (hx s hs w hw) z hz

/-- A pure result preserves every state invariant. -/
theorem StateT.PreservesInv.pure' {ι σ α : Type} {spec : OracleSpec ι} (a : α) (Inv : σ → Prop) :
    StateT.PreservesInv (pure a : StateT σ (OracleComp spec) α) Inv := by
  intro s hs z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hs

/-- Lifting a base computation preserves every state invariant. -/
theorem StateT.PreservesInv.lift' {ι σ α : Type} {spec : OracleSpec ι} (x : OracleComp spec α)
    (Inv : σ → Prop) :
    StateT.PreservesInv (StateT.lift x : StateT σ (OracleComp spec) α) Inv := by
  intro s hs z hz
  simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz
  exact hs

/-- A simulation keeps an invariant when each step at a query that the computation can make keeps
it. -/
theorem preservesInv_simulateQ_of_bound {ι ι' σ α : Type} {spec : OracleSpec ι'} {spec' : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (Inv : σ → Prop) (bad : ι' → Prop)
    (himpl : ∀ t, ¬ bad t → StateT.PreservesInv (impl t) Inv) :
    ∀ oa : OracleComp spec α, IsQueryBoundP oa bad 0 →
      StateT.PreservesInv (simulateQ impl oa) Inv := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun _ => StateT.PreservesInv.pure' a Inv
  | query_bind t k ih =>
    intro hb
    rw [isQueryBoundP_query_bind_iff] at hb
    have ht : ¬ bad t := hb.1.resolve_right (lt_irrefl 0)
    simp only [ht, ite_false] at hb
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query]
    exact StateT.PreservesInv.bind' (himpl t ht) fun u => ih u (hb.2 u)

/-- Sequencing a finite family preserves a state invariant if each computation preserves it. -/
theorem sequenceFin_preservesInv {ι σ α : Type} {spec : OracleSpec ι} {Inv : σ → Prop} :
    ∀ {n : ℕ} (f : Fin n → StateT σ (OracleComp spec) α),
      (∀ i, StateT.PreservesInv (f i) Inv) →
        StateT.PreservesInv (OverPermutation.sequenceFin f) Inv
  | 0, _, _ => by
    simp only [OverPermutation.sequenceFin]
    exact StateT.PreservesInv.pure' _ Inv
  | n + 1, f, hf => by
    simp only [OverPermutation.sequenceFin]
    exact StateT.PreservesInv.bind' (hf 0) fun _ =>
      StateT.PreservesInv.bind' (sequenceFin_preservesInv _ fun i => hf i.succ) fun _ =>
        StateT.PreservesInv.pure' _ Inv

/-- An outcome of the lazy oracle adds at most the asked cell. -/
theorem randomOracle_run_isSome {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] (x : ι) (c : spec.QueryCache)
    (z : spec.Range x × spec.QueryCache) (hz : z ∈ support ((spec.randomOracle x).run c))
    (y : ι) (hy : (z.2 y).isSome) : (c y).isSome ∨ y = x := by
  rw [randomOracle.run_eq] at hz
  cases h : c x with
  | some u =>
    rw [h] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact .inl hy
  | none =>
    rw [h] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    by_cases hxy : y = x
    · exact .inr hxy
    · left
      simpa [QueryCache.cacheQuery_of_ne _ _ hxy] using hy

/-- A call of the world on bytes keeps `TableLogged` when it is logged or not at a derive
input. -/
private theorem streamCall_preservesInv (aes : Aes) (logged : Bool)
    (t : (unifSpec + StreamWorld HashSpec C).Domain) (ht : logged = true ∨ ¬ IsDeriveQuery t) :
    StateT.PreservesInv ((byteWorld (C := C) aes).streamCall logged t) TableLogged := by
  rcases t with n | x | x
  · exact StateT.PreservesInv.lift' _ _
  · change StateT.PreservesInv (byteCall logged (.inr x)) TableLogged
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · intro s hs z hz
      cases logged <;>
      simp only [byteCall, hset, ite_true, tableCall, StateT.run_bind, StateT.run_mk,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff, bind_assoc,
        pure_bind, StateT.run_pure, StateT.run_modify, Bool.false_eq_true, ite_false] at hz
      all_goals obtain ⟨w, hw, rfl⟩ := hz
      all_goals have hw' : w ∈ support ((randomOracle x).run s.table) :=
        (mem_support_liftComp_iff (superSpec := SetupSpec) _ w).1 hw
      all_goals intro y hy hder
      all_goals rcases randomOracle_run_isSome x s.table w hw' y hy with hold | rfl
      · exact hs y hold hder
      · exact absurd hder (ht.resolve_left (by simp))
      · obtain ⟨e, he, hex⟩ := hs y hold hder
        exact ⟨e, List.mem_append_left _ he, hex⟩
      · exact ⟨(y, w.1), by simp, rfl⟩
    · simp only [byteCall, hset, ite_false]
      exact StateT.PreservesInv.lift' _ _
  · intro s hs z hz
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hs

/-- A hash call at a derive input, in the world without the stream oracle. -/
private def IsBaseDeriveQuery : (unifSpec + HashSpec).Domain → Prop
  | .inr x => IsDeriveInput x
  | _ => False

private theorem isQueryBoundP_liftStreams_derive {α : Type} (oa : OracleComp (unifSpec + HashSpec) α)
    (h : IsQueryBoundP oa IsBaseDeriveQuery 0) :
    IsQueryBoundP (liftStreams (C := C) oa) IsDeriveQuery 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [liftStreams]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ IsBaseDeriveQuery t := h.1.resolve_right (lt_irrefl 0)
    simp only [ht, ite_false] at h
    unfold liftStreams at ih ⊢
    rw [simulateQ_query_bind]
    rcases t with n | x
    · exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨.inl id, fun u => by
        simpa [IsDeriveQuery] using ih u (h.2 u)⟩
    · exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨.inl ht, fun u => by
        simpa [IsDeriveQuery, ht] using ih u (h.2 u)⟩

/-- An honest commit call is a hash call at a commit input, not at a derive input. -/
private theorem isQueryBoundP_hiddenCommit (aes : Aes) (D : Coalition C) (i j : C.Party) (r : List Seed) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).commit .seedGen i j r) IsDeriveQuery 0 := by
  refine isQueryBoundP_liftStreams_derive _ ?_
  simp only [romHash, Hash.ofBytes, isQueryBoundP_map_iff]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + HashSpec)
    (.inr (EthLib.Base.listEquivByteArray.symm
      { data := (commitBytes Phase.seedGen i j r).toArray })))) IsBaseDeriveQuery 0
  rw [isQueryBoundP_query_iff]
  rintro ⟨k, L, h⟩
  exact absurd h (commitBytes_ne_deriveBytes i j r k L)

/-- A waiting step is quiet if each resumption advances to a value without making a query. -/
def QuietStep {α : Type} : Step (StreamWorld HashSpec C) C E RealSpec α → Prop
  | .wait _ resume => ∀ inbox, ∃ st, advance (resume inbox) = pure st
  | _ => True

/-- A post-condition of each computation of `sequenceFin` holds for each entry. -/
theorem sequenceFin_post {ι σ α : Type} {spec : OracleSpec ι} {Inv : σ → Prop} {Q : α → Prop} :
    ∀ {n : ℕ} (f : Fin n → StateT σ (OracleComp spec) α),
      (∀ i s, Inv s → ∀ z ∈ support ((f i).run s), Inv z.2 ∧ Q z.1) →
        ∀ s, Inv s → ∀ z ∈ support ((OverPermutation.sequenceFin f).run s), Inv z.2 ∧ ∀ i, Q (z.1 i)
  | 0, _, _, s, hs, z, hz => by
    simp only [OverPermutation.sequenceFin, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, fun i => i.elim0⟩
  | n + 1, f, hf, s, hs, z, hz => by
    simp only [OverPermutation.sequenceFin, StateT.run_bind, mem_support_bind_iff,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, w', hw', rfl⟩ := hz
    obtain ⟨hw1, hw2⟩ := hf 0 s hs w hw
    obtain ⟨hw'1, hw'2⟩ := sequenceFin_post (fun i : Fin n => f i.succ) (fun i => hf i.succ) _
      hw1 w' hw'
    exact ⟨hw'1, fun i => Fin.cases hw2 hw'2 i⟩

variable (aes : Aes) (D : Coalition C)

/-- The byte-world adversary preserves the log coverage of derivation cells. -/
theorem roles_adversary_preservesInv {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    StateT.PreservesInv ((byteWorld (C := C) aes).roles.adversary oa) TableLogged :=
  OracleComp.simulateQ_run_preservesInv _ _
    (fun t => streamCall_preservesInv aes true t (.inl rfl)) oa

private theorem roles_honest_preservesInv {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : IsQueryBoundP oa IsDeriveQuery 0) :
    StateT.PreservesInv ((byteWorld (C := C) aes).roles.honest oa) TableLogged :=
  preservesInv_simulateQ_of_bound _ _ IsDeriveQuery
    (fun t ht => streamCall_preservesInv aes false t (.inr ht)) oa h

/-- The first steps of the honest operators make only commit calls, and their next local steps make
no call. -/
theorem startSteps_post (parts : C.Party → Parts C) (s : TableState C) (hs : TableLogged s) :
    ∀ z ∈ support ((startSteps (byteWorld (C := C) aes).roles D fun i =>
      (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))).run s),
      TableLogged z.2 ∧ ∀ j, QuietStep (z.1 j) := by
  refine sequenceFin_post _ (fun i s hs z hz => ?_) s hs
  split_ifs at hz with hi
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, trivial⟩
  · have hsg : (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) =
        commitRevealEcho ((byteWorld (C := C) aes).emulatedHash D) .seedGen i (parts i) >>=
          fun keys => pure (⟨halfOf 0 keys.1, keys.2.1, keys.2.2⟩ : Tsig.Keys C) := rfl
    simp only [] at hz
    rw [hsg, advance_setup_start] at hz
    simp only [ForgerWorld.roles, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨roles_honest_preservesInv aes _ (isQueryBoundP_mapM_zero _
      (fun j => isQueryBoundP_hiddenCommit aes D i j _) _) s hs w hw, fun inbox => ?_⟩
    unfold exchangeResume
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, advance_exchange_bind _ _⟩

/-- The commit round keeps `TableLogged` when the next local steps of the honest operators make no
call. -/
private theorem stepRound_preservesInv (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (hq : ∀ j, QuietStep (steps j)) :
    StateT.PreservesInv (stepRound (byteWorld (C := C) aes).roles D A state steps) TableLogged := by
  unfold stepRound
  refine StateT.PreservesInv.bind' (roles_adversary_preservesInv aes _) fun r => ?_
  obtain ⟨state', sent⟩ := r
  refine StateT.PreservesInv.bind' (sequenceFin_preservesInv _ fun j => ?_) fun _ =>
    StateT.PreservesInv.pure' _ _
  have hj := hq j
  split
  · exact StateT.PreservesInv.pure' _ _
  · next outbox resume heq =>
    rw [heq] at hj
    split_ifs
    · exact StateT.PreservesInv.pure' _ _
    · obtain ⟨st, hst⟩ := hj fun k => if k ∈ D.1 then sent k j else (steps k).delivered j
      rw [hst]
      simp only [ForgerWorld.roles, simulateQ_pure]
      exact StateT.PreservesInv.pure' _ _
  · exact StateT.PreservesInv.pure' _ _

/-- On `setupPrefix` from an empty table, each cell at a derive input holds a logged call. -/
theorem tableLogged_setupPrefix (A : NetAdversary (StreamWorld HashSpec C) C E) :
    ∀ z ∈ support ((setupPrefix aes D A).run ⟨∅, ∅, ∅, [], []⟩), TableLogged z.1.2.2 := by
  intro z hz
  have h0 : TableLogged (C := C) ⟨∅, ∅, ∅, [], []⟩ := fun x hx => by simp at hx
  unfold setupPrefix at hz
  simp only [byteWorld_honest_liftComp, StateT.run_bind, mem_support_bind_iff, StateT.run_lift,
    StateT.run_get, StateT.run_pure, support_pure, Set.mem_singleton_iff, bind_assoc, pure_bind]
    at hz
  obtain ⟨x, hx, x1, -, x2, hx2, x3, hx3, rfl⟩ := hz
  have h1 := roles_adversary_preservesInv aes A.start _ h0 x hx
  obtain ⟨h2, hq⟩ := startSteps_post aes D x1 x.2 h1 x2 hx2
  exact stepRound_preservesInv aes D A x.1 x2.1 hq x2.2 h2 x3 hx3

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.ChargeStep
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LayoutProof

/-!
# The first hit of one term

The shadow execution runs the flat stopped eager world from one state with each value `s` of the
seed of `T` (`reseed`).

- A query that reveals no `T` and is no candidate for two values has one step (`shadowImpl_reseed`).
- A reveal of `T`, or a stop with another cause, gives no later hit of `T` (`run_dead`).

`ChargeShadow.lean` proves `FirstHitShadow C` and `FirstHit C` from these steps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf.Charge

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open Tsig (Point)

variable {C : Committee} {T : C.Term}

/-! ## The flat steps -/

/-- The flat state of the stopped eager world, namely its state, the stop and the cache of the
random oracle. -/
abbrev FlatState (C : Committee) := ((EagerState C × Log C) × Option (Stop C)) × Cache

/-- The flat state with the master key `master₀` and the seed value `s` at `T`. -/
abbrev reseed (T : C.Term) (master₀ : MasterKey C) (s : BitVec 256) (p : FlatState C) : FlatState C :=
  ((reseedState T master₀ s p.1.1, p.1.2), p.2)

/-- The flat steps of the stopped eager world. -/
def shadowImpl (C : Committee) : QueryImpl (DistinguisherSpec C) (StateT (FlatState C) ProbComp) :=
  fun t => flat ((eagerWW C).stoppedOracle t)

theorem flat_run_of_eq {σ α : Type} {X Y : StateT σ RomComp α} {q q' : σ} {G : α × σ → α × σ}
    (h : X.run q = G <$> Y.run q') (c : Cache) :
    (flat X).run (q, c) = (fun z => ((G (z.1, z.2.1)).1, ((G (z.1, z.2.1)).2, z.2.2))) <$> (flat Y).run (q', c) := by
  simp only [flat_run, h, simulateQ_map, StateT.run_map, Functor.map_map]

/-- One flat step for two seed values. -/
theorem shadowImpl_reseed (layout : Layout) (T : C.Term) (master₀ : MasterKey C) {s s' : BitVec 256}
    (hs : Function.Injective (master₀.withSeed T s).seeds) (hs' : Function.Injective (master₀.withSeed T s').seeds)
    (p : FlatState C) (hp : p.1.2 = none) (t : (DistinguisherSpec C).Domain) (hc : ¬Candidate s t)
    (hc' : ¬Candidate s' t) (hrev : ¬Reveals T p.1.1.2 t) :
    (shadowImpl C t).run (reseed T master₀ s p) =
      Prod.map id (reseed T master₀ s) <$> (shadowImpl C t).run (reseed T master₀ s' p) := by
  obtain ⟨⟨st, fl⟩, c⟩ := p
  simp only at hp
  subst hp
  have h : ((eagerWW C).stoppedOracle t).run (reseedState T master₀ s st, none) =
      Prod.map id (Prod.map (reseedState T master₀ s) id) <$>
        ((eagerWW C).stoppedOracle t).run (reseedState T master₀ s' st, none) :=
    stoppedStep_reseed layout T master₀ hs hs' st t hc hc' hrev
  exact flat_run_of_eq h c

theorem mem_support_flat {σ α : Type} {X : StateT σ RomComp α} {q : σ} {c : Cache} {z : α × σ × Cache}
    (hz : z ∈ support ((flat X).run (q, c))) : (z.1, z.2.1) ∈ support (X.run q) := by
  rw [flat_run] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine support_simulateQ_run'_subset HashSpec.romImpl (X.run q) c ?_
  rw [StateT.run'_eq]
  simp only [support_map, Set.mem_image]
  exact ⟨w, hw, rfl⟩

/-! ## The log and the stop along a step -/

theorem Log.step_corrupt_subset {log next : Log C} {oneContext : Bool} {request : Request C}
    (h : log.step oneContext request = some next) : log.corrupt ⊆ next.corrupt := by
  cases request with
  | corrupt i =>
    simp only [Log.step] at h
    split_ifs at h
    cases h
    exact Finset.subset_insert _ _
  | eval i J x ec =>
    simp only [Log.step] at h
    split_ifs at h
    cases h
    exact subset_rfl
  | value x =>
    cases h
    exact subset_rfl

/-- The corrupt operators grow along a step. -/
theorem step_corrupt_subset (st : EagerState C × Log C) (t : (DistinguisherSpec C).Domain) :
    ∀ r ∈ support ((eagerW C).step st t), st.2.corrupt ⊆ r.2.2.corrupt := by
  intro r hr
  rcases t with ((n | input) | (i | ⟨i, J, x, ec⟩ | x))
  · simp only [TableWorld.step, support_map, Set.mem_image] at hr
    obtain ⟨_, -, rfl⟩ := hr
    exact subset_rfl
  · by_cases htag : Tagged input
    · simp only [TableWorld.step, htag, ↓reduceIte, support_map, Set.mem_image] at hr
      obtain ⟨_, -, rfl⟩ := hr
      exact subset_rfl
    · simp only [TableWorld.step, htag, ↓reduceIte, support_map, Set.mem_image] at hr
      obtain ⟨_, -, rfl⟩ := hr
      exact subset_rfl
  · simp only [TableWorld.step] at hr
    cases hlog : st.2.step true (.corrupt i) with
    | none =>
      simp only [hlog, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact subset_rfl
    | some next =>
      simp only [hlog, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, -, rfl⟩ := hr
      exact Log.step_corrupt_subset hlog
  · simp only [TableWorld.step] at hr
    cases hlog : st.2.step true (.eval i J x ec) with
    | none =>
      simp only [hlog, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact subset_rfl
    | some next =>
      simp only [hlog, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, -, _, -, rfl⟩ := hr
      exact Log.step_corrupt_subset hlog
  · simp only [TableWorld.step, support_map, Set.mem_image] at hr
    obtain ⟨_, -, rfl⟩ := hr
    exact subset_rfl

/-- After a reveal, `T` is not hidden. -/
theorem step_reveals (st : EagerState C × Log C) (t : (DistinguisherSpec C).Domain) (hrev : Reveals T st.2 t) :
    ∀ r ∈ support ((eagerW C).step st t), ¬Hidden r.2.2.corrupt T := by
  intro r hr
  rcases t with ((n | input) | (i | ⟨i, J, x, ec⟩ | x)) <;> simp only [Reveals] at hrev
  obtain ⟨hsome, hi⟩ := hrev
  obtain ⟨next, hlog⟩ := Option.isSome_iff_exists.mp hsome
  simp only [TableWorld.step, hlog, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨_, -, rfl⟩ := hr
  simp only [Log.step] at hlog
  split_ifs at hlog
  cases hlog
  exact fun h => hi (h (Finset.mem_insert_self i _))

theorem hidden_of_hitAt {seeds : C.Term → Seed} {corrupt : Finset C.Party} {T : C.Term}
    {t : (DistinguisherSpec C).Domain} (h : HitAt seeds corrupt T t) : Hidden corrupt T := by
  rcases t with ((_ | input) | _) <;> simp only [HitAt] at h
  exact h.2.1

/-- A stopped state that gives no later hit of `T`. -/
def Dead (T : C.Term) (q : (EagerState C × Log C) × Option (Stop C)) : Prop :=
  q.2 ≠ some (.hit T) ∧ (q.2 = none → ¬Hidden q.1.2.corrupt T)

theorem stoppedStep_dead (q : (EagerState C × Log C) × Option (Stop C)) (hq : Dead T q)
    (t : (DistinguisherSpec C).Domain) : ∀ r ∈ support ((eagerWW C).stoppedStep q t), Dead T r.2 := by
  intro r hr
  unfold World.stoppedStep at hr
  split_ifs at hr with h1 h2
  · simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact hq
  · simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    have hnone : q.2 = none := by simpa using h1
    refine ⟨fun h => hq.2 hnone ?_, fun h => by simp at h⟩
    simp only [Option.some.injEq, Stop.hit.injEq] at h
    exact h ▸ hidden_of_hitAt h2.choose_spec
  · simp only [support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have hnone : q.2 = none := by simpa using h1
    exact ⟨by simp, fun _ hh => hq.2 hnone (hh.trans' (step_corrupt_subset q.1 t r' hr'))⟩

theorem stoppedStep_not_hit {master₀ : MasterKey C} {s : BitVec 256} (q : (EagerState C × Log C) × Option (Stop C))
    (hq : q.2 = none) (hseeds : q.1.1.master.seeds = (master₀.withSeed T s).seeds) (t : (DistinguisherSpec C).Domain)
    (hc : ¬Candidate s t) : ∀ r ∈ support ((eagerWW C).stoppedStep q t), r.2.2 ≠ some (.hit T) := by
  intro r hr
  unfold World.stoppedStep at hr
  split_ifs at hr with h1 h2
  · simp [hq] at h1
  · simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    intro h
    simp only [Option.some.injEq, Stop.hit.injEq] at h
    have hhit : HitAt q.1.1.master.seeds q.1.2.corrupt T t := h ▸ h2.choose_spec
    rw [hseeds] at hhit
    exact hc (candidate_of_hitAt hhit)
  · simp only [support_map, Set.mem_image] at hr
    obtain ⟨r', -, rfl⟩ := hr
    simp

theorem stoppedStep_reveals (q : (EagerState C × Log C) × Option (Stop C)) (hq : q.2 = none)
    (t : (DistinguisherSpec C).Domain) (hrev : Reveals T q.1.2 t) :
    ∀ r ∈ support ((eagerWW C).stoppedStep q t), r.2.2 = none ∧ ¬Hidden r.2.1.2.corrupt T := by
  intro r hr
  have hnohit : ¬∃ T', HitAt (eagerWW C |>.seeds q.1) ((eagerWW C).corrupt q.1) T' t := by
    rintro ⟨T', h⟩
    rcases t with ((_ | _) | _) <;> simp only [Reveals, HitAt] at hrev h
  unfold World.stoppedStep at hr
  rw [ite_eq_right (by simp [hq]), dite_eq_right hnohit] at hr
  simp only [support_map, Set.mem_image] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  exact ⟨rfl, step_reveals q.1 t hrev r' hr'⟩

/-- A dead state gives no later hit of `T`. -/
theorem run_dead {α : Type} (oa : OracleComp (DistinguisherSpec C) α) (p : FlatState C) (hp : Dead T p.1) :
    ∀ z ∈ support ((simulateQ (shadowImpl C) oa).run p), z.2.1.2 ≠ some (.hit T) := fun z hz =>
  (support_simulateQ_inv (shadowImpl C) (fun p : FlatState C => Dead T p.1)
    (fun t p hp _z hz => stoppedStep_dead p.1 hp t _ (mem_support_flat (q := p.1) (c := p.2) hz)) oa p hp z hz).1

end ThresholdLeanXmss.Tprf.Charge

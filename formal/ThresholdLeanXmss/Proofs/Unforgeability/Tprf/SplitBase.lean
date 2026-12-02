module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Hops

/-!
# Maps of states for the hops of the simulation claim

- `StateMap φ m₁ m₂` says that `m₂` runs as `m₁` through the map `φ` of the state.
- `flat` puts the state of a world and the cache of the random oracle into one state.
- `TableWorld.stoppedFrom_flatMap` and `World.run_eq_of_flatMap` give one stopped run from a map
  that commutes with each step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open Tsig (Point Hash)

variable {C : Committee}

/-! ## Maps of states -/

/-- `m₂` runs as `m₁` through the map `φ` of the state, in each monad `m`. -/
def StateMap {m : Type → Type} [Monad m] {σ₁ σ₂ α : Type} (φ : σ₁ → σ₂) (m₁ : StateT σ₁ m α)
    (m₂ : StateT σ₂ m α) : Prop :=
  ∀ s, m₂.run (φ s) = Prod.map id φ <$> m₁.run s

section StateMap

variable {m : Type → Type} [Monad m] [LawfulMonad m] {σ₁ σ₂ : Type} {φ : σ₁ → σ₂}

theorem StateMap.pure {α : Type} (a : α) : StateMap φ (pure a : StateT σ₁ m α) (pure a) := fun s => by simp

theorem StateMap.bind {α β : Type} {m₁ : StateT σ₁ m α} {m₂ : StateT σ₂ m α} {f₁ : α → StateT σ₁ m β}
    {f₂ : α → StateT σ₂ m β} (h : StateMap φ m₁ m₂) (hf : ∀ a, StateMap φ (f₁ a) (f₂ a)) :
    StateMap φ (m₁ >>= f₁) (m₂ >>= f₂) := fun s => by
  simp only [StateT.run_bind, h s, bind_map_left, map_bind, Prod.map_fst, id, Prod.map_snd]
  exact bind_congr fun z => hf z.1 z.2

theorem StateMap.map {α β : Type} {m₁ : StateT σ₁ m α} {m₂ : StateT σ₂ m α} (f : α → β)
    (h : StateMap φ m₁ m₂) : StateMap φ (f <$> m₁) (f <$> m₂) := by
  simp only [map_eq_bind_pure_comp]
  exact h.bind fun a => StateMap.pure _

theorem StateMap.mapM {α β : Type} {f₁ : α → StateT σ₁ m β} {f₂ : α → StateT σ₂ m β}
    (h : ∀ a, StateMap φ (f₁ a) (f₂ a)) : ∀ l : List α, StateMap φ (l.mapM f₁) (l.mapM f₂)
  | [] => by simpa using StateMap.pure []
  | a :: l => by
    simp only [List.mapM_cons]
    exact (h a).bind fun b => (StateMap.mapM h l).bind fun bs => StateMap.pure _

/-- A run of an implementation through a map of its state. -/
theorem StateMap.simulateQ {ι : Type} {spec : OracleSpec ι} {α : Type} {impl₁ : QueryImpl spec (StateT σ₁ m)}
    {impl₂ : QueryImpl spec (StateT σ₂ m)} (h : ∀ t, StateMap φ (impl₁ t) (impl₂ t)) (oa : OracleComp spec α) :
    StateMap φ (simulateQ impl₁ oa) (simulateQ impl₂ oa) := fun s => by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, h t s, bind_map_left, map_bind]
    exact bind_congr fun z => ih _ _

/-- `F` runs through a map of the state if the PRF calls do. -/
theorem StateMap.F {hash₁ : Hash C (StateT σ₁ m)} {hash₂ : Hash C (StateT σ₂ m)}
    (h : ∀ seed x, StateMap φ (hash₁.prf seed x) (hash₂.prf seed x)) (seeds : C.Term → Seed) (x : Point) :
    StateMap φ (Tsig.F hash₁ seeds x) (Tsig.F hash₂ seeds x) :=
  (StateMap.mapM (fun T => h (seeds T) x) _).bind fun _ => StateMap.pure _

/-- `Eval'` runs through a map of the state if the PRF calls and the mask calls do. -/
theorem StateMap.eval {hash₁ : Hash C (StateT σ₁ m)} {hash₂ : Hash C (StateT σ₂ m)}
    (hprf : ∀ seed x, StateMap φ (hash₁.prf seed x) (hash₂.prf seed x))
    (hmask : ∀ key x message J, StateMap φ (hash₁.mask key x message J) (hash₂.mask key x message J))
    (keys : OperatorKeys C) (i : C.Party) (J : C.Quorum) (x : Point) (message : Message) :
    StateMap φ (evalShare hash₁ keys i J x message) (evalShare hash₂ keys i J x message) :=
  (StateMap.mapM (fun _ => hprf _ x) _).bind fun _ =>
    (StateMap.mapM (fun _ => hmask _ x message J) _).bind fun _ => StateMap.pure _

end StateMap

/-- An invariant of each step holds after a simulation. -/
theorem support_simulateQ_inv {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (h : ∀ t s, Inv s → ∀ z ∈ support ((impl t).run s), Inv z.2) (oa : OracleComp spec α) (s : σ) (hs : Inv s) :
    ∀ z ∈ support ((simulateQ impl oa).run s), Inv z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    exact ih w.1 w.2 (h t s hs w hw) z hz

/-! ## The world and the cache in one state -/

/-- The cache of the random oracle on bytes. -/
abbrev Cache := HashSpec.QueryCache

/-- A step of a world on its state and on the cache of the random oracle. -/
def flat {σ α : Type} (mx : StateT σ RomComp α) : StateT (σ × Cache) ProbComp α :=
  StateT.mk fun p => (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ HashSpec.romImpl (mx.run p.1)).run p.2

theorem flat_run {σ α : Type} (mx : StateT σ RomComp α) (p : σ × Cache) :
    (flat mx).run p = (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ HashSpec.romImpl (mx.run p.1)).run p.2 :=
  rfl

theorem flat_pure {σ α : Type} (a : α) : flat (pure a : StateT σ RomComp α) = pure a :=
  StateT.ext fun ⟨s, c⟩ => by simp [flat_run]

theorem flat_bind {σ α β : Type} (mx : StateT σ RomComp α) (f : α → StateT σ RomComp β) :
    flat (mx >>= f) = flat mx >>= fun a => flat (f a) :=
  StateT.ext fun ⟨s, c⟩ => by simp [flat_run, StateT.run_bind, map_bind, bind_map_left]

theorem flat_map {σ α β : Type} (g : α → β) (mx : StateT σ RomComp α) : flat (g <$> mx) = g <$> flat mx := by
  simp only [map_eq_bind_pure_comp, flat_bind, Function.comp_def, flat_pure]

/-- A simulation of a world, then of the random oracle, is one simulation of the flat steps. -/
theorem simulateQ_flat {ι : Type} {spec : OracleSpec ι} {σ α : Type} (impl : QueryImpl spec (StateT σ RomComp))
    (oa : OracleComp spec α) (s : σ) (c : Cache) :
    (simulateQ HashSpec.romImpl ((simulateQ impl oa).run s)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (fun t => flat (impl t)) oa).run (s, c) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, flat_run, bind_map_left, map_bind]
    exact bind_congr fun z => ih _ _ _

/-- A map of the state of a world keeps the cache. -/
theorem stateMap_flat {σ₁ σ₂ α : Type} {ψ : σ₁ → σ₂} {m₁ : StateT σ₁ RomComp α} {m₂ : StateT σ₂ RomComp α}
    (h : StateMap ψ m₁ m₂) : StateMap (Prod.map ψ id) (flat m₁) (flat m₂) := by
  rintro ⟨s, c⟩
  simp only [Prod.map_apply, id, flat_run, h s, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-! ## The hash calls through a morphism of monads -/

/-- The hash calls through a map of monads. -/
def mapHash {m n : Type → Type} (μ : ∀ {α}, m α → n α) (hash : Hash C m) : Hash C n :=
  ⟨fun input => μ (hash.lanes input), fun seed x => μ (hash.prf seed x), fun key x message J => μ (hash.mask key x message J)⟩

section MonadHom

variable {m n : Type → Type} [Monad m] [Monad n] {μ : ∀ {α}, m α → n α}

theorem F_map (hμ : Cslib.IsMonadHom m n μ) (hash : Hash C m) (seeds : C.Term → Seed) (x : Point) :
    μ (Tsig.F hash seeds x) = Tsig.F (mapHash μ hash) seeds x := by
  simp only [Tsig.F, hμ.map_bind, hμ.map_listMapM, hμ.map_pure]
  rfl

theorem evalShare_map (hμ : Cslib.IsMonadHom m n μ) (hash : Hash C m) (keys : OperatorKeys C) (i : C.Party)
    (J : C.Quorum) (x : Point) (message : Message) :
    μ (evalShare hash keys i J x message) = evalShare (mapHash μ hash) keys i J x message := by
  simp only [evalShare, Tsig.eval, hμ.map_bind, hμ.map_listMapM, hμ.map_pure]
  rfl

end MonadHom

theorem flat_isMonadHom {σ : Type} :
    Cslib.IsMonadHom (StateT σ RomComp) (StateT (σ × Cache) ProbComp) (fun mx => flat mx) :=
  Cslib.IsMonadHom.mk' flat_pure flat_bind

/-- A map of the flat state, after a bind of the flat run. -/
theorem flat_run_bind_of_stateMap {σ₁ σ₂ α β : Type} {φ : σ₁ × Cache → σ₂ × Cache} {m₁ : StateT σ₁ RomComp α}
    {m₂ : StateT σ₂ RomComp α} (h : StateMap φ (flat m₁) (flat m₂)) (p : σ₁ × Cache)
    (g : (α × σ₂) × Cache → ProbComp β) :
    (simulateQ HashSpec.romImpl (m₂.run (φ p).1)).run (φ p).2 >>= g =
      (simulateQ HashSpec.romImpl (m₁.run p.1)).run p.2 >>= fun z =>
        g ((z.1.1, (φ (z.1.2, z.2)).1), (φ (z.1.2, z.2)).2) := by
  have h' := congrArg (· >>= fun w => g ((w.1, w.2.1), w.2.2)) (h p)
  simpa only [flat_run, bind_map_left, Prod.map_apply, id] using h'

/-- A common map of the output keeps a map of the flat state. -/
theorem stateMap_flat_map {σ₁ σ₂ α β : Type} {φ : σ₁ × Cache → σ₂ × Cache} {m₁ : StateT σ₁ RomComp α}
    {m₂ : StateT σ₂ RomComp α} (g : α → β) (h : StateMap φ (flat m₁) (flat m₂)) :
    StateMap φ (flat (g <$> m₁)) (flat (g <$> m₂)) := by
  rw [flat_map, flat_map]
  exact h.map g

/-- The PRF calls and the mask calls of a world through a map of the flat state. -/
theorem TableWorld.hash_flatMap (world₁ world₂ : TableWorld C) {φ : world₁.State × Cache → world₂.State × Cache}
    (hread : ∀ input, Tagged input → StateMap φ (flat (world₁.read input)) (flat (world₂.read input))) :
    (∀ seed x, StateMap φ ((mapHash flat world₁.hash).prf seed x) ((mapHash flat world₂.hash).prf seed x)) ∧
      ∀ key x message J,
        StateMap φ ((mapHash flat world₁.hash).mask key x message J) ((mapHash flat world₂.hash).mask key x message J) :=
  ⟨fun seed x => stateMap_flat_map _ (stateMap_flat_map _ (hread _ (Layout.prf_tagged seed x))),
    fun key x message J => stateMap_flat_map _ (stateMap_flat_map _ (hread _ (Layout.mask_tagged key x message J)))⟩

/-- The flat state of a world with its log, from a map of the flat state of the world. The log
stays. -/
def tableFlatMap {σ₁ σ₂ : Type} (φ : σ₁ × Cache → σ₂ × Cache) (p : (σ₁ × Log C) × Cache) : (σ₂ × Log C) × Cache :=
  (((φ (p.1.1, p.2)).1, p.1.2), (φ (p.1.1, p.2)).2)

/-- The steps of two worlds with a private table through a map of the flat state. The map
keeps the master key, and it commutes with the tagged reads, with the hash calls with no tag, with
`value` and with `expose`. -/
theorem TableWorld.step_flatMap (world₁ world₂ : TableWorld C) (φ : world₁.State × Cache → world₂.State × Cache)
    (hmaster : ∀ p, world₂.master (φ p).1 = world₁.master p.1)
    (hread : ∀ input, Tagged input → StateMap φ (flat (world₁.read input)) (flat (world₂.read input)))
    (hrandom : ∀ input, ¬Tagged input →
      StateMap φ (flat (StateT.lift (liftM ((unifSpec + HashSpec).query (.inr input))) : StateT world₁.State RomComp _))
        (flat (StateT.lift (liftM ((unifSpec + HashSpec).query (.inr input))) : StateT world₂.State RomComp _)))
    (hvalue : ∀ x, StateMap φ (flat (world₁.value world₁.hash x)) (flat (world₂.value world₂.hash x)))
    (hexpose : ∀ log x, StateMap φ (flat (world₁.expose log x)) (flat (world₂.expose log x)))
    (t : (DistinguisherSpec C).Domain) :
    StateMap (tableFlatMap φ) (flat (StateT.mk fun s => world₁.step s t)) (flat (StateT.mk fun s => world₂.step s t)) := by
  obtain ⟨hprf, hmask⟩ := TableWorld.hash_flatMap world₁ world₂ hread
  rintro ⟨⟨s, log⟩, c⟩
  rcases t with ((n | input) | (i | ⟨i, J, x, ec⟩ | x))
  · have hcoin : ∀ c' : Cache, (unifFwdImpl HashSpec n).run c' = (fun u => (u, c')) <$> (unifSpec.query n : ProbComp _) :=
      fun c' => roSim.run_apply_inl (ro := HashSpec.randomOracle) n c'
    simp [flat_run, TableWorld.step, tableFlatMap, hcoin]
  · by_cases htag : Tagged input
    · have h := congrArg (fun mx => (fun w : _ × _ => (w.1, (w.2.1, log), w.2.2)) <$> mx) (hread input htag (s, c))
      simp only [flat_run, Functor.map_map] at h
      simp only [flat_run, StateT.run_mk, TableWorld.step, htag, ite_true, simulateQ_map, StateT.run_map,
        Functor.map_map]
      exact h.trans rfl
    · have h := congrArg (fun mx => (fun w : _ × _ => (w.1, (w.2.1, log), w.2.2)) <$> mx)
        (hrandom input htag (s, c))
      simp only [flat_run, Functor.map_map, StateT.run_lift, bind_pure_comp, simulateQ_map, StateT.run_map] at h
      simp only [flat_run, StateT.run_mk, TableWorld.step, htag, ite_false, simulateQ_map, StateT.run_map,
        Functor.map_map]
      exact h.trans rfl
  · simp only [flat_run, StateT.run_mk, TableWorld.step, tableFlatMap]
    cases log.step true (.corrupt i) with
    | none => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
    | some next =>
      simp only [simulateQ_bind, StateT.run_bind, map_bind]
      rw [flat_run_bind_of_stateMap (hexpose next none) (s, c)]
      refine bind_congr fun z => ?_
      simp only [hmaster, simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  · simp only [flat_run, StateT.run_mk, TableWorld.step, tableFlatMap]
    cases log.step true (.eval i J x ec) with
    | none => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
    | some next =>
      simp only [simulateQ_bind, StateT.run_bind, map_bind]
      rw [flat_run_bind_of_stateMap (hexpose next (some x)) (s, c)]
      refine bind_congr fun z => ?_
      rw [hmaster]
      have h := StateMap.eval hprf hmask ((world₁.master z.1.2).keys i) i J x ec
      rw [← evalShare_map flat_isMonadHom, ← evalShare_map flat_isMonadHom] at h
      rw [flat_run_bind_of_stateMap h (z.1.2, z.2)]
      simp only [simulateQ_pure, StateT.run_pure, Functor.map_map]
      rfl
  · have h := congrArg (fun mx => (fun w : _ × _ => (w.1, (w.2.1, log), w.2.2)) <$> mx) (hvalue x (s, c))
    simp only [flat_run, Functor.map_map] at h
    simp only [flat_run, StateT.run_mk, TableWorld.step, simulateQ_map, StateT.run_map, Functor.map_map]
    exact h.trans rfl

/-- The oracle of the stopped experiment of a world. -/
def World.stoppedOracle (world : World C) :
    QueryImpl (DistinguisherSpec C) (StateT (world.State × Option (Stop C)) RomComp) :=
  fun t => StateT.mk fun st => world.stoppedStep st t

theorem World.stoppedFrom_eq (world : World C) {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α)
    (state : world.State) :
    world.stoppedFrom distinguisher state = (fun r => (r.1, r.2.2)) <$> (simulateQ world.stoppedOracle distinguisher).run
      (state, if Function.Injective (world.seeds state) then none else some .collision) :=
  rfl

/-! ## A stopped run through a map of the flat state -/

/-- The flat state of a stopped run from a map of the flat state of a world. The stop stays. -/
def stoppedFlatMap {σ₁ σ₂ : Type} (φ : σ₁ × Cache → σ₂ × Cache) (p : (σ₁ × Option (Stop C)) × Cache) :
    (σ₂ × Option (Stop C)) × Cache :=
  (((φ (p.1.1, p.2)).1, p.1.2), (φ (p.1.1, p.2)).2)

/-- A flat step that commutes with a map of the flat state gives a flat stopped step that commutes
with it. -/
theorem World.flatStoppedStep_map (world₁ world₂ : World C) (φ : world₁.State × Cache → world₂.State × Cache)
    (hseeds : ∀ p, world₂.seeds (φ p).1 = world₁.seeds p.1)
    (hcorrupt : ∀ p, world₂.corrupt (φ p).1 = world₁.corrupt p.1)
    (hstep : ∀ t, StateMap φ (flat (StateT.mk fun s => world₁.step s t)) (flat (StateT.mk fun s => world₂.step s t)))
    (t : (DistinguisherSpec C).Domain) :
    StateMap (stoppedFlatMap φ) (flat (world₁.stoppedOracle t)) (flat (world₂.stoppedOracle t)) := by
  rintro ⟨⟨s, stop⟩, c⟩
  simp only [flat_run, World.stoppedOracle, StateT.run_mk, World.stoppedStep, stoppedFlatMap]
  rw [hseeds, hcorrupt]
  split_ifs
  · simp [stoppedFlatMap]
  · simp [stoppedFlatMap]
  · have h := congrArg (fun mx => (fun w : _ × _ => (w.1, (w.2.1, (none : Option (Stop C))), w.2.2)) <$> mx)
      (hstep t (s, c))
    simp only [flat_run, StateT.run_mk, Functor.map_map] at h
    simp only [simulateQ_map, StateT.run_map, Functor.map_map]
    exact h.trans rfl

/-- The stopped experiment as one simulation of the flat stopped steps. -/
theorem World.run_eq_flat (world : World C) {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) :
    world.run distinguisher = (simulateQ HashSpec.romImpl world.init).run ∅ >>= fun z =>
      (fun w => (w.1, w.2.1.2)) <$> (simulateQ (fun t => flat (world.stoppedOracle t)) distinguisher).run
        ((z.1, if Function.Injective (world.seeds z.1) then none else some .collision), z.2) := by
  rw [World.run, EthLib.Cryptography.SufCma.runIn_randomOracleModel, StateT.run'_eq, simulateQ_bind,
    StateT.run_bind, map_bind]
  refine bind_congr fun z => ?_
  rw [World.stoppedFrom_eq, simulateQ_map, StateT.run_map, simulateQ_flat, Functor.map_map, Functor.map_map]

/-- A stopped run from one start through a map of the flat state. -/
theorem World.stoppedFrom_flatMap (world₁ world₂ : World C) (φ : world₁.State × Cache → world₂.State × Cache)
    (hseeds : ∀ p, world₂.seeds (φ p).1 = world₁.seeds p.1)
    (hcorrupt : ∀ p, world₂.corrupt (φ p).1 = world₁.corrupt p.1)
    (hstep : ∀ t, StateMap φ (flat (StateT.mk fun s => world₁.step s t)) (flat (StateT.mk fun s => world₂.step s t)))
    {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) (s : world₁.State) (c : Cache) :
    (simulateQ HashSpec.romImpl (world₂.stoppedFrom distinguisher (φ (s, c)).1)).run' (φ (s, c)).2 =
      (simulateQ HashSpec.romImpl (world₁.stoppedFrom distinguisher s)).run' c := by
  have h := StateMap.simulateQ (World.flatStoppedStep_map world₁ world₂ φ hseeds hcorrupt hstep) distinguisher
    ((s, if Function.Injective (world₁.seeds s) then none else some .collision), c)
  simp only [stoppedFlatMap] at h
  rw [World.stoppedFrom_eq, World.stoppedFrom_eq, StateT.run'_eq, StateT.run'_eq, simulateQ_map, simulateQ_map,
    StateT.run_map, StateT.run_map, simulateQ_flat, simulateQ_flat, hseeds, h]
  simp only [Functor.map_map]
  rfl

/-- One stopped run through a map of the flat state. -/
theorem World.run_eq_of_flatMap (world₁ world₂ : World C) (φ : world₁.State × Cache → world₂.State × Cache)
    (hseeds : ∀ p, world₂.seeds (φ p).1 = world₁.seeds p.1)
    (hcorrupt : ∀ p, world₂.corrupt (φ p).1 = world₁.corrupt p.1)
    (hstep : ∀ t, StateMap φ (flat (StateT.mk fun s => world₁.step s t)) (flat (StateT.mk fun s => world₂.step s t)))
    (hinit : (simulateQ HashSpec.romImpl world₂.init).run ∅ = φ <$> (simulateQ HashSpec.romImpl world₁.init).run ∅)
    {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) :
    world₁.run distinguisher = world₂.run distinguisher := by
  rw [World.run_eq_flat, World.run_eq_flat, hinit, bind_map_left]
  refine bind_congr fun z => ?_
  have h := StateMap.simulateQ (World.flatStoppedStep_map world₁ world₂ φ hseeds hcorrupt hstep) distinguisher
    ((z.1, if Function.Injective (world₁.seeds z.1) then none else some .collision), z.2)
  simp only [stoppedFlatMap] at h
  rw [hseeds, h, Functor.map_map]
  rfl

/-- One stopped run of two worlds with a private table through a map of the flat state. -/
theorem TableWorld.run_eq_of_flatMap (world₁ world₂ : TableWorld C) (φ : world₁.State × Cache → world₂.State × Cache)
    (hmaster : ∀ p, world₂.master (φ p).1 = world₁.master p.1)
    (hread : ∀ input, Tagged input → StateMap φ (flat (world₁.read input)) (flat (world₂.read input)))
    (hrandom : ∀ input, ¬Tagged input →
      StateMap φ (flat (StateT.lift (liftM ((unifSpec + HashSpec).query (.inr input))) : StateT world₁.State RomComp _))
        (flat (StateT.lift (liftM ((unifSpec + HashSpec).query (.inr input))) : StateT world₂.State RomComp _)))
    (hvalue : ∀ x, StateMap φ (flat (world₁.value world₁.hash x)) (flat (world₂.value world₂.hash x)))
    (hexpose : ∀ log x, StateMap φ (flat (world₁.expose log x)) (flat (world₂.expose log x)))
    (hinit : (simulateQ HashSpec.romImpl world₂.init).run ∅ = φ <$> (simulateQ HashSpec.romImpl world₁.init).run ∅)
    {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) :
    world₁.world.run distinguisher = world₂.world.run distinguisher := by
  refine World.run_eq_of_flatMap world₁.world world₂.world (tableFlatMap φ) (fun p => ?_) (fun _ => rfl)
    (TableWorld.step_flatMap world₁ world₂ φ hmaster hread hrandom hvalue hexpose) ?_ distinguisher
  · simp only [TableWorld.world, tableFlatMap, hmaster]
  · simp only [TableWorld.world, simulateQ_map, StateT.run_map, hinit, Functor.map_map]
    rfl

/-- A stopped run of two worlds with a private table from one start, through a map of the flat
state. -/
theorem TableWorld.stoppedFrom_flatMap (world₁ world₂ : TableWorld C) (φ : world₁.State × Cache → world₂.State × Cache)
    (hmaster : ∀ p, world₂.master (φ p).1 = world₁.master p.1)
    (hread : ∀ input, Tagged input → StateMap φ (flat (world₁.read input)) (flat (world₂.read input)))
    (hrandom : ∀ input, ¬Tagged input →
      StateMap φ (flat (StateT.lift (liftM ((unifSpec + HashSpec).query (.inr input))) : StateT world₁.State RomComp _))
        (flat (StateT.lift (liftM ((unifSpec + HashSpec).query (.inr input))) : StateT world₂.State RomComp _)))
    (hvalue : ∀ x, StateMap φ (flat (world₁.value world₁.hash x)) (flat (world₂.value world₂.hash x)))
    (hexpose : ∀ log x, StateMap φ (flat (world₁.expose log x)) (flat (world₂.expose log x)))
    {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) (s : world₁.State) (log : Log C) (c : Cache) :
    (simulateQ HashSpec.romImpl (world₂.world.stoppedFrom distinguisher ((φ (s, c)).1, log))).run' (φ (s, c)).2 =
      (simulateQ HashSpec.romImpl (world₁.world.stoppedFrom distinguisher (s, log))).run' c :=
  World.stoppedFrom_flatMap world₁.world world₂.world (tableFlatMap φ)
    (fun p => by simp only [TableWorld.world, tableFlatMap, hmaster]) (fun _ => rfl)
    (TableWorld.step_flatMap world₁ world₂ φ hmaster hread hrandom hvalue hexpose) distinguisher (s, log) c

theorem stateMap_lift {σ₁ σ₂ α : Type} (ψ : σ₁ → σ₂) (mx : RomComp α) :
    StateMap ψ (StateT.lift mx) (StateT.lift mx) := fun s => by
  simp [StateT.run_lift]

/-- A stopped run of two worlds with a private table from one start, through a map of the state. -/
theorem TableWorld.stoppedFrom_map (world₁ world₂ : TableWorld C) (ψ : world₁.State → world₂.State)
    (hmaster : ∀ s, world₂.master (ψ s) = world₁.master s)
    (hread : ∀ input, StateMap ψ (world₁.read input) (world₂.read input))
    (hvalue : ∀ x, StateMap ψ (world₁.value world₁.hash x) (world₂.value world₂.hash x))
    (hexpose : ∀ log x, StateMap ψ (world₁.expose log x) (world₂.expose log x))
    {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) (s : world₁.State) (log : Log C) (c : Cache) :
    (simulateQ HashSpec.romImpl (world₂.world.stoppedFrom distinguisher (ψ s, log))).run' c =
      (simulateQ HashSpec.romImpl (world₁.world.stoppedFrom distinguisher (s, log))).run' c :=
  TableWorld.stoppedFrom_flatMap world₁ world₂ (Prod.map ψ id) (fun p => hmaster p.1)
    (fun input _ => stateMap_flat (hread input)) (fun _ _ => stateMap_flat (stateMap_lift ψ _))
    (fun x => stateMap_flat (hvalue x)) (fun log x => stateMap_flat (hexpose log x)) distinguisher s log c

end ThresholdLeanXmss.Tprf

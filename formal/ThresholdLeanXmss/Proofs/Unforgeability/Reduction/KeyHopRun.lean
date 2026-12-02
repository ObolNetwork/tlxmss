module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.CouplingRunners
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyValue

/-!
# The key hop: two sources through the ideal experiment

`KeyHop C` compares the ideal experiment over two sources of `f`. The code of the experiment is the
same for each source, so a relation of two reads is a relation of two experiments. `SourceMap.run`
takes a map of two sources, and `SourceFill.run` a fill of a source, through the experiment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.KeyHopProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec)
open ThresholdLeanXmss.Tprf
open Tsig (Point)

variable {C : Committee}

/-- A run in the random-oracle model only adds entries to the cache. -/
theorem cache_le_of_mem_support {β : Type} (x : RomComp β) (c : Cache) :
    ∀ z ∈ support (romRun x c), c ≤ z.2 := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure a =>
    intro z hz
    simp only [romRun, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    simp [hz]
  | query_bind t k ih =>
    intro z hz
    simp only [romRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    refine le_trans ?_ (ih w.1 w.2 z hz)
    rcases t with n | input
    · rw [roSim.run_apply_inl (ro := HashSpec.randomOracle) n c, support_map] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact le_rfl
    · exact QueryImpl.withCaching_cache_le _ input c w hw

/-! ## Runs from each cache above a fixed cache -/

section Runs

variable (c₀ : Cache)

/-- `y` runs as `x` with the map `ψ` on the output, from each cache above `c₀`. -/
def RunsAsAt {β β' : Type} (ψ : β → β') (x : RomComp β) (y : RomComp β') : Prop :=
  ∀ c, c₀ ≤ c → romRun y c =ᵈ (fun z => (ψ z.1, z.2)) <$> romRun x c

/-- `m₂` from `φ s` has the law of `m₁` from `s`, with `φ` on the end state, in the random-oracle
model from each cache above `c₀`. A read of the row source makes hash calls, and from such a cache
these calls make no new entry. -/
def RunsAs {σ τ α : Type} (φ : σ → τ) (m₁ : StateT σ RomComp α) (m₂ : StateT τ RomComp α) : Prop :=
  ∀ s, RunsAsAt c₀ (Prod.map id φ) (m₁.run s) (m₂.run (φ s))

variable {c₀}

theorem RunsAsAt.pure {β β' : Type} (ψ : β → β') (b : β) : RunsAsAt c₀ ψ (Pure.pure b) (Pure.pure (ψ b)) :=
  fun c _ => by
    simp only [romRun, simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.refl _

theorem RunsAsAt.of_eq {β β' : Type} {ψ : β → β'} {x : RomComp β} {y : RomComp β'} (h : y = ψ <$> x) :
    RunsAsAt c₀ ψ x y := fun c _ => by
  simp only [romRun, h, simulateQ_map, StateT.run_map]
  exact EvalDistEq.refl _

theorem RunsAsAt.bind {β β' γ γ' : Type} {ψ : β → β'} {ψ' : γ → γ'} {x : RomComp β} {y : RomComp β'}
    (h : RunsAsAt c₀ ψ x y) {k₁ : β → RomComp γ} {k₂ : β' → RomComp γ'}
    (hk : ∀ b, RunsAsAt c₀ ψ' (k₁ b) (k₂ (ψ b))) : RunsAsAt c₀ ψ' (x >>= k₁) (y >>= k₂) := fun c hc => by
  simp only [romRun, simulateQ_bind, StateT.run_bind]
  calc ((simulateQ HashSpec.romImpl y).run c >>= fun z => (simulateQ HashSpec.romImpl (k₂ z.1)).run z.2)
      = romRun y c >>= fun z => romRun (k₂ z.1) z.2 := rfl
    _ =ᵈ ((fun z => (ψ z.1, z.2)) <$> romRun x c) >>= fun z => romRun (k₂ z.1) z.2 := (h c hc).bind_left _
    _ = romRun x c >>= fun z => romRun (k₂ (ψ z.1)) z.2 := by simp only [bind_map_left]
    _ =ᵈ romRun x c >>= fun z => (fun w => (ψ' w.1, w.2)) <$> romRun (k₁ z.1) z.2 :=
        EvalDistEq.bind_congr_of_support _ fun z hz =>
          hk z.1 z.2 (le_trans hc (cache_le_of_mem_support x c z hz))
    _ = _ := by simp only [romRun, map_bind]

theorem RunsAsAt.map {β β' γ γ' : Type} {ψ : β → β'} {ψ' : γ → γ'} {x : RomComp β} {y : RomComp β'}
    (h : RunsAsAt c₀ ψ x y) (f : β → γ) (f' : β' → γ') (hf : ∀ b, f' (ψ b) = ψ' (f b)) :
    RunsAsAt c₀ ψ' (f <$> x) (f' <$> y) := by
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact h.bind fun b => by simpa only [hf] using RunsAsAt.pure ψ' (f b)

variable {σ τ : Type} {φ : σ → τ}

theorem RunsAs.pure {α : Type} (a : α) : RunsAs c₀ φ (Pure.pure a) (Pure.pure a) := fun s => by
  simp only [StateT.run_pure]
  exact RunsAsAt.pure (c₀ := c₀) (Prod.map id φ) (a, s)

theorem RunsAs.bind {α β : Type} {m₁ : StateT σ RomComp α} {m₂ : StateT τ RomComp α}
    {f₁ : α → StateT σ RomComp β} {f₂ : α → StateT τ RomComp β} (h : RunsAs c₀ φ m₁ m₂)
    (hf : ∀ a, RunsAs c₀ φ (f₁ a) (f₂ a)) : RunsAs c₀ φ (m₁ >>= f₁) (m₂ >>= f₂) := fun s => by
  simp only [StateT.run_bind]
  exact (h s).bind fun z => hf z.1 z.2

theorem RunsAs.map {α β : Type} {m₁ : StateT σ RomComp α} {m₂ : StateT τ RomComp α} (f : α → β)
    (h : RunsAs c₀ φ m₁ m₂) : RunsAs c₀ φ (f <$> m₁) (f <$> m₂) := by
  simp only [map_eq_bind_pure_comp]
  exact h.bind fun a => RunsAs.pure _

theorem RunsAs.of_stateMap {α : Type} {m₁ : StateT σ RomComp α} {m₂ : StateT τ RomComp α}
    (h : StateMap φ m₁ m₂) : RunsAs c₀ φ m₁ m₂ :=
  fun s => RunsAsAt.of_eq (h s)

theorem RunsAs.simulateQ {ι : Type} {spec : OracleSpec ι} {impl₁ : QueryImpl spec (StateT σ RomComp)}
    {impl₂ : QueryImpl spec (StateT τ RomComp)} (h : ∀ t, RunsAs c₀ φ (impl₁ t) (impl₂ t)) {α : Type}
    (oa : OracleComp spec α) : RunsAs c₀ φ (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [simulateQ_pure] using RunsAs.pure a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact (h t).bind ih

end Runs

/-! ## The ideal experiment over a source -/

/-- The oracle of `idealOver`. -/
def overOracle (source : TableSource) :
    QueryImpl (DistinguisherSpec C) (StateT (Log C × source.State × SimulatorState C) RomComp) :=
  fun t => StateT.mk fun st => idealStepOver source st t

theorem idealOver_eq (source : TableSource) {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) :
    idealOver source body = (do
      let state ← (liftM (simulator C).init : RomComp _)
      let (publicParam, table) ← source.init
      (simulateQ (overOracle source) (body publicParam)).run' (Log.empty, table, state)) := rfl

/-- A coin of a simulator keeps each map of the source state. -/
theorem stateMap_coin {σ τ : Type} (φ : σ → τ) (n : ℕ) :
    StateMap φ (QueryImpl.ofLift unifSpec (StateT σ RomComp) n) (QueryImpl.ofLift unifSpec (StateT τ RomComp) n) :=
  fun s => stateMap_lift φ _ s

/-! ## A map of two sources -/

section Map

variable {c₀ : Cache}

/-- A map of the states of two sources that takes each read to a read, from each cache
above `c₀`. -/
structure SourceMap (c₀ : Cache) (S₁ S₂ : TableSource) where
  map : S₁.State → S₂.State
  read : ∀ x, RunsAs c₀ map (S₁.read x) (S₂.read x)

variable {S₁ S₂ : TableSource} (Φ : SourceMap c₀ S₁ S₂)

/-- The map on the state of the ideal experiment. -/
def SourceMap.triple (st : Log C × S₁.State × SimulatorState C) : Log C × S₂.State × SimulatorState C :=
  (st.1, Φ.map st.2.1, st.2.2)

theorem SourceMap.simulator {α : Type} (log : Log C) (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α)
    (state : SimulatorState C) :
    RunsAs c₀ Φ.map (runSimulatorOver S₁ log step state) (runSimulatorOver S₂ log step state) := by
  refine RunsAs.simulateQ (fun t => ?_) _
  rcases t with n | x
  · exact RunsAs.of_stateMap (stateMap_coin Φ.map n)
  · change RunsAs c₀ Φ.map (exposedOver S₁ log x) (exposedOver S₂ log x)
    unfold exposedOver
    split_ifs
    · exact (Φ.read x).map some
    · exact RunsAs.pure none

theorem SourceMap.step (st : Log C × S₁.State × SimulatorState C) (t : (DistinguisherSpec C).Domain) :
    RunsAsAt c₀ (Prod.map id Φ.triple) (idealStepOver S₁ st t) (idealStepOver S₂ (Φ.triple st) t) := by
  obtain ⟨log, s, state⟩ := st
  rcases t with (n | input) | (i | ⟨i, J, x, ec⟩ | x)
  · exact RunsAsAt.of_eq (by simp only [idealStepOver, Functor.map_map]; rfl)
  · by_cases htag : Tagged input
    · simp only [idealStepOver, htag, ite_true]
      exact (Φ.simulator log _ state s).bind fun _ => RunsAsAt.pure _ _
    · exact RunsAsAt.of_eq (by simp only [idealStepOver, htag, ite_false, Functor.map_map]; rfl)
  · simp only [idealStepOver, SourceMap.triple]
    cases log.step true (.corrupt i) with
    | none => exact RunsAsAt.pure _ _
    | some next => exact (Φ.simulator next _ state s).bind fun _ => RunsAsAt.pure _ _
  · simp only [idealStepOver, SourceMap.triple]
    cases log.step true (.eval i J x ec) with
    | none => exact RunsAsAt.pure _ _
    | some next => exact (Φ.simulator next _ state s).bind fun _ => RunsAsAt.pure _ _
  · simp only [idealStepOver, SourceMap.triple]
    exact (Φ.read x s).bind fun _ => RunsAsAt.pure _ _

/-- A map of two sources through the ideal experiment. -/
theorem SourceMap.run {α : Type} (oa : OracleComp (DistinguisherSpec C) α) (st : Log C × S₁.State × SimulatorState C) :
    RunsAsAt c₀ id ((simulateQ (overOracle S₁) oa).run' st) ((simulateQ (overOracle S₂) oa).run' (Φ.triple st)) := by
  have h := RunsAs.simulateQ (c₀ := c₀) (φ := Φ.triple) (impl₁ := overOracle S₁) (impl₂ := overOracle S₂)
    (fun t st => Φ.step st t) oa st
  simpa only [StateT.run'_eq] using h.map Prod.fst Prod.fst fun _ => rfl

end Map

/-! ## A fill of a source -/

section Fill

variable {G : Type} [SampleableType G] [Countable G]

/-- A fill of the state of a source that each read commutes with. -/
structure SourceFill (G : Type) [SampleableType G] (S : TableSource) where
  fill : G → S.State → S.State
  read : ∀ x, Fills fill (S.read x) (S.read x)

variable {S : TableSource} (Ψ : SourceFill G S)

/-- The fill on the state of the ideal experiment. -/
def SourceFill.triple (g : G) (st : Log C × S.State × SimulatorState C) : Log C × S.State × SimulatorState C :=
  (st.1, Ψ.fill g st.2.1, st.2.2)

theorem SourceFill.simulator {α : Type} (log : Log C) (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α)
    (state : SimulatorState C) :
    Fills Ψ.fill (runSimulatorOver S log step state) (runSimulatorOver S log step state) := by
  refine Fills.simulateQ (fun t => ?_) _
  rcases t with n | x
  · exact Fills.of_stateMap fun g => stateMap_coin (Ψ.fill g) n
  · change Fills Ψ.fill (exposedOver S log x) (exposedOver S log x)
    unfold exposedOver
    split_ifs
    · simp only [map_eq_bind_pure_comp]
      exact (Ψ.read x).bind fun a => Fills.pure _
    · exact Fills.pure none

theorem SourceFill.step (st : Log C × S.State × SimulatorState C) (t : (DistinguisherSpec C).Domain) :
    FillsAt (fun g z => (z.1, Ψ.triple g z.2)) (idealStepOver S st t) (fun g => idealStepOver S (Ψ.triple g st) t) := by
  obtain ⟨log, s, state⟩ := st
  rcases t with (n | input) | (i | ⟨i, J, x, ec⟩ | x)
  · exact FillsAt.of_map fun g => by simp only [idealStepOver, Functor.map_map]
  · by_cases htag : Tagged input
    · simp only [idealStepOver, htag, ite_true, SourceFill.triple]
      exact (Ψ.simulator log _ state s).bind fun _ => FillsAt.pure _ _
    · exact FillsAt.of_map fun g => by simp only [idealStepOver, htag, ite_false, Functor.map_map]
  · simp only [idealStepOver, SourceFill.triple]
    cases log.step true (.corrupt i) with
    | none => exact FillsAt.pure _ _
    | some next => exact (Ψ.simulator next _ state s).bind fun _ => FillsAt.pure _ _
  · simp only [idealStepOver, SourceFill.triple]
    cases log.step true (.eval i J x ec) with
    | none => exact FillsAt.pure _ _
    | some next => exact (Ψ.simulator next _ state s).bind fun _ => FillsAt.pure _ _
  · simp only [idealStepOver, SourceFill.triple]
    exact (Ψ.read x s).bind fun _ => FillsAt.pure _ _

/-- A fill of a source goes through the ideal experiment. The run from the filled state has the
law of the run. `Fills` of `Proofs/Unforgeability/Tprf/LazyValue.lean` is the same for a world of
the threshold-PRF experiment. -/
theorem SourceFill.run {α : Type} (oa : OracleComp (DistinguisherSpec C) α) (st : Log C × S.State × SimulatorState C)
    (c : Cache) :
    ($ᵗ G >>= fun g => romRun ((simulateQ (overOracle S) oa).run' (Ψ.triple g st)) c) =ᵈ
      romRun ((simulateQ (overOracle S) oa).run' st) c := by
  have h := (Fills.simulateQ (ψ := Ψ.triple) (impl₁ := overOracle S) (impl₂ := overOracle S)
    (fun t st => Ψ.step st t) oa st).map Prod.fst Prod.fst (ψ' := fun _ b => b) fun _ _ => rfl
  simp only [StateT.run'_eq] at h ⊢
  refine (h c).trans ?_
  refine (EvalDistEq.bind_right _ fun z => EvalDistEq.map_const ($ᵗ G) ((z : α × Cache).1, z.2)).trans ?_
  simp only [Prod.mk.eta, bind_pure]
  exact EvalDistEq.refl _

end Fill

end ThresholdLeanXmss.Reduction.KeyHopProof

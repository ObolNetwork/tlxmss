module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Hops
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# The stop on the two end experiments

`realStopped` and `idealStopped` prove `RealStopped` and `IdealStopped`.

- A world with a flag runs the steps of the world with no stop, and the flag records the first stop.
- With the flag forgotten, it is the experiment with no stop.
- Before the flag, it is the stopped experiment, by identical until bad (VCVio
  `ProgramLogic/Relational/SimulateQ/UntilBad.lean`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)

variable {C : Committee}

/-! ## The random oracle as one more handler

The random oracle on bytes is one more handler on the state, by `simulateQ_StateT_StateT_compose`.
-/

/-- The cache of the random oracle on bytes. -/
abbrev RomCache := HashSpec.QueryCache

/-- The handler of the random oracle on bytes. -/
abbrev romHandler : QueryImpl (unifSpec + HashSpec) (StateT RomCache ProbComp) :=
  (randomOracleModel HashSpec).handler

/-- A handler on `RomComp` and the random oracle on bytes, as one handler on `ProbComp`. -/
def romLift {ι σ : Type} {spec : OracleSpec ι} (red : QueryImpl spec (StateT σ RomComp)) :
    QueryImpl spec (StateT (σ × RomCache) ProbComp) :=
  fun t => StateT.mk fun sc => (fun z => (z.1.1, z.1.2, z.2)) <$> (simulateQ romHandler ((red t).run sc.1)).run sc.2

theorem romLift_run {ι σ : Type} {spec : OracleSpec ι} (red : QueryImpl spec (StateT σ RomComp))
    (t : spec.Domain) (s : σ) (c : RomCache) :
    (romLift red t).run (s, c) =
      (fun z => (z.1.1, z.1.2, z.2)) <$> (simulateQ romHandler ((red t).run s)).run c := rfl

theorem simulateQ_romLift {ι σ α : Type} {spec : OracleSpec ι} (red : QueryImpl spec (StateT σ RomComp))
    (oa : OracleComp spec α) (s : σ) (c : RomCache) :
    (simulateQ romHandler ((simulateQ red oa).run s)).run c =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (simulateQ (romLift red) oa).run (s, c) :=
  simulateQ_StateT_StateT_compose red romHandler (romLift red)
    (fun q s c => by
      show _ = (fun r => ((r.1, r.2.1), r.2.2)) <$> (romLift red q).run (s, c)
      rw [romLift_run, Functor.map_map]
      exact (id_map _).symm) oa s c

/-- An event of a run on `RomComp` in the random-oracle model, as an event of the lifted run. -/
theorem prEvent_romLift {ι σ α β : Type} {spec : OracleSpec ι} (red : QueryImpl spec (StateT σ RomComp))
    (oa : OracleComp spec α) (s : σ) (c : RomCache) (h : α × σ → β) (p : β → Prop) :
    Pr{let z ← (simulateQ romHandler (h <$> (simulateQ red oa).run s)).run' c}[p z] =
      Pr{let z ← (simulateQ (romLift red) oa).run (s, c)}[p (h (z.1, z.2.1))] := by
  rw [simulateQ_map, StateT.run'_eq, StateT.run_map, simulateQ_romLift]
  simp only [Functor.map_map]

/-- A step of the lifted handler ends in a state that the step on `RomComp` can end in. -/
theorem mem_support_romLift {ι σ : Type} {spec : OracleSpec ι} (red : QueryImpl spec (StateT σ RomComp))
    (t : spec.Domain) (sc : σ × RomCache) {z : spec.Range t × σ × RomCache}
    (hz : z ∈ support ((romLift red t).run sc)) : (z.1, z.2.1) ∈ support ((red t).run sc.1) := by
  simp only [romLift, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact mem_support_of_mem_support_simulateQ_run romHandler _ _ hw

/-- An experiment in the random-oracle model after a start, as a sum over the start and the
cache. -/
theorem prEvent_runIn_bind {σ β : Type} (init : RomComp σ) (k : σ → RomComp β) (p : β → Prop) :
    Pr{let b ← runIn (randomOracleModel HashSpec) (init >>= k)}[p b] =
      ∑' x, Pr{let z ← (simulateQ romHandler init).run ∅}[z = x] *
        Pr{let b ← (simulateQ romHandler (k x.1)).run' x.2}[p b] := by
  have h : runIn (randomOracleModel HashSpec) (init >>= k) =
      (simulateQ romHandler init).run ∅ >>= fun x => (simulateQ romHandler (k x.1)).run' x.2 := by
    show (pure ∅ >>= fun c => (simulateQ romHandler (init >>= k)).run' c) = _
    rw [pure_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    rfl
  rw [h, prEvent_bind_eq_tsum]

/-! ## A world with a flag -/

/-- The handler of the steps of a world, with no stop. -/
def World.impl (world : World C) : QueryImpl (DistinguisherSpec C) (StateT world.State RomComp) :=
  fun t => StateT.mk fun s => world.step s t

/-- The handler of the stopped experiment. -/
def World.stoppedImpl (world : World C) :
    QueryImpl (DistinguisherSpec C) (StateT (world.State × Option (Stop C)) RomComp) :=
  fun t => StateT.mk fun st => world.stoppedStep st t

/-- The cause of the stop at the start. -/
def World.startStop (world : World C) (s : world.State) : Option (Stop C) :=
  open Classical in if Function.Injective (world.seeds s) then none else some .collision

open Classical in
/-- The flag after one query, namely the first stop. -/
def World.nextFlag (world : World C) (st : world.State × Option (Stop C)) (t : (DistinguisherSpec C).Domain) :
    Option (Stop C) :=
  if st.2.isSome then st.2
  else if h : ∃ T, HitAt (world.seeds st.1) (world.corrupt st.1) T t then some (.hit h.choose) else none

/-- The steps of a world with no stop, with a flag at the first stop. -/
def World.flaggedImpl (world : World C) :
    QueryImpl (DistinguisherSpec C) (StateT (world.State × Option (Stop C)) RomComp) :=
  fun t => StateT.mk fun st => (fun r => (r.1, r.2, world.nextFlag st t)) <$> world.step st.1 t

/-- With the flag forgotten, the world with a flag is the world with no stop. -/
theorem World.flagged_forget (world : World C) {α : Type} (oa : OracleComp (DistinguisherSpec C) α)
    (st : world.State × Option (Stop C)) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ world.flaggedImpl oa).run st = (simulateQ world.impl oa).run st.1 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, flaggedImpl, impl,
      StateT.run_mk, bind_map_left]
    exact bind_congr fun r => ih r.1 _

/-- A state with a flag is bad. -/
def flagBad {σ : Type} (z : (σ × Option (Stop C)) × RomCache) : Prop := z.1.2.isSome

open Classical in
/-- The stopped world and the world with a flag agree until the flag, step by step. -/
theorem World.stopped_flagged_agree (world : World C) (t : (DistinguisherSpec C).Domain)
    (sc : (world.State × Option (Stop C)) × RomCache) (hsc : ¬flagBad sc)
    (q : (DistinguisherSpec C).Range t × (world.State × Option (Stop C)) × RomCache → Prop) :
    Pr{let z ← (romLift world.stoppedImpl t).run sc}[q z ∧ ¬flagBad z.2] =
      Pr{let z ← (romLift world.flaggedImpl t).run sc}[q z ∧ ¬flagBad z.2] := by
  obtain ⟨⟨s, b⟩, c⟩ := sc
  have hb : b = none := by simpa [flagBad] using hsc
  subst hb
  by_cases h : ∃ T, HitAt (world.seeds s) (world.corrupt s) T t
  · have hzero : ∀ (red : QueryImpl (DistinguisherSpec C) (StateT (world.State × Option (Stop C)) RomComp)),
        (∀ r ∈ support ((red t).run (s, none)), r.2.2.isSome) →
          Pr{let z ← (romLift red t).run ((s, none), c)}[q z ∧ ¬flagBad z.2] = 0 := fun red hred =>
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hq =>
        hq.2 (by simpa [flagBad] using hred _ (mem_support_romLift red t _ hz))
    rw [hzero _ fun r hr => ?_, hzero _ fun r hr => ?_]
    · simp only [flaggedImpl, StateT.run_mk, support_map, Set.mem_image] at hr
      obtain ⟨w, -, rfl⟩ := hr
      simp [nextFlag, h]
    · simp only [stoppedImpl, StateT.run_mk, World.stoppedStep, h] at hr
      simp at hr
      simp [hr]
  · have heq : (world.stoppedImpl t).run (s, none) = (world.flaggedImpl t).run (s, none) := by
      simp only [stoppedImpl, flaggedImpl, StateT.run_mk, World.stoppedStep, nextFlag, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]
    simp only [romLift, StateT.run_mk, heq]

/-- After the flag, the stopped world keeps the flag. -/
theorem World.stopped_mono (world : World C) (t : (DistinguisherSpec C).Domain)
    (sc : (world.State × Option (Stop C)) × RomCache) (hsc : flagBad sc) :
    ∀ z ∈ support ((romLift world.stoppedImpl t).run sc), flagBad z.2 := fun z hz => by
  have hz' := mem_support_romLift _ t sc hz
  have hb : sc.1.2.isSome := hsc
  simp [stoppedImpl, World.stoppedStep, hb] at hz'
  simp [flagBad, hz'.2, hb]

/-- After the flag, the world with a flag keeps the flag. -/
theorem World.flagged_mono (world : World C) (t : (DistinguisherSpec C).Domain)
    (sc : (world.State × Option (Stop C)) × RomCache) (hsc : flagBad sc) :
    ∀ z ∈ support ((romLift world.flaggedImpl t).run sc), flagBad z.2 := fun z hz => by
  have hz' := mem_support_romLift _ t sc hz
  have hb : sc.1.2.isSome := hsc
  simp only [flaggedImpl, StateT.run_mk, support_map, Set.mem_image] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  have : z.2.1.2 = world.nextFlag sc.1 t := congrArg (fun r => r.2.2) hw.symm
  simp [flagBad, this, nextFlag, hb]

/-! ## The two directions of the stop -/

/-- The experiment of a world with no stop, in the random-oracle model. -/
def World.unstopped (world : World C) {α : Type} (oa : OracleComp (DistinguisherSpec C) α) : ProbComp α :=
  runIn (randomOracleModel HashSpec) (world.init >>= fun s => Prod.fst <$> (simulateQ world.impl oa).run s)

/-- The stopped experiment from one start state and one cache, as a lifted run. -/
theorem World.prEvent_stopped (world : World C) {α : Type} (oa : OracleComp (DistinguisherSpec C) α)
    (s : world.State) (c : RomCache) (p : α × Option (Stop C) → Prop) :
    Pr{let r ← (simulateQ romHandler (world.stoppedFrom oa s)).run' c}[p r] =
      Pr{let z ← (simulateQ (romLift world.stoppedImpl) oa).run ((s, world.startStop s), c)}[p (z.1, z.2.1.2)] :=
  prEvent_romLift world.stoppedImpl oa _ c (fun r => (r.1, r.2.2)) p

/-- The experiment with no stop from one start state and one cache, as a lifted run with a flag. -/
theorem World.prEvent_unstopped (world : World C) {α : Type} (oa : OracleComp (DistinguisherSpec C) α)
    (s : world.State) (c : RomCache) (p : α → Prop) :
    Pr{let r ← (simulateQ romHandler (Prod.fst <$> (simulateQ world.impl oa).run s)).run' c}[p r] =
      Pr{let z ← (simulateQ (romLift world.flaggedImpl) oa).run ((s, world.startStop s), c)}[p z.1] := by
  rw [← prEvent_romLift world.flaggedImpl oa _ c Prod.fst p, ← world.flagged_forget oa (s, world.startStop s)]
  simp only [Functor.map_map]

/-- From one start state and one cache, the stopped run before the stop is the run with no stop
before the flag. The stop is the flag. -/
theorem World.stopped_eq_flagged (world : World C) {α : Type} (oa : OracleComp (DistinguisherSpec C) α)
    (s : world.State) (c : RomCache) (p : α → Prop) :
    Pr{let r ← (simulateQ romHandler (world.stoppedFrom oa s)).run' c}[p r.1 ∧ r.2 = none] =
      Pr{let z ← (simulateQ (romLift world.flaggedImpl) oa).run ((s, world.startStop s), c)}[
        p z.1 ∧ ¬flagBad z.2] ∧
    Pr{let r ← (simulateQ romHandler (world.stoppedFrom oa s)).run' c}[r.2.isSome] =
      Pr{let z ← (simulateQ (romLift world.flaggedImpl) oa).run ((s, world.startStop s), c)}[flagBad z.2] := by
  refine ⟨?_, ?_⟩
  · rw [world.prEvent_stopped]
    refine (prEvent_congr _ _ (fun z => p z.1 ∧ ¬flagBad z.2) fun z => by
      simp [flagBad, Option.isSome_iff_ne_none]).trans ?_
    exact ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq _ _ flagBad
      world.stopped_flagged_agree world.stopped_mono world.flagged_mono oa _ fun z => p z.1
  · rw [world.prEvent_stopped]
    exact ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq _ _ flagBad
      world.stopped_flagged_agree world.stopped_mono world.flagged_mono oa _

/-- An event of the experiment with no stop has at most the probability of the event before the
stop plus the stop. -/
theorem World.unstopped_le (world : World C) {α : Type} (oa : OracleComp (DistinguisherSpec C) α) (p : α → Prop) :
    Pr{let b ← world.unstopped oa}[p b] ≤
      Pr{let r ← world.run oa}[p r.1 ∧ r.2 = none] + Pr{let r ← world.run oa}[r.2.isSome] := by
  simp only [World.unstopped, World.run, prEvent_runIn_bind, ← tsum_add, ← mul_add]
  refine tsum_le_tsum fun x => ?_
  gcongr _ * ?_
  obtain ⟨h₁, h₂⟩ := world.stopped_eq_flagged oa x.1 x.2 p
  rw [world.prEvent_unstopped, h₁, h₂]
  refine (prEvent_mono _ _ (fun z => (p z.1 ∧ ¬flagBad z.2) ∨ flagBad z.2) fun z hz => ?_).trans
    (prEvent_or_le _ _ _)
  by_cases hb : flagBad z.2
  · exact Or.inr hb
  · exact Or.inl ⟨hz, hb⟩

/-- An event before the stop has at most the probability of the event in the experiment with no
stop. -/
theorem World.good_le_unstopped (world : World C) {α : Type} (oa : OracleComp (DistinguisherSpec C) α)
    (p : α → Prop) :
    Pr{let r ← world.run oa}[p r.1 ∧ r.2 = none] ≤ Pr{let b ← world.unstopped oa}[p b] := by
  simp only [World.unstopped, World.run, prEvent_runIn_bind]
  refine tsum_le_tsum fun x => ?_
  gcongr _ * ?_
  rw [(world.stopped_eq_flagged oa x.1 x.2 p).1, world.prEvent_unstopped]
  exact prEvent_mono _ _ _ fun z hz => hz.1

/-! ## The two end experiments -/

/-- The handler of the real world, on its state type. -/
def realImpl (C : Committee) : QueryImpl (DistinguisherSpec C) (StateT (MasterKey C × Log C) RomComp) :=
  fun t => StateT.mk fun st => (realWorld C).step st t

/-- The handler of the real experiment with the master key `master`. -/
def realOracle (master : MasterKey C) : QueryImpl (DistinguisherSpec C) (StateT (Log C) RomComp) :=
  QueryImpl.ofLift (unifSpec + HashSpec) (StateT (Log C) RomComp) +
    fun request => StateT.mk fun log => realStep true master log request

/-- The real world runs the handler of the real experiment and keeps the master key. -/
theorem realImpl_run (master : MasterKey C) {α : Type} (oa : OracleComp (DistinguisherSpec C) α) (log : Log C) :
    (simulateQ (realImpl C) oa).run (master, log) =
      (fun r => (r.1, master, r.2)) <$> (simulateQ (realOracle master) oa).run log := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a => rfl
  | query_bind t k ih =>
    have hstep : ((realImpl C) t).run (master, log) =
        (fun r => (r.1, master, r.2)) <$> (realOracle master t).run log := by
      rcases t with t | request
      · simp [realImpl, realOracle, realWorld, QueryImpl.ofLift]
      · rfl
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, StateT.run_bind,
      StateT.run_bind, hstep, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1 r.2

/-- The real experiment is the real world with no stop. -/
theorem realExperiment_eq_unstopped (distinguisher : OracleComp (DistinguisherSpec C) Bool) :
    runIn (randomOracleModel HashSpec) (realExperiment true distinguisher) = (realWorld C).unstopped distinguisher := by
  have hworld : (realWorld C).unstopped distinguisher = runIn (randomOracleModel HashSpec)
      (((liftM (sampleMasterKey (C := C)) : RomComp (MasterKey C)) >>= fun master => pure (master, Log.empty)) >>=
        fun st => Prod.fst <$> (simulateQ (realImpl C) distinguisher).run st) := rfl
  rw [hworld, bind_assoc]
  congr 1
  refine bind_congr fun master => ?_
  rw [pure_bind, realImpl_run, Functor.map_map]
  rfl

/-- The ideal experiment is the ideal world with no stop. -/
theorem idealExperiment_eq_unstopped (distinguisher : OracleComp (DistinguisherSpec C) Bool) :
    runIn (randomOracleModel HashSpec) (idealExperiment true (simulator C) distinguisher) =
      (idealWorld C).unstopped distinguisher := by
  simp only [World.unstopped, idealExperiment, idealWorld, bind_assoc, pure_bind, StateT.run'_eq]
  rfl

/-- The real experiment is at most the real world before the stop, plus the stop. -/
theorem realStopped (C : Committee) : RealStopped C := fun distinguisher => by
  rw [realExperiment_eq_unstopped]
  exact (realWorld C).unstopped_le distinguisher (· = true)

/-- The ideal world before the stop is at most the ideal experiment. -/
theorem idealStopped (C : Committee) : IdealStopped C := fun distinguisher => by
  rw [idealExperiment_eq_unstopped]
  exact (idealWorld C).good_le_unstopped distinguisher (· = true)

end ThresholdLeanXmss.Tprf

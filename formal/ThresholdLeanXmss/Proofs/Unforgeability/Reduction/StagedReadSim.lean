module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRead

/-!
# The step of the one simulator in the staged hop

`simulatorContract` proves `SimulatorContract (hopInduction C)` from `ReadContract C` and
`ExposedReadStep (hopInduction C)`, by induction over the program of the simulator.

- A coin is the same coin on the two sides.
- A query of `f` at a point that is not exposed gives `none` on the two sides, with no read.
- A query at an exposed point is the shared row read. `ExposedReadStep` gives the facts of the
  staged side after it, for the next query.
- The last step writes the new state of the simulator and the log on the two sides.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.ReadProof

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The two runs of a program of the simulator -/

/-- The reads of `f` of the simulator on the left side under a log. -/
abbrev leftValues (next : Log C) : QueryImpl (Point →ₒ Option Digest) (StateT DeferredState RomComp) :=
  exposedOver deferredSource next

/-- The oracle of the simulator on the left side under a log, as `runSimulatorOver` runs it. -/
abbrev leftOracle (next : Log C) : QueryImpl SimulatorSpec (StateT DeferredState RomComp) :=
  QueryImpl.ofLift unifSpec (StateT DeferredState RomComp) + leftValues next

/-- A program of the simulator on the left side under the answers. It changes only the table and the
record. -/
def simLeft (answers : Answers) (next : Log C) {β : Type} (oa : OracleComp SimulatorSpec β) (s : LeftWorld C) :
    ProbComp (β × LeftWorld C) :=
  (fun z => (z.1.1, afterRead s z.1.2 z.2)) <$>
    answersRun answers ((simulateQ (leftOracle next) oa).run s.table) s.cache

theorem simLeft_pure (answers : Answers) (next : Log C) {β : Type} (b : β) (s : LeftWorld C) :
    simLeft answers next (pure b : OracleComp SimulatorSpec β) s = pure (b, s) := by
  simp [simLeft, answersRun]
  rfl

theorem simLeft_bind (answers : Answers) (next : Log C) {β γ : Type} (oa : OracleComp SimulatorSpec β)
    (f : β → OracleComp SimulatorSpec γ) (s : LeftWorld C) :
    simLeft answers next (oa >>= f) s = simLeft answers next oa s >>= fun z => simLeft answers next (f z.1) z.2 := by
  simp only [simLeft, simulateQ_bind, StateT.run_bind, answersRun_bind, map_bind, bind_map_left]
  rfl

/-- A coin of the simulator on the left side. -/
theorem simLeft_coin (answers : Answers) (next : Log C) (n : ℕ) (s : LeftWorld C) :
    simLeft answers next (liftM (SimulatorSpec.query (.inl n)) : OracleComp SimulatorSpec _) s =
      (fun u => (u, s)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rw [simLeft]
  rw [show ((simulateQ (leftOracle next) (liftM (SimulatorSpec.query (.inl n)) : OracleComp SimulatorSpec _)).run
      s.table : RomComp _) = (fun u => (u, s.table)) <$>
        (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) : RomComp _) from rfl,
    answersRun_map, answersRun_liftProb]
  simp only [Functor.map_map]
  rfl

/-- A coin of the simulator on the right side. -/
theorem rightRun_coin (answers : Answers) (next : Log C) (n : ℕ) (w : StagedRun.World C) :
    rightRun answers (simulatorOracle (C := C) next (.inl n)) w =
      (fun u => (u, w)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp only [rightRun, simulatorOracle, answersRun]
  simp [StagedRun.signerImpl]
  erw [WriterT.run_monadLift', simulateQ_map, simulateQ_spec_query]
  simp [StateT.run_map]
  erw [answersImpl_coin_run]
  simp only [Functor.map_map]

open Classical in
/-- A query of `f` of the simulator on the left side is the shared row read at an exposed point. -/
theorem simLeft_value (answers : Answers) (next : Log C) (x : Point) (s : LeftWorld C) :
    simLeft answers next (liftM (SimulatorSpec.query (.inr x)) : OracleComp SimulatorSpec _) s =
      if next.Exposed x then
        (fun z => (some z.1, z.2)) <$> leftRun answers (liftM (askB (C := C) (.value x)) : MonitorM C Digest) s
      else pure (none, s) := by
  rw [simLeft, show ((simulateQ (leftOracle next)
      (liftM (SimulatorSpec.query (.inr x)) : OracleComp SimulatorSpec _)).run s.table : RomComp _) =
        (leftValues next x).run s.table by rw [simulateQ_spec_query]; rfl, leftRun_value]
  by_cases h : next.Exposed x
  · simp only [leftValues, exposedOver, h, ite_true]
    erw [StateT.run_map, answersRun_map, Functor.map_map, Functor.map_map]
    rfl
  · simp only [leftValues, exposedOver, h, ite_false, answersRun]
    rfl

open Classical in
/-- A query of `f` of the simulator on the right side is the read of `R` at an exposed point. -/
theorem rightRun_value (answers : Answers) (next : Log C) (x : Point) (w : StagedRun.World C) :
    rightRun answers (simulatorOracle (C := C) next (.inr x)) w =
      if next.Exposed x then (fun z => (some z.1, z.2)) <$> rightRun answers (readF x) w else pure (none, w) := by
  by_cases h : next.Exposed x
  · simp only [simulatorOracle, h, ite_true, rightRun_map]
  · simp only [simulatorOracle, h, ite_false, rightRun_pure]

section Step

variable {d : PendingInduction C} {answers : Answers} {pk : PublicKeyA} {pending : Pending C} {next : Log C}

/-- What a step of the simulator keeps on the two sides. -/
def Kept (s : LeftWorld C) (w : StagedRun.World C) (a : LeftWorld C) (b : StagedRun.World C) : Prop :=
  a.monitor = s.monitor ∧ a.log = s.log ∧ a.sim = s.sim ∧
    b.r = { w.r with openings := b.r.openings, signs := b.r.signs }

theorem Kept.refl (s : LeftWorld C) (w : StagedRun.World C) : Kept s w s w :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s a a' : LeftWorld C} {w b b' : StagedRun.World C} (h : Kept s w a b) (h' : Kept a b a' b') :
    Kept s w a' b' := by
  refine ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, ?_⟩
  rw [h'.2.2.2]
  conv_lhs => rw [h.2.2.2]

/-- In one query of the simulator, the two sides give one reply and keep `SharedAt`, and the facts
of the staged side hold after it. -/
theorem query_step (hread : ReadContract C) (hexposed : ExposedReadStep d) (t : SimulatorSpec.Domain)
    (s : LeftWorld C) (w : StagedRun.World C) (hs : SharedAt answers pk s w) (hin : Inner answers pk pending next w)
    (hinv : d.Inv pk pending next (ExposureProof.withBit false w)) :
    RelTriple (simLeft answers next (liftM (SimulatorSpec.query t) : OracleComp SimulatorSpec _) s)
      (rightRun answers (simulatorOracle (C := C) next t) w) fun a b =>
        a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Kept s w a.2 b.2 ∧ Inner answers pk pending next b.2 ∧
          d.Inv pk pending next (ExposureProof.withBit false b.2) := by
  rcases t with n | x
  · rw [simLeft_coin, rightRun_coin]
    refine relTriple_map (relTriple_post_mono (relTriple_refl _) fun u u' (h : u = u') => ?_)
    subst h
    exact ⟨rfl, hs, Kept.refl s w, hin, hinv⟩
  · rw [simLeft_value, rightRun_value]
    by_cases hx : next.Exposed x
    · simp only [hx, ite_true]
      refine relTriple_map (relTriple_post_mono (relTriple_and_support (hread answers pk pending next x s w hs hin hx))
        fun a b hab => ?_)
      obtain ⟨⟨hv, hs', hframe⟩, -, hb⟩ := hab
      obtain ⟨hin', hinv'⟩ := hexposed answers pk pending next w x hin hinv hx b hb
      exact ⟨by rw [hv], hs', ⟨hframe.monitor, hframe.log, hframe.sim, hframe.right⟩, hin', hinv'⟩
    · simp only [hx, ite_false]
      exact relTriple_pure_pure ⟨rfl, hs, Kept.refl s w, hin, hinv⟩

/-- A program of the simulator gives one result on the two sides and keeps `SharedAt`. -/
theorem program_coupled (hread : ReadContract C) (hexposed : ExposedReadStep d) {β : Type}
    (oa : OracleComp SimulatorSpec β) :
    ∀ (s : LeftWorld C) (w : StagedRun.World C), SharedAt answers pk s w → Inner answers pk pending next w →
      d.Inv pk pending next (ExposureProof.withBit false w) →
      RelTriple (simLeft answers next oa s) (rightRun answers (simulateQ (simulatorOracle (C := C) next) oa) w)
        fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Kept s w a.2 b.2 := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro s w hs _ _
    rw [simLeft_pure, simulateQ_pure, rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, hs, Kept.refl s w⟩
  | query_bind t k ih =>
    intro s w hs hin hinv
    rw [simLeft_bind, simulateQ_bind, simulateQ_spec_query, rightRun_bind]
    refine relTriple_bind (query_step hread hexposed t s w hs hin hinv) fun a b hab => ?_
    obtain ⟨hv, hs', hkept, hin', hinv'⟩ := hab
    rw [hv]
    exact relTriple_post_mono (ih b.1 a.2 b.2 hs' hin' hinv') fun x y hxy =>
      ⟨hxy.1, hxy.2.1, hkept.trans hxy.2.2⟩

end Step

/-! ## The step of the one simulator -/

/-- The step of the simulator on the right side is the program of the simulator. Then it writes
the state of the simulator and the log. -/
theorem rightRun_runSim (answers : Answers) {α : Type} (next : Log C)
    (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) (w : StagedRun.World C) :
    rightRun answers (runSim next step) w =
      (fun z => (z.1.1, { z.2 with r := { z.2.r with sim := z.1.2, log := next } })) <$>
        rightRun answers (simulateQ (simulatorOracle (C := C) next) (step.run w.r.sim)) w := by
  simp only [runSim, rightRun_bind, rightRun_get, pure_bind, rightRun_modify, rightRun_pure, map_eq_bind_pure_comp]
  rfl

/-- The step of the simulator on the left side is the program of the simulator. Then it writes the
state of the simulator and the log. -/
theorem leftSim_eq (answers : Answers) {α : Type} (next : Log C)
    (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) (s : LeftWorld C) :
    leftSim answers next step s =
      (fun z => (z.1.1, (⟨z.2.monitor, (next, z.2.table, z.1.2), z.2.cache⟩ : LeftWorld C))) <$>
        simLeft answers next (step.run s.sim) s := by
  rw [leftSim, simLeft, Functor.map_map]
  rfl

/-- The step of the one simulator, `SimulatorContract`, for each invariant with the step of
`ExposedReadStep`. -/
theorem simulatorContract_of (hread : ReadContract C) {d : PendingInduction C} (hexposed : ExposedReadStep d) :
    SimulatorContract d := by
  intro answers pk pending next α step s w hs hin hinv hsim
  rw [leftSim_eq, rightRun_runSim, ← hsim]
  refine relTriple_map (relTriple_post_mono (program_coupled hread hexposed (step.run s.sim) s w hs hin hinv)
    fun a b hab => ?_)
  obtain ⟨hv, ⟨hsh, hcache⟩, hkept⟩ := hab
  obtain ⟨key, dealer, bound, trees, topSeed, pads, fresh, openings⟩ := hsh
  refine ⟨congrArg Prod.fst hv, ⟨⟨key, dealer, bound, trees, topSeed, pads, fresh, openings⟩, hcache⟩,
    congrArg Prod.snd hv, rfl, ?_⟩
  show { b.2.r with sim := b.1.2, log := next } = _
  rw [hkept.2.2.2]

/-- The step of the one simulator at the invariant of the pending-query induction. -/
theorem simulatorContract (hexposed : ExposedReadStep (hopInduction C)) : SimulatorContract (hopInduction C) :=
  simulatorContract_of readContract hexposed

end ThresholdLeanXmss.Reduction.StagedCoupling.ReadProof

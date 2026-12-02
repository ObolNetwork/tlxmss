module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyHop
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.EagerPrefill

/-!
# Hop 4, the value

`lazyValueHop` proves `LazyValueHop C`. Two lazy worlds give one law of the stopped run.

In one world `f` is sampled at the start, and in the other world at the first read.

This is the lazy and eager sampling argument of VCVio `RandomOracle/EagerTable.lean` for the table
of `f`, with the random oracle on bytes beside it.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open Tsig (Point)

variable {C : Committee}

/-! ## Programs that commute with a uniform fill of the state -/

section Fill

variable {G : Type} [SampleableType G]

/-- The run of a program in the random-oracle model on bytes from a cache. -/
abbrev romRun {β : Type} (x : RomComp β) (c : Cache) : ProbComp (β × Cache) :=
  (simulateQ HashSpec.romImpl x).run c

/-- A run in the random-oracle model ends in an output of the program. -/
theorem mem_support_romRun {β : Type} (x : RomComp β) (c : Cache) :
    ∀ z ∈ support (romRun x c), z.1 ∈ support x := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure a =>
    intro z hz
    simp only [romRun, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    simp [hz]
  | query_bind t k ih =>
    intro z hz
    simp only [romRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, -, hz⟩ := hz
    exact (mem_support_bind_iff _ _ _).mpr ⟨w.1, mem_support_query t w.1, ih w.1 w.2 z hz⟩

/-- `y g` is `x` with the fill `ψ g` on its output, for a uniform `g`. -/
def FillsAt {β β' : Type} (ψ : G → β → β') (x : RomComp β) (y : G → RomComp β') : Prop :=
  ∀ c, ($ᵗ G >>= fun g => romRun (y g) c) =ᵈ (romRun x c >>= fun z => (fun g => (ψ g z.1, z.2)) <$> ($ᵗ G))

theorem FillsAt.pure {β β' : Type} (ψ : G → β → β') (b : β) : FillsAt ψ (Pure.pure b) (fun g => Pure.pure (ψ g b)) :=
  fun c => by
    simp only [romRun, simulateQ_pure, StateT.run_pure, pure_bind, map_eq_bind_pure_comp]
    exact EvalDistEq.refl _

theorem FillsAt.bind_of_support {β β' γ γ' : Type} {ψ : G → β → β'} {ψ' : G → γ → γ'} {x : RomComp β}
    {y : G → RomComp β'} (h : FillsAt ψ x y) {k₁ : β → RomComp γ} {k₂ : β' → RomComp γ'}
    (hk : ∀ b ∈ support x, FillsAt ψ' (k₁ b) (fun g => k₂ (ψ g b))) :
    FillsAt ψ' (x >>= k₁) (fun g => y g >>= k₂) := fun c => by
  simp only [romRun, simulateQ_bind, StateT.run_bind]
  calc ($ᵗ G >>= fun g => (simulateQ HashSpec.romImpl (y g)).run c >>= fun z =>
          (simulateQ HashSpec.romImpl (k₂ z.1)).run z.2)
      = ($ᵗ G >>= fun g => romRun (y g) c) >>= fun z => romRun (k₂ z.1) z.2 := by
        simp only [romRun, bind_assoc]
    _ =ᵈ (romRun x c >>= fun z => (fun g => (ψ g z.1, z.2)) <$> ($ᵗ G)) >>= fun z => romRun (k₂ z.1) z.2 :=
        (h c).bind_left _
    _ = romRun x c >>= fun z => $ᵗ G >>= fun g => romRun (k₂ (ψ g z.1)) z.2 := by
        simp only [bind_assoc, bind_map_left]
    _ =ᵈ romRun x c >>= fun z => romRun (k₁ z.1) z.2 >>= fun w => (fun g => (ψ' g w.1, w.2)) <$> ($ᵗ G) :=
        EvalDistEq.bind_congr_of_support _ fun z hz => hk z.1 (mem_support_romRun x c z hz) z.2
    _ = _ := by simp only [romRun, bind_assoc]

theorem FillsAt.bind {β β' γ γ' : Type} {ψ : G → β → β'} {ψ' : G → γ → γ'} {x : RomComp β}
    {y : G → RomComp β'} (h : FillsAt ψ x y) {k₁ : β → RomComp γ} {k₂ : β' → RomComp γ'}
    (hk : ∀ b, FillsAt ψ' (k₁ b) (fun g => k₂ (ψ g b))) : FillsAt ψ' (x >>= k₁) (fun g => y g >>= k₂) :=
  h.bind_of_support fun b _ => hk b

theorem FillsAt.map {β β' γ γ' : Type} {ψ : G → β → β'} {ψ' : G → γ → γ'} {x : RomComp β}
    {y : G → RomComp β'} (h : FillsAt ψ x y) (f : β → γ) (f' : β' → γ') (hf : ∀ g b, f' (ψ g b) = ψ' g (f b)) :
    FillsAt ψ' (f <$> x) (fun g => f' <$> y g) := by
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact h.bind fun b => by simpa only [hf] using FillsAt.pure ψ' (f b)

theorem FillsAt.dite {β β' : Type} {ψ : G → β → β'} (c : Prop) {_ : Decidable c} {x₁ : c → RomComp β}
    {x₂ : ¬c → RomComp β} {y₁ : G → c → RomComp β'} {y₂ : G → ¬c → RomComp β'}
    (h₁ : ∀ h, FillsAt ψ (x₁ h) (fun g => y₁ g h)) (h₂ : ∀ h, FillsAt ψ (x₂ h) (fun g => y₂ g h)) :
    FillsAt ψ (dite c x₁ x₂) (fun g => dite c (y₁ g) (y₂ g)) := by
  by_cases h : c
  · rw [show (fun g => _root_.dite c (y₁ g) (y₂ g)) = fun g => y₁ g h from funext fun g => dite_eq_left h,
      dite_eq_left h]
    exact h₁ h
  · rw [show (fun g => _root_.dite c (y₁ g) (y₂ g)) = fun g => y₂ g h from funext fun g => dite_eq_right h,
      dite_eq_right h]
    exact h₂ h

/-- A program whose run commutes with each fill. -/
theorem FillsAt.of_map [Countable G] {β β' : Type} {ψ : G → β → β'} {x : RomComp β} {y : G → RomComp β'}
    (h : ∀ g, y g = ψ g <$> x) : FillsAt ψ x y := fun c => by
  simp only [romRun, h, simulateQ_map, StateT.run_map]
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact evalDistEq_swap ($ᵗ G) _ fun g (z : β × Cache) => (Pure.pure (ψ g z.1, z.2) : ProbComp _)

/-- A program from the filled state is the program with the fill on its end state, for a uniform
`g`. A program that does not read `f` fills by a map of the state. -/
def Fills {σ α : Type} (ψ : G → σ → σ) (m₁ m₂ : StateT σ RomComp α) : Prop :=
  ∀ s, FillsAt (fun g z => (z.1, ψ g z.2)) (m₁.run s) (fun g => m₂.run (ψ g s))

variable {σ : Type} {ψ : G → σ → σ}

theorem FillsAt.pure_fill {α : Type} (a : α) (s : σ) :
    FillsAt (fun g (z : α × σ) => (z.1, ψ g z.2)) (Pure.pure (a, s)) (fun g => Pure.pure (a, ψ g s)) :=
  FillsAt.pure _ (a, s)

theorem Fills.pure {α : Type} (a : α) : Fills ψ (Pure.pure a) (Pure.pure a) := fun s => by
  simpa only [StateT.run_pure] using FillsAt.pure (fun g (z : α × σ) => (z.1, ψ g z.2)) (a, s)

theorem Fills.bind {α β : Type} {m₁ m₂ : StateT σ RomComp α} {f₁ f₂ : α → StateT σ RomComp β}
    (h : Fills ψ m₁ m₂) (hf : ∀ a, Fills ψ (f₁ a) (f₂ a)) : Fills ψ (m₁ >>= f₁) (m₂ >>= f₂) := fun s => by
  simp only [StateT.run_bind]
  exact (h s).bind fun z => hf z.1 z.2

theorem Fills.of_stateMap [Countable G] {α : Type} {m₁ m₂ : StateT σ RomComp α}
    (h : ∀ g, StateMap (ψ g) m₁ m₂) : Fills ψ m₁ m₂ := fun s =>
  FillsAt.of_map fun g => h g s

theorem Fills.forM {α : Type} {f₁ f₂ : α → StateT σ RomComp PUnit} (h : ∀ a, Fills ψ (f₁ a) (f₂ a)) :
    ∀ l : List α, Fills ψ (l.forM f₁) (l.forM f₂)
  | [] => Fills.pure _
  | a :: l => (h a).bind fun _ => Fills.forM h l

/-- A read of the state that the fill does not change. -/
theorem Fills.get_bind {α : Type} {k : σ → StateT σ RomComp α} (hk : ∀ g s, k (ψ g s) = k s)
    (h : ∀ s, Fills ψ (k s) (k s)) : Fills ψ (get >>= k) (get >>= k) := fun s => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hk]
  exact h s s

theorem Fills.simulateQ {ι : Type} {spec : OracleSpec ι} {impl₁ impl₂ : QueryImpl spec (StateT σ RomComp)}
    (h : ∀ t, Fills ψ (impl₁ t) (impl₂ t)) {α : Type} (oa : OracleComp spec α) :
    Fills ψ (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [simulateQ_pure] using Fills.pure a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact (h t).bind ih

end Fill

/-! ## The fill of the table of `f` -/

/-- The lazy world as a reducible structure. It is `lazyWorld C` by `rfl`. -/
abbrev lazyW (C : Committee) : TableWorld C where
  State := LazyState C
  init := do
    let master ← (liftM (sampleMasterKey (C := C)) : RomComp _)
    pure ⟨master, fun _ => none, fun _ => none, fun _ => none, [], []⟩
  master st := st.master
  read input := StateT.mk fun st =>
    match slotOf st.master.seeds input with
    | some slot => (lazySlot slot).run st
    | none => (fun r => (r.1, { st with table := r.2 })) <$> sampleAt st.table input
  value _ := lazyValue
  expose := lazyExpose

theorem lazyW_eq (C : Committee) : lazyW C = lazyWorld C := rfl

/-- The lazy world with `f` sampled at the start, as a reducible structure. -/
abbrev lazyWF (C : Committee) : TableWorld C :=
  { lazyW C with
    init := do
      let master ← (liftM (sampleMasterKey (C := C)) : RomComp _)
      let f ← (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _)
      pure ⟨master, fun x => some (Tsig.lanes2 (f x)), fun _ => none, fun _ => none, [], []⟩ }

theorem lazyWF_eq (C : Committee) : lazyWF C = lazyWorldF C := rfl

/-- The table of `f` with the value `g x` at each point `x` that it does not hold. -/
def fillValues (g : Point → BitVec 128) (st : LazyState C) : LazyState C :=
  { st with f := fun x => (st.f x).or (some (Tsig.lanes2 (g x))) }

theorem stateMap_modify {σ : Type} {φ : σ → σ} {f : σ → σ} (h : ∀ s, f (φ s) = φ (f s)) :
    StateMap φ (modify f : StateT σ RomComp PUnit) (modify f) := fun s => by
  simp [h]

theorem stateMap_lazySlot (g : Point → BitVec 128) (slot : C.Term × Point) :
    StateMap (fillValues g) (lazySlot slot) (lazySlot slot) := fun st => by
  simp only [lazySlot, StateT.run_mk, Functor.map_map]
  rfl

theorem stateMap_read (g : Point → BitVec 128) (input : HashInput) :
    StateMap (fillValues g) ((lazyW C).read input) ((lazyW C).read input) := fun st => by
  rcases h : slotOf st.master.seeds input with _ | slot
  · simp only [StateT.run_mk, fillValues, h, Functor.map_map]
    rfl
  · simp only [StateT.run_mk, fillValues, h]
    exact stateMap_lazySlot g slot st

theorem lazyValue_run (x : Point) (st : LazyState C) :
    (lazyValue x).run st = match st.f x with
      | some v => Pure.pure (v, st)
      | none => (fun v => (Tsig.lanes2 v, { st with f := Function.update st.f x (some (Tsig.lanes2 v)) })) <$>
          (liftM ($ᵗ BitVec 128 : ProbComp _) : RomComp _) := by
  simp only [lazyValue, readTable, StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind]
  rcases h : st.f x with _ | v <;> simp

theorem romRun_liftM {α : Type} (pc : ProbComp α) (c : Cache) :
    (simulateQ HashSpec.romImpl (liftM pc : RomComp α)).run c = (fun a => (a, c)) <$> pc :=
  roSim.run_liftM (ro := HashSpec.randomOracle) pc c

/-- A uniform table of `f` with one fresh uniform value at one point is a uniform table. -/
theorem evalDistEq_update_cell {β : Type} (x : Point) (f : (Point → BitVec 128) → ProbComp β) :
    ($ᵗ BitVec 128 >>= fun v => $ᵗ (Point → BitVec 128) >>= fun u => f (Function.update u x v)) =ᵈ
      ($ᵗ (Point → BitVec 128) >>= f) := by
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace (BitVec 128) := ⊤
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update _ _ SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample x f)

theorem fillValues_update (g : Point → BitVec 128) (st : LazyState C) {x : Point} (h : st.f x = none)
    (v : BitVec 128) :
    fillValues g { st with f := Function.update st.f x (some (Tsig.lanes2 v)) } =
      fillValues (Function.update g x v) st := by
  simp only [fillValues, LazyState.mk.injEq, and_true, true_and]
  funext y
  by_cases hy : y = x
  · subst hy
    simp [h]
  · simp [hy]

/-- `f` at its first read is a fill, by the resampling of one entry of `g`. The value of the fill
at `x` is the value of the read. -/
theorem fills_lazyValue (x : Point) : Fills fillValues (lazyValue (C := C) x) (lazyValue x) := fun st c => by
  simp only [lazyValue_run]
  rcases h : st.f x with _ | v
  · have hf : ∀ g : Point → BitVec 128, (fillValues g st).f x = some (Tsig.lanes2 (g x)) := fun g => by
      simp [fillValues, h]
    simp only [hf, romRun, simulateQ_pure, StateT.run_pure, simulateQ_map, StateT.run_map]
    rw [show (simulateQ HashSpec.romImpl (liftM ($ᵗ BitVec 128 : ProbComp _) : RomComp _)).run c = _ from
      romRun_liftM _ c]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, fillValues_update _ _ h]
    have hu := evalDistEq_update_cell x fun u : Point → BitVec 128 =>
      (Pure.pure ((Tsig.lanes2 (u x), fillValues u st), c) : ProbComp _)
    simp only [Function.update_self] at hu
    exact hu.symm
  · have hf : ∀ g : Point → BitVec 128, (fillValues g st).f x = some v := fun g => by simp [fillValues, h]
    simp only [hf]
    exact FillsAt.pure (fun g (z : Digest × LazyState C) => (z.1, fillValues g z.2)) (v, st) c

theorem fills_lazyComplete (x : Point) : Fills fillValues (lazyComplete (C := C) x) (lazyComplete x) := by
  unfold lazyComplete
  refine (fills_lazyValue x).bind fun value => Fills.get_bind (fun g s => rfl) fun s => Fills.of_stateMap fun g => ?_
  split_ifs
  · exact StateMap.pure _
  · simp only []
    split
    · exact stateMap_modify fun _ => by rfl
    · exact (StateMap.mapM (fun T => (stateMap_lazySlot g (T, x)).map lowHalf) _).bind fun _ =>
        (stateMap_lift _ _).bind fun _ => (stateMap_modify fun _ => by rfl).bind fun _ => stateMap_modify fun _ => by rfl

theorem fills_lazyExpose (log : Log C) (p : Option Point) :
    Fills fillValues (lazyExpose (C := C) log p) (lazyExpose log p) := by
  cases p with
  | some x =>
    simp only [lazyExpose]
    split_ifs
    · exact fills_lazyComplete x
    · exact Fills.of_stateMap fun g => stateMap_modify fun _ => by rfl
  | none =>
    simp only [lazyExpose]
    refine Fills.get_bind (fun g s => rfl) fun s => Fills.forM (fun x => ?_) _
    split_ifs
    · exact fills_lazyComplete x
    · exact Fills.pure _

theorem stateMap_evalShare (g : Point → BitVec 128) (keys : OperatorKeys C) (i : C.Party) (J : C.Quorum)
    (x : Point) (ec : Message) :
    StateMap (fillValues g) (evalShare (lazyW C).hash keys i J x ec) (evalShare (lazyW C).hash keys i J x ec) :=
  StateMap.eval (fun _ _ => ((stateMap_read g _).map _).map _) (fun _ _ _ _ => ((stateMap_read g _).map _).map _)
    keys i J x ec

/-! ## The steps of the lazy world -/

/-- The fill of the state of the lazy world with its log. -/
def fillStep (g : Point → BitVec 128) (s : LazyState C × Log C) : LazyState C × Log C := (fillValues g s.1, s.2)

theorem fills_step (t : (DistinguisherSpec C).Domain) (s : LazyState C × Log C) :
    FillsAt (fun g z => (z.1, fillStep g z.2)) ((lazyW C).step s t) (fun g => (lazyW C).step (fillStep g s) t) := by
  obtain ⟨st, log⟩ := s
  rcases t with ((n | input) | (i | ⟨i, J, x, ec⟩ | x))
  · exact FillsAt.of_map fun g => by simp only [TableWorld.step, fillStep, Functor.map_map]
  · by_cases htag : Tagged input
    · refine FillsAt.of_map fun g => ?_
      simp only [TableWorld.step, fillStep, htag, ite_true, stateMap_read g input st, Functor.map_map]
      rfl
    · exact FillsAt.of_map fun g => by simp only [TableWorld.step, fillStep, htag, ite_false, Functor.map_map]
  · simp only [TableWorld.step, fillStep]
    cases log.step true (.corrupt i) with
    | none => exact FillsAt.pure_fill (ψ := fillStep) _ (st, log)
    | some next =>
      refine (fills_lazyExpose next none st).bind fun z => ?_
      exact FillsAt.pure_fill (ψ := fillStep) _ (z.2, next)
  · simp only [TableWorld.step, fillStep]
    cases log.step true (.eval i J x ec) with
    | none => exact FillsAt.pure_fill (ψ := fillStep) _ (st, log)
    | some next =>
      refine (fills_lazyExpose next (some x) st).bind fun z => ?_
      refine (Fills.of_stateMap (fun g => stateMap_evalShare g (z.2.master.keys i) i J x ec) z.2).bind fun w => ?_
      exact FillsAt.pure_fill (ψ := fillStep) _ (w.2, next)
  · simp only [TableWorld.step, fillStep]
    exact (fills_lazyValue x st).map _ _ fun _ _ => rfl

/-- The world of `lazyW C`, as a reducible structure. It is `(lazyW C).world` by `rfl`. -/
abbrev lazyWW (C : Committee) : World C where
  State := LazyState C × Log C
  init := (fun state => (state, Log.empty)) <$> (lazyW C).init
  step := TableWorld.step (lazyW C)
  seeds st := st.1.master.seeds
  corrupt st := st.2.corrupt

/-- The world of `lazyWF C` with the steps of `lazyW C`. It is `(lazyWF C).world` by `rfl`. -/
abbrev lazyWFW (C : Committee) : World C := { lazyWW C with init := (fun state => (state, Log.empty)) <$> (lazyWF C).init }

theorem lazyWW_eq (C : Committee) : (lazyW C).world = lazyWW C := rfl

theorem TableWorld.world_init (world : TableWorld C) (init : RomComp world.State) :
    TableWorld.world { world with init := init } = { world.world with init := (fun state => (state, Log.empty)) <$> init } :=
  rfl

theorem lazyWFW_eq (C : Committee) : (lazyWF C).world = lazyWFW C := TableWorld.world_init (lazyW C) _

/-- The fill of the state of the stopped lazy world. -/
def fillStop (g : Point → BitVec 128) (p : (LazyState C × Log C) × Option (Stop C)) :
    (LazyState C × Log C) × Option (Stop C) :=
  (fillStep g p.1, p.2)

theorem fills_stoppedStep (t : (DistinguisherSpec C).Domain) :
    Fills fillStop ((lazyWW C).stoppedOracle t) ((lazyWW C).stoppedOracle t) := by
  rintro ⟨s, stop⟩
  simp only [World.stoppedOracle, StateT.run_mk, World.stoppedStep, fillStop, fillStep, fillValues]
  by_cases h1 : stop.isSome
  · simp only [h1, ite_true]
    exact FillsAt.pure_fill (ψ := fillStop) _ (s, stop)
  · simp only [h1, Bool.false_eq_true, ite_false]
    refine FillsAt.dite _ (fun h2 => ?_) (fun _ => ?_)
    · exact FillsAt.pure_fill (ψ := fillStop) _ (s, some (.hit h2.choose))
    · exact (fills_step t s).map _ _ fun _ _ => rfl

/-! ## The stopped runs -/

/-- The start of `lazyWorldF` is the start of `lazyWorld` with the fill. -/
theorem romRun_lazyWorldF_init :
    (simulateQ HashSpec.romImpl (lazyWFW C).init).run ∅ =
      (simulateQ HashSpec.romImpl (lazyWW C).init).run ∅ >>= fun z => (fun g => (fillStep g z.1, z.2)) <$> ($ᵗ (Point → BitVec 128)) := by
  simp [lazyW, romRun_liftM, fillStep, fillValues, map_bind]

/-- A stopped run from the filled state, with the output and the stop only, is the stopped run. -/
theorem stoppedFrom_fill {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) (s : LazyState C × Log C)
    (c : Cache) :
    ($ᵗ (Point → BitVec 128) >>= fun g => romRun ((lazyWFW C).stoppedFrom distinguisher (fillStep g s)) c) =ᵈ
      romRun ((lazyWW C).stoppedFrom distinguisher s) c := by
  have h := ((Fills.simulateQ fills_stoppedStep distinguisher)
    (s, if Function.Injective s.1.master.seeds then none else some .collision)).map
    (fun r : α × ((LazyState C × Log C) × Option (Stop C)) => (r.1, r.2.2))
    (fun r : α × ((LazyState C × Log C) × Option (Stop C)) => (r.1, r.2.2)) (ψ' := fun _ b => b) fun _ _ => rfl
  refine (h c).trans ?_
  refine (EvalDistEq.bind_right _ fun z => EvalDistEq.map_const ($ᵗ (Point → BitVec 128))
    ((z : (α × Option (Stop C)) × Cache).1, z.2)).trans ?_
  simp only [Prod.mk.eta, bind_pure]
  exact EvalDistEq.refl _

/-- Hop 4, the value, holds. -/
theorem lazyValueHop (C : Committee) : LazyValueHop C := fun distinguisher p => by
  rw [← lazyWF_eq, ← lazyW_eq, lazyWFW_eq, lazyWW_eq]
  refine EvalDistEq.prEvent_eq ?_ _
  simp only [World.run, EthLib.Cryptography.SufCma.runIn_randomOracleModel, StateT.run'_eq]
  refine EvalDistEq.map ?_ _
  simp only [simulateQ_bind, StateT.run_bind]
  rw [romRun_lazyWorldF_init]
  simp only [bind_assoc, bind_map_left]
  exact EvalDistEq.bind_right _ fun z => stoppedFrom_fill distinguisher z.1 z.2

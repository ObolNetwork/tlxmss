module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Fiber
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LayoutProof
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Eager

/-!
# Hop 5: the return to bytes

`bytesHop` proves `BytesHop`.

With distinct seeds the bytes of a slot give the slot (`Layout.slotOf_eq`). So `complete` of the
simulator is `lazyComplete`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open EthLib.Cryptography.Hash.Keccak (Lanes2 digestEquiv)
open EthLib.Base (listEquivByteArray)
open Tsig (Point prfInput)

variable {C : Committee}

/-! ## The state map -/

/-- The byte table of the simulator for a lazy state `st`. A term slot of `st.cache` is the entry
at the bytes of the slot, and each other entry is in `st.table`. -/
def bytesTable (st : LazyState C) (input : HashInput) : Option HashOutput :=
  match slotOf st.master.seeds input with
  | some slot => st.cache slot
  | none => st.table input

/-- The state of `simulator C` for a lazy state. -/
def simState (st : LazyState C) : SimulatorState C := ⟨st.master, bytesTable st, st.points, st.completed⟩

/-- At `st`, the simulator program `X` from `simState st` with the table `st.f` is the lazy program
`Y`, and `Y` keeps the master key. -/
def SimAt (log : Log C) {α : Type} (X : SimulatorM C α) (Y : StateT (LazyState C) RomComp α) (st : LazyState C) :
    Prop :=
  (runSimulator log X (simState st)).run st.f = (fun r => ((r.1, simState r.2), r.2.f)) <$> Y.run st ∧
    ∀ r ∈ support (Y.run st), r.2.master = st.master

/-- `SimAt` at each state with the master key `m`. -/
def SimRel (log : Log C) (m : MasterKey C) {α : Type} (X : SimulatorM C α) (Y : StateT (LazyState C) RomComp α) :
    Prop :=
  ∀ st : LazyState C, st.master = m → SimAt log X Y st

theorem runSimulator_bind (log : Log C) {α β σ : Type} (X : StateT σ (OracleComp SimulatorSpec) α)
    (g : α → StateT σ (OracleComp SimulatorSpec) β) (s : σ) :
    runSimulator log (X >>= g) s = runSimulator log X s >>= fun p => runSimulator log (g p.1) p.2 := by
  simp only [runSimulator, StateT.run_bind, simulateQ_bind]

theorem runSimulator_pure (log : Log C) {α σ : Type} (a : α) (s : σ) :
    runSimulator log (pure a : StateT σ (OracleComp SimulatorSpec) α) s = pure (a, s) := by
  simp [runSimulator]

theorem SimRel.pure (log : Log C) (m : MasterKey C) {α : Type} (a : α) : SimRel log m (Pure.pure a) (Pure.pure a : StateT (LazyState C) RomComp α) :=
  fun st _ => ⟨by simp [runSimulator_pure], by simp⟩

theorem SimAt.bind {log : Log C} {α β : Type} {X : SimulatorM C α} {Y : StateT (LazyState C) RomComp α}
    {g : α → SimulatorM C β} {h : α → StateT (LazyState C) RomComp β} {st : LazyState C} (hXY : SimAt log X Y st)
    (hgh : ∀ r ∈ support (Y.run st), SimAt log (g r.1) (h r.1) r.2) : SimAt log (X >>= g) (Y >>= h) st := by
  obtain ⟨heq, hsupp⟩ := hXY
  refine ⟨?_, fun r hr => ?_⟩
  · rw [runSimulator_bind, StateT.run_bind, heq, bind_map_left, StateT.run_bind, map_bind]
    exact bind_congr_of_forall_mem_support _ fun r hr => (hgh r hr).1
  · rw [StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨r₁, hr₁, hr⟩ := hr
    exact ((hgh r₁ hr₁).2 r hr).trans (hsupp r₁ hr₁)

theorem SimRel.bind {log : Log C} {m : MasterKey C} {α β : Type} {X : SimulatorM C α} {Y : StateT (LazyState C) RomComp α}
    {g : α → SimulatorM C β} {h : α → StateT (LazyState C) RomComp β} (hXY : SimRel log m X Y)
    (hgh : ∀ a, SimRel log m (g a) (h a)) : SimRel log m (X >>= g) (Y >>= h) := fun st hm =>
  (hXY st hm).bind fun r hr => hgh r.1 r.2 (((hXY st hm).2 r hr).trans hm)

theorem SimRel.map {log : Log C} {m : MasterKey C} {α β : Type} {X : SimulatorM C α} {Y : StateT (LazyState C) RomComp α}
    (f : α → β) (hXY : SimRel log m X Y) : SimRel log m (f <$> X) (f <$> Y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact hXY.bind fun a => SimRel.pure log m (f a)

theorem SimRel.mapM {log : Log C} {m : MasterKey C} {α β : Type} {g : α → SimulatorM C β} {h : α → StateT (LazyState C) RomComp β}
    (hgh : ∀ a, SimRel log m (g a) (h a)) : ∀ l : List α, SimRel log m (l.mapM g) (l.mapM h)
  | [] => by simpa using SimRel.pure log m ([] : List β)
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons]
    exact (hgh a).bind fun b => (SimRel.mapM hgh l).bind fun bs => SimRel.pure log m _

theorem SimRel.forM {log : Log C} {m : MasterKey C} {α : Type} {g : α → SimulatorM C PUnit} {h : α → StateT (LazyState C) RomComp PUnit}
    (hgh : ∀ a, SimRel log m (g a) (h a)) : ∀ l : List α, SimRel log m (l.forM g) (l.forM h)
  | [] => by simpa using SimRel.pure log m PUnit.unit
  | a :: l => by
    show SimRel log m (g a >>= fun _ => l.forM g) (h a >>= fun _ => l.forM h)
    exact (hgh a).bind fun _ => SimRel.forM hgh l

theorem SimAt.get {log : Log C} {α : Type} {K : SimulatorState C → SimulatorM C α}
    {K' : LazyState C → StateT (LazyState C) RomComp α} {st : LazyState C} (h : SimAt log (K (simState st)) (K' st) st) :
    SimAt log (MonadStateOf.get >>= K) (MonadStateOf.get >>= K') st := by
  obtain ⟨heq, hsupp⟩ := h
  refine ⟨?_, ?_⟩
  · rw [runSimulator_bind]
    simpa [runSimulator] using heq
  · simpa using hsupp

theorem SimRel.modify {log : Log C} {m : MasterKey C} {f : SimulatorState C → SimulatorState C} {f' : LazyState C → LazyState C}
    (hf : ∀ st, st.master = m →
      simState (f' st) = f (simState st) ∧ (f' st).master = st.master ∧ (f' st).f = st.f) :
    SimRel log m (modify f) (modify f') := fun st hm => by
  obtain ⟨h₁, h₂, h₃⟩ := hf st hm
  refine ⟨?_, ?_⟩
  · simp [runSimulator, h₁, h₃]
  · simp [h₂]

/-- Coins of the simulator are coins of the world, with the table unchanged. -/
theorem ofLift_run {α : Type} (pc : ProbComp α) (tbl : Table) :
    (simulateQ (QueryImpl.ofLift unifSpec (StateT Table RomComp)) pc).run tbl =
      (fun a => (a, tbl)) <$> (liftM pc : RomComp α) := by
  induction pc using OracleComp.inductionOn generalizing tbl with
  | pure a => simp
  | query_bind t k ih =>
    simp [ih, map_bind]
    rfl

theorem runSimulator_liftM (log : Log C) {α σ : Type} (pc : ProbComp α) (s : σ) (tbl : Table) :
    (runSimulator log ((liftM pc : OracleComp SimulatorSpec α) : StateT σ (OracleComp SimulatorSpec) α) s).run tbl =
      (fun a => ((a, s), tbl)) <$> (liftM pc : RomComp α) := by
  simp only [runSimulator]
  simp [← OracleComp.liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_left, ofLift_run]

/-! ## The byte table -/

/-- A new cache value is the new byte table entry at the bytes of its slot. -/
theorem bytesTable_cache_update (st : LazyState C) {input : HashInput} {slot : C.Term × Point}
    (h : slotOf st.master.seeds input = some slot) (o : Option HashOutput) :
    bytesTable { st with cache := Function.update st.cache slot o } = Function.update (bytesTable st) input o := by
  funext input'
  simp only [bytesTable]
  rcases h' : slotOf st.master.seeds input' with _ | slot'
  · have hne : input' ≠ input := fun he => by rw [he, h] at h'; exact absurd h' (by simp)
    simp [Function.update_of_ne hne, bytesTable, h']
  · by_cases hs : slot' = slot
    · subst hs
      rw [← slotOf_spec h', ← slotOf_spec h]
      simp
    · have hne : input' ≠ input := fun he => hs (by rw [he, h] at h'; exact (Option.some.inj h').symm)
      simp [Function.update_of_ne hne, Function.update_of_ne hs, bytesTable, h']

/-- A new table value is the new byte table entry. -/
theorem bytesTable_table_update (st : LazyState C) {input : HashInput} (h : slotOf st.master.seeds input = none)
    (o : Option HashOutput) :
    bytesTable { st with table := Function.update st.table input o } = Function.update (bytesTable st) input o := by
  funext input'
  simp only [bytesTable]
  rcases h' : slotOf st.master.seeds input' with _ | slot'
  · by_cases he : input' = input
    · subst he
      simp
    · simp [Function.update_of_ne he, bytesTable, h']
  · have hne : input' ≠ input := fun he => by rw [he, h] at h'; exact absurd h' (by simp)
    simp [Function.update_of_ne hne, bytesTable, h']

/-- With distinct seeds, the byte table at the bytes of a slot is the cache. -/
theorem bytesTable_slot (st : LazyState C) (hinj : Function.Injective st.master.seeds) (T : C.Term) (x : Point) :
    bytesTable st (listEquivByteArray.symm (prfInput (st.master.seeds T) x)) = st.cache (T, x) := by
  simp [bytesTable, Layout.slotOf_eq layout hinj]

/-! ## The hash calls -/

/-- The read of the lazy world, on its state type. -/
def lazyRead (input : HashInput) : StateT (LazyState C) RomComp HashOutput := (lazyWorld C).read input

/-- The hash calls of the lazy world, on its state type. -/
def lazyHash : Tsig.Hash C (StateT (LazyState C) RomComp) :=
  Tsig.Hash.ofBytes (fun _ => pure ⟨0, 0, 0, 0⟩) fun input => digestEquiv <$> lazyRead (listEquivByteArray.symm input)

theorem simRel_read (log : Log C) (m : MasterKey C) (input : HashInput) :
    SimRel log m (readHash input) (lazyRead input) := by
  intro st _
  dsimp only [lazyRead, lazyWorld]
  refine ⟨?_, ?_⟩
  · rcases h : slotOf st.master.seeds input with _ | slot
    · rcases ht : st.table input with _ | o
      · have hb := bytesTable_table_update st h
        simp [readHash, runSimulator, simState, bytesTable, h, ht, sampleAt, ← OracleComp.liftComp_eq_liftM,
          QueryImpl.simulateQ_add_liftComp_left, ofLift_run, hb]
      · simp [readHash, runSimulator, simState, bytesTable, h, ht, sampleAt]
    · rcases hc : st.cache slot with _ | o
      · have hb := bytesTable_cache_update st h
        simp [readHash, runSimulator, simState, bytesTable, h, hc, sampleAt, lazySlot, ← OracleComp.liftComp_eq_liftM,
          QueryImpl.simulateQ_add_liftComp_left, ofLift_run, hb]
      · simp [readHash, runSimulator, simState, bytesTable, h, hc, sampleAt, lazySlot]
  · intro r hr
    rcases h : slotOf st.master.seeds input with _ | slot <;>
      simp only [StateT.run_mk, h, lazySlot, support_map, Set.mem_image] at hr <;>
      obtain ⟨w, -, rfl⟩ := hr <;> rfl

theorem simState_completed (st : LazyState C) (l : List Point) :
    simState { st with completed := l } = { simState st with completed := l } := by
  cases st
  rfl

theorem simState_points (st : LazyState C) (l : List Point) :
    simState { st with points := l } = { simState st with points := l } := by
  cases st
  rfl

theorem SimAt.congr_right {log : Log C} {α : Type} {X : SimulatorM C α} {Y Y' : StateT (LazyState C) RomComp α}
    {st : LazyState C} (h : SimAt log X Y st) (he : Y.run st = Y'.run st) : SimAt log X Y' st := by
  rw [SimAt, ← he]
  exact h

theorem simRel_evalShare (log : Log C) (m : MasterKey C) (keys : OperatorKeys C) (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    SimRel log m (evalShare simulatorHash keys i J x ec) (evalShare lazyHash keys i J x ec) := by
  simp only [evalShare, Tsig.eval, simulatorHash, lazyHash, Tsig.Hash.ofBytes]
  exact (SimRel.mapM (fun T => ((simRel_read log m _).map _).map _) _).bind fun _ =>
    (SimRel.mapM (fun j => ((simRel_read log m _).map _).map _) _).bind fun _ => SimRel.pure log m _

/-- With distinct seeds, a read of the lazy world at the bytes of a slot reads the slot. -/
theorem lazy_read_slot (st : LazyState C) (hinj : Function.Injective st.master.seeds) (T : C.Term) (x : Point) :
    (lazyRead (listEquivByteArray.symm (prfInput (st.master.seeds T) x))).run st = (lazySlot (T, x)).run st := by
  have h := Layout.slotOf_eq layout hinj T x
  generalize listEquivByteArray.symm (prfInput (st.master.seeds T) x) = input at h ⊢
  dsimp only [lazyRead, lazyWorld]
  simp [h]

theorem map_digest {σ : Type} (y : StateT σ RomComp HashOutput) :
    (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$> (digestEquiv <$> y) = lowHalf <$> y :=
  Functor.map_map _ _ _

/-- The PRF call of the simulator at a slot is the low half of the slot. -/
theorem simAt_prf (log : Log C) (st : LazyState C) (hinj : Function.Injective st.master.seeds) (T : C.Term) (x : Point) :
    SimAt log (simulatorHash.prf (st.master.seeds T) x) (lowHalf <$> lazySlot (T, x)) st := by
  have hprf : (simulatorHash (C := C)).prf (st.master.seeds T) x = (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$>
      (digestEquiv <$> readHash (C := C) (listEquivByteArray.symm (prfInput (st.master.seeds T) x))) := rfl
  have hslot := lazy_read_slot st hinj T x
  rw [hprf]
  generalize listEquivByteArray.symm (prfInput (st.master.seeds T) x) = input at hslot ⊢
  have h1 := ((simRel_read log st.master input).map (⇑digestEquiv)).map (fun value => Lanes2.read ⟨value.toArray⟩ 0)
  refine (h1 st rfl).congr_right ?_
  rw [map_digest, StateT.run_map, StateT.run_map, hslot]

theorem runSimulator_readValue (log : Log C) (x : Point) (s : SimulatorState C) :
    runSimulator log (readValue x) s = (fun v => (v, s)) <$> exposedValue log x := by
  simp [runSimulator, readValue]

/-- At an exposed point, the read of `f` by the simulator is the read of `f` by the lazy world. -/
theorem SimAt.readValue_exposed {log : Log C} {β : Type} {x : Point} (hx : log.Exposed x)
    {g : Option Digest → SimulatorM C β} {h : Digest → StateT (LazyState C) RomComp β} {st : LazyState C}
    (hgh : ∀ v f', SimAt log (g (some v)) (h v) { st with f := f' }) :
    SimAt log (readValue x >>= g) (lazyValue x >>= h) st := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [runSimulator_bind, StateT.run_bind, runSimulator_readValue, StateT.run_bind]
    simp only [exposedValue, hx, ↓reduceIte, lazyValue, StateT.run_mk, StateT.run_map, bind_map_left, map_bind]
    exact bind_congr fun r => (hgh r.1 r.2).1
  · simp only [lazyValue, StateT.run_bind, StateT.run_mk, bind_map_left, mem_support_bind_iff] at hr
    obtain ⟨r₁, -, hr⟩ := hr
    exact (hgh r₁.1 r₁.2).2 r hr

/-- At a point that is not exposed, the simulator reads nothing. -/
theorem SimAt.readValue_hidden {log : Log C} {β : Type} {x : Point} (hx : ¬log.Exposed x)
    {g : Option Digest → SimulatorM C β} {Y : StateT (LazyState C) RomComp β} {st : LazyState C}
    (h : SimAt log (g none) Y st) : SimAt log (readValue x >>= g) Y st := by
  refine ⟨?_, h.2⟩
  rw [runSimulator_bind, runSimulator_readValue]
  simpa [exposedValue, hx] using h.1

theorem simRel_liftM (log : Log C) (m : MasterKey C) {α : Type} (pc : ProbComp α) :
    SimRel log m (liftM (liftM pc : OracleComp SimulatorSpec α) : SimulatorM C α)
      (liftM (liftM pc : RomComp α) : StateT (LazyState C) RomComp α) := fun st _ => by
  refine ⟨?_, ?_⟩
  · rw [runSimulator_liftM]
    simp
  · simp

/-- `complete` of the simulator is the rest of `lazyComplete` after the read of `f`. -/
theorem complete_simRel (log : Log C) (m : MasterKey C) (hm : Function.Injective m.seeds) (x : Point) :
    ∃ h : Digest → StateT (LazyState C) RomComp Unit, lazyComplete x = lazyValue x >>= h ∧
      ∀ v, SimRel log m (complete x v) (h v) := by
  refine ⟨_, rfl, fun v st hst => ?_⟩
  have hinj : Function.Injective st.master.seeds := hst ▸ hm
  unfold complete
  apply SimAt.get
  dsimp only
  by_cases hc : x ∈ st.completed
  · simp only [simState, hc, ↓reduceIte]
    exact SimRel.pure log m () st hst
  simp only [simState, hc, ↓reduceIte]
  have hfind : List.find? (fun T => (bytesTable st (listEquivByteArray.symm (prfInput (st.master.seeds T) x))).isNone)
      C.terms = List.find? (fun T => (st.cache (T, x)).isNone) C.terms := by
    congr 1
    funext T
    rw [bytesTable_slot st hinj]
  simp only [hfind]
  rcases hf : List.find? (fun T => (st.cache (T, x)).isNone) C.terms with _ | slack
  · refine (SimRel.modify ?_) st hst
    intro r _
    exact ⟨simState_completed r _, rfl, rfl⟩
  have hmap := (SimRel.mapM (m := m) (fun T r hr => by
    have h := simAt_prf log r (hr ▸ hm) T x
    rwa [hr, ← hst] at h) (C.terms.filter (· ≠ slack))) st hst
  refine SimAt.bind hmap fun others hothers => ?_
  have hmo : others.2.master = m := (hmap.2 others hothers).trans hst
  have hlift := simRel_liftM log m ($ᵗ HashOutput) others.2 hmo
  refine SimAt.bind hlift fun rest hrest => ?_
  have hmr : rest.2.master = m := (hlift.2 rest hrest).trans hmo
  refine SimAt.bind ((SimRel.modify ?_) rest.2 hmr) fun u hu => ?_
  · intro r hr
    refine ⟨?_, rfl, rfl⟩
    have e : st.master = r.master := hst.trans hr.symm
    simp only [simState, e, bytesTable_cache_update r (Layout.slotOf_eq layout (hr ▸ hm) slack x)]
  refine (SimRel.modify (m := m) ?_) u.2 ?_
  · intro r _
    exact ⟨simState_completed r _, rfl, rfl⟩
  · simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hu
    rw [hu]
    exact hmr

open Classical in
/-- A share of the simulator is the exposure and the share of the lazy world. -/
theorem simRel_eval (log : Log C) (m : MasterKey C) (hm : Function.Injective m.seeds) (i : C.Party) (J : C.Quorum)
    (x : Point) (ec : Message) :
    SimRel log m ((simulator C).eval i J x ec)
      (lazyExpose log (some x) >>= fun _ => MonadStateOf.get >>= fun s : LazyState C =>
        evalShare lazyHash (s.master.keys i) i J x ec) := by
  simp only [simulator, lazyExpose]
  intro st hst
  obtain ⟨h, hlc, hrel⟩ := complete_simRel log m hm x
  have hG : ∀ _u : Unit, SimRel log m
      (MonadStateOf.get >>= fun d : SimulatorState C => evalShare simulatorHash (d.master.keys i) i J x ec)
      (MonadStateOf.get >>= fun s : LazyState C => evalShare lazyHash (s.master.keys i) i J x ec) := fun _ r hr =>
    SimAt.get (K := fun d => evalShare simulatorHash (d.master.keys i) i J x ec)
      (K' := fun s => evalShare lazyHash (s.master.keys i) i J x ec) (simRel_evalShare log m (r.master.keys i) i J x ec r hr)
  by_cases hx : log.Exposed x
  · simp only [hx, ↓reduceIte, hlc, bind_assoc]
    exact SimAt.readValue_exposed hx fun v f' => ((hrel v).bind hG) _ hst
  · simp only [hx, ↓reduceIte]
    refine SimAt.readValue_hidden hx (((SimRel.modify ?_).bind hG) st hst)
    intro r _
    exact ⟨simState_points r _, rfl, rfl⟩

open Classical in
/-- The read of `f` and the completion at one point, in the simulator and in the lazy world. -/
theorem simRel_completeAt (log : Log C) (m : MasterKey C) (hm : Function.Injective m.seeds) (x : Point) :
    SimRel log m (readValue x >>= fun o => match o with | some value => complete x value | none => pure ())
      (if log.Exposed x then lazyComplete x else pure ()) := fun st hst => by
  obtain ⟨h, hlc, hrel⟩ := complete_simRel log m hm x
  by_cases hx : log.Exposed x
  · simp only [hx, ↓reduceIte, hlc]
    exact SimAt.readValue_exposed hx fun v f' => hrel v _ hst
  · simp only [hx, ↓reduceIte]
    exact SimAt.readValue_hidden hx (SimRel.pure log m () st hst)

/-- A corruption of the simulator is the sweep and the keys of the lazy world. -/
theorem simRel_corrupt (log : Log C) (m : MasterKey C) (hm : Function.Injective m.seeds) (i : C.Party) :
    SimRel log m ((simulator C).corrupt i)
      (lazyExpose log none >>= fun _ => MonadStateOf.get >>= fun s : LazyState C => pure (s.master.keys i)) := by
  simp only [simulator, lazyExpose, bind_assoc]
  intro st hst
  exact SimAt.get (((SimRel.forM (simRel_completeAt log m hm) st.points).bind fun _ r hr =>
    SimAt.get (K := fun s => pure (s.master.keys i)) (K' := fun s => pure (s.master.keys i))
      (SimRel.pure log m (r.master.keys i) r hr)) st hst)

/-! ## One step -/

/-- The state of the ideal world for a state of the lazy world. -/
def idealOf (s : LazyState C × Log C) : Log C × Table × SimulatorState C := (s.2, s.1.f, simState s.1)

/-- With distinct seeds, one step of the ideal world is one step of the lazy world, which keeps the
master key. -/
theorem ideal_step (st : LazyState C) (log : Log C) (hinj : Function.Injective st.master.seeds)
    (t : (DistinguisherSpec C).Domain) :
    idealStep true (simulator C) (idealOf (st, log)) t =
        (fun r => (r.1, idealOf r.2)) <$> TableWorld.step (lazyWorld C) (st, log) t ∧
      ∀ r ∈ support (TableWorld.step (lazyWorld C) (st, log) t), r.2.1.master = st.master := by
  rcases t with (n | input) | (i | ⟨i, J, x, ec⟩ | x)
  · refine ⟨?_, by simp [TableWorld.step]⟩
    simp [idealStep, TableWorld.step, idealOf]
    rfl
  · by_cases ht : Tagged input
    · have h := simRel_read log st.master input st rfl
      obtain ⟨h1, h2⟩ := h
      dsimp only [lazyRead, lazyWorld] at h1 h2
      dsimp only [idealStep, TableWorld.step, idealOf, simulator, lazyWorld]
      simp only [ht, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [h1, bind_map_left, Functor.map_map, map_eq_bind_pure_comp]
        rfl
      · simp only [support_map]
        rintro _ ⟨r, hr, rfl⟩
        exact h2 r hr
    · refine ⟨?_, by simp [TableWorld.step, ht]⟩
      simp [idealStep, TableWorld.step, ht, idealOf]
      rfl
  · rcases h : log.step true (.corrupt i) with _ | next
    · refine ⟨?_, by simp [TableWorld.step, h]⟩
      simp [idealStep, TableWorld.step, h, idealOf]
      rfl
    obtain ⟨h1, h2⟩ := simRel_corrupt next st.master hinj i st rfl
    dsimp only [simulator] at h1
    dsimp only [idealStep, TableWorld.step, idealOf, lazyWorld, simulator]
    simp only [h]
    refine ⟨?_, ?_⟩
    · rw [h1]
      simp [StateT.run_bind]
    · intro r hr
      simp [StateT.run_bind] at hr h2
      obtain ⟨p, hp, rfl⟩ := hr
      exact h2 _ _ p.1 p.2 hp rfl rfl
  · rcases h : log.step true (.eval i J x ec) with _ | next
    · refine ⟨?_, by simp [TableWorld.step, h]⟩
      simp [idealStep, TableWorld.step, h, idealOf]
      rfl
    obtain ⟨h1, h2⟩ := simRel_eval next st.master hinj i J x ec st rfl
    dsimp only [simulator, lazyHash, lazyRead, lazyWorld] at h1 h2
    dsimp only [idealStep, TableWorld.step, TableWorld.hash, idealOf, lazyWorld, simulator]
    simp only [h]
    refine ⟨?_, ?_⟩
    · rw [h1]
      simp [StateT.run_bind]
    · intro r hr
      simp [StateT.run_bind] at h2
      simp only [support_bind, support_pure] at hr
      obtain ⟨p, hp, hr⟩ := Set.mem_iUnion₂.mp hr
      obtain ⟨q, hq, hr⟩ := Set.mem_iUnion₂.mp hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      exact h2 q.1 q.2 p.1 p.2 hp hq
  · refine ⟨?_, ?_⟩
    swap
    · intro r hr
      dsimp only [TableWorld.step, lazyWorld, lazyValue] at hr
      simp at hr
      obtain ⟨_, _, rfl⟩ := hr
      rfl
    simp [idealStep, TableWorld.step, idealOf, lazyWorld, lazyValue]
    rfl

/-! ## The stopped runs -/

/-- `idealOf` on the state type of the lazy world. -/
def idealOfW (s : (lazyWorld C).world.State) : (idealWorld C).State := idealOf s

/-- The map on the states of the stopped experiment. -/
def idealOfStopped (s : (lazyWorld C).world.State × Option (Stop C)) : (idealWorld C).State × Option (Stop C) :=
  (idealOfW s.1, s.2)

/-- A stopped state, or a state with distinct seeds. -/
def BytesInv (s : (lazyWorld C).world.State × Option (Stop C)) : Prop :=
  s.2.isSome = true ∨ Function.Injective s.1.1.master.seeds

theorem ideal_stoppedStep (s : (lazyWorld C).world.State × Option (Stop C)) (hs : BytesInv s)
    (t : (DistinguisherSpec C).Domain) :
    (idealWorld C).stoppedStep (idealOfStopped s) t =
        (fun r => (r.1, idealOfStopped r.2)) <$> (lazyWorld C).world.stoppedStep s t ∧
      ∀ r ∈ support ((lazyWorld C).world.stoppedStep s t), BytesInv r.2 := by
  unfold World.stoppedStep
  by_cases h1 : s.2.isSome = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show (idealOfStopped s).2.isSome = true from h1)),
      ite_eq_left_of_eq_true _ _ (eq_true h1), map_pure]
    exact ⟨rfl, fun r hr => by rw [support_pure, Set.mem_singleton_iff] at hr; exact hr ▸ Or.inl h1⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(idealOfStopped s).2.isSome = true from h1)),
    ite_eq_right_of_eq_false _ _ (eq_false h1)]
  by_cases h2 : ∃ T, HitAt ((lazyWorld C).world.seeds s.1) ((lazyWorld C).world.corrupt s.1) T t
  · have h2' : ∃ T, HitAt ((idealWorld C).seeds (idealOfStopped s).1) ((idealWorld C).corrupt (idealOfStopped s).1) T t :=
      h2
    rw [dite_eq_left_of_eq_true (eq_true h2'), dite_eq_left_of_eq_true (eq_true h2), map_pure]
    exact ⟨rfl, fun r hr => by rw [support_pure, Set.mem_singleton_iff] at hr; exact hr ▸ Or.inl rfl⟩
  have h2' : ¬∃ T, HitAt ((idealWorld C).seeds (idealOfStopped s).1) ((idealWorld C).corrupt (idealOfStopped s).1) T t :=
    h2
  rw [dite_eq_right_of_eq_false (eq_false h2'), dite_eq_right_of_eq_false (eq_false h2)]
  have hinj : Function.Injective s.1.1.master.seeds := hs.resolve_left h1
  obtain ⟨e1, e2⟩ := ideal_step s.1.1 s.1.2 hinj t
  have e1' : (idealWorld C).step (idealOfStopped s).1 t =
      (fun r => (r.1, idealOfW r.2)) <$> (lazyWorld C).world.step s.1 t := e1
  refine ⟨by rw [e1', Functor.map_map, Functor.map_map]; rfl, fun r hr => Or.inr ?_⟩
  rw [support_map] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  exact (e2 w hw) ▸ hinj

theorem ideal_run {α : Type} (oa : OracleComp (DistinguisherSpec C) α) (s : (lazyWorld C).world.State × Option (Stop C))
    (hs : BytesInv s) :
    (simulateQ (idealWorld C).stoppedImpl oa).run (idealOfStopped s) =
      (fun r => (r.1, idealOfStopped r.2)) <$> (simulateQ (lazyWorld C).world.stoppedImpl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, World.stoppedImpl, StateT.run_mk,
      (ideal_stoppedStep s hs t).1, bind_map_left, map_bind]
    exact bind_congr_of_forall_mem_support _ fun r hr => ih r.1 r.2 ((ideal_stoppedStep s hs t).2 r hr)

theorem ideal_stoppedFrom {α : Type} (oa : OracleComp (DistinguisherSpec C) α) (s : (lazyWorld C).world.State) :
    (idealWorld C).stoppedFrom oa (idealOfW s) = (lazyWorld C).world.stoppedFrom oa s := by
  have hs : BytesInv (s, (lazyWorld C).world.startStop s) := by
    by_cases h : Function.Injective s.1.master.seeds
    · exact Or.inr h
    · have hm : (lazyWorld C).master s.1 = s.1.master := rfl
      exact Or.inl (by simp [World.startStop, TableWorld.world, hm, h])
  have e : ∀ (w : World C) (s₀ : w.State),
      w.stoppedFrom oa s₀ = (fun r => (r.1, r.2.2)) <$> (simulateQ w.stoppedImpl oa).run (s₀, w.startStop s₀) :=
    fun _ _ => rfl
  have hstart : ((idealOfW s, (idealWorld C).startStop (idealOfW s)) : (idealWorld C).State × Option (Stop C)) =
      idealOfStopped (s, (lazyWorld C).world.startStop s) := rfl
  rw [e, e, hstart, ideal_run oa _ hs, Functor.map_map]
  rfl

/-! ## The hop -/

/-- The start state of the lazy world. -/
def lazyStart (master : MasterKey C) : LazyState C := ⟨master, fun _ => none, fun _ => none, fun _ => none, [], []⟩

theorem simState_lazyStart (master : MasterKey C) :
    simState (lazyStart master) = ⟨master, fun _ => none, [], []⟩ := by
  simp only [simState, lazyStart, SimulatorState.mk.injEq, and_true, true_and]
  funext input
  simp only [bytesTable]
  split <;> rfl

theorem run_of_init {σ : Type} (w : World C) (pc : ProbComp σ) (g : σ → w.State)
    (hinit : w.init = (liftM pc : RomComp σ) >>= fun a => pure (g a)) {α : Type}
    (oa : OracleComp (DistinguisherSpec C) α) :
    w.run oa = pc >>= fun a => runIn (randomOracleModel HashSpec) (w.stoppedFrom oa (g a)) := by
  rw [World.run, hinit, bind_assoc]
  simp only [pure_bind]
  exact runIn_liftM_bind _ _

theorem lazy_run_eq {α : Type} (oa : OracleComp (DistinguisherSpec C) α) :
    (lazyWorld C).world.run oa = sampleMasterKey >>= fun master =>
      runIn (randomOracleModel HashSpec) ((lazyWorld C).world.stoppedFrom oa (lazyStart master, Log.empty)) := by
  have hinit : (lazyWorld C).world.init = (liftM (sampleMasterKey (C := C)) : RomComp _) >>= fun master =>
      pure ((lazyStart master, Log.empty) : (lazyWorld C).world.State) := by
    show (fun state => (state, Log.empty)) <$> ((liftM (sampleMasterKey (C := C)) : RomComp _) >>= fun master =>
      pure (lazyStart master : (lazyWorld C).State)) = _
    rw [map_bind]
    simp only [map_pure]
    rfl
  exact run_of_init _ _ _ hinit oa

theorem ideal_run_eq {α : Type} (oa : OracleComp (DistinguisherSpec C) α) :
    (idealWorld C).run oa = sampleMasterKey >>= fun master =>
      runIn (randomOracleModel HashSpec) ((idealWorld C).stoppedFrom oa (Log.empty, fun _ => none, ⟨master, fun _ => none, [], []⟩)) := by
  simp [World.run, idealWorld, simulator, runIn_liftM_bind]

/-- Hop 5 holds. -/
theorem bytesHop (C : Committee) : BytesHop C := by
  intro α oa p
  have h : (lazyWorld C).world.run oa = (idealWorld C).run oa := by
    rw [lazy_run_eq, ideal_run_eq]
    refine bind_congr fun master => ?_
    have hs := ideal_stoppedFrom oa ((lazyStart master, Log.empty) : (lazyWorld C).world.State)
    have hi : idealOfW ((lazyStart master, Log.empty) : (lazyWorld C).world.State) =
        (Log.empty, fun _ => none, ⟨master, fun _ => none, [], []⟩) :=
      congrArg (fun σ => (Log.empty, fun _ => none, σ)) (simState_lazyStart master)
    rw [hi] at hs
    exact congrArg _ hs.symm
  rw [h]

end ThresholdLeanXmss.Tprf

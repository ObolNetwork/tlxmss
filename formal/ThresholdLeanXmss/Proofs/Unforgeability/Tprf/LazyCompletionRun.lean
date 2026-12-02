module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyCompletionHop
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LayoutProof

/-!
# Hop 4, the completion: the stopped runs

`completionHop_of_laws` proves `CompletionHop C` from `SlotReadLaw C` and `CompleteLaw C`, and
`lazyHop_of_laws` proves `LazyHop C` from them with `lazyValueHop`.

`historyStep` keeps the history, so the stopped run fills from the start.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open Tsig (Point)

variable {C : Committee}

/-- The state at the boundary of a step: distinct seeds, the history, and `f` sampled. -/
def StepPre (s : LazyState C × Log C) : Prop := Function.Injective s.1.master.seeds ∧ s.1.History s.2 ∧ FFull s.1

/-- The eager state of a step. -/
def eagerStep (u : Slots C) (s : LazyState C × Log C) : EagerState C × Log C := (eagerOf u s.1, s.2)

theorem TableWorld.step_tagged (world : TableWorld C) (st : world.State) (log : Log C) {input : HashInput}
    (h : Tagged input) :
    world.step (st, log) (.inl (.inr input)) = (fun r => (r.1, r.2, log)) <$> (world.read input).run st := by
  simp [TableWorld.step, h]

theorem TableWorld.step_untagged (world : TableWorld C) (st : world.State) (log : Log C) {input : HashInput}
    (h : ¬Tagged input) :
    world.step (st, log) (.inl (.inr input)) =
      (fun u => (u, st, log)) <$> liftM ((unifSpec + HashSpec).query (.inr input)) := by
  simp [TableWorld.step, h]

theorem lazyW_step_tagged (st : LazyState C) (log : Log C) {input : HashInput} (h : Tagged input) :
    (lazyW C).step (st, log) (.inl (.inr input)) =
      (fun r => (r.1, r.2, log)) <$> StateT.run (σ := LazyState C) ((lazyW C).read input) st :=
  TableWorld.step_tagged _ _ _ h

theorem FillsAt.pure_map {α σ σ' : Type} {ψ : Slots C → σ → σ'} (a : α) (s : σ) :
    FillsAt (fun u (z : α × σ) => (z.1, ψ u z.2)) (Pure.pure (a, s)) (fun u => Pure.pure (a, ψ u s)) :=
  FillsAt.pure _ (a, s)

/-- One step of the lazy world from a reachable state with no hit fills. Its reads use the
free-slot invariant (`readOk_of_history`, `fillsOn_evalShare`), and its completions use
`CompleteLaw`. -/
theorem completion_step (hread : SlotReadLaw C) (hcomplete : CompleteLaw C) (t : (DistinguisherSpec C).Domain)
    (st : LazyState C) (log : Log C) (hinj : Function.Injective st.master.seeds) (hhist : st.History log)
    (hf : FFull st) (hhit : ¬∃ T, HitAt st.master.seeds log.corrupt T t) :
    FillsAt (fun u z => (z.1, eagerStep u z.2)) ((lazyW C).step (st, log) t)
        (fun u => (eagerT C).step (eagerStep u (st, log)) t) ∧
      ∀ z ∈ support ((lazyW C).step (st, log) t), FM st.master z.2.1 := by
  rcases t with ((n | input) | (i | ⟨i, J, x, ec⟩ | x))
  · refine ⟨FillsAt.of_map fun u => by simp only [TableWorld.step, eagerStep, Functor.map_map], fun z hz => ?_⟩
    simp only [TableWorld.step, support_map, Set.mem_image] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨hf, rfl⟩
  · by_cases htag : Tagged input
    · rw [lazyW_step_tagged _ _ htag]
      simp -proj only [eagerStep, TableWorld.step_tagged _ _ _ htag]
      have hr : FillsOn (fun s : LazyState C => s = st) (fun _ => FM st.master) eagerOf ((lazyW C).read input)
          ((eagerT C).read input) := by
        rcases hslot : slotOf st.master.seeds input with _ | k
        · exact fillsOn_table (fun s hs => by subst hs; exact hslot) fun s hs _ => by subst hs; exact ⟨hf, rfl⟩
        · exact fillsOn_slot hread (fun s hs => by subst hs; exact ⟨hslot, readOk_of_history hhist htag hslot hhit⟩)
            fun s hs _ => by subst hs; exact ⟨hf, rfl⟩
      obtain ⟨h1, h2⟩ := hr st rfl
      have h3 := h1.map (fun r : HashOutput × LazyState C => (r.1, r.2, log))
        (fun r : HashOutput × EagerState C => (r.1, r.2, log))
        (ψ' := fun u (z : HashOutput × (LazyState C × Log C)) => (z.1, eagerStep u z.2)) fun _ _ => rfl
      refine ⟨h3, fun z hz => ?_⟩
      simp -proj only [support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact h2 w hw
    · refine ⟨FillsAt.of_map fun u => by
        rw [eagerStep, TableWorld.step_untagged _ _ _ htag, TableWorld.step_untagged _ _ _ htag, Functor.map_map]; rfl, fun z hz => ?_⟩
      rw [TableWorld.step_untagged _ _ _ htag] at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact ⟨hf, rfl⟩
  · simp only [TableWorld.step, eagerStep]
    cases log.step true (.corrupt i) with
    | none =>
      refine ⟨FillsAt.pure_map (ψ := eagerStep) _ (st, log), fun z hz => ?_⟩
      simp only [mem_support_pure_iff] at hz
      subst hz
      exact ⟨hf, rfl⟩
    | some next =>
      obtain ⟨h1, h2⟩ := fillsOn_sweep hcomplete st.master next st ⟨hf, rfl⟩
      refine ⟨h1.bind_of_support fun ⟨_, s1⟩ _ => FillsAt.pure_map (ψ := eagerStep) _ (s1, next), fun z hz => ?_⟩
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact h2 w hw
  · simp only [TableWorld.step, eagerStep]
    cases hlog : log.step true (.eval i J x ec) with
    | none =>
      refine ⟨FillsAt.pure_map (ψ := eagerStep) _ (st, log), fun z hz => ?_⟩
      simp only [mem_support_pure_iff] at hz
      subst hz
      exact ⟨hf, rfl⟩
    | some next =>
      have hexpose : FillsOn (fun s => s = st) (fun _ => SharePre st.master i x) eagerOf (lazyExpose next (some x))
          (Pure.pure ()) := by
        by_cases hexp : next.Exposed x
        · simp only [lazyExpose, hexp, ite_true]
          intro s hs
          rw [hs]
          obtain ⟨h1, h2⟩ := fillsOn_complete hcomplete st.master x st ⟨hf, rfl⟩
          exact ⟨h1, fun z hz => ⟨(h2 z hz).1.1, (h2 z hz).1.2, Or.inl (h2 z hz).2⟩⟩
        · simp only [lazyExpose, hexp, ite_false]
          obtain ⟨T, hiT, hT⟩ := free_share hhist hlog hexp
          refine FillsOn.of_stateMap (fun u s => ?_) fun s hs z hz => ?_
          · simp only [StateT.run_pure, StateT.run_modify, map_pure]
            rfl
          · subst hs
            simp only [StateT.run_modify, mem_support_pure_iff] at hz
            subst hz
            exact ⟨hf, rfl, Or.inr ⟨T, hiT, hT⟩⟩
      obtain ⟨h1, h2⟩ := hexpose st rfl
      have hshare : ∀ s1 : LazyState C, SharePre st.master i x s1 →
          FillsOn (fun s => s = s1) (fun _ => SharePre st.master i x) eagerOf
            (evalShare (lazyW C).hash (s1.master.keys i) i J x ec) (evalShare (eagerT C).hash (s1.master.keys i) i J x ec) :=
        fun s1 hpre s hs => by
          subst hs
          rw [hpre.2.1]
          exact fillsOn_evalShare hread layout st.master hinj i J x ec s hpre
      refine ⟨h1.bind_of_support fun ⟨_, s1⟩ hz => ?_, fun z hz => ?_⟩
      · exact ((hshare s1 (h2 _ hz)) s1 rfl).1.bind fun ⟨w, s2⟩ => FillsAt.pure_map (ψ := eagerStep) (some w) (s2, next)
      · simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
        obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hz
        have hp := ((hshare w₁.2 (h2 w₁ hw₁)) w₁.2 rfl).2 w₂ hw₂
        exact ⟨hp.1, hp.2.1⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf x)
    have hl : (lazyW C).step (st, log) (.inr (.value x)) = Pure.pure (v, st, log) := by
      simp [TableWorld.step, lazyValue_run, hv]
      rfl
    have he : ∀ u, (eagerT C).step (eagerStep u (st, log)) (.inr (.value x)) = Pure.pure (v, eagerStep u (st, log)) :=
      fun u => by simp [TableWorld.step, eagerStep, eagerOf, hv]; rfl
    rw [hl, show (fun u => (eagerT C).step (eagerStep u (st, log)) (.inr (.value x))) =
      fun u => Pure.pure (v, eagerStep u (st, log)) from funext he]
    refine ⟨FillsAt.pure_map (ψ := eagerStep) v (st, log), fun z hz => ?_⟩
    simp only at hz
    subst hz
    exact ⟨hf, rfl⟩

/-! ## The stopped runs -/

/-- A stopped state, or a state at the boundary of a step. -/
def StopPre (p : (LazyState C × Log C) × Option (Stop C)) : Prop := p.2.isSome ∨ StepPre p.1

/-- The eager state of a stopped step. -/
def eagerStop (u : Slots C) (p : (LazyState C × Log C) × Option (Stop C)) : (EagerState C × Log C) × Option (Stop C) :=
  (eagerStep u p.1, p.2)

theorem fillsOn_stoppedStep (hread : SlotReadLaw C) (hcomplete : CompleteLaw C) (t : (DistinguisherSpec C).Domain) :
    FillsOn StopPre (fun _ => StopPre) eagerStop ((lazyWW C).stoppedOracle t) ((eagerTW C).stoppedOracle t) := by
  rintro ⟨⟨st, log⟩, stop⟩ hs
  simp only [World.stoppedOracle, StateT.run_mk, World.stoppedStep, eagerStop, eagerStep, eagerOf]
  by_cases h1 : stop.isSome
  · simp only [h1, ite_true, mem_support_pure_iff, forall_eq]
    exact ⟨FillsAt.pure_map (ψ := eagerStop) _ ((st, log), stop), Or.inl h1⟩
  · simp only [h1, Bool.false_eq_true, ite_false]
    obtain ⟨hinj, hhist, hf⟩ := hs.resolve_left h1
    refine ⟨FillsAt.dite _ (fun h2 => ?_) (fun h2 => ?_), fun z hz => ?_⟩
    · exact FillsAt.pure_map (ψ := eagerStop) _ ((st, log), some (.hit h2.choose))
    · exact ((completion_step hread hcomplete t st log hinj hhist hf h2).1).map _ _ fun _ _ => rfl
    · by_cases h2 : ∃ T, HitAt st.master.seeds log.corrupt T t
      · rw [dite_eq_left h2, mem_support_pure_iff] at hz
        subst hz
        exact Or.inl rfl
      · rw [dite_eq_right h2] at hz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨hwf, hwm⟩ := (completion_step hread hcomplete t st log hinj hhist hf h2).2 w hw
        refine Or.inr ⟨by rw [hwm]; exact hinj, historyStep layout (st, log) t hinj hhist h2 w hw, hwf⟩

/-- The start of the eager world is the fill of the start of the lazy world with `f` sampled. -/
theorem eagerState_eq (master : MasterKey C) (f : Point → BitVec 128) (u : Slots C) :
    eagerState true master f u =
      eagerOf u ⟨master, fun x => some (Tsig.lanes2 (f x)), fun _ => none, fun _ => none, [], []⟩ := by
  have hfind : ∀ l : List C.Term, l.find? (fun _ => true) = l.head? := fun l => by cases l <;> simp
  simp only [eagerState, eagerOf, ↓reduceIte, Option.getD_some, EagerState.mk.injEq, true_and, and_true]
  funext k
  simp [fiberSlots, slotTable, slackOf, hfind]

theorem romRun_eagerTW_init :
    (simulateQ HashSpec.romImpl (eagerTW C).init).run ∅ =
      (simulateQ HashSpec.romImpl (lazyWFW C).init).run ∅ >>= fun z =>
        (fun u => (eagerStep u z.1, z.2)) <$> ($ᵗ (Slots C)) := by
  simp [lazyW, romRun_liftM, eagerStep, map_bind, eagerState_eq]

/-- A stopped run of the eager world from the fill, with the output and the stop only, is the
stopped run of the lazy world. -/
theorem stoppedFrom_completion (hread : SlotReadLaw C) (hcomplete : CompleteLaw C) {α : Type}
    (distinguisher : OracleComp (DistinguisherSpec C) α) (s : LazyState C × Log C) (c : Cache)
    (hs : StopPre (s, if Function.Injective s.1.master.seeds then none else some .collision)) :
    ($ᵗ (Slots C) >>= fun u => romRun ((eagerTW C).stoppedFrom distinguisher (eagerStep u s)) c) =ᵈ
      romRun ((lazyWFW C).stoppedFrom distinguisher s) c := by
  have h := ((FillsOn.simulateQ (fillsOn_stoppedStep hread hcomplete) distinguisher) _ hs).1.map
    (fun r : α × ((LazyState C × Log C) × Option (Stop C)) => (r.1, r.2.2))
    (fun r : α × ((EagerState C × Log C) × Option (Stop C)) => (r.1, r.2.2)) (ψ' := fun _ b => b) fun _ _ => rfl
  refine (h c).trans ?_
  refine (EvalDistEq.bind_right _ fun z => EvalDistEq.map_const ($ᵗ (Slots C))
    ((z : (α × Option (Stop C)) × Cache).1, z.2)).trans ?_
  simp only [Prod.mk.eta, bind_pure]
  exact EvalDistEq.refl _

/-- The start of the lazy world with `f` sampled is a state at the boundary of a step, or it
stops. -/
theorem stopPre_init {z : (LazyState C × Log C) × Cache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl (lazyWFW C).init).run ∅)) :
    StopPre (z.1, if Function.Injective z.1.1.master.seeds then none else some .collision) := by
  have h := mem_support_romRun _ _ z hz
  simp only [lazyW, support_map, Set.mem_image, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨_, ⟨master, -, f, -, rfl⟩, hz1⟩ := h
  rw [← hz1]
  by_cases hinj : Function.Injective master.seeds
  · refine Or.inr ⟨hinj, ⟨fun _ _ _ _ _ => rfl, by simp only [Log.empty, Finset.card_empty]; exact C.one_le_t,
      fun _ _ h => by simp [Log.empty] at h, fun x => by simpa using not_exposed_empty x, fun _ h => by simp at h⟩,
      fun x => rfl⟩
  · exact Or.inl (by simp [hinj])

/-- Hop 4, the completion, follows from the laws of a read and of a completion. -/
theorem completionHop_of_laws (hread : SlotReadLaw C) (hcomplete : CompleteLaw C) : CompletionHop C :=
  fun distinguisher p => by
    rw [← eagerT_eq, ← lazyWF_eq, eagerTW_eq, lazyWFW_eq]
    refine EvalDistEq.prEvent_eq ?_ _
    simp only [World.run, EthLib.Cryptography.SufCma.runIn_randomOracleModel, StateT.run'_eq]
    refine EvalDistEq.map ?_ _
    simp only [simulateQ_bind, StateT.run_bind]
    rw [romRun_eagerTW_init]
    simp only [bind_assoc, bind_map_left]
    exact EvalDistEq.bind_congr_of_support _ fun z hz =>
      stoppedFrom_completion hread hcomplete distinguisher z.1 z.2 (stopPre_init hz)

/-- Hop 4 follows from the laws of a read and of a completion. -/
theorem lazyHop_of_laws (hread : SlotReadLaw C) (hcomplete : CompleteLaw C) : LazyHop C :=
  lazyHop_of_parts (completionHop_of_laws hread hcomplete) (lazyValueHop C)

end ThresholdLeanXmss.Tprf

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyValue

/-!
# Hop 4, the completion, from the laws of two primitives

`SlotReadLaw` and `CompleteLaw` are the laws of a read and of a completion, one primitive each.
`completionHop_of_laws` proves `CompletionHop C` from them.

`ReadOk` is the free-slot invariant of the reads. Each read of a step with no hit from a reachable
state leaves a free slot at an open point. The reads of `lazyComplete` are inside `CompleteLaw`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Base (listEquivByteArray)
open Tsig (Point)

variable {C : Committee}

/-! ## The private eager table of a lazy state -/

/-- The uniform tables of the term slots. -/
abbrev Slots (C : Committee) := C.Term × Point → HashOutput

/-- The slack of `lazyComplete`, the first term of `x` with no value in the cache. -/
def slackOf (st : LazyState C) (x : Point) : Option C.Term := C.terms.find? fun T => (st.cache (T, x)).isNone

/-- The private eager table for a lazy state `st` and a uniform table `u`. A cached slot keeps its
value. At a point that is not completed, the slack of `lazyComplete` gets the low half that gives
`f x`, with the high half of `u`. Each other slot is `u`. -/
def slotTable (st : LazyState C) (u : Slots C) (k : C.Term × Point) : HashOutput :=
  match st.cache k with
  | some v => v
  | none =>
    if k.2 ∉ st.completed ∧ slackOf st k.2 = some k.1 then
      programmed (((C.terms.filter (· ≠ k.1)).map fun T => lowHalf ((st.cache (T, k.2)).getD (u (T, k.2)))).foldl
        Tsig.xor ((st.f k.2).getD ⟨0, 0⟩)) (u k)
    else u k

/-- The eager state for a lazy state and a uniform table `u`. -/
def eagerOf (u : Slots C) (st : LazyState C) : EagerState C :=
  ⟨st.master, fun x => (st.f x).getD ⟨0, 0⟩, slotTable st u, st.table⟩

/-- A read of the slot `k` does not consume the last free slot of an unfinished row. -/
def ReadOk (st : LazyState C) (k : C.Term × Point) : Prop :=
  st.cache k ≠ none ∨ k.2 ∈ st.completed ∨ ∃ T, T ≠ k.1 ∧ st.cache (T, k.2) = none

/-- The table of `f` holds each point. -/
def FFull (st : LazyState C) : Prop := ∀ x, (st.f x).isSome

/-- The law of a read. A read that does not consume the last free slot of an unfinished row is a
fill. -/
def SlotReadLaw (C : Committee) : Prop :=
  ∀ (st : LazyState C) (k : C.Term × Point), ReadOk st k →
    FillsAt (fun u (z : HashOutput × LazyState C) => (z.1, eagerOf u z.2)) ((lazySlot k).run st)
      (fun u => Pure.pure (slotTable st u k, eagerOf u st))

/-- The law of a completion. With `f` sampled, `lazyComplete` is a fill. -/
def CompleteLaw (C : Committee) : Prop :=
  ∀ (st : LazyState C) (x : Point), FFull st →
    FillsAt (fun u (z : Unit × LazyState C) => (z.1, eagerOf u z.2)) ((lazyComplete x).run st)
      (fun u => Pure.pure ((), eagerOf u st))

/-! ## Fills with a precondition -/

/-- A program from a state with `P` fills, and ends in `Q`. -/
def FillsOn {σ σ' α : Type} (P : σ → Prop) (Q : α → σ → Prop) (ψ : Slots C → σ → σ')
    (m₁ : StateT σ RomComp α) (m₂ : StateT σ' RomComp α) : Prop :=
  ∀ s, P s → FillsAt (fun u z => (z.1, ψ u z.2)) (m₁.run s) (fun u => m₂.run (ψ u s)) ∧
    ∀ z ∈ support (m₁.run s), Q z.1 z.2

section FillsOn

variable {σ σ' α β : Type} {P : σ → Prop} {ψ : Slots C → σ → σ'}

theorem FillsOn.pure {Q : α → σ → Prop} (a : α) (h : ∀ s, P s → Q a s) :
    FillsOn P Q ψ (Pure.pure a) (Pure.pure a) := fun s hs => by
  simp only [StateT.run_pure, mem_support_pure_iff, forall_eq]
  exact ⟨FillsAt.pure _ (a, s), h s hs⟩

theorem FillsOn.bind {Q : α → σ → Prop} {R : β → σ → Prop} {m₁ : StateT σ RomComp α} {m₂ : StateT σ' RomComp α}
    {f₁ : α → StateT σ RomComp β} {f₂ : α → StateT σ' RomComp β} (h : FillsOn P Q ψ m₁ m₂)
    (hf : ∀ a, FillsOn (Q a) R ψ (f₁ a) (f₂ a)) : FillsOn P R ψ (m₁ >>= f₁) (m₂ >>= f₂) := fun s hs => by
  obtain ⟨h₁, h₂⟩ := h s hs
  simp only [StateT.run_bind, mem_support_bind_iff]
  refine ⟨h₁.bind_of_support fun z hz => (hf z.1 z.2 (h₂ z hz)).1, ?_⟩
  rintro w ⟨z, hz, hw⟩
  exact (hf z.1 z.2 (h₂ z hz)).2 w hw

theorem FillsOn.of_stateMap {Q : α → σ → Prop} {m₁ : StateT σ RomComp α} {m₂ : StateT σ' RomComp α}
    (h : ∀ u, StateMap (ψ u) m₁ m₂) (hq : ∀ s, P s → ∀ z ∈ support (m₁.run s), Q z.1 z.2) :
    FillsOn P Q ψ m₁ m₂ := fun s hs => ⟨FillsAt.of_map fun u => h u s, hq s hs⟩

theorem FillsOn.map {R : σ → Prop} {m₁ : StateT σ RomComp α} {m₂ : StateT σ' RomComp α}
    (h : FillsOn P (fun _ => R) ψ m₁ m₂) (f : α → β) : FillsOn P (fun _ => R) ψ (f <$> m₁) (f <$> m₂) := by
  simp only [map_eq_bind_pure_comp]
  exact h.bind fun _ => FillsOn.pure _ fun _ hs => hs

theorem FillsOn.mapM {γ : Type} {f₁ : γ → StateT σ RomComp β} {f₂ : γ → StateT σ' RomComp β} :
    ∀ l : List γ, (∀ c ∈ l, FillsOn P (fun _ => P) ψ (f₁ c) (f₂ c)) →
      FillsOn P (fun _ => P) ψ (l.mapM f₁) (l.mapM f₂)
  | [], _ => FillsOn.pure _ fun _ hs => hs
  | c :: l, h => by
    simp only [List.mapM_cons]
    exact (h c List.mem_cons_self).bind fun _ =>
      (FillsOn.mapM l fun c hc => h c (List.mem_cons_of_mem _ hc)).bind fun _ => FillsOn.pure _ fun _ hs => hs

/-- A loop on one side with no step on the other side. -/
theorem FillsOn.forM_pure {γ : Type} {f : γ → StateT σ RomComp PUnit}
    (h : ∀ c, FillsOn P (fun _ => P) ψ (f c) (Pure.pure ())) :
    ∀ l : List γ, FillsOn P (fun _ => P) ψ (l.forM f) (Pure.pure ())
  | [] => FillsOn.pure _ fun _ hs => hs
  | c :: l => by
    rw [show (Pure.pure () : StateT σ' RomComp PUnit) = Pure.pure () >>= fun _ => Pure.pure () by simp]
    exact (h c).bind fun _ => FillsOn.forM_pure h l

theorem FillsOn.get_bind {Q : α → σ → Prop} {k : σ → StateT σ RomComp α} {m₂ : StateT σ' RomComp α}
    (h : ∀ s₀, FillsOn P Q ψ (k s₀) m₂) : FillsOn P Q ψ (get >>= k) m₂ := fun s hs => by
  simpa only [StateT.run_bind, StateT.run_get, pure_bind] using h s s hs

theorem FillsOn.simulateQ {ι : Type} {spec : OracleSpec ι} {impl₁ : QueryImpl spec (StateT σ RomComp)}
    {impl₂ : QueryImpl spec (StateT σ' RomComp)} (h : ∀ t, FillsOn P (fun _ => P) ψ (impl₁ t) (impl₂ t))
    (oa : OracleComp spec α) : FillsOn P (fun _ => P) ψ (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [simulateQ_pure] using FillsOn.pure (ψ := ψ) (Q := fun _ => P) a fun _ hs => hs
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact (h t).bind ih

end FillsOn

/-! ## The eager world with `f` first, as a reducible structure -/

/-- `eagerWorld C true` as a reducible structure. -/
abbrev eagerT (C : Committee) : TableWorld C where
  State := EagerState C
  init := do
    let master ← (liftM (sampleMasterKey (C := C)) : RomComp _)
    let f ← (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _)
    let u ← (liftM ($ᵗ (C.Term × Point → HashOutput) : ProbComp _) : RomComp _)
    pure (eagerState true master f u)
  master st := st.master
  read input := StateT.mk fun st =>
    match slotOf st.master.seeds input with
    | some slot => pure (st.slots slot, st)
    | none => (fun r => (r.1, { st with table := r.2 })) <$> sampleAt st.table input
  value _ x := do
    let st ← get
    pure (if true then st.f x else termSum fun T => lowHalf (st.slots (T, x)))
  expose _ _ := pure ()

theorem eagerT_eq (C : Committee) : eagerT C = eagerWorld C true := rfl

/-- The world of `eagerT C`, as a reducible structure. -/
abbrev eagerTW (C : Committee) : World C where
  State := EagerState C × Log C
  init := (fun state => (state, Log.empty)) <$> (eagerT C).init
  step := TableWorld.step (eagerT C)
  seeds st := st.1.master.seeds
  corrupt st := st.2.corrupt

theorem eagerTW_eq (C : Committee) : (eagerT C).world = eagerTW C := rfl

/-! ## The reads -/

theorem fillsOn_slot (hread : SlotReadLaw C) {P Q : LazyState C → Prop} {input : HashInput} {k : C.Term × Point}
    (hk : ∀ s, P s → slotOf s.master.seeds input = some k ∧ ReadOk s k)
    (hq : ∀ s, P s → ∀ v, Q { s with cache := Function.update s.cache k (some v) }) :
    FillsOn P (fun _ => Q) eagerOf ((lazyW C).read input) ((eagerT C).read input) := fun s hs => by
  obtain ⟨hslot, hok⟩ := hk s hs
  have hl : ((lazyW C).read input).run s = (lazySlot k).run s := by simp only [StateT.run_mk, hslot]
  have he : ∀ u, ((eagerT C).read input).run (eagerOf u s) = Pure.pure (slotTable s u k, eagerOf u s) := fun u => by
    simp only [StateT.run_mk, eagerOf, hslot]
  simp only [hl, he]
  refine ⟨hread s k hok, fun z hz => ?_⟩
  rw [(lazySlot_spec k s z hz).1]
  exact hq s hs z.1

theorem fillsOn_table {P Q : LazyState C → Prop} {input : HashInput}
    (hk : ∀ s, P s → slotOf s.master.seeds input = none) (hq : ∀ s, P s → ∀ t, Q { s with table := t }) :
    FillsOn P (fun _ => Q) eagerOf ((lazyW C).read input) ((eagerT C).read input) := fun s hs => by
  have hslot := hk s hs
  refine ⟨FillsAt.of_map fun u => ?_, fun z hz => ?_⟩
  · simp only [StateT.run_mk, eagerOf, hslot, Functor.map_map]
    rfl
  · simp only [StateT.run_mk, hslot, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact hq s hs r.2

/-! ## A share and a completion -/

/-- The precondition of a share of operator `i` at `x`. If `x` is open, a slot of a term with `i` is
free. -/
def SharePre (m : MasterKey C) (i : C.Party) (x : Point) (s : LazyState C) : Prop :=
  FFull s ∧ s.master = m ∧ (x ∈ s.completed ∨ ∃ T : C.Term, i ∈ T.1 ∧ s.cache (T, x) = none)

/-- In the share case of the free-slot invariant, each read of a share of `i` leaves the free slot
of a term with `i`. -/
theorem fillsOn_evalShare (hread : SlotReadLaw C) (layout : Layout) (m : MasterKey C)
    (hinj : Function.Injective m.seeds) (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    FillsOn (SharePre m i x) (fun _ => SharePre m i x) eagerOf
      (evalShare (lazyW C).hash (m.keys i) i J x ec) (evalShare (eagerT C).hash (m.keys i) i J x ec) := by
  unfold evalShare Tsig.eval
  refine (FillsOn.mapM _ fun T hT => ?_).bind fun _ =>
    (FillsOn.mapM _ fun j _ => ?_).bind fun _ => FillsOn.pure _ fun _ hs => hs
  · have hiT : i ∉ T.1 := not_mem_of_mem_L (of_decide_eq_true (List.mem_filter.mp hT).2)
    have hseed : ((m.keys i).withParam ⟨0, 0⟩).seed T = m.seeds T := by
      simp [OperatorKeys.withParam, MasterKey.keys, Committee.holders, hiT]
    rw [hseed]
    refine FillsOn.map (FillsOn.map (fillsOn_slot hread (k := (T, x)) (fun s hs => ⟨?_, ?_⟩) fun s hs v => ?_) _) _
    · rw [hs.2.1, Layout.slotOf_eq layout hinj]
    · rcases hs.2.2 with h | ⟨T', hiT', hT'⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨T', fun h => hiT (by have h' : T' = T := h; exact h' ▸ hiT'), hT'⟩)
    · refine ⟨hs.1, hs.2.1, ?_⟩
      rcases hs.2.2 with h | ⟨T', hiT', hT'⟩
      · exact Or.inl h
      · have hne : (T', x) ≠ (T, x) := fun h => hiT (by cases h; exact hiT')
        exact Or.inr ⟨T', hiT', by simp [Function.update_of_ne hne, hT']⟩
  · exact FillsOn.map (FillsOn.map (fillsOn_table (fun _ _ => slotOf_mask _ _ _ _ _) fun _ hs _ => hs) _) _

/-- `f` is sampled and the master key is `m`. -/
def FM (m : MasterKey C) (s : LazyState C) : Prop := FFull s ∧ s.master = m

theorem fillsOn_complete (hcomplete : CompleteLaw C) (m : MasterKey C) (x : Point) :
    FillsOn (FM m) (fun _ s => FM m s ∧ x ∈ s.completed) eagerOf (lazyComplete x) (Pure.pure ()) := fun s hs => by
  refine ⟨by simpa only [StateT.run_pure] using hcomplete s x hs.1, fun z hz => ?_⟩
  obtain ⟨hm, -, -, -, -, hf, hc, -⟩ := complete_spec x s z hz
  refine ⟨⟨fun y => ?_, hm.trans hs.2⟩, (hc x).mpr (Or.inl rfl)⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs.1 y)
  rw [hf y v hv]
  rfl

theorem fillsOn_sweep (hcomplete : CompleteLaw C) (m : MasterKey C) (log : Log C) :
    FillsOn (FM m) (fun _ => FM m) eagerOf (lazyExpose log none) (Pure.pure ()) := by
  refine FillsOn.get_bind fun s₀ => FillsOn.forM_pure (fun x => ?_) _
  split_ifs
  · exact fun s hs => ⟨((fillsOn_complete hcomplete m x) s hs).1, fun z hz => ((fillsOn_complete hcomplete m x) s hs).2 z hz |>.1⟩
  · exact FillsOn.pure _ fun _ hs => hs

/-! ## The free-slot invariant at the reads of the distinguisher and at a share -/

/-- A read of the distinguisher with no hit leaves a free slot at an open point. -/
theorem readOk_of_history {st : LazyState C} {log : Log C} (hhist : st.History log) {input : HashInput}
    (htag : Tagged input) {k : C.Term × Point} (hslot : slotOf st.master.seeds input = some k)
    (hhit : ¬∃ T, HitAt st.master.seeds log.corrupt T (.inl (.inr input))) : ReadOk st k := by
  obtain ⟨hslack, -, hctx, hexp, -⟩ := hhist
  by_cases hc : st.cache k ≠ none
  · exact Or.inl hc
  by_cases hx : k.2 ∈ st.completed
  · exact Or.inr (Or.inl hx)
  obtain ⟨T, hT, hq⟩ := exists_free_term log k.2 (fun h => hx ((hexp k.2).mpr h)) fun ec ec' h1 h2 =>
    Option.some.inj ((hctx k.2 ec h1).1.symm.trans (hctx k.2 ec' h2).1)
  refine Or.inr (Or.inr ⟨T, fun h => hhit ⟨k.1, htag, h ▸ hT, ?_⟩, hslack k.2 hx T hT hq⟩)
  rw [← slotOf_some hslot, Layout.prf_key]

/-- At a share that does not expose its point, a slot of a term with the operator is free. -/
theorem free_share {st : LazyState C} {log next : Log C} (hhist : st.History log) {i : C.Party} {J : C.Quorum}
    {x : Point} {ec : Message} (hlog : log.step true (.eval i J x ec) = some next) (hexp : ¬next.Exposed x) :
    ∃ T : C.Term, i ∈ T.1 ∧ st.cache (T, x) = none := by
  obtain ⟨hslack, -, hctx, hexpl, -⟩ := hhist
  obtain ⟨hold, hcor, hq, hcx, -⟩ := step_eval_some hlog
  have hsub : ∀ e, log.queried x e ⊆ next.queried x e := fun e => by
    rw [hq]
    split_ifs with h
    · obtain ⟨-, rfl⟩ := h
      exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  have hx : x ∉ st.completed := fun h =>
    hexp (exposed_mono (by rw [hcor]) (fun y e => by
      rw [hq]; split_ifs with h'
      · obtain ⟨rfl, rfl⟩ := h'; exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _) ((hexpl x).mp h))
  obtain ⟨T, hT, hTq⟩ := exists_free_term next x hexp fun e e' h1 h2 => by
    have key : ∀ e, (next.queried x e).Nonempty → e = ec := fun e he => by
      by_cases hee : e = ec
      · exact hee
      · rw [hq, ite_eq_right (fun h => hee h.2)] at he
        exact hold e (hctx x e he).1
    exact (key e h1).trans (key e' h2).symm
  refine ⟨T, hTq ec (by rw [hq, ite_eq_left ⟨rfl, rfl⟩]; exact Finset.mem_insert_self _ _), ?_⟩
  exact hslack x hx T (by rw [← hcor]; exact hT) fun e => (hsub e).trans (hTq e)

end ThresholdLeanXmss.Tprf

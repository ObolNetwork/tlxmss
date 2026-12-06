module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Mask

/-!
# Equal laws in each context of the ideal world on the matched cells

`TopParts.LawEq Dset enc p oa ob` says that `oa` and `ob` give one law of the result and of the log
before each continuation, from each state of the ideal world on the cells of `p`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopParts

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

variable {X : Type} [DecidableEq X] (Dset : Set HashInput) (enc : X → HashInput) (p : X → Prop)

/-- The ideal world on the cells of `p` of a computation of `DeriveOverSpec X`. -/
abbrev world {α : Type} (oa : OracleComp (DeriveOverSpec X) α) :
    StateT (DeriveState {x // p x}) ProbComp α :=
  simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa))

/-- **Equal laws in each context on the states `G`** give one law of the result and of the log of
each continuation, from each state with `G` of the ideal world on the cells of `p`. -/
def LawEqOn (G : DeriveState {x // p x} → Prop) {α : Type} (oa ob : OracleComp (DeriveOverSpec X) α) :
    Prop :=
  ∀ (β : Type) (k : α → OracleComp (DeriveOverSpec X) β) (s : DeriveState {x // p x}), G s →
    (fun w => (w.1, w.2.log)) <$> (world Dset enc p (oa >>= k)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (world Dset enc p (ob >>= k)).run s

/-- **Equal laws in each context** are `LawEqOn` on all states. -/
abbrev LawEq {α : Type} (oa ob : OracleComp (DeriveOverSpec X) α) : Prop :=
  LawEqOn Dset enc p (fun _ => True) oa ob

/-- A property of the states that each run keeps. -/
def RunConsistent (G : DeriveState {x // p x} → Prop) : Prop :=
  ∀ {γ : Type} (oa : OracleComp (DeriveOverSpec X) γ) (s : DeriveState {x // p x}), G s →
    ∀ z ∈ support ((world Dset enc p oa).run s), G z.2

variable {Dset enc p} {G : DeriveState {x // p x} → Prop}

/-- Every ideal run preserves the predicate that admits all states. -/
theorem runClosed_true : RunConsistent Dset enc p (fun _ => True) := fun _ _ _ _ _ => trivial

/-- Each computation has its own law in every admissible context. -/
theorem LawEqOn.refl {α : Type} (oa : OracleComp (DeriveOverSpec X) α) : LawEqOn Dset enc p G oa oa :=
  fun _ _ _ _ => EvalDistEq.rfl

/-- Equal computations have equal laws in each admissible context. -/
theorem LawEqOn.of_eq {α : Type} {oa ob : OracleComp (DeriveOverSpec X) α} (h : oa = ob) :
    LawEqOn Dset enc p G oa ob :=
  h ▸ LawEqOn.refl oa

/-- Equality of laws on the specified states is symmetric. -/
theorem LawEqOn.symm {α : Type} {oa ob : OracleComp (DeriveOverSpec X) α}
    (h : LawEqOn Dset enc p G oa ob) : LawEqOn Dset enc p G ob oa :=
  fun β k s hs => (h β k s hs).symm

/-- Equality of laws on the specified states is transitive. -/
theorem LawEqOn.trans {α : Type} {oa ob oc : OracleComp (DeriveOverSpec X) α}
    (h : LawEqOn Dset enc p G oa ob) (h' : LawEqOn Dset enc p G ob oc) : LawEqOn Dset enc p G oa oc :=
  fun β k s hs => (h β k s hs).trans (h' β k s hs)

/-- Appending the same continuation preserves equality of laws on the specified states. -/
theorem LawEqOn.bind_left {α β : Type} {oa ob : OracleComp (DeriveOverSpec X) α}
    (h : LawEqOn Dset enc p G oa ob) (f : α → OracleComp (DeriveOverSpec X) β) :
    LawEqOn Dset enc p G (oa >>= f) (ob >>= f) := by
  intro γ k s hs
  rw [bind_assoc, bind_assoc]
  exact h γ _ s hs

/-- Applying the same function to both outputs preserves equality of laws. -/
theorem LawEqOn.map {α β : Type} {oa ob : OracleComp (DeriveOverSpec X) α}
    (h : LawEqOn Dset enc p G oa ob) (f : α → β) : LawEqOn Dset enc p G (f <$> oa) (f <$> ob) := by
  simp only [map_eq_bind_pure_comp]
  exact h.bind_left _

/-- Two continuations with equal laws in each context after each possible result of one first
step give equal laws in each context, on states that each run keeps. -/
theorem LawEqOn.bind_right (hG : RunConsistent Dset enc p G) {α β : Type} (oa : OracleComp (DeriveOverSpec X) α)
    {f g : α → OracleComp (DeriveOverSpec X) β} (h : ∀ a ∈ support oa, LawEqOn Dset enc p G (f a) (g a)) :
    LawEqOn Dset enc p G (oa >>= f) (oa >>= g) := by
  intro γ k s hs
  have split : ∀ (f : α → OracleComp (DeriveOverSpec X) β),
      (world Dset enc p (oa >>= f >>= k)).run s =
        (world Dset enc p oa).run s >>= fun z => (world Dset enc p (f z.1 >>= k)).run z.2 := by
    intro f
    simp only [world, bind_assoc, simulateQ_bind, StateT.run_bind]
  rw [split f, split g, map_bind, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => h z.1 ?_ γ k z.2 (hG oa s hs z hz)
  have hsub := support_simulateQ_run'_subset (deriveIdealImpl Dset)
    (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa)) s
  have hsub' := support_simulateQ_subset (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa)
  have hsub'' := support_simulateQ_subset deriveOverImpl oa
  refine hsub'' (hsub' (hsub ?_))
  rw [StateT.run'_eq, support_map]
  exact ⟨z, hz, rfl⟩

/-- Continuations with equal laws on every reachable output give equal laws after a common
prefix. -/
theorem LawEq.bind_right {α β : Type} (oa : OracleComp (DeriveOverSpec X) α)
    {f g : α → OracleComp (DeriveOverSpec X) β} (h : ∀ a ∈ support oa, LawEq Dset enc p (f a) (g a)) :
    LawEq Dset enc p (oa >>= f) (oa >>= g) :=
  LawEqOn.bind_right runClosed_true oa h

/-- A first step whose result is not used and that leaves each state of the world unchanged is no
step. -/
theorem LawEqOn.drop_keep {α β : Type} (oa : OracleComp (DeriveOverSpec X) α)
    (ob : OracleComp (DeriveOverSpec X) β)
    (hkeep : ∀ s, ∀ z ∈ support ((world Dset enc p oa).run s), z.2 = s) :
    LawEqOn Dset enc p G (oa >>= fun _ => ob) ob := by
  intro γ k s _
  have e : (world Dset enc p (oa >>= (fun _ => ob) >>= k)).run s =
      (world Dset enc p oa).run s >>= fun z => (world Dset enc p (ob >>= k)).run z.2 := by
    simp only [world, bind_assoc, simulateQ_bind, StateT.run_bind]
  rw [e, map_bind]
  refine (EvalDistEq.bind_congr_of_support _ (g := fun _ => (fun w => (w.1, w.2.log)) <$>
    (world Dset enc p (ob >>= k)).run s) fun z hz => by rw [hkeep s z hz]).trans ?_
  exact EvalDistEq.bind_const _ _

/-- **The lift of equal laws through the run of a forger.** Two handlers of one computation, the
second one with one more state `F` over the first one, give the run of the first one after the
second state is forgotten, with equal laws in each context, when each step does so from each
inner state with the invariant `Inv` and the second handler keeps `Inv`. -/
theorem lawEq_simulateQ_layers {κ : Type} {spec : OracleSpec.{0, 0} κ} {F S W : Type}
    [EmptyCollection W] [Append W] [LawfulAppend W]
    (inner₁ : QueryImpl spec (StateT S (WriterT W (OracleComp (DeriveOverSpec X)))))
    (inner₂ : QueryImpl spec (StateT F (StateT S (WriterT W (OracleComp (DeriveOverSpec X))))))
    (hG : RunConsistent Dset enc p G) (Inv : S → Prop)
    (step : ∀ t f s, Inv s → LawEqOn Dset enc p G
      ((fun z => ((z.1.1.1, z.1.2), z.2)) <$> (((inner₂ t).run f).run s).run)
      ((inner₁ t).run s).run)
    (keep : ∀ t f s, Inv s → ∀ z ∈ support (((inner₂ t).run f).run s).run, Inv z.1.2)
    {α : Type} (oa : OracleComp spec α) :
    ∀ (f : F) (s : S), Inv s → LawEqOn Dset enc p G
      ((fun z => ((z.1.1.1, z.1.2), z.2)) <$> (((simulateQ inner₂ oa).run f).run s).run)
      ((simulateQ inner₁ oa).run s).run := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro f s _
    simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', map_pure]
    exact LawEqOn.refl _
  | query_bind t k ih =>
    intro f s hs
    rw [simulateQ_query_bind, simulateQ_query_bind]
    simp only [StateT.run_bind, WriterT.run_bind', map_bind]
    -- the rest of the run after each step of the second handler
    have hrest : ∀ z ∈ support (((inner₂ t).run f).run s).run, LawEqOn Dset enc p G
        ((fun z => ((z.1.1.1, z.1.2), z.2)) <$> (Prod.map id (z.2 ++ ·) <$>
          (((simulateQ inner₂ (k z.1.1.1)).run z.1.1.2).run z.1.2).run))
        (Prod.map id (z.2 ++ ·) <$> ((simulateQ inner₁ (k z.1.1.1)).run z.1.2).run) := by
      intro z hz
      have h := (ih z.1.1.1 z.1.1.2 z.1.2 (keep t f s hs z hz)).map (Prod.map id (z.2 ++ ·))
      simp only [Functor.map_map] at h ⊢
      exact h
    refine (LawEqOn.bind_right hG _ hrest).trans ?_
    have h := (step t f s hs).bind_left fun y =>
      Prod.map id (y.2 ++ ·) <$> ((simulateQ inner₁ (k y.1.1)).run y.1.2).run
    simp only [bind_map_left] at h
    exact h

end ThresholdLeanXmss.Dkg.TreeGeneration.TopParts

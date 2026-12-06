module

public import ThresholdLeanXmssDkg.Proofs.IdealProcess.Agree

/-!
# Lifting agreement on one query to the forger's run

Handlers that agree in law under a state map give the same law to a program when the first
handler preserves their invariant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section General

variable {C : Committee} {ι : Type} [DecidableEq ι] {hs : OracleSpec ι}
  [∀ t, SampleableType (hs.Range t)]

/-- Equal laws in each context are closed under a bind with an invariant of the first
computation. -/
theorem LawEq.bind_inv_left {good : World hs C → Prop} {α β : Type}
    {good' : α → World hs C → Prop} {oa ob : OracleComp (unifSpec + StreamWorld hs C) α}
    {f g : α → OracleComp (unifSpec + StreamWorld hs C) β} (h : LawEq good oa ob)
    (inv : ∀ w, good w → ∀ p ∈ support ((simulateQ worldImpl oa).run w), good' p.1 p.2)
    (hfg : ∀ a, LawEq (good' a) (f a) (g a)) : LawEq good (oa >>= f) (ob >>= g) := by
  intro γ k w q hw
  rw [bind_assoc, bind_assoc]
  refine (prEvent_law_bind_congr_support oa (fun a => f a >>= k) (fun a => g a >>= k) w q
    fun p hp => hfg p.1 _ k p.2 q (inv w hw p hp)).trans ?_
  exact h _ (fun a => g a >>= k) w q hw

/-- Two oracles that answer each query with one law in each context, the first one on its state
and the second one on the map of that state, from each state and world with the invariant
`good`, which the first oracle keeps, give one law to each program. -/
theorem simulateQ_lawEq_map {σ₁ σ₂ κ : Type} {spec : OracleSpec κ} (good : σ₁ → World hs C → Prop)
    (f : σ₁ → σ₂) (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp (unifSpec + StreamWorld hs C))))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp (unifSpec + StreamWorld hs C))))
    (step : ∀ t s, LawEq (good s) ((fun p => (p.1, f p.2)) <$> (impl₁ t).run s)
      ((impl₂ t).run (f s)))
    (keep : ∀ t s w, good s w → ∀ p ∈ support ((simulateQ worldImpl ((impl₁ t).run s)).run w),
      good p.1.2 p.2) {α : Type} :
    ∀ (oa : OracleComp spec α) (s : σ₁),
      LawEq (good s) ((fun p => (p.1, f p.2)) <$> (simulateQ impl₁ oa).run s)
        ((simulateQ impl₂ oa).run (f s)) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact LawEq.refl _ _
  | query_bind t k ih =>
    intro s
    have split : ∀ {σ : Type} (impl : QueryImpl spec (StateT σ (OracleComp (unifSpec + StreamWorld hs C))))
        (s : σ), (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
          (impl t).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 :=
      fun _ _ => by simp
    rw [split, split, map_bind]
    have h₁ := LawEq.bind_inv_left (LawEq.refl (good s) ((impl₁ t).run s)) (keep t s)
      (g := fun p => (simulateQ impl₂ (k p.1)).run (f p.2)) fun p => ih p.1 p.2
    refine h₁.trans ?_
    have h₂ := LawEq.bind_left (step t s) fun p => (simulateQ impl₂ (k p.1)).run p.2
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind] at h₂
    exact h₂

/-- A run of a program on an oracle that keeps an invariant keeps it. -/
theorem simulateQ_keep {σ κ : Type} {spec : OracleSpec κ} (good : σ → World hs C → Prop)
    (impl : QueryImpl spec (StateT σ (OracleComp (unifSpec + StreamWorld hs C))))
    (keep : ∀ t s w, good s w → ∀ p ∈ support ((simulateQ worldImpl ((impl t).run s)).run w),
      good p.1.2 p.2) {α : Type} :
    ∀ (oa : OracleComp spec α) (s : σ) (w : World hs C), good s w →
      ∀ p ∈ support ((simulateQ worldImpl ((simulateQ impl oa).run s)).run w), good p.1.2 p.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s w hw p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hw
  | query_bind t k ih =>
    intro s w hw p hp
    have split : (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
        (impl t).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 := by simp
    rw [split, simulateQ_bind, StateT.run_bind] at hp
    obtain ⟨p₁, hp₁, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
    exact ih p₁.1.1 p₁.1.2 p₁.2 (keep t s w hw p₁ hp₁) p hp

/-- A fact that each good world gives can be used in a proof of equal laws. -/
theorem LawEq.of_fact {good : World hs C → Prop} {P : Prop} {α : Type}
    {oa ob : OracleComp (unifSpec + StreamWorld hs C) α} (fact : ∀ w, good w → P)
    (h : P → LawEq good oa ob) : LawEq good oa ob :=
  fun β k w q hw => h (fact w hw) β k w q hw

end General

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

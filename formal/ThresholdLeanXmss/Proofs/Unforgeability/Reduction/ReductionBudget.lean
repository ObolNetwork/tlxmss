module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReductionBudgetCore
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Statements

/-!
# The steps of the reduction under a potential

The two budgets of `R A` use one argument. A potential on the four caches of `RState` pays for the
marked queries of each step. For the requests it is the count of the empty cache slots, and for the
own hash calls it is a constant. `Accounting p F` holds the facts for the four cached requests, and
the other steps follow from them.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReductionBudget

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (RequestA AnswerA PublicKeyA maxRequestsA)
open ThresholdLeanXmss.Tprf
open Tsig (Point)

variable {C : Committee}

/-- The four caches of the reduction. -/
abbrev Caches :=
  (Fin (2 ^ LAYER_HEIGHT) → Option (Option (Tsig.BottomTree × Digest))) × (LeafIndex → Option (Option Digest)) ×
    (LeafIndex → Option (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V))) × (LeafIndex → Option (Option Signature))

/-- The four caches of a state. -/
def cachesOf (s : RState C) : Caches := (s.trees, s.openings, s.finds, s.signs)

/-- A potential on the caches, as a potential on the states. -/
abbrev potential (F : Caches → ℕ) (s : RState C) : ℕ := F (cachesOf s)

/-- Coins lifted to the oracles of the reduction make no query that `p` marks, if `p` marks no
coin. -/
theorem isQueryBoundP_liftM_probComp (p : StagedSpec.Domain → Prop) [DecidablePred p]
    (hp : ∀ n, ¬p (Sum.inl (Sum.inl n))) {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp StagedSpec α) p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind n k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := StagedSpec) p (Sum.inl (Sum.inl n)) 0).2 fun h => absurd h (hp n)) ih

/-- The facts of the four cached requests under the potential `F`. -/
structure Accounting (C : Committee) (p : StagedSpec.Domain → Prop) [DecidablePred p] (F : Caches → ℕ) :
    Prop where
  coin : ∀ n, ¬p (Sum.inl (Sum.inl n))
  askOpening : ∀ e, Spends p (potential F) (askOpening (C := C) e)
  askFind : ∀ e, Spends p (potential F) (askFind (C := C) e)
  askSign : ∀ e, Spends p (potential F) (askSign (C := C) e)
  treeR : ∀ pk b, Spends p (potential F) (treeR (C := C) pk b)

section Steps

variable {p : StagedSpec.Domain → Prop} [DecidablePred p] {F : Caches → ℕ} (hA : Accounting C p F)
include hA

theorem spends_readF (x : Point) : Spends p (potential F) (readF (C := C) x) := by
  intro s
  unfold readF
  split
  · exact within_bind_spends (hA.askOpening _) fun _ _ => within_pure _ le_rfl
  · refine within_get ?_
    split
    · split
      · exact within_bind_spends (hA.askSign _) fun a _ => by split <;> exact within_pure _ le_rfl
      · exact within_pure _ le_rfl
    · exact within_pure _ le_rfl
  · exact within_pure _ le_rfl

theorem spends_simulatorOracle (log : Log C) (t : SimulatorSpec.Domain) :
    Spends p (potential F) (simulatorOracle log t) := by
  intro s
  rcases t with n | x
  · rw [← Nat.zero_add (potential F s)]
    exact within_liftM _ ((isQueryBoundP_query_iff (spec := StagedSpec) p _ 0).2 fun h => absurd h (hA.coin n))
      le_rfl
  · dsimp only [simulatorOracle]
    split
    · exact within_map _ (spends_readF hA x s)
    · exact within_pure _ le_rfl

theorem spends_runSim {α : Type} (log : Log C) (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) :
    Spends p (potential F) (runSim log step) := by
  intro s
  unfold runSim
  refine within_get ?_
  refine within_bind_spends (spends_simulateQ (spends_simulatorOracle hA log) _) fun r _ => ?_
  exact within_modify _ (within_pure _ le_rfl)

theorem spends_evalR (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    Spends p (potential F) (evalR i J x ec) := by
  intro s
  unfold evalR
  refine within_get ?_
  split
  · exact within_pure _ le_rfl
  · exact within_map _ (spends_runSim hA _ _ s)

end Steps

theorem within_ite {p : StagedSpec.Domain → Prop} [DecidablePred p] {n : ℕ} {f : RState C → ℕ}
    {s : RState C} {α : Type} {P : Prop} [Decidable P] {m₁ m₂ : RM C α} (h₁ : P → Within p n f s m₁)
    (h₂ : ¬P → Within p n f s m₂) : Within p n f s (if P then m₁ else m₂) := by
  by_cases hP : P
  · simpa only [hP, ↓reduceIte] using h₁ hP
  · simpa only [hP, ↓reduceIte] using h₂ hP

/-- The commitment of a round 2 is one hash call. It costs `c` if `p` marks it. -/
theorem within_commitmentR {p : StagedSpec.Domain → Prop} [DecidablePred p] {c : ℕ} {f : RState C → ℕ}
    {s : RState C} (hc : ∀ x, p (Sum.inl (Sum.inr x)) → 0 < c) (publicParam : PublicParam) (e : LeafIndex)
    (seed : Digest) : Within p (f s + c) f s (commitmentR publicParam e seed) := by
  unfold commitmentR LeanXmssStaged.commitment
  simp only [bind_assoc, pure_bind]
  rw [Nat.add_comm]
  exact within_query _ (hc _) fun _ => within_pure _ le_rfl

/-- One answer of the operators. The commitment of a round 2 costs `c`. Before the commitment,
the steps spend from a potential `G` with `F + c ≤ G`, and after it from `F`. -/
theorem within_answerR {p : StagedSpec.Domain → Prop} [DecidablePred p] {F G : Caches → ℕ} {c : ℕ}
    (hA : Accounting C p F) (hA' : Accounting C p G) (hG : ∀ x, F x + c ≤ G x)
    (hc : ∀ x, p (Sum.inl (Sum.inr x)) → 0 < c) (pk : PublicKeyA) (request : Tsig.Request C) (s : RState C) :
    Within p (potential G s) (potential F) s (answerR pk request) := by
  have hFG : ∀ s : RState C, potential F s ≤ potential G s := fun s => (Nat.le_add_right _ c).trans (hG _)
  cases request with
  | corrupt i =>
    refine Within.mono ?_ (hFG _)
    refine within_get ?_
    split
    · exact within_pure _ le_rfl
    · exact within_bind_spends (spends_runSim hA _ _) fun _ _ => within_pure _ le_rfl
  | tree b => exact (hA.treeR pk b s).mono (hFG _)
  | round1 i J e m =>
    refine Within.mono ?_ (hFG _)
    refine within_get (within_ite (fun _ => within_pure _ le_rfl) fun _ => ?_)
    exact within_modify _ (within_bind_spends (hA.askOpening _) fun _ s' => spends_evalR hA _ _ _ _ s')
  | round2 i J e m parts =>
    refine within_get (within_ite (fun _ => within_pure _ (hFG _)) fun _ => ?_)
    refine within_bind (g := potential G) (hA'.treeR _ _ _) fun r _ => ?_
    split
    · refine within_bind (g := potential G) (spends_evalR hA' _ _ _ _ _) fun r _ => ?_
      split
      · refine within_bind (g := potential F) ((within_commitmentR hc _ _ _).mono (hG _)) fun _ _ => ?_
        split
        · exact within_pure _ le_rfl
        refine within_bind_spends (hA.askOpening _) fun r _ => ?_
        split
        · split
          · exact within_modify _ (within_pure _ le_rfl)
          refine within_bind_spends (hA.askFind _) fun r _ => ?_
          split
          · refine within_modify _ (within_bind_spends (spends_ofFnInOrder _ fun l s => ?_) fun _ _ =>
              within_pure _ le_rfl)
            split
            · exact spends_evalR hA _ _ _ _ s
            · exact within_pure _ le_rfl
          · exact within_pure _ le_rfl
        · exact within_pure _ le_rfl
      · exact within_pure _ (hFG _)
    · exact within_pure _ (hFG _)

end ThresholdLeanXmss.Reduction.ReductionBudget

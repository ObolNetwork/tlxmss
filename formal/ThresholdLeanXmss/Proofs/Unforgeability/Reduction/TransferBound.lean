module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.TransferSimulate
public import EthLib.Cryptography.Proofs.SufCma.Simulate

/-!
# The calls of a routed threshold adversary and the charge of the threshold game

This file adapts the parts "The calls of a routed adversary" and "The charge of the game" of EthLib
`Cryptography/Proofs/SufCma/Simulate.lean` at `48a333a41` to `Tsig.game`.
The check of the threshold game is charged as a whole, because it also builds the honest signature.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.Transfer

open OracleComp OracleSpec PFunctor.FreeM
open EthLib.Cryptography
open EthLib.Cryptography.SufCma (IsHashCall hashCost)
open Tsig (OperatorSpec)

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {SecretKey σ : Type}

/-! ## The calls of a routed adversary -/

/-- A query of an adversary that is a coin or hash query marked by `p`, not a query to the
operators. -/
def IsMarkedQuery (p : (unifSpec + hs').Domain → Prop) : ((unifSpec + hs') + OperatorSpec C).Domain → Prop
  | .inl t => p t
  | .inr _ => False

instance (p : (unifSpec + hs').Domain → Prop) [DecidablePred p] : DecidablePred (IsMarkedQuery (C := C) p)
  | .inl t => inferInstanceAs (Decidable (p t))
  | .inr _ => inferInstanceAs (Decidable False)

/-- Coins and hash queries lifted to the adversary's oracles keep a bound on marked queries. -/
theorem isQueryBoundP_liftComp {p : (unifSpec + hs).Domain → Prop} [DecidablePred p]
    {q : ((unifSpec + hs) + OperatorSpec C).Domain → Prop} [DecidablePred q]
    (hpq : ∀ t, p t ↔ q (.inl t)) {α : Type} {oa : OracleComp (unifSpec + hs) α} {n : ℕ}
    (h : IsQueryBoundP oa p n) : IsQueryBoundP (oa.liftComp ((unifSpec + hs) + OperatorSpec C)) q n := by
  have := IsQueryBoundP.liftComp_subSpec (superSpec := (unifSpec + hs) + OperatorSpec C) (q := q) hpq h
  convert this using 1
  exact liftComp_inst_irrel (fun t => by rcases t with i | i <;> rfl) oa

/-- Let each answer of `ψ` to a query that `p` marks ask at most one hash query, and the others
none. Then an adversary with at most `q` marked queries is routed into one with at most `q` hash
calls. -/
theorem isQueryBoundP_route (ψ : QueryImpl (unifSpec + hs') (StateT σ (OracleComp (unifSpec + hs))))
    (s₀ : σ) (p : (unifSpec + hs').Domain → Prop) [DecidablePred p]
    (hψ : ∀ t s, IsQueryBoundP ((ψ t).run s) (IsHashCall hs) (if p t then 1 else 0))
    (adversary : Tsig.Adversary hs' C) {q : ℕ}
    (hq : ∀ out, IsQueryBoundP (adversary.main out) (IsMarkedQuery (C := C) p) q) (out : Tsig.PublicOutput) :
    IsQueryBoundP ((Adversary.route ψ s₀ adversary).main out) (Tsig.IsAdversaryHash hs C) q := by
  refine (isQueryBoundP_map_iff _ _ _).2 ((hq out).simulateQ_run_StateT_of_step ?_ s₀)
  rintro (t | request) s
  · exact isQueryBoundP_liftComp (fun t => by
      rcases t with n | x <;> simp [IsHashCall, Tsig.IsAdversaryHash]) (hψ t s)
  · exact (isQueryBoundP_query_bind_iff (spec := (unifSpec + hs) + OperatorSpec C)
      (p := Tsig.IsAdversaryHash hs C) (Sum.inr request) _ _).2 ⟨Or.inl id, fun _ => trivial⟩

/-- A routed adversary makes at most as many queries to the operators as the adversary. -/
theorem isQueryBoundP_route_request
    (ψ : QueryImpl (unifSpec + hs') (StateT σ (OracleComp (unifSpec + hs)))) (s₀ : σ)
    (adversary : Tsig.Adversary hs' C) {n : ℕ}
    (hn : ∀ out, IsQueryBoundP (adversary.main out) (Tsig.IsAdversaryRequest hs' C) n) (out : Tsig.PublicOutput) :
    IsQueryBoundP ((Adversary.route ψ s₀ adversary).main out) (Tsig.IsAdversaryRequest hs C) n := by
  refine (isQueryBoundP_map_iff _ _ _).2 ((hn out).simulateQ_run_StateT_of_step ?_ s₀)
  rintro (t | request) s
  · exact isQueryBoundP_liftComp (p := fun _ => False) (fun t => by
      rcases t with n | x <;> simp [Tsig.IsAdversaryRequest]) (isQueryBoundP_false _ _)
  · exact (isQueryBoundP_query_bind_iff (spec := (unifSpec + hs) + OperatorSpec C)
      (p := Tsig.IsAdversaryRequest hs C) (Sum.inr request) _ _).2 ⟨Or.inr Nat.one_pos, fun _ => trivial⟩

/-! ## The charge of the game -/

/-- An adversary's coin or hash query costs what the scheme pays for it, and a query to the
operators nothing. -/
def adversaryCharge (c : (unifSpec + hs).Domain → ℕ) : ((unifSpec + hs) + OperatorSpec C).Domain → ℕ
  | .inl t => c t
  | .inr _ => 0

/-- The adversary's phase is charged its own queries, and the bound `S` of the operators per
query. -/
theorem isChargeBound_adversaryPhase (c : (unifSpec + hs).Domain → ℕ) {S q n : ℕ}
    (scheme : Tsig.Scheme hs C SecretKey) (hS : ∀ sk request, IsChargeBound (scheme.answer sk request) c S)
    {α : Type} (oa : OracleComp ((unifSpec + hs) + OperatorSpec C) α)
    (hq : IsChargeBound oa (adversaryCharge (C := C) c) q)
    (hn : IsQueryBoundP oa (Tsig.IsAdversaryRequest hs C) n) (sk : SecretKey) :
    IsChargeBound ((simulateQ (QueryImpl.ofLift (unifSpec + hs)
      (StateT SecretKey (WriterT (QueryLog (OperatorSpec C)) (OracleComp (unifSpec + hs)))) +
        Tsig.operatorOracle scheme) oa).run sk).run c (q + n * S) := by
  have h := hq.add_mul ((isQueryBoundP_iff_isChargeBound _ _ _).1 hn) S
  rw [zero_mul, add_zero] at h
  refine isChargeBound_run_simulateQ _ (fun t sk => ?_) h sk
  rcases t with t | request
  · simp only [QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, StateT.run_monadLift,
      adversaryCharge, Tsig.IsAdversaryRequest, ↓reduceIte, zero_mul, add_zero]
    exact (isChargeBound_lift_iff (P := (unifSpec + hs).toPFunctor) t).2 (by rw [zero_add])
  · simp only [QueryImpl.add_apply_inr, Tsig.operatorOracle, StateT.run_mk, WriterT.run_mk,
      isChargeBound_map_iff', adversaryCharge, Tsig.IsAdversaryRequest, ↓reduceIte, one_mul, zero_add]
    exact hS sk request

/-- The charge of the threshold game is at most `K + (q + n * S) + V` on every run. `KeyGen`
costs `K`, the adversary's own queries `q`, each of the at most `n` queries to the operators `S`,
and the whole check `V`. -/
theorem isChargeBound_game (c : (unifSpec + hs).Domain → ℕ) {K S V q n : ℕ}
    (scheme : Tsig.Scheme hs C SecretKey) (adversary : Tsig.Adversary hs C)
    (hK : IsChargeBound scheme.keyGen c K)
    (hS : ∀ sk request, IsChargeBound (scheme.answer sk request) c S)
    (hV : ∀ out sk y, IsChargeBound (Tsig.checkForgery scheme out sk y) c V)
    (hq : ∀ out, IsChargeBound (adversary.main out) (adversaryCharge (C := C) c) q)
    (hn : ∀ out, IsQueryBoundP (adversary.main out) (Tsig.IsAdversaryRequest hs C) n) :
    IsChargeBound (Tsig.game scheme adversary) c (K + (q + n * S) + V) := by
  rw [add_assoc]
  refine hK.bind fun keys => ?_
  exact (isChargeBound_adversaryPhase c scheme hS _ (hq keys.1) (hn keys.1) keys.2).bind fun x => hV _ _ _

end ThresholdLeanXmss.Reduction.Transfer

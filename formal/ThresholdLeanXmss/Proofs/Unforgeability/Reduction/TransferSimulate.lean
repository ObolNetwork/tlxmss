module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Statements

/-!
# The threshold game under a change of oracles

This file adapts EthLib `Cryptography/Proofs/SufCma/Simulate.lean` at `48a333a41` from
`SufCma.game` to `Tsig.game`. The operators have the place of the signer,
and the check of the threshold game also calls `honest`. The game commutes with a change of the
oracles of the scheme and of the adversary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.Transfer

open OracleComp OracleSpec PFunctor.FreeM
open EthLib.Cryptography
open EthLib.Cryptography.SufCma (IsHashCall)
open Tsig (OperatorSpec)

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {SecretKey σ : Type}

/-! ## Adversaries over other oracles -/

/-- The adversary's oracles: coin and hash queries answered by `ψ`, queries to the operators sent
unchanged. -/
def Adversary.routeImpl (ψ : QueryImpl (unifSpec + hs') (StateT σ (OracleComp (unifSpec + hs)))) :
    QueryImpl ((unifSpec + hs') + OperatorSpec C) (StateT σ (OracleComp ((unifSpec + hs) + OperatorSpec C)))
  | .inl t => StateT.mk fun s => ((ψ t).run s).liftComp _
  | .inr request => liftM (((unifSpec + hs) + OperatorSpec C).query (.inr request))

/-- The adversary run through `ψ` from the state `s₀`. The final state of `ψ` is dropped. -/
def Adversary.route (ψ : QueryImpl (unifSpec + hs') (StateT σ (OracleComp (unifSpec + hs)))) (s₀ : σ)
    (adversary : Tsig.Adversary hs' C) : Tsig.Adversary hs C where
  main out := (simulateQ (Adversary.routeImpl ψ) (adversary.main out)).run' s₀

/-! ## The game -/

/-- Coin and hash queries alone, run with the operators, keep the key and log no query. -/
theorem run_simulateQ_adversaryOracles_liftM (scheme : Tsig.Scheme hs C SecretKey) {β : Type}
    (oa : OracleComp (unifSpec + hs) β) (sk : SecretKey) :
    ((simulateQ (QueryImpl.ofLift (unifSpec + hs)
      (StateT SecretKey (WriterT (QueryLog (OperatorSpec C)) (OracleComp (unifSpec + hs)))) +
        Tsig.operatorOracle scheme)
      (oa.liftComp ((unifSpec + hs) + OperatorSpec C))).run sk).run =
      (fun x => ((x, sk), ∅)) <$> oa := by
  rw [simulateQ_add_liftComp_sum_left]
  induction oa using OracleComp.inductionOn generalizing sk with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, QueryImpl.ofLift_apply, StateT.run_bind,
      StateT.run_monadLift, WriterT.run_bind', ih, Functor.map_map]
    rfl

/-- The adversary's phase commutes with a simulator that turns one scheme into the other. -/
theorem run_simulateQ_adversaryPhase
    (ψ : QueryImpl (unifSpec + hs') (StateT σ (OracleComp (unifSpec + hs))))
    (scheme' : Tsig.Scheme hs' C SecretKey) (scheme : Tsig.Scheme hs C SecretKey)
    (hanswer : ∀ sk request s,
      (simulateQ ψ (scheme'.answer sk request)).run s = (·, s) <$> scheme.answer sk request)
    {α : Type} (oa : OracleComp ((unifSpec + hs') + OperatorSpec C) α) (sk : SecretKey) (s : σ) :
    (simulateQ ψ ((simulateQ (QueryImpl.ofLift (unifSpec + hs')
      (StateT SecretKey (WriterT (QueryLog (OperatorSpec C)) (OracleComp (unifSpec + hs')))) +
        Tsig.operatorOracle scheme') oa).run sk).run).run s =
      (fun r => (((r.1.1.1, r.1.2), r.2), r.1.1.2)) <$>
        ((simulateQ (QueryImpl.ofLift (unifSpec + hs)
          (StateT SecretKey (WriterT (QueryLog (OperatorSpec C)) (OracleComp (unifSpec + hs)))) +
            Tsig.operatorOracle scheme)
          ((simulateQ (Adversary.routeImpl ψ) oa).run s)).run sk).run := by
  induction oa using OracleComp.inductionOn generalizing sk s with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | request
    · simp only [add_apply_inl, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply,
        LawfulFunctor.id_map, StateT.run_bind, StateT.run_monadLift, LawfulMonad.bind_pure_comp,
        bind_map_left, WriterT.run_bind, simulateQ_map, StateT.run_map, ih, Functor.map_map,
        Adversary.routeImpl, StateT.run_mk, run_simulateQ_adversaryOracles_liftM, List.empty_eq,
        List.nil_append, Prod.mk.eta, id_map', _root_.map_bind]
      erw [WriterT.run_monadLift']
      simp only [List.empty_eq, monadLift_self, simulateQ_map, StateT.run_map, bind_map_left,
        List.nil_append]
      have hq : simulateQ ψ (MonadLift.monadLift (OracleSpec.query t) :
          OracleComp (unifSpec + hs') ((unifSpec + hs').Range t)) = ψ t :=
        (simulateQ_query ψ (OracleSpec.query t)).trans (by simp)
      rw [hq]
    · simp only [add_apply_inr, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, QueryImpl.add_apply_inr, Tsig.operatorOracle, LawfulFunctor.id_map,
        StateT.run_bind, StateT.run_mk, WriterT.run_bind, WriterT.run_mk, bind_map_left,
        List.cons_append, List.nil_append, simulateQ_map, hanswer, StateT.run_map, ih,
        Functor.map_map, Adversary.routeImpl, StateT.run_monadLift, LawfulMonad.bind_pure_comp,
        _root_.map_bind]

/-- The check commutes with a simulator that turns one scheme into the other. -/
theorem run_simulateQ_checkForgery
    (ψ : QueryImpl (unifSpec + hs') (StateT σ (OracleComp (unifSpec + hs))))
    (scheme' : Tsig.Scheme hs' C SecretKey) (scheme : Tsig.Scheme hs C SecretKey)
    (hverify : ∀ pk message signature s,
      (simulateQ ψ (scheme'.verify pk message signature)).run s = (·, s) <$> scheme.verify pk message signature)
    (hhonest : ∀ sk leafIndex message s,
      (simulateQ ψ (scheme'.honest sk leafIndex message)).run s = (·, s) <$> scheme.honest sk leafIndex message)
    (out : Tsig.PublicOutput) (sk : SecretKey) (y : Tsig.Forgery × QueryLog (OperatorSpec C)) (s : σ) :
    (simulateQ ψ (Tsig.checkForgery scheme' out sk y)).run s = (·, s) <$> Tsig.checkForgery scheme out sk y := by
  unfold Tsig.checkForgery
  simp only [simulateQ_bind, StateT.run_bind, hverify, bind_map_left]
  rw [_root_.map_bind]
  refine _root_.bind_congr fun verified => ?_
  split <;> simp [hhonest]

/-- A simulator that turns one threshold scheme into another moves into the adversary. -/
theorem run'_simulateQ_game
    (ψ : QueryImpl (unifSpec + hs') (StateT σ (OracleComp (unifSpec + hs)))) (s₀ : σ)
    (scheme' : Tsig.Scheme hs' C SecretKey) (scheme : Tsig.Scheme hs C SecretKey)
    (hkey : ∀ s, (simulateQ ψ scheme'.keyGen).run s = (·, s) <$> scheme.keyGen)
    (hanswer : ∀ sk request s,
      (simulateQ ψ (scheme'.answer sk request)).run s = (·, s) <$> scheme.answer sk request)
    (hverify : ∀ pk message signature s,
      (simulateQ ψ (scheme'.verify pk message signature)).run s = (·, s) <$> scheme.verify pk message signature)
    (hhonest : ∀ sk leafIndex message s,
      (simulateQ ψ (scheme'.honest sk leafIndex message)).run s = (·, s) <$> scheme.honest sk leafIndex message)
    (adversary : Tsig.Adversary hs' C) :
    (simulateQ ψ (Tsig.game scheme' adversary)).run' s₀ = Tsig.game scheme (Adversary.route ψ s₀ adversary) := by
  unfold Tsig.game Adversary.route
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, hkey, bind_map_left, _root_.map_bind]
  refine _root_.bind_congr fun keys => ?_
  simp only [run_simulateQ_adversaryPhase ψ scheme' scheme hanswer, bind_map_left,
    run_simulateQ_checkForgery ψ scheme' scheme hverify hhonest, Functor.map_map]
  simp only [simulateQ_map, StateT.run_map, WriterT.run_map, bind_map_left, id_map']

/-! ## Oracles answered without a state -/

/-- The adversary with its coin and hash queries answered by `φ`, and its queries to the operators
unchanged. -/
def Adversary.mapOracles (φ : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
    (adversary : Tsig.Adversary hs C) : Tsig.Adversary hs' C where
  main out := simulateQ (φ.addLift (QueryImpl.id' (OperatorSpec C))) (adversary.main out)

/-- Answering by `φ` with a state of type `Unit` is the plain simulation, state unchanged. -/
theorem run_simulateQ_liftTarget_unit (φ : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
    {α : Type} (oa : OracleComp (unifSpec + hs) α) (s : Unit) :
    (simulateQ (φ.liftTarget (StateT Unit (OracleComp (unifSpec + hs')))) oa).run s = (·, s) <$> simulateQ φ oa := by
  rw [simulateQ_liftTarget]
  simp only [StateT.run_monadLift, monadLift_self, LawfulMonad.bind_pure_comp]

/-- Routing an adversary through `φ` with a state of type `Unit` answers its queries by `φ`. -/
theorem Adversary.route_liftTarget_eq_mapOracles (φ : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
    (adversary : Tsig.Adversary hs C) :
    Adversary.route (φ.liftTarget (StateT Unit (OracleComp (unifSpec + hs')))) () adversary =
      Adversary.mapOracles φ adversary := by
  have key : ∀ {α : Type} (oa : OracleComp ((unifSpec + hs) + OperatorSpec C) α),
      (simulateQ (Adversary.routeImpl (φ.liftTarget (StateT Unit (OracleComp (unifSpec + hs'))))) oa).run () =
        (·, ()) <$> simulateQ (φ.addLift (QueryImpl.id' (OperatorSpec C))) oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure x => simp
    | query_bind t k ih =>
      rcases t with t | request
      · simp only [add_apply_inl, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, Adversary.routeImpl, PFunctor.Handler.liftTarget_apply,
          ofPFunctor_toPFunctor, StateT.run_monadLift, monadLift_self, LawfulMonad.bind_pure_comp,
          liftComp_map, LawfulFunctor.id_map, StateT.run_bind, StateT.run_mk, ih,
          QueryImpl.addLift_def, bind_map_left, QueryImpl.add_apply_inl, _root_.map_bind]
        rw [liftComp_eq_liftM_add_add]
      · simp only [add_apply_inr, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, Adversary.routeImpl, LawfulFunctor.id_map, StateT.run_bind,
          StateT.run_monadLift, LawfulMonad.bind_pure_comp, ih, QueryImpl.addLift_def,
          bind_map_left, QueryImpl.add_apply_inr, PFunctor.Handler.liftTarget_apply,
          ofPFunctor_toPFunctor, QueryImpl.id'_apply, _root_.map_bind]
        rfl
  obtain ⟨main⟩ := adversary
  simp only [Adversary.route, Adversary.mapOracles, StateT.run'_eq, key, Functor.map_map, id_map']

/-- By the naturality of the threshold game, answering every query of the game by `φ` gives the
same game with `φ` pushed into the scheme and into the adversary. -/
theorem simulateQ_game (φ : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
    (scheme : Tsig.Scheme hs C SecretKey) (adversary : Tsig.Adversary hs C) :
    simulateQ φ (Tsig.game scheme adversary) = Tsig.game (mapOracles scheme φ) (Adversary.mapOracles φ adversary) := by
  have h := run'_simulateQ_game (φ.liftTarget (StateT Unit (OracleComp (unifSpec + hs')))) ()
    scheme (mapOracles scheme φ)
    (fun s => run_simulateQ_liftTarget_unit φ _ s)
    (fun sk request s => run_simulateQ_liftTarget_unit φ _ s)
    (fun pk message signature s => run_simulateQ_liftTarget_unit φ _ s)
    (fun sk leafIndex message s => run_simulateQ_liftTarget_unit φ _ s) adversary
  rw [← Adversary.route_liftTarget_eq_mapOracles, ← h, StateT.run'_eq, run_simulateQ_liftTarget_unit]
  simp only [Functor.map_map, id_map']

/-- Answering a scheme's queries by `φ`, then by `φ'`, is answering them by the composite. -/
theorem mapOracles_mapOracles {ι'' : Type} {hs'' : OracleSpec ι''}
    (φ : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
    (φ' : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs''))) (scheme : Tsig.Scheme hs C SecretKey) :
    mapOracles (mapOracles scheme φ) φ' = mapOracles scheme (φ' ∘ₛ φ) := by
  simp only [mapOracles, QueryImpl.simulateQ_compose]

/-- Answering an adversary's queries by `φ`, then by `φ'`, is answering them by the composite. -/
theorem Adversary.mapOracles_mapOracles {ι'' : Type} {hs'' : OracleSpec ι''}
    (φ : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
    (φ' : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs''))) (adversary : Tsig.Adversary hs C) :
    Adversary.mapOracles φ' (Adversary.mapOracles φ adversary) = Adversary.mapOracles (φ' ∘ₛ φ) adversary := by
  have key : (φ'.addLift (QueryImpl.id' (OperatorSpec C)) :
      QueryImpl _ (OracleComp ((unifSpec + hs'') + OperatorSpec C))) ∘ₛ
      (φ.addLift (QueryImpl.id' (OperatorSpec C)) :
        QueryImpl _ (OracleComp ((unifSpec + hs') + OperatorSpec C))) =
      (φ' ∘ₛ φ).addLift (QueryImpl.id' (OperatorSpec C)) := by
    ext (t | request) <;>
      simp only [QueryImpl.apply_compose, QueryImpl.addLift_def, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply]
    · rw [simulateQ_add_liftM_add_add, simulateQ_liftTarget]
    · exact (simulateQ_query _
        (((unifSpec + hs') + OperatorSpec C).query (.inr request))).trans (by simp)
  obtain ⟨main⟩ := adversary
  unfold Adversary.mapOracles
  simp only [Tsig.Adversary.mk.injEq]
  funext out
  rw [← QueryImpl.simulateQ_compose, key]

/-- Answering an adversary's queries by the same queries leaves it unchanged. -/
theorem Adversary.mapOracles_id' (adversary : Tsig.Adversary hs C) :
    Adversary.mapOracles (QueryImpl.id' (unifSpec + hs)) adversary = adversary := by
  have key : ((QueryImpl.id' (unifSpec + hs)).addLift (QueryImpl.id' (OperatorSpec C)) :
      QueryImpl _ (OracleComp ((unifSpec + hs) + OperatorSpec C))) =
      QueryImpl.id' ((unifSpec + hs) + OperatorSpec C) := by
    ext ((n | i) | request) <;> rfl
  obtain ⟨main⟩ := adversary
  unfold Adversary.mapOracles
  simp only [Tsig.Adversary.mk.injEq]
  funext out
  rw [key, simulateQ_id']

end ThresholdLeanXmss.Reduction.Transfer

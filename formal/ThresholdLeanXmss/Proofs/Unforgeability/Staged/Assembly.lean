module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneFull
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Reordering

/-!
# Proofs: the eager game as a traced run

The win of the traced game has the probability of a win of the eager game.
The check of a forgery that is a `tree` or a `found` fails.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal

/-! ## The traced game is the eager game -/

/-- The signer of the eager game, as `SufCma.gameAfterKeys` has it. -/
abbrev eagerSignerImpl :=
  QueryImpl.ofLift (unifSpec + XmssSecurity.HashSpec)
      (StateT StateE (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA))
        (OracleComp (unifSpec + XmssSecurity.HashSpec)))) + SufCma.signingOracle schemeEager

/-- Without its hash calls, the trace of the adversary is the log of its requests. -/
theorem tracedImpl_erase {α : Type}
    (oa : OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (st : StateE) :
    (fun z => (z.1, Event.requests z.2)) <$> ((simulateQ tracedImpl oa).run st).run =
      ((simulateQ eagerSignerImpl oa).run st).run := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp [Event.requests]
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
        map_bind]
      have hlift : ∀ t : (unifSpec + XmssSecurity.HashSpec).Domain,
          ((eagerSignerImpl (.inl t)).run st).run =
            (fun a => ((a, st), ([] : QueryLog (SufCma.SigningSpec RequestA AnswerA)))) <$>
              (liftM (OracleSpec.query t) : OracleComp (unifSpec + XmssSecurity.HashSpec) _) := by
        intro t
        change ((StateT.lift (monadLift (liftM (OracleSpec.query t) :
          OracleComp (unifSpec + XmssSecurity.HashSpec) _)) : StateT StateE (WriterT _
            (OracleComp (unifSpec + XmssSecurity.HashSpec))) _).run st).run = _
        simp
      have hid : ∀ {γ : Type} (x : OracleComp (unifSpec + XmssSecurity.HashSpec)
          (γ × QueryLog (SufCma.SigningSpec RequestA AnswerA))),
          (Prod.map id fun l => l) <$> x = x :=
        fun x => by rw [show (Prod.map id fun l => l) = id from rfl, id_map]
      rcases t with (n | input) | q
      · rw [hlift]
        simp [tracedImpl, ih, hid]
      · rw [hlift]
        simp [tracedImpl, ih, hid, Event.requests]
      · simp only [tracedImpl, eagerSignerImpl, QueryImpl.add_apply_inr, SufCma.signingOracle,
          StateT.run_mk, WriterT.run_mk, bind_map_left]
        refine bind_congr fun a => ?_
        rw [← ih]
        simp [Functor.map_map, Event.requests]

/-- The eager game is the win bit of the traced game. -/
theorem game_eq_map_lane
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA) :
    SufCma.game schemeEager adversary = (fun run => run.2.2.2.2) <$> (do
      let (publicKey, st) ← keyGenE
      let ((forgery, _), trace) ← ((simulateQ tracedImpl (adversary.main publicKey)).run st).run
      let won ← SufCma.checkForgery schemeEager publicKey (forgery, Event.requests trace)
      pure (st.key, publicKey, trace, forgery, won) :
        OracleComp (unifSpec + XmssSecurity.HashSpec)
          (IdealKey × PublicKeyA × List Event × SufCma.Forgery Message AnswerA × Bool)) := by
  simp only [SufCma.game, SufCma.gameAfterKeys, map_bind, map_pure, bind_pure]
  refine bind_congr fun keys => ?_
  rw [← tracedImpl_erase, bind_map_left]

/-- The win of the traced game has the probability of a win of the eager game. -/
theorem advantage_eq_laneRun
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA) :
    SufCma.advantage schemeEager (SufCma.randomOracleModel XmssSecurity.HashSpec) adversary =
      Pr{let run ← laneRun adversary}[run.2.2.2.2 = true] := by
  unfold SufCma.advantage laneRun
  rw [game_eq_map_lane]
  simp [SufCma.runIn]

/-! ## The win events -/

/-- `verifyA` rejects each `tree` and each `found`, so the check of such a forgery fails. -/
theorem checkForgery_eq_false (publicKey : PublicKeyA)
    (y : SufCma.Forgery Message AnswerA × QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (h : (∀ s, y.1.signature ≠ .signature s) ∧ ∀ e seed, y.1.signature ≠ .opening e seed) :
    SufCma.checkForgery schemeEager publicKey y = pure false := by
  obtain ⟨⟨message, signature⟩, log⟩ := y
  cases signature with
  | signature s => exact absurd rfl (h.1 s)
  | opening e seed => exact absurd rfl (h.2 e seed)
  | tree data => simp [SufCma.checkForgery, schemeEager, schemeA, verifyA]
  | found randomizer codeword => simp [SufCma.checkForgery, schemeEager, schemeA, verifyA]

end LeanXmssStaged

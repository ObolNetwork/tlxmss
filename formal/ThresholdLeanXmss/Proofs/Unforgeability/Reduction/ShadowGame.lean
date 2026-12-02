module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Statements

/-!
# The run of the reduction is the staged game

`ShadowIsGame C` holds. The signature of the staged signer at the end of `stagedShadow A` is not a
part of `win`. A computation with an unused result changes no chance.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA)
open ThresholdLeanXmss.Tprf

variable {C : Committee}

/-- The run of `R A` with the staged signer after key generation. -/
def stagedRun (A : Tsig.Adversary HashSpec C) (keys : PublicKeyA × StateA) :
    OracleComp (unifSpec + HashSpec)
      (((Tsig.Forgery × RState C) × StateA) × QueryLog (SufCma.SigningSpec RequestA AnswerA)) :=
  ((simulateQ (QueryImpl.ofLift (unifSpec + HashSpec)
      (StateT StateA (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA)) (OracleComp (unifSpec + HashSpec)))) +
    SufCma.signingOracle schemeA) (runR A keys.1)).run keys.2).run

/-- The staged game with `R A`, with the run of `R A` in the open. -/
theorem game_eq (A : Tsig.Adversary HashSpec C) :
    SufCma.game schemeA (R A) = schemeA.keyGen >>= fun keys => stagedRun A keys >>= fun x =>
      schemeA.verify keys.1 (outputR x.1.1).message (outputR x.1.1).signature >>= fun verified =>
        pure (decide (schemeA.Admissible x.2 ∧ ¬SufCma.Returned schemeA x.2 (outputR x.1.1)) && verified) := by
  unfold SufCma.game SufCma.gameAfterKeys SufCma.checkForgery R stagedRun
  simp only [simulateQ_map]
  refine bind_congr fun keys => ?_
  simp only [StateT.run_map, WriterT.run_map, bind_map_left]

/-- The signature of the staged signer for the threshold forgery, after the game. -/
def canonicalAfter (x : ((Tsig.Forgery × RState C) × StateA) × QueryLog (SufCma.SigningSpec RequestA AnswerA)) :
    OracleComp (unifSpec + HashSpec) (Except XmssError Signature × SecretKey) :=
  liftM (Internal.signWithTrials Unforgeability.H (x.1.2.key.prf Unforgeability.H) x.1.2.secretKey
    x.1.1.1.signature.leafIndex x.1.1.1.message (hashTrials Unforgeability.H))

/-- `win` of `stagedShadow A`, with the run of `R A` in the open. -/
theorem win_stagedShadow (A : Tsig.Adversary HashSpec C) :
    StagedTrace.win <$> stagedShadow A = schemeA.keyGen >>= fun keys => stagedRun A keys >>= fun x =>
      schemeA.verify keys.1 (outputR x.1.1).message (outputR x.1.1).signature >>= fun verified =>
        canonicalAfter x >>= fun _ =>
          pure (decide (schemeA.Admissible x.2 ∧ ¬SufCma.Returned schemeA x.2 (outputR x.1.1)) && verified) := by
  unfold stagedShadow stagedRun canonicalAfter
  simp only [map_bind, map_pure]
  rfl

/-- A computation with an unused result at the end of a run changes no chance. -/
theorem runIn_bind_unused {ι : Type} {hs : OracleSpec ι} (model : SufCma.Model hs) {α β γ : Type}
    (run : OracleComp (unifSpec + hs) α) (unused : α → OracleComp (unifSpec + hs) β) (f : α → γ) :
    runIn model (run >>= fun y => unused y >>= fun _ => pure (f y)) =ᵈ runIn model (run >>= fun y => pure (f y)) := by
  unfold runIn
  refine EvalDistEq.bind_congr_of_support _ fun state _ => ?_
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  refine EvalDistEq.bind_congr_of_support _ fun y _ => ?_
  exact EvalDistEq.bind_const _ _

/-- A map of the result of a run is a map of the run in the model. -/
theorem runIn_map {ι : Type} {hs : OracleSpec ι} (model : SufCma.Model hs) {α β : Type} (f : α → β)
    (run : OracleComp (unifSpec + hs) α) : runIn model (f <$> run) = f <$> runIn model run := by
  unfold runIn
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, map_bind, Functor.map_map]

/-- The run is the staged game. -/
theorem shadowIsGame : ShadowIsGame C := by
  intro A
  have hmap : Pr{let trace ← runIn (randomOracleModel HashSpec) (stagedShadow A)}[trace.win = true] =
      Pr{let b ← runIn (randomOracleModel HashSpec) (StagedTrace.win <$> stagedShadow A)}[b = true] := by
    rw [runIn_map, prEvent_map]
  have h := runIn_bind_unused (randomOracleModel HashSpec)
    (schemeA.keyGen >>= fun keys => stagedRun A keys >>= fun x =>
      schemeA.verify keys.1 (outputR x.1.1).message (outputR x.1.1).signature >>= fun verified =>
        pure (x, verified))
    (fun y => canonicalAfter y.1)
    (fun y => decide (schemeA.Admissible y.1.2 ∧ ¬SufCma.Returned schemeA y.1.2 (outputR y.1.1.1)) && y.2)
  simp only [bind_assoc, pure_bind] at h
  rw [hmap, win_stagedShadow, SufCma.advantage, game_eq]
  exact h.prEvent_eq (· = true)

end ThresholdLeanXmss.Reduction

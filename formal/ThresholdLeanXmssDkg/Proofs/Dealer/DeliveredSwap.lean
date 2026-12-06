module

public import ThresholdLeanXmssDkg.Proofs.Dealer.Lift

/-!
# Exchanging state layers in the forgery game

Interpreting the base oracles commutes with running the two state layers. This gives the state
order for the stream-world computation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

section World

variable {C : Committee} {κ : Type} {X : OracleSpec κ} {σ : Type}

/-- Coins and the byte oracle answered by themselves, with the state `σ` kept. -/
private theorem run_simulateQ_ofLift {α : Type} (oa : OracleComp SetupSpec α) (st : σ) :
    (simulateQ (QueryImpl.ofLift SetupSpec (StateT σ (OracleComp SetupSpec))) oa).run st =
      (·, st) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, QueryImpl.ofLift_apply, ih,
      map_bind]
    rfl

/-- Coins and the byte oracle beside the oracle `X`. -/
def setupLeft : QueryImpl SetupSpec (OracleComp (SetupSpec + X)) := fun t =>
  liftM ((SetupSpec + X).query (.inl t))

/-- **A handler on bytes related to a handler in the stream world**. Under the lazy byte
oracle, with the state mapped to the world of the forger tables, each call of `byte` has
the law of the call of `stream` in the stream world. -/
def TableRelated {γ : Type} {G : OracleSpec γ} (byte : QueryImpl G (SetupM C))
    (stream : QueryImpl G (OracleComp (unifSpec + StreamWorld HashSpec C))) : Prop :=
  ∀ t s cache, (fun z => (z.1.1, tableWorld z.2 z.1.2)) <$>
      (simulateQ HashSpec.romImpl ((byte t).run s)).run cache =
    (simulateQ worldImpl (stream t)).run (tableWorld cache s)

/-- The world of the forger on bytes is related to the stream world. -/
theorem tableRelated_streamCall (aes : Aes) (logged : Bool) :
    TableRelated ((byteWorld (C := C) aes).streamCall logged)
      (QueryImpl.ofLift (unifSpec + StreamWorld HashSpec C)
        (OracleComp (unifSpec + StreamWorld HashSpec C))) := by
  intro t s cache
  rw [run_tableWorld_query, QueryImpl.ofLift_apply, simulateQ_spec_query]

/-- The sum of two related handlers is related. -/
theorem TableRelated.add {γ γ' : Type} {G : OracleSpec γ} {G' : OracleSpec γ'}
    {byte : QueryImpl G (SetupM C)} {stream : QueryImpl G (OracleComp (unifSpec + StreamWorld HashSpec C))}
    {byte' : QueryImpl G' (SetupM C)}
    {stream' : QueryImpl G' (OracleComp (unifSpec + StreamWorld HashSpec C))}
    (h : TableRelated byte stream) (h' : TableRelated byte' stream') :
    TableRelated (byte + byte') (stream + stream') := by
  rintro (t | t) s cache
  · exact h t s cache
  · exact h' t s cache

variable {γ : Type} {G : OracleSpec γ}

/-- **Byte handler with an auxiliary oracle**. It interprets calls of `G` through `byte` and
forwards calls of `X`. -/
def byteSideImpl (byte : QueryImpl G (SetupM C)) :
    QueryImpl (G + X) (StateT (TableState C) (OracleComp (SetupSpec + X))) := fun t =>
  match t with
  | .inl t => StateT.mk fun s => simulateQ setupLeft ((byte t).run s)
  | .inr x => StateT.lift (liftM ((SetupSpec + X).query (.inr x)))

/-- The answers `answer` of `X` beside the coins and the byte oracle. -/
def answerImpl (answer : QueryImpl X (StateT σ (OracleComp SetupSpec))) :
    QueryImpl (SetupSpec + X) (StateT σ (OracleComp SetupSpec)) :=
  QueryImpl.ofLift SetupSpec (StateT σ (OracleComp SetupSpec)) + answer

/-- The handler `stream` of `G` and the answers `answer` of `X` in the stream world. -/
def streamSideImpl (stream : QueryImpl G (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (answer : QueryImpl X (StateT σ (OracleComp SetupSpec))) :
    QueryImpl (G + X) (StateT σ (OracleComp (unifSpec + StreamWorld HashSpec C))) := fun t =>
  match t with
  | .inl t => StateT.lift (stream t)
  | .inr x => StateT.mk fun st => liftStreams (C := C) ((answer x).run st)

/-- A computation on a related handler beside the oracle `X`, with `X` answered on the byte
oracle at no setup input, has under the lazy byte oracle the law of the same computation in
the stream world on the world of the forger tables. -/
theorem run_tableWorld_answer {byte : QueryImpl G (SetupM C)}
    {stream : QueryImpl G (OracleComp (unifSpec + StreamWorld HashSpec C))}
    (related : TableRelated byte stream) (answer : QueryImpl X (StateT σ (OracleComp SetupSpec)))
    (h : ∀ x st, AllQueriesSatisfy ((answer x).run st) (NoSetupCall C)) {α : Type}
    (oa : OracleComp (G + X) α) (s : TableState C) (st : σ) (cache : HashSpec.QueryCache) :
    (fun z => ((z.1.1.1, z.1.2), tableWorld z.2 z.1.1.2)) <$>
        (simulateQ HashSpec.romImpl ((simulateQ (answerImpl answer)
          ((simulateQ (byteSideImpl byte) oa).run s)).run st)).run cache =
      (simulateQ worldImpl ((simulateQ (streamSideImpl stream answer) oa).run st)).run
        (tableWorld cache s) := by
  induction oa using OracleComp.inductionOn generalizing s st cache with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | x
    · have step := related t s cache
      have hl : ∀ {β : Type} (ob : OracleComp SetupSpec β),
          simulateQ (QueryImpl.ofLift SetupSpec (StateT σ (OracleComp SetupSpec)) + answer)
            (simulateQ (setupLeft (X := X)) ob) =
          simulateQ (QueryImpl.ofLift SetupSpec (StateT σ (OracleComp SetupSpec))) ob := by
        intro β ob
        exact QueryImpl.simulateQ_simulateQ_eq_of_apply
          (fun t => QueryImpl.simulateQ_add_query_left _ _ t) ob
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, byteSideImpl, StateT.run_mk,
        answerImpl, streamSideImpl, StateT.run_lift, map_bind]
      rw [hl, run_simulateQ_ofLift, simulateQ_map, StateT.run_map, bind_map_left]
      simp only [bind_assoc, simulateQ_pure, StateT.run_pure,
        pure_bind]
      rw [← step, bind_map_left]
      exact bind_congr fun z => ih _ _ _ _
    · have step := run_tableWorld_liftStreams _ (h x st) cache s
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, byteSideImpl, answerImpl,
        streamSideImpl, QueryImpl.add_apply_inr, StateT.run_lift, StateT.run_mk, map_bind, bind_assoc,
        pure_bind]
      rw [← step, bind_map_left]
      exact bind_congr fun z => ih _ _ _ _

end World

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

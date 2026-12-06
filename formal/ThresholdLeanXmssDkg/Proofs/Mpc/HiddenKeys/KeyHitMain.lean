module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitHash
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitHeld

/-!
# The adversary in the world with calls by name

A ceremony adversary can use a named auxiliary answer while its own queries remain ordinary
calls. Interpreting the names recovers the corresponding game.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

variable {C : Committee} {Q : Type} {E : Type}

variable {F : MpcFamily C} in
/-- `Aux` in the world with calls by name with the answer `answer`. -/
@[reducible] def MpcAux.withNamed (X : MpcAux (StreamWorld HashSpec C) F)
    (answer : SessionHeld F → X.State → (x : X.Query) → OracleComp (NamedWorld C Q) (X.spec x × X.State)) :
    MpcAux (StreamWorld HashSpec C + NamedSpec C Q) F where
  Query := X.Query
  spec := X.spec
  State := X.State
  init := X.init
  answer := answer

variable {F : MpcFamily C} in
/-- The adversary in the world with calls by name, with the answer `answer` of `Aux`. The adversary
makes no call by name. -/
def MpcAdversary.withNamed {X : MpcAux (StreamWorld HashSpec C) F}
    (A : MpcAdversary (StreamWorld HashSpec C) F E X)
    (answer : SessionHeld F → X.State → (x : X.Query) → OracleComp (NamedWorld C Q) (X.spec x × X.State)) :
    MpcAdversary (StreamWorld HashSpec C + NamedSpec C Q) F E (X.withNamed answer) where
  net :=
    { State := A.net.State
      start := simulateQ (Mpc.liftNamed (C := C) (Q := Q)) A.net.start
      round := fun state sent =>
        simulateQ (Mpc.liftNamed (C := C) (Q := Q)) (A.net.round state sent) }
  main := simulateQ (fun t => match t with
    | .inl (.inl n) => query
        (spec := (unifSpec + (StreamWorld HashSpec C + NamedSpec C Q)) +
          ((SessionSpec F + X.spec) + StateSpec A.net.State)) (.inl (.inl n))
    | .inl (.inr x) => query
        (spec := (unifSpec + (StreamWorld HashSpec C + NamedSpec C Q)) +
          ((SessionSpec F + X.spec) + StateSpec A.net.State)) (.inl (.inr (.inl x)))
    | .inr t => query
        (spec := (unifSpec + (StreamWorld HashSpec C + NamedSpec C Q)) +
          ((SessionSpec F + X.spec) + StateSpec A.net.State)) (.inr t)) A.main

variable (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)

/-- Under the table `v`, the oracles of `main` of the adversary in the world with calls by name are
the oracles of `main` with the programs, the monitor and the answer of `Aux` under the table, for
each program, each monitor and each answer of `Aux`. -/
theorem simulateQ_withNamed_sessionMain {X : MpcAux (StreamWorld HashSpec C) F}
    (A : MpcAdversary (StreamWorld HashSpec C) F E X) (cell : Seed → Q → HashInput)
    (v : KeyName C → Seed) (hash : Hash C (OracleComp (NamedWorld C Q)))
    (program : ℕ → F.Request → OracleComp (NamedWorld C Q)
      (C.Party → PartyM (StreamWorld HashSpec C + NamedSpec C Q) C E RealSpec F.Out))
    (program' : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C Q) Bool)
    (monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (answer : SessionHeld F → X.State → (x : X.Query) → OracleComp (NamedWorld C Q) (X.spec x × X.State))
    (answer' : SessionHeld F → X.State → (x : X.Query) →
      OracleComp (unifSpec + StreamWorld HashSpec C) (X.spec x × X.State))
    (hprogram : (fun session tree => mapParties (namedImpl cell v) <$>
      simulateQ (namedImpl cell v) (program session tree)) = program')
    (hmonitor : (fun keys tree outputs => simulateQ (namedImpl cell v) (monitor keys tree outputs)) =
      monitor')
    (hanswer : ∀ held state x, simulateQ (namedImpl cell v) (answer held state x) =
      answer' held state x)
    (s : SessionState F A.net.State X.State) :
    simulateQ (namedImpl cell v) ((simulateQ (mpcImpl publicRoles hash mode D
        sessions program monitor (A.withNamed answer)) (A.withNamed answer).main).run s) =
      (simulateQ (mpcImpl publicRoles (mapDkgHash (simulateQ (namedImpl cell v)) hash) mode D sessions program' monitor' (A.withAnswer answer')) A.main).run s := by
  subst hprogram hmonitor
  refine simulateQ_run_simulateQ_simulateQ (namedImpl cell v) _ _ _ (fun t s => ?_) A.main s
  rcases t with ((n | x) | ((tree | x) | (_ | st))) <;> erw [run_simulateQ_query] <;>
    dsimp only [MpcAdversary.withNamed]
  · simp [mpcImpl, publicRoles_adversary, namedImpl]
    rfl
  · simp [mpcImpl, publicRoles_adversary, namedImpl]
    rfl
  · have request := congrArg (fun x => StateT.run x s) (mapState_sessionRequest
      (namedImpl cell v) hash F mode D sessions program monitor
      (A.withNamed answer).net tree)
    simp only [mapState] at request
    exact request.trans (run_sessionRequest_net _ _ _ _ _ _ _ _ _ _ _
      (simulateQ_namedImpl_liftNamed cell v _)
      (funext fun state => funext fun sent => simulateQ_namedImpl_liftNamed cell v _) tree s)
  · simp [mpcImpl, mpcAuxRequest, publicRoles_adversary, hanswer]
  · rfl
  · rfl

end ThresholdLeanXmss.Mpc

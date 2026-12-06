module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Simulation

/-!
# The named run of Game 4 in the world with hidden calls

`bindingEventOver`, `topFlagAnswerOver` and `callRunOver` are `bindingEvent`, `topFlagAnswerWith`
and `callRunWith` over each spec of hash calls, with the hash calls of the forger through a handler.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

section Over

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))

/-- `bindingEvent` over each spec of hash calls. -/
def bindingEventOver (evalPart : Tsig.Point → OracleComp (unifSpec + hs) Digest)
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) (ρ : Digest) :
    OracleComp (unifSpec + hs) Bool := do
  let own ← evalPart (.randomizer .top (topKey b))
  let ρ' := Tsig.combine J (Function.update parts i own)
  let c ← commitmentAt hash publicParam .top (topKey b) ρ'
  pure (decide (c = top.commitments[b] ∧ ρ' ≠ ρ))

variable (D : Coalition C)

/-- `topFlagAnswerWith` over each spec of hash calls. -/
def topFlagAnswerOver
    (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Tsig.Point → OracleComp (unifSpec + hs) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + hs) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) :
    (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C)
  | .round1 i J b => (fun answer => ((answer.1, false), answer.2)) <$>
      topAnswerWith hash D evalPart search top st (.round1 i J b)
  | .round2 i J b parts =>
      if i ∈ D.1 ∨ i ∉ J.1 then pure ((none, false), st) else do
        let (tree, st) ← Tsig.bottomOnce hash st b
        match tree with
        | none => pure ((none, false), st)
        | some tree => do
            let ρ ← Tsig.F hash st.dealer.seeds (.randomizer .top (topKey b))
            let bad ← bindingEventOver hash (evalPart st i J b tree) st.dealer.publicParam J i top b
              parts ρ
            let values ← topSignRound2 hash (evalPart st i J b tree) (search st b tree)
              st.dealer.publicParam J i top b parts
            pure ((values, bad), st)

/-- The monad of `callRunOver`. -/
abbrev CallOverM (hs : OracleSpec ι) (C : Committee) :=
  StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM hs C)

/-- The handler logs the forger's byte calls, forwards signing requests and records the binding
flag on top requests. -/
def callImplOver (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    (answer : Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C)) :
    QueryImpl ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)) (CallOverM hs C) :=
  ((fun t => StateT.mk fun flags => (·, (t :: flags.1, flags.2)) <$> (liftM (forgerHash t) : GameM hs C _)) :
      QueryImpl (unifSpec + HashSpec) (CallOverM hs C)) +
    (((fun request => StateT.lift (staticOperators hash request)) :
        QueryImpl (Tsig.OperatorSpec C) (CallOverM hs C)) +
      ((fun request => StateT.mk fun flags => StateT.mk fun st => do
        let ((value, bad), st) ← liftM (answer st request)
        pure ((value, (flags.1, flags.2 || bad)), st)) : QueryImpl (TopSessionSpec C) (CallOverM hs C)))

/-- `callRunWith` over each spec of hash calls, with the hash calls of the forger through
`forgerHash`. -/
def callRunOver (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    OracleComp (unifSpec + hs) (List (unifSpec + HashSpec).Domain) := do
  let (top, values) ← makeTop st.dealer
  let run : CallOverM hs C Tsig.Forgery := do
    let coalition ← StateT.lift (corruptCoalition hash D)
    simulateQ (callImplOver hash forgerHash (answer values top)) (B.main ⟨out.publicKey, top, coalition⟩)
  let (((forgery, calls, _), _), log) ← ((run.run ([], false)).run st).run
  let _ ← Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)
  pure calls

end Over

section Original

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)

/-- On the byte oracle the general top handler gives the ordinary answer and binding flag. -/
theorem topFlagAnswerOver_hashSpec
    (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Tsig.Point → OracleComp (unifSpec + HashSpec) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    topFlagAnswerOver hash D evalPart search top st request =
      topFlagAnswerWith hash D evalPart search top st request := by
  cases request <;> rfl

/-- Forwarding the forger's coins and byte queries recovers the byte-oracle run with logged
calls. -/
theorem callRunOver_hashSpec {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    callRunOver hash D (fun t => liftM ((unifSpec + HashSpec).query t)) makeTop answer B out st =
      callRunWith hash D makeTop answer B out st := by
  unfold callRunOver callRunWith
  refine bind_congr fun topValues => ?_
  rfl

end Original

section Map

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂}
  (impl : QueryImpl (unifSpec + hs₁) (OracleComp (unifSpec + hs₂)))
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs₁))) (D : Coalition C)

private theorem bindingEventOver_map (evalPart : Tsig.Point → OracleComp (unifSpec + hs₁) Digest)
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) (ρ : Digest) :
    simulateQ impl (bindingEventOver hash evalPart publicParam J i top b parts ρ) =
      bindingEventOver (Mpc.mapHash (simulateQ impl) hash) (fun x => simulateQ impl (evalPart x))
        publicParam J i top b parts ρ := by
  simp only [bindingEventOver, simulateQ_bind, simulateQ_pure,
    commitmentAt_map (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]

/-- Simulating a top answer maps its hash, parts and search into the target oracle. -/
theorem topFlagAnswerOver_map
    (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Tsig.Point → OracleComp (unifSpec + hs₁) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + hs₁) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    simulateQ impl (topFlagAnswerOver hash D evalPart search top st request) =
      topFlagAnswerOver (Mpc.mapHash (simulateQ impl) hash) D
        (fun st i J b tree x => simulateQ impl (evalPart st i J b tree x))
        (fun st b tree ρ => simulateQ impl (search st b tree ρ)) top st request := by
  cases request with
  | round1 i J b => simp only [topFlagAnswerOver, simulateQ_map, topAnswerWith_map impl hash]
  | round2 i J b parts =>
      simp only [topFlagAnswerOver]
      split
      · rfl
      · simp only [simulateQ_bind,
          bottomOnce_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]
        refine bind_congr fun r => ?_
        rcases r with ⟨_ | tree, st⟩
        · rfl
        · simp only [simulateQ_bind, simulateQ_pure,
            F_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl),
            bindingEventOver_map impl hash,
            topSignRound2_map (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]
          rfl

/-- Mapping a lifted signing computation commutes with adding the flag state. -/
theorem layersHom_lift {F S W : Type} [EmptyCollection W] [Append W] {α : Type}
    (x : StateT S (WriterT W (OracleComp (unifSpec + hs₁))) α) :
    layersHom F S W impl (StateT.lift x) = StateT.lift (gameHom S W impl x) := by
  refine StateT.ext fun f => ?_
  change gameHom S W impl ((StateT.lift x).run f) = (StateT.lift (gameHom S W impl x)).run f
  simp only [StateT.run_lift, MonadHom.mmap_bind, MonadHom.mmap_pure]

/-- Mapping a lifted oracle computation simulates its queries before the lift. -/
theorem gameHom_liftM {S W : Type} [EmptyCollection W] [Append W] [LawfulAppend W] {α : Type}
    (c : OracleComp (unifSpec + hs₁) α) :
    gameHom S W impl (liftM c) = liftM (simulateQ impl c) := by
  refine StateT.ext fun s => WriterT.ext _ _ ?_
  rw [run_gameHom]
  simp [StateT.run_monadLift, simulateQ_map]

/-- Simulating the call handler maps the forger's oracle and top answers into the target game.
-/
theorem callImplOver_map (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs₁)))
    (answer : Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs₁) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain) :
    layersHom _ _ _ impl (callImplOver hash forgerHash answer t) =
      callImplOver (Mpc.mapHash (simulateQ impl) hash) (fun t => simulateQ impl (forgerHash t))
        (fun st request => simulateQ impl (answer st request)) t := by
  rcases t with t | request | request
  · refine StateT.ext fun f => ?_
    change gameHom _ _ impl ((·, (t :: f.1, f.2)) <$> (liftM (forgerHash t) : GameM hs₁ C _)) = _
    rw [MonadHom.mmap_map, gameHom_liftM]
    rfl
  · change layersHom _ _ _ impl (StateT.lift (staticOperators hash request)) = _
    rw [layersHom_lift, staticOperators_map]
    rfl
  · refine StateT.ext fun f => StateT.ext fun s => WriterT.ext _ _ ?_
    rw [run_layersHom]
    simp [callImplOver, simulateQ_map]

/-- The full run with logged calls commutes with simulation when coins are preserved. -/
theorem callRunOver_map (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs₁)))
    {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs₁) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs₁) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    simulateQ impl (callRunOver hash D forgerHash makeTop answer B out st) =
      callRunOver (Mpc.mapHash (simulateQ impl) hash) D (fun t => simulateQ impl (forgerHash t))
        (fun dealer => simulateQ impl (makeTop dealer))
        (fun values top st request => simulateQ impl (answer values top st request)) B out st := by
  unfold callRunOver
  rw [simulateQ_bind]
  refine bind_congr fun topValues => ?_
  obtain ⟨top, values⟩ := topValues
  dsimp only
  rw [simulateQ_bind, ← run_layersHom, MonadHom.mmap_bind, layersHom_lift, corruptCoalition_map]
  have himpl : (fun t => layersHom _ _ _ impl (callImplOver hash forgerHash (answer values top) t)) =
      callImplOver (Mpc.mapHash (simulateQ impl) hash) (fun t => simulateQ impl (forgerHash t))
        (fun st request => simulateQ impl (answer values top st request)) :=
    funext fun t => callImplOver_map impl hash forgerHash _ t
  simp only [simulateQ_natural, himpl]
  refine bind_congr fun p => ?_
  rcases p with ⟨⟨⟨forgery, calls, bound⟩, st'⟩, log⟩
  simp only [simulateQ_bind, simulateQ_pure, checkForgery_map impl hash]

end Map

end ThresholdLeanXmss.Dkg.TreeGeneration

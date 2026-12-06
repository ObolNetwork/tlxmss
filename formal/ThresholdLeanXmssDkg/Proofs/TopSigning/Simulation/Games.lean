module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Calls
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Agree

/-!
# The four games of the top session steps over another world of hash calls

`topGameOver` and `topFlagGameOver` are `topGameWith` and `topFlagGameWith` over each spec of hash
calls, with the hash calls of the forger through a handler.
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
  (D : Coalition C)

/-- The handler of the forger of `topGameOver`. -/
def gameImplOver (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    (answer : Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) (TopSessionSpec C request × Tsig.SignerState C)) :
    QueryImpl ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)) (GameM hs C) :=
  ((fun t => (liftM (forgerHash t) : GameM hs C _)) : QueryImpl (unifSpec + HashSpec) (GameM hs C)) +
    (staticOperators hash +
      ((fun request => StateT.mk fun st => liftM (answer st request)) :
        QueryImpl (TopSessionSpec C) (GameM hs C)))

/-- `topGameWith` over each spec of hash calls, with the hash calls of the forger through
`forgerHash`. -/
def topGameOver (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) (TopSessionSpec C request × Tsig.SignerState C))
    (B : TopForger HashSpec C) : OracleComp (unifSpec + hs) Bool := do
  let (out, st) ← (Tsig.scheme C hash).keyGen
  let (top, values) ← makeTop st.dealer
  let run : GameM hs C Tsig.Forgery := do
    let coalition ← corruptCoalition hash D
    simulateQ (gameImplOver hash forgerHash (answer values top)) (B.main ⟨out.publicKey, top, coalition⟩)
  let ((forgery, _), log) ← (run.run st).run
  Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)

/-- The monad of `topFlagGameOver`. -/
abbrev FlagOverM (hs : OracleSpec ι) (C : Committee) := StateT (Bool × Bool) (GameM hs C)

/-- The game handler records a hit whenever the forger queries a hidden dealer input. -/
def flagImplOver (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    (dealer : Tsig.Dealer C)
    (answer : Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C)) :
    QueryImpl ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)) (FlagOverM hs C) :=
  ((fun t => StateT.mk fun flags => (·, (flags.1 || decide (IsHiddenCall D dealer t), flags.2)) <$>
      (liftM (forgerHash t) : GameM hs C _)) : QueryImpl (unifSpec + HashSpec) (FlagOverM hs C)) +
    (((fun request => StateT.lift (staticOperators hash request)) :
        QueryImpl (Tsig.OperatorSpec C) (FlagOverM hs C)) +
      ((fun request => StateT.mk fun flags => StateT.mk fun st => do
        let ((value, bad), st) ← liftM (answer st request)
        pure ((value, (flags.1, flags.2 || bad)), st)) : QueryImpl (TopSessionSpec C) (FlagOverM hs C)))

/-- `topFlagGameWith` over each spec of hash calls, with the hash calls of the forger through
`forgerHash`. -/
def topFlagGameOver (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) : OracleComp (unifSpec + hs) (Bool × Bool × Bool) := do
  let (out, st) ← (Tsig.scheme C hash).keyGen
  let (top, values) ← makeTop st.dealer
  let run : FlagOverM hs C Tsig.Forgery := do
    let coalition ← StateT.lift (corruptCoalition hash D)
    simulateQ (flagImplOver hash D forgerHash st.dealer (answer values top))
      (B.main ⟨out.publicKey, top, coalition⟩)
  let (((forgery, hit, bound), _), log) ←
    ((run.run (decide (KeyCollision st.dealer), false)).run st).run
  let win ← Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)
  pure (win, hit, bound)

/-- `topForgeryGame` over each spec of hash calls. -/
def topForgeryGameOver (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    (B : TopForger HashSpec C) : OracleComp (unifSpec + hs) Bool :=
  topGameOver hash D forgerHash
    (fun dealer => (·, ()) <$> dealerTree hash dealer.publicParam dealer.seeds .top)
    (fun _ => topAnswerWith hash D (realTopPart hash) (realTopSearch hash)) B

/-- `partsFlagGame` over each spec of hash calls. -/
def partsFlagGameOver (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    (B : TopForger HashSpec C) : OracleComp (unifSpec + hs) (Bool × Bool × Bool) :=
  topFlagGameOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← samplePads
      pure (top, pads))
    (fun pads => topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash))
      (realTopSearch hash)) B

/-- `searchFlagGame` over each spec of hash calls. -/
def searchFlagGameOver (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    (B : TopForger HashSpec C) : OracleComp (unifSpec + hs) (Bool × Bool × Bool) :=
  topFlagGameOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← samplePads
      pure (top, pads))
    (fun pads => topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash))
      (dealerSearch hash)) B

/-- `rowsFlagGame` over each spec of hash calls. -/
def rowsFlagGameOver (spare : Bool)
    (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
    (B : TopForger HashSpec C) : OracleComp (unifSpec + hs) (Bool × Bool × Bool) :=
  topFlagGameOver hash D forgerHash
    (fun dealer => do
      let top ← dealerForgerTop hash spare dealer
      let pads ← samplePads
      pure (top, pads))
    (fun pads top => topFlagAnswerOver hash D (idealTopPart hash D pads (signatureTarget hash top))
      (dealerSearch hash) top) B

end Over

section Original

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)
  (B : TopForger HashSpec C)

/-- Forwarding the forger's queries to the byte oracle recovers the top forgery game. -/
theorem topForgeryGameOver_hashSpec :
    topForgeryGameOver hash D (fun t => liftM ((unifSpec + HashSpec).query t)) B =
      topForgeryGame hash D B := rfl

/-- Forwarding the forger's queries to the byte oracle recovers the game with simulated parts.
-/
theorem partsFlagGameOver_hashSpec :
    partsFlagGameOver hash D (fun t => liftM ((unifSpec + HashSpec).query t)) B =
      partsFlagGame hash D B := by
  unfold partsFlagGameOver partsFlagGame
  rfl

/-- Forwarding the forger's queries to the byte oracle recovers the game with simulated search.
-/
theorem searchFlagGameOver_hashSpec :
    searchFlagGameOver hash D (fun t => liftM ((unifSpec + HashSpec).query t)) B =
      searchFlagGame hash D B := by
  unfold searchFlagGameOver searchFlagGame
  rfl

/-- Forwarding the forger's queries to the byte oracle recovers the game with simulated rows. -/
theorem rowsFlagGameOver_hashSpec (spare : Bool) :
    rowsFlagGameOver hash D spare (fun t => liftM ((unifSpec + HashSpec).query t)) B =
      rowsFlagGame hash D spare B := by
  unfold rowsFlagGameOver rowsFlagGame
  rfl

end Original

section General

variable {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
  (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
  (hash : Tsig.Hash C m)

include map_pure map_bind

omit [LawfulMonad m] [LawfulMonad m'] in
private theorem chainRowAt_map (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer)
    (e : UInt32) (i : Fin V) :
    φ (chainRowAt hash publicParam seeds layer e i) =
      chainRowAt (Mpc.mapHash φ hash) publicParam seeds layer e i := by
  simp only [chainRowAt, map_bind, map_pure, F_map_monad φ map_pure map_bind, chainStep,
    th_map_monad φ map_pure map_bind]
  rfl

omit [LawfulMonad m] [LawfulMonad m'] in
/-- A monad map commutes with building the dealer tree when it maps the hash operations. -/
theorem dealerTree_map (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : Tree) :
    φ (dealerTree hash publicParam seeds tree) = dealerTree (Mpc.mapHash φ hash) publicParam seeds tree := by
  simp only [dealerTree, map_bind, map_pure, HashSig.ofFnInOrder_map_monad φ map_pure map_bind,
    chainRowAt_map φ map_pure map_bind, commitmentAt_map φ map_pure map_bind,
    F_map_monad φ map_pure map_bind, treeRoot_map_monad φ map_pure map_bind]
  rfl

end General

section Map

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂}
  (impl : QueryImpl (unifSpec + hs₁) (OracleComp (unifSpec + hs₂)))
  (hlift : ∀ {β : Type} (x : ProbComp β),
    simulateQ impl (liftM x : OracleComp (unifSpec + hs₁) β) = liftM x)
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs₁))) (D : Coalition C)

/-- Simulating an honest top part maps its hash queries into the target oracle. -/
theorem realTopPart_map (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (x : Tsig.Point) :
    simulateQ impl (realTopPart hash st i J b tree x) =
      realTopPart (Mpc.mapHash (simulateQ impl) hash) st i J b tree x :=
  eval_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl) hash _ _ _ _ _

/-- Simulating the honest top search maps its hash queries into the target oracle. -/
theorem realTopSearch_map (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (ρ : Digest) :
    simulateQ impl (realTopSearch hash st b tree ρ) =
      realTopSearch (Mpc.mapHash (simulateQ impl) hash) st b tree ρ :=
  topCodeword_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl) hash _ _ _ _

/-- Simulating the dealer's target maps its hash queries into the target oracle. -/
theorem dealerTarget_map (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (x : Tsig.Point) :
    simulateQ impl (dealerTarget hash st b tree x) =
      dealerTarget (Mpc.mapHash (simulateQ impl) hash) st b tree x :=
  F_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl) hash _ _

/-- Simulating the game handler maps its hash queries and operator answers into the target game.
-/
theorem gameImplOver_map (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs₁)))
    (answer : Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs₁) (TopSessionSpec C request × Tsig.SignerState C))
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain) :
    gameHom _ _ impl (gameImplOver hash forgerHash answer t) =
      gameImplOver (Mpc.mapHash (simulateQ impl) hash) (fun t => simulateQ impl (forgerHash t))
        (fun st request => simulateQ impl (answer st request)) t := by
  rcases t with t | request | request
  · exact gameHom_liftM impl _
  · exact staticOperators_map impl hash request
  · refine StateT.ext fun s => WriterT.ext _ _ ?_
    rw [run_gameHom]
    simp [gameImplOver, simulateQ_map]

end Map

end ThresholdLeanXmss.Dkg.TreeGeneration

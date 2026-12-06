module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.HybridCalls

/-!
# The lift of a game into another world of hash calls

A simulation `simulateQ ψ` is a map of monads.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open OracleComp OracleSpec

section Layers

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]

/-- A map of monads through a log with an append. -/
def writerHom (ω : Type) [EmptyCollection ω] [Append ω] (φ : m →ᵐ n) :
    WriterT ω m →ᵐ WriterT ω n where
  toFun _ x := WriterT.mk (φ x.run)
  toFun_pure' a := by
    apply WriterT.ext
    simp only [WriterT.run_mk, WriterT.run_pure', MonadHom.mmap_pure]
  toFun_bind' x y := by
    apply WriterT.ext
    simp only [WriterT.run_bind', WriterT.run_mk, MonadHom.mmap_bind, MonadHom.mmap_map]

variable {ι κ κ' : Type} {spec : OracleSpec.{0, 0} ι} {spec₁ : OracleSpec.{0, 0} κ}
  {spec₂ : OracleSpec.{0, 0} κ'}

/-- `simulateQ ψ` through the state and the log of a game. -/
def gameHom (S W : Type) [EmptyCollection W] [Append W] (ψ : QueryImpl spec₁ (OracleComp spec₂)) :
    StateT S (WriterT W (OracleComp spec₁)) →ᵐ StateT S (WriterT W (OracleComp spec₂)) :=
  StateT.mapHom (writerHom W (simulateQ' ψ))

/-- `simulateQ ψ` through the two states and the log of a game with flags. -/
def layersHom (F S W : Type) [EmptyCollection W] [Append W] (ψ : QueryImpl spec₁ (OracleComp spec₂)) :
    StateT F (StateT S (WriterT W (OracleComp spec₁))) →ᵐ
      StateT F (StateT S (WriterT W (OracleComp spec₂))) :=
  StateT.mapHom (gameHom S W ψ)

variable {F S W : Type} [EmptyCollection W] [Append W] (ψ : QueryImpl spec₁ (OracleComp spec₂))

/-- Running the mapped game simulates the original computation with its output, state and log.
-/
theorem run_gameHom {α : Type} (x : StateT S (WriterT W (OracleComp spec₁)) α) (s : S) :
    ((gameHom S W ψ x).run s).run = simulateQ ψ (x.run s).run := rfl

/-- Running the mapped flag game also carries the flags through the original computation. -/
theorem run_layersHom {α : Type} (x : StateT F (StateT S (WriterT W (OracleComp spec₁))) α)
    (f : F) (s : S) :
    (((layersHom F S W ψ x).run f).run s).run = simulateQ ψ ((x.run f).run s).run := rfl

end Layers

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

section General

variable {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
  (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
  (hash : Tsig.Hash C m)

include map_pure map_bind

omit [LawfulMonad m] [LawfulMonad m'] in
/-- A monad map commutes with the randomizer commitment. -/
theorem commitmentAt_map (publicParam : PublicParam) (layer : Layer) (e : UInt32) (ρ : Digest) :
    φ (commitmentAt hash publicParam layer e ρ) = commitmentAt (Mpc.mapHash φ hash) publicParam layer e ρ := by
  simp only [commitmentAt, map_bind, map_pure]
  rfl

/-- A monad map commutes with the second round when it maps the hash, parts and search. -/
theorem topSignRound2_map (evalPart : Tsig.Point → m Digest)
    (search : Digest → m (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) :
    φ (topSignRound2 hash evalPart search publicParam J i top b parts) =
      topSignRound2 (Mpc.mapHash φ hash) (fun x => φ (evalPart x)) (fun ρ => φ (search ρ))
        publicParam J i top b parts := by
  simp only [topSignRound2, map_bind, commitmentAt_map φ map_pure map_bind]
  refine bind_congr fun own => bind_congr fun c => ?_
  split
  · exact map_pure _
  · simp only [map_bind]
    refine bind_congr fun found => ?_
    rcases found with _ | ⟨_, x⟩
    · exact map_pure _
    · simp only [map_bind, map_pure, HashSig.ofFnInOrder_map_monad φ map_pure map_bind]
      congr 2
      funext l
      split
      · rw [HashSig.map_monad_map φ map_pure map_bind]
      · exact map_pure _

omit [LawfulMonad m] [LawfulMonad m'] in
/-- A monad map commutes with computing the coalition's signing parts. -/
theorem coalitionParts_map (D : Coalition C) (corrupt : C.Party → Option (Tsig.Keys C))
    (J : C.Quorum) (root : Digest) (x : Tsig.Point) :
    φ (coalitionParts hash D corrupt J root x) = coalitionParts (Mpc.mapHash φ hash) D corrupt J root x := by
  simp only [coalitionParts, mapM_map_monad φ map_pure map_bind]
  congr 1
  funext j
  split
  · exact eval_map_monad φ map_pure map_bind hash _ _ _ _ _
  · exact map_pure _

omit [LawfulMonad m] [LawfulMonad m'] in
private theorem topSimulatedPart_map (D : Coalition C) (corrupt : C.Party → Option (Tsig.Keys C))
    (J : C.Quorum) (root : Digest) (pad : C.Party → Digest) (target : Digest) (i : C.Party)
    (x : Tsig.Point) :
    φ (topSimulatedPart hash D corrupt J root pad target i x) =
      topSimulatedPart (Mpc.mapHash φ hash) D corrupt J root pad target i x := by
  unfold topSimulatedPart
  split
  · exact map_pure _
  · split
    · simp only [map_bind, map_pure, coalitionParts_map φ map_pure map_bind]
    · exact map_pure _

end General

section Sim

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂}
  (impl : QueryImpl (unifSpec + hs₁) (OracleComp (unifSpec + hs₂)))
  (hlift : ∀ {β : Type} (x : ProbComp β),
    simulateQ impl (liftM x : OracleComp (unifSpec + hs₁) β) = liftM x)
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs₁)))

/-- An oracle simulation that preserves coins preserves pad sampling. -/
theorem samplePads_map (hlift : ∀ {β : Type} (x : ProbComp β),
      simulateQ impl (liftM x : OracleComp (unifSpec + hs₁) β) = liftM x) :
    simulateQ impl (samplePads (C := C) (hs := hs₁)) = samplePads := by
  simp only [samplePads, simulateQ_map, hlift]

private theorem forgerTop_map (publicParam : PublicParam) (top : Tsig.TopTree)
    (first second : Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) (ρ : Fin (2 ^ LAYER_HEIGHT) → Digest) :
    simulateQ impl (forgerTop hash publicParam top first second ρ) =
      forgerTop (Mpc.mapHash (simulateQ impl) hash) publicParam top first second ρ := by
  simp only [forgerTop, simulateQ_bind, simulateQ_pure,
    HashSig.ofFnInOrder_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl),
    commitmentAt_map (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]

include hlift in
/-- A coin-preserving simulation commutes with constructing the forger's top tree. -/
theorem dealerForgerTop_map (spare : Bool) (dealer : Tsig.Dealer C) :
    simulateQ impl (dealerForgerTop hash spare dealer) =
      dealerForgerTop (Mpc.mapHash (simulateQ impl) hash) spare dealer := by
  cases spare <;>
  simp only [dealerForgerTop, simulateQ_bind, simulateQ_pure, hlift, forgerTop_map impl hash,
    Bool.false_eq_true, ↓reduceIte,
    HashSig.ofFnInOrder_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl),
    F_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl),
    bottomTree_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)] <;>
  rfl

private theorem operatorOracle_map (request : Tsig.Request C) :
    gameHom (Tsig.SignerState C) (QueryLog (Tsig.OperatorSpec C)) impl
        (Tsig.operatorOracle (Tsig.scheme C hash) request) =
      Tsig.operatorOracle (Tsig.scheme C (Mpc.mapHash (simulateQ impl) hash)) request := by
  refine StateT.ext fun st => WriterT.ext _ _ ?_
  rw [run_gameHom]
  simp only [Tsig.operatorOracle, StateT.run_mk, WriterT.run_mk, simulateQ_map, Tsig.scheme,
    answer_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]
  rfl

/-- Oracle simulation commutes with answering ordinary requests under static corruption. -/
theorem staticOperators_map (request : Tsig.Request C) :
    gameHom (Tsig.SignerState C) (QueryLog (Tsig.OperatorSpec C)) impl
        (staticOperators hash request) =
      staticOperators (Mpc.mapHash (simulateQ impl) hash) request := by
  rcases request with i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩
  · exact MonadHom.mmap_pure _ _
  all_goals exact operatorOracle_map impl hash _

/-- Oracle simulation commutes with reading the coalition's keys. -/
theorem corruptCoalition_map (D : Coalition C) :
    gameHom (Tsig.SignerState C) (QueryLog (Tsig.OperatorSpec C)) impl (corruptCoalition hash D) =
      corruptCoalition (Mpc.mapHash (simulateQ impl) hash) D := by
  unfold corruptCoalition
  rw [MonadHom.mmap_bind]
  rw [mapM_map_monad (fun x => gameHom (Tsig.SignerState C) (QueryLog (Tsig.OperatorSpec C)) impl x)
    (fun b => MonadHom.mmap_pure _ b) (fun x f => MonadHom.mmap_bind _ x f)]
  congr 1
  congr 1
  funext i
  refine (MonadHom.mmap_ite (gameHom _ _ impl) _ _ _).trans ?_
  by_cases h : i ∈ D.1
  · exact (ite_eq_left_of_eq_true _ _ (eq_true h)).trans ((operatorOracle_map impl hash _).trans
      (ite_eq_left_of_eq_true _ _ (eq_true h)).symm)
  · exact (ite_eq_right_of_eq_false _ _ (eq_false h)).trans ((MonadHom.mmap_pure _ none).trans
      (ite_eq_right_of_eq_false _ _ (eq_false h)).symm)

/-- Oracle simulation commutes with the dealer game's forgery test. -/
theorem checkForgery_map (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (y : Tsig.Forgery × QueryLog (Tsig.OperatorSpec C)) :
    simulateQ impl (Tsig.checkForgery (Tsig.scheme C hash) out st y) =
      Tsig.checkForgery (Tsig.scheme C (Mpc.mapHash (simulateQ impl) hash)) out st y := by
  simp only [Tsig.checkForgery, Tsig.scheme, simulateQ_bind,
    verifyWith_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]
  refine bind_congr fun verified => ?_
  split
  · rfl
  · simp only [simulateQ_bind, simulateQ_pure,
      honestSignature_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]
    rfl

/-- Simulating the signature target maps its hash calls into the target oracle. -/
theorem signatureTarget_map (top : GenTree) (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (x : Tsig.Point) :
    simulateQ impl (signatureTarget hash top st b tree x) =
      signatureTarget (Mpc.mapHash (simulateQ impl) hash) top st b tree x := by
  cases x with
  | randomizer layer e =>
      exact F_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl) hash _ _
  | chain _ _ l mu => rfl

/-- Simulating the dealer search maps its hash calls into the target oracle. -/
theorem dealerSearch_map (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree)
    (ρ' : Digest) :
    simulateQ impl (dealerSearch hash st b tree ρ') =
      dealerSearch (Mpc.mapHash (simulateQ impl) hash) st b tree ρ' := by
  simp only [dealerSearch, simulateQ_bind,
    F_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]
  refine bind_congr fun ρ => ?_
  split
  · simp only [simulateQ_bind, simulateQ_pure, messageDigest,
      th_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]
    rfl
  · rfl

/-- Simulating an ideal part maps its target and hash calls into the target oracle. -/
theorem idealTopPart_map (D : Coalition C) (pads : CellPadIndex C → Digest)
    (target : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Tsig.Point →
      OracleComp (unifSpec + hs₁) Digest)
    (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (x : Tsig.Point) :
    simulateQ impl (idealTopPart hash D pads target st i J b tree x) =
      idealTopPart (Mpc.mapHash (simulateQ impl) hash) D pads
        (fun st b tree x => simulateQ impl (target st b tree x)) st i J b tree x := by
  simp only [idealTopPart, simulateQ_bind,
    topSimulatedPart_map (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]

/-- Simulating a top session answer maps its hash, parts and search into the target oracle. -/
theorem topAnswerWith_map (D : Coalition C)
    (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Tsig.Point → OracleComp (unifSpec + hs₁) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + hs₁) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    simulateQ impl (topAnswerWith hash D evalPart search top st request) =
      topAnswerWith (Mpc.mapHash (simulateQ impl) hash) D
        (fun st i J b tree x => simulateQ impl (evalPart st i J b tree x))
        (fun st b tree ρ => simulateQ impl (search st b tree ρ)) top st request := by
  cases request with
  | round1 i J b =>
      simp only [topAnswerWith]
      split
      · rfl
      · simp only [simulateQ_bind,
          bottomOnce_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]
        refine bind_congr fun r => ?_
        rcases r with ⟨_ | tree, st⟩
        · rfl
        · simp only [simulateQ_bind, simulateQ_pure]
  | round2 i J b parts =>
      simp only [topAnswerWith]
      split
      · rfl
      · simp only [simulateQ_bind,
          bottomOnce_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]
        refine bind_congr fun r => ?_
        rcases r with ⟨_ | tree, st⟩
        · rfl
        · simp only [simulateQ_bind, simulateQ_pure,
            topSignRound2_map (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl)]

end Sim

end ThresholdLeanXmss.Dkg.TreeGeneration

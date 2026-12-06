module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Games
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Named

/-!
# Dealer draws and continuations of the top signing games

Each game draws the public parameter, term seeds and pair keys before running its body.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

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
  (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))

/-- The rest of `topGameOver` after the key generation, on its output `out` and `st`. -/
def topRunOver {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) (TopSessionSpec C request × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    OracleComp (unifSpec + hs) Bool := do
  let (top, values) ← makeTop st.dealer
  let run : GameM hs C Tsig.Forgery := do
    let coalition ← corruptCoalition hash D
    simulateQ (gameImplOver hash forgerHash (answer values top)) (B.main ⟨out.publicKey, top, coalition⟩)
  let ((forgery, _), log) ← (run.run st).run
  Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)

/-- The rest of `topFlagGameOver` after the key generation, on its output `out` and `st`. -/
def topFlagRunOver {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    OracleComp (unifSpec + hs) (Bool × Bool × Bool) := do
  let (top, values) ← makeTop st.dealer
  let run : FlagOverM hs C Tsig.Forgery := do
    let coalition ← StateT.lift (corruptCoalition hash D)
    simulateQ (flagImplOver hash D forgerHash st.dealer (answer values top))
      (B.main ⟨out.publicKey, top, coalition⟩)
  let (((forgery, hit, bound), _), log) ←
    ((run.run (decide (KeyCollision st.dealer), false)).run st).run
  let win ← Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)
  pure (win, hit, bound)

/-- After the dealer draws its keys, the game builds the top tree and runs the forger on this
dealer. -/
def topBodyOver {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) (TopSessionSpec C request × Tsig.SignerState C))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) : OracleComp (unifSpec + hs) Bool := do
  let top ← Tsig.topTree hash (Tsig.lanes2 publicParam) seeds
  topRunOver hash D forgerHash makeTop answer B ⟨⟨top.root, Tsig.lanes2 publicParam⟩, top⟩
    ⟨⟨Tsig.lanes2 publicParam, seeds, pairKeys, top⟩, ∅, fun _ => none, fun _ => none⟩

/-- The rest of `topFlagGameOver` after the draws of the dealer. -/
def topFlagBodyOver {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) : OracleComp (unifSpec + hs) (Bool × Bool × Bool) := do
  let top ← Tsig.topTree hash (Tsig.lanes2 publicParam) seeds
  topFlagRunOver hash D forgerHash makeTop answer B ⟨⟨top.root, Tsig.lanes2 publicParam⟩, top⟩
    ⟨⟨Tsig.lanes2 publicParam, seeds, pairKeys, top⟩, ∅, fun _ => none, fun _ => none⟩

private theorem topGameOver_eq_body {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) (TopSessionSpec C request × Tsig.SignerState C))
    (B : TopForger HashSpec C) :
    topGameOver hash D forgerHash makeTop answer B =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun publicParam =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun seeds =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun pairKeys =>
      topBodyOver hash D forgerHash makeTop answer B publicParam (fun T => Tsig.lanes4 (seeds T))
        (fun p => Tsig.lanes4 (pairKeys p)) := by
  simp only [topGameOver, topBodyOver, topRunOver, Tsig.scheme, Tsig.dealerKeyGen, bind_assoc,
    pure_bind]

private theorem topFlagGameOver_eq_body {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) :
    topFlagGameOver hash D forgerHash makeTop answer B =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun publicParam =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun seeds =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun pairKeys =>
      topFlagBodyOver hash D forgerHash makeTop answer B publicParam (fun T => Tsig.lanes4 (seeds T))
        (fun p => Tsig.lanes4 (pairKeys p)) := by
  simp only [topFlagGameOver, topFlagBodyOver, topFlagRunOver, Tsig.scheme, Tsig.dealerKeyGen,
    bind_assoc, pure_bind]

/-- `topForgeryGame` after the draws of the dealer. -/
def forgeryBodyOver (B : TopForger HashSpec C) :=
  topBodyOver hash D forgerHash
    (fun dealer => (·, ()) <$> dealerTree hash dealer.publicParam dealer.seeds .top)
    (fun _ => topAnswerWith hash D (realTopPart hash) (realTopSearch hash)) B

/-- `partsFlagGame` after the draws of the dealer. -/
def partsBodyOver (B : TopForger HashSpec C) :=
  topFlagBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← samplePads
      pure (top, pads))
    (fun pads => topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash))
      (realTopSearch hash)) B

/-- `searchFlagGame` after the draws of the dealer. -/
def searchBodyOver (B : TopForger HashSpec C) :=
  topFlagBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← samplePads
      pure (top, pads))
    (fun pads => topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash))
      (dealerSearch hash)) B

/-- `rowsFlagGame` after the draws of the dealer. -/
def rowsBodyOver (spare : Bool) (B : TopForger HashSpec C) :=
  topFlagBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerForgerTop hash spare dealer
      let pads ← samplePads
      pure (top, pads))
    (fun pads top => topFlagAnswerOver hash D (idealTopPart hash D pads (signatureTarget hash top))
      (dealerSearch hash) top) B

end Over

section Map

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂}
  (impl : QueryImpl (unifSpec + hs₁) (OracleComp (unifSpec + hs₂)))
  (hlift : ∀ {β : Type} (x : ProbComp β),
    simulateQ impl (liftM x : OracleComp (unifSpec + hs₁) β) = liftM x)
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs₁))) (D : Coalition C)
  (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs₁)))

private theorem topRunOver_map {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs₁) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs₁) (TopSessionSpec C request × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    simulateQ impl (topRunOver hash D forgerHash makeTop answer B out st) =
      topRunOver (Mpc.mapHash (simulateQ impl) hash) D (fun t => simulateQ impl (forgerHash t))
        (fun dealer => simulateQ impl (makeTop dealer))
        (fun values top st request => simulateQ impl (answer values top st request)) B out st := by
  unfold topRunOver
  rw [simulateQ_bind]
  refine bind_congr fun topValues => ?_
  obtain ⟨top, values⟩ := topValues
  dsimp only
  rw [simulateQ_bind, ← run_gameHom, MonadHom.mmap_bind, corruptCoalition_map]
  have himpl : (fun t => gameHom _ _ impl (gameImplOver hash forgerHash (answer values top) t)) =
      gameImplOver (Mpc.mapHash (simulateQ impl) hash) (fun t => simulateQ impl (forgerHash t))
        (fun st request => simulateQ impl (answer values top st request)) :=
    funext fun t => gameImplOver_map impl hash forgerHash _ t
  simp only [simulateQ_natural, himpl]
  refine bind_congr fun p => ?_
  rcases p with ⟨⟨forgery, st'⟩, log⟩
  exact checkForgery_map impl hash _ _ _

private theorem topBodyOver_map {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs₁) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs₁) (TopSessionSpec C request × Tsig.SignerState C))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) :
    simulateQ impl (topBodyOver hash D forgerHash makeTop answer B publicParam seeds pairKeys) =
      topBodyOver (Mpc.mapHash (simulateQ impl) hash) D (fun t => simulateQ impl (forgerHash t))
        (fun dealer => simulateQ impl (makeTop dealer))
        (fun values top st request => simulateQ impl (answer values top st request)) B
        publicParam seeds pairKeys := by
  simp only [topBodyOver, simulateQ_bind,
    topTree_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl), topRunOver_map]
  rfl

variable (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
  (pairKeys : C.Pair → Seed)

private theorem forgeryBodyOver_map :
    simulateQ impl (forgeryBodyOver hash D forgerHash B publicParam seeds pairKeys) =
      forgeryBodyOver (Mpc.mapHash (simulateQ impl) hash) D (fun t => simulateQ impl (forgerHash t)) B
        publicParam seeds pairKeys := by
  simp only [forgeryBodyOver, topBodyOver_map, simulateQ_map,
    dealerTree_map (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl),
    topAnswerWith_map, realTopPart_map, realTopSearch_map]

end Map

section Original

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)
  (B : TopForger HashSpec C)

/-- The top forgery game draws dealer keys before it runs the real signing body. -/
theorem topForgeryGame_eq_body :
    topForgeryGame hash D B =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun publicParam =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun seeds =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pairKeys =>
      forgeryBodyOver hash D (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam (fun T => Tsig.lanes4 (seeds T))
        (fun p => Tsig.lanes4 (pairKeys p)) := by
  rw [← topForgeryGameOver_hashSpec]
  exact topGameOver_eq_body _ _ _ _ _ _

/-- The parts game draws dealer keys before it runs the body with simulated parts. -/
theorem partsFlagGame_eq_body :
    partsFlagGame hash D B =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun publicParam =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun seeds =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pairKeys =>
      partsBodyOver hash D (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam (fun T => Tsig.lanes4 (seeds T))
        (fun p => Tsig.lanes4 (pairKeys p)) := by
  rw [← partsFlagGameOver_hashSpec]
  exact topFlagGameOver_eq_body _ _ _ _ _ _

/-- The search game draws dealer keys before it runs the body with simulated search. -/
theorem searchFlagGame_eq_body :
    searchFlagGame hash D B =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun publicParam =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun seeds =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pairKeys =>
      searchBodyOver hash D (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam (fun T => Tsig.lanes4 (seeds T))
        (fun p => Tsig.lanes4 (pairKeys p)) := by
  rw [← searchFlagGameOver_hashSpec]
  exact topFlagGameOver_eq_body _ _ _ _ _ _

/-- The rows game draws dealer keys before it runs the body with simulated rows. -/
theorem rowsFlagGame_eq_body (spare : Bool) :
    rowsFlagGame hash D spare B =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun publicParam =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun seeds =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pairKeys =>
      rowsBodyOver hash D (fun t => liftM ((unifSpec + HashSpec).query t)) spare B publicParam (fun T => Tsig.lanes4 (seeds T))
        (fun p => Tsig.lanes4 (pairKeys p)) := by
  rw [← rowsFlagGameOver_hashSpec]
  exact topFlagGameOver_eq_body _ _ _ _ _ _

end Original

section Named

variable (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed) (B : TopForger HashSpec C)
  (publicParam : BitVec 128) (w v : SeedPriv C)

private theorem forgerOver_named :
    (fun t => simulateQ (deriveNamedOverImpl (topEnc D v)) (forgerOver (X := TopX C D) t)) =
      (fun t => liftM ((unifSpec + HashSpec).query t)) :=
  funext fun t => simulateQ_deriveNamedOverImpl_forgerOver (topEnc D v) t

/-- On the hidden private values, the named forgery body equals the body on placeholders with
the relabelled hash. -/
theorem namedForgeryBody_eq :
    simulateQ (deriveNamedImpl (topEnc D v)) (simulateQ deriveOverImpl
        (forgeryBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)) =
      forgeryBodyOver (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair := by
  rw [← QueryImpl.simulateQ_compose, ← deriveNamedOverImpl, forgeryBodyOver_map, mapHash_namedOver,
    forgerOver_named]

end Named

section Split

open EthLib.Cryptography.SufCma (runIn)

variable (D : Coalition C)

/-- A game that is the draws of the dealer and a body is the draw of the parameter, of the open
values of one draw and of the hidden values of an independent draw, and the body on the merged
keys. -/
theorem prEvent_split_of_eq_body {α : Type} (game : OracleComp (unifSpec + HashSpec) α)
    (body : BitVec 128 → (C.Term → Seed) → (C.Pair → Seed) → OracleComp (unifSpec + HashSpec) α)
    (hgame : game =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun publicParam =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun seeds =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pairKeys =>
      body publicParam (fun T => Tsig.lanes4 (seeds T)) (fun p => Tsig.lanes4 (pairKeys p)))
    (cache : HashSpec.QueryCache) (E : α → Prop) :
    Pr{let z ← runIn (lazyFrom cache) game}[E z] =
      Pr{let z ← ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= fun w =>
        samplePriv (C := C) >>= fun v => (simulateQ HashSpec.romImpl (body publicParam
          (mergePriv D w v).term (mergePriv D w v).pair)).run' cache)}[E z] := by
  let rest : BitVec 128 → SeedPriv C → ProbComp Prop := fun publicParam m =>
    (fun z => E z) <$> (simulateQ HashSpec.romImpl (body publicParam m.term m.pair)).run' cache
  have hl : Pr{let z ← runIn (lazyFrom cache) game}[E z] =
      prEvent ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= rest publicParam) := by
    have hrun : runIn (lazyFrom cache) game =
        (simulateQ HashSpec.romImpl game).run' cache := rfl
    rw [hrun, hgame, simulateQ_bind, roSim.run'_liftM_bind]
    simp only [rest, samplePriv, sampleSeeds, samplePairKeys, bind_map_left, bind_assoc, prEvent_norm]
    refine prEvent_bind_congr_of_support _ _ _ fun publicParam _ => ?_
    rw [OracleComp.prEvent_bind_const, simulateQ_bind, roSim.run'_liftM_bind]
    simp only [prEvent_norm]
    refine prEvent_bind_congr_of_support _ _ _ fun seeds _ => ?_
    rw [simulateQ_bind, roSim.run'_liftM_bind]
    simp only [prEvent_norm]
  have hr : Pr{let z ← ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= fun w =>
        samplePriv (C := C) >>= fun v => (simulateQ HashSpec.romImpl (body publicParam
          (mergePriv D w v).term (mergePriv D w v).pair)).run' cache)}[E z] =
      prEvent ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= fun w =>
        samplePriv (C := C) >>= fun v => rest publicParam (mergePriv D w v)) := by
    simp only [rest, prEvent_norm]
  rw [hl, hr]
  refine prEvent_bind_congr_of_support _ _ _ fun publicParam _ => ?_
  have h := (EvalDistEq.bind_left (mergePriv_evalDistEq D) (rest publicParam)).prEvent_eq id
  simpa only [prEvent_norm, id_map, id_map', id_eq, bind_assoc, pure_bind] using h.symm

end Split

end ThresholdLeanXmss.Dkg.TreeGeneration

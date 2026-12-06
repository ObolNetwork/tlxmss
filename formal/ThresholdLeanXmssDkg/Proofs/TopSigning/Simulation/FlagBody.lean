module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.FlagCalls

/-!
# The lift of the three flag games

`flagCallBodyOver` is the body of a flag game with the top tree and the list of the hash calls of
the forger as its output, and the flags are a function of it (`topFlagBodyOver_eq_map`).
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

/-- The body of a flag game with the top tree, the win, the list of the hash calls of the forger
and the binding flag as its output. -/
def flagCallBodyOver {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) :
    OracleComp (unifSpec + hs) (Tsig.TopTree × Bool × List (unifSpec + HashSpec).Domain × Bool) := do
  let top ← Tsig.topTree hash (Tsig.lanes2 publicParam) seeds
  let r ← flagCallRunOver hash D forgerHash makeTop answer B ⟨⟨top.root, Tsig.lanes2 publicParam⟩, top⟩
    ⟨⟨Tsig.lanes2 publicParam, seeds, pairKeys, top⟩, ∅, fun _ => none, fun _ => none⟩
  pure (top, r)

private theorem topFlagBodyOver_eq_map {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) :
    topFlagBodyOver hash D forgerHash makeTop answer B publicParam seeds pairKeys =
      (fun y => callFlags D ⟨Tsig.lanes2 publicParam, seeds, pairKeys, y.1⟩ y.2) <$>
        flagCallBodyOver hash D forgerHash makeTop answer B publicParam seeds pairKeys := by
  unfold topFlagBodyOver flagCallBodyOver
  simp only [map_bind, map_pure]
  refine bind_congr fun top => ?_
  rw [topFlagRunOver_eq_map, bind_pure_comp]

end Over

section Map

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂}
  (impl : QueryImpl (unifSpec + hs₁) (OracleComp (unifSpec + hs₂)))
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs₁))) (D : Coalition C)
  (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs₁)))

/-- A coin-preserving oracle simulation commutes with the body that records flags and calls. -/
theorem flagCallBodyOver_map {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs₁) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs₁) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) :
    simulateQ impl (flagCallBodyOver hash D forgerHash makeTop answer B publicParam seeds pairKeys) =
      flagCallBodyOver (Mpc.mapHash (simulateQ impl) hash) D (fun t => simulateQ impl (forgerHash t))
        (fun dealer => simulateQ impl (makeTop dealer))
        (fun values top st request => simulateQ impl (answer values top st request)) B
        publicParam seeds pairKeys := by
  simp only [flagCallBodyOver, simulateQ_bind, simulateQ_pure,
    topTree_map_monad (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl),
    flagCallRunOver_map]
  rfl

end Map

section Place

variable {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}
  (v : SeedPriv C)

/-- The body of a flag game on the merged keys is the body on the placeholders with the hash calls
after the map of the placeholders, when the top tree and the operators of the top sessions read
the dealer the same way. -/
private theorem flagCallBodyOver_placePriv (hu : TopPlaceholders D w u)
    (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + HashSpec))) {α : Type}
    (makeTop makeTop' : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer answer' : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (hmake : ∀ dealer, makeTop (relabelDealer (topPlaceMap D u v) dealer) = makeTop' dealer)
    (hanswer : ∀ values top st request, answer values top (relabelSigner (topPlaceMap D u v) st) request =
      Prod.map id (relabelSigner (topPlaceMap D u v)) <$> answer' values top st request)
    (B : TopForger HashSpec C) (publicParam : BitVec 128) :
    flagCallBodyOver (Tsig.romHash C) D forgerHash makeTop answer B publicParam (mergePriv D w v).term
        (mergePriv D w v).pair =
      flagCallBodyOver (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D forgerHash makeTop' answer'
        B publicParam (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair := by
  unfold flagCallBodyOver
  rw [← topTree_placePriv v hu]
  refine bind_congr fun top => ?_
  let placeDealer : Tsig.Dealer C := ⟨Tsig.lanes2 publicParam, (mergePriv D w (placePriv D u)).term,
    (mergePriv D w (placePriv D u)).pair, top⟩
  have hstate : (⟨⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩, ∅,
      fun _ => none, fun _ => none⟩ : Tsig.SignerState C) =
      relabelSigner (topPlaceMap D u v) ⟨placeDealer, ∅, fun _ => none, fun _ => none⟩ := by
    simp only [relabelSigner, placeDealer, relabelDealer_placePriv v hu]
  have hzero : topPlaceMap D u v zeroSeed = zeroSeed := topPlaceMap_of_forall_ne D u v hu.2.2
  have hfix : ∀ i ∈ D.1, relabelKeys (topPlaceMap D u v) (placeDealer.keys i) = placeDealer.keys i :=
    fun i hi => relabelKeys_placePriv_of_mem v hu (Tsig.lanes2 publicParam) top hi
  rw [hstate, flagCallRunOver_relabelSigner (topPlaceMap D u v) (Tsig.romHash C) D forgerHash hzero
    _ _ _ _ hmake hanswer B _ ⟨placeDealer, ∅, fun _ => none, fun _ => none⟩ hfix]

end Place

section Games

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
  (B : TopForger HashSpec C)

/-- `partsFlagGame` after the draws of the dealer, with the list of the hash calls of the forger. -/
def partsCallBodyOver :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← samplePads
      pure (top, pads))
    (fun pads => topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash))
      (realTopSearch hash)) B

/-- `searchFlagGame` after the draws of the dealer, with the list of the hash calls of the forger. -/
def searchCallBodyOver :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← samplePads
      pure (top, pads))
    (fun pads => topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash))
      (dealerSearch hash)) B

/-- `rowsFlagGame` after the draws of the dealer, with the list of the hash calls of the forger. -/
def rowsCallBodyOver (spare : Bool) :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerForgerTop hash spare dealer
      let pads ← samplePads
      pure (top, pads))
    (fun pads top => topFlagAnswerOver hash D (idealTopPart hash D pads (signatureTarget hash top))
      (dealerSearch hash) top) B

variable (publicParam : BitVec 128) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)

private theorem partsBodyOver_eq_map :
    partsBodyOver hash D forgerHash B publicParam seeds pairKeys =
      (fun y => callFlags D ⟨Tsig.lanes2 publicParam, seeds, pairKeys, y.1⟩ y.2) <$>
        partsCallBodyOver hash D forgerHash B publicParam seeds pairKeys :=
  topFlagBodyOver_eq_map _ _ _ _ _ _ _ _ _

private theorem searchBodyOver_eq_map :
    searchBodyOver hash D forgerHash B publicParam seeds pairKeys =
      (fun y => callFlags D ⟨Tsig.lanes2 publicParam, seeds, pairKeys, y.1⟩ y.2) <$>
        searchCallBodyOver hash D forgerHash B publicParam seeds pairKeys :=
  topFlagBodyOver_eq_map _ _ _ _ _ _ _ _ _

private theorem rowsBodyOver_eq_map (spare : Bool) :
    rowsBodyOver hash D forgerHash spare B publicParam seeds pairKeys =
      (fun y => callFlags D ⟨Tsig.lanes2 publicParam, seeds, pairKeys, y.1⟩ y.2) <$>
        rowsCallBodyOver hash D forgerHash B spare publicParam seeds pairKeys :=
  topFlagBodyOver_eq_map _ _ _ _ _ _ _ _ _

end Games

section GamesMap

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂}
  (impl : QueryImpl (unifSpec + hs₁) (OracleComp (unifSpec + hs₂)))
  (hlift : ∀ {β : Type} (x : ProbComp β),
    simulateQ impl (liftM x : OracleComp (unifSpec + hs₁) β) = liftM x)
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs₁))) (D : Coalition C)
  (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs₁)))
  (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
  (pairKeys : C.Pair → Seed)

include hlift in
private theorem partsCallBodyOver_map :
    simulateQ impl (partsCallBodyOver hash D forgerHash B publicParam seeds pairKeys) =
      partsCallBodyOver (Mpc.mapHash (simulateQ impl) hash) D (fun t => simulateQ impl (forgerHash t)) B
        publicParam seeds pairKeys := by
  simp only [partsCallBodyOver, flagCallBodyOver_map, simulateQ_bind, simulateQ_pure,
    dealerTree_map (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl),
    samplePads_map impl hlift, topFlagAnswerOver_map, idealTopPart_map, dealerTarget_map,
    realTopSearch_map]

include hlift in
private theorem searchCallBodyOver_map :
    simulateQ impl (searchCallBodyOver hash D forgerHash B publicParam seeds pairKeys) =
      searchCallBodyOver (Mpc.mapHash (simulateQ impl) hash) D (fun t => simulateQ impl (forgerHash t)) B
        publicParam seeds pairKeys := by
  simp only [searchCallBodyOver, flagCallBodyOver_map, simulateQ_bind, simulateQ_pure,
    dealerTree_map (simulateQ impl) (simulateQ_pure impl) (simulateQ_bind impl),
    samplePads_map impl hlift, topFlagAnswerOver_map, idealTopPart_map, dealerTarget_map,
    dealerSearch_map]

include hlift in
private theorem rowsCallBodyOver_map (spare : Bool) :
    simulateQ impl (rowsCallBodyOver hash D forgerHash B spare publicParam seeds pairKeys) =
      rowsCallBodyOver (Mpc.mapHash (simulateQ impl) hash) D (fun t => simulateQ impl (forgerHash t)) B
        spare publicParam seeds pairKeys := by
  simp only [rowsCallBodyOver, flagCallBodyOver_map, simulateQ_bind, simulateQ_pure,
    dealerForgerTop_map impl hlift, samplePads_map impl hlift, topFlagAnswerOver_map,
    idealTopPart_map, signatureTarget_map, dealerSearch_map]

end GamesMap

section GamesRelabel

variable (σ : Seed → Seed) (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)

private theorem idealTopPart_dealerTarget_relabelSigner (hzero : σ zeroSeed = zeroSeed)
    (pads : CellPadIndex C → Digest) (st : Tsig.SignerState C) :
    idealTopPart hash D pads (dealerTarget hash) (relabelSigner σ st) =
      idealTopPart (relabelTsig σ hash) D pads (dealerTarget (relabelTsig σ hash)) st := by
  funext i J b tree x
  simp only [idealTopPart, topSimulatedPart_relabelTsig]
  rw [show (relabelSigner σ st).dealer = relabelDealer σ st.dealer from rfl,
    coalitionKeys_relabelDealer σ hzero]
  rfl

private theorem partsAnswer_relabelSigner (hzero : σ zeroSeed = zeroSeed) (pads : CellPadIndex C → Digest)
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash)) (realTopSearch hash) top
        (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$> topFlagAnswerOver (relabelTsig σ hash) D
        (idealTopPart (relabelTsig σ hash) D pads (dealerTarget (relabelTsig σ hash)))
        (realTopSearch (relabelTsig σ hash)) top st request := by
  rw [topFlagAnswerOver_hashSpec, topFlagAnswerOver_hashSpec]
  exact topFlagAnswerWith_relabelSigner σ hash D _ _ _ _
    (idealTopPart_dealerTarget_relabelSigner σ hash D hzero pads)
    (realTopSearch_relabelSigner σ hash) top st request

private theorem searchAnswer_relabelSigner (hzero : σ zeroSeed = zeroSeed) (pads : CellPadIndex C → Digest)
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash)) (dealerSearch hash) top
        (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$> topFlagAnswerOver (relabelTsig σ hash) D
        (idealTopPart (relabelTsig σ hash) D pads (dealerTarget (relabelTsig σ hash)))
        (dealerSearch (relabelTsig σ hash)) top st request := by
  rw [topFlagAnswerOver_hashSpec, topFlagAnswerOver_hashSpec]
  exact topFlagAnswerWith_relabelSigner σ hash D _ _ _ _
    (idealTopPart_dealerTarget_relabelSigner σ hash D hzero pads)
    (dealerSearch_relabelSigner σ hash) top st request

private theorem rowsAnswerOver_relabelSigner (hzero : σ zeroSeed = zeroSeed) (pads : CellPadIndex C → Digest)
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    topFlagAnswerOver hash D (idealTopPart hash D pads (signatureTarget hash top)) (dealerSearch hash)
        top (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$> topFlagAnswerOver (relabelTsig σ hash) D
        (idealTopPart (relabelTsig σ hash) D pads (signatureTarget (relabelTsig σ hash) top))
        (dealerSearch (relabelTsig σ hash)) top st request := by
  rw [topFlagAnswerOver_hashSpec, topFlagAnswerOver_hashSpec]
  exact rowsAnswer_relabelSigner σ hash D hzero pads top st request

end GamesRelabel

section GamesNamed

variable (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed) (B : TopForger HashSpec C)
  (publicParam : BitVec 128) (w v : SeedPriv C)

private theorem hlift_namedOver {β : Type} (x : ProbComp β) :
    simulateQ (deriveNamedOverImpl (topEnc D v)) (liftM x : OracleComp (DeriveOverSpec (TopX C D)) β) =
      liftM x :=
  simulateQ_deriveNamedOverImpl_liftM (topEnc D v) x

private theorem forgerOver_namedOver :
    (fun t => simulateQ (deriveNamedOverImpl (topEnc D v)) (forgerOver (X := TopX C D) t)) =
      fun t => liftM ((unifSpec + HashSpec).query t) :=
  funext fun t => simulateQ_deriveNamedOverImpl_forgerOver (topEnc D v) t

/-- The named run of the body of `partsFlagGame` with the list of the hash calls of the forger. -/
private theorem namedPartsCallBody_eq :
    simulateQ (deriveNamedImpl (topEnc D v)) (simulateQ deriveOverImpl
        (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)) =
      partsCallBodyOver (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair := by
  rw [← QueryImpl.simulateQ_compose, ← deriveNamedOverImpl, partsCallBodyOver_map _ (hlift_namedOver D v),
    mapHash_namedOver, forgerOver_namedOver]

/-- The named run of the body of `searchFlagGame` with the list of the hash calls of the forger. -/
private theorem namedSearchCallBody_eq :
    simulateQ (deriveNamedImpl (topEnc D v)) (simulateQ deriveOverImpl
        (searchCallBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)) =
      searchCallBodyOver (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair := by
  rw [← QueryImpl.simulateQ_compose, ← deriveNamedOverImpl, searchCallBodyOver_map _ (hlift_namedOver D v),
    mapHash_namedOver, forgerOver_namedOver]

/-- The named run of the body of `rowsFlagGame` with the list of the hash calls of the forger. -/
private theorem namedRowsCallBody_eq (spare : Bool) :
    simulateQ (deriveNamedImpl (topEnc D v)) (simulateQ deriveOverImpl
        (rowsCallBodyOver (namedOver D u) D forgerOver B spare publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)) =
      rowsCallBodyOver (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B spare publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair := by
  rw [← QueryImpl.simulateQ_compose, ← deriveNamedOverImpl, rowsCallBodyOver_map _ (hlift_namedOver D v),
    mapHash_namedOver, forgerOver_namedOver]

end GamesNamed

section GamesPlace

variable {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}
  (v : SeedPriv C)

/-- On merged keys, the parts game has the same body as the named run on placeholders under the
corresponding hidden keys. -/
private theorem run_partsCallBodyOver_mergePriv (hu : TopPlaceholders D w u) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) (cache : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl (partsCallBodyOver (Tsig.romHash C) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam (mergePriv D w v).term
        (mergePriv D w v).pair)).run' cache =
      (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run' cache := by
  have hzero : topPlaceMap D u v zeroSeed = zeroSeed := topPlaceMap_of_forall_ne D u v hu.2.2
  have h : partsCallBodyOver (Tsig.romHash C) D (fun t => liftM ((unifSpec + HashSpec).query t)) B
      publicParam (mergePriv D w v).term (mergePriv D w v).pair =
      partsCallBodyOver (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair :=
    flagCallBodyOver_placePriv v hu _ _ _ _ _ (fun _ => rfl)
      (fun pads top st request => partsAnswer_relabelSigner (topPlaceMap D u v) (Tsig.romHash C) D hzero pads top st
        request) B publicParam
  rw [h, ← namedPartsCallBody_eq, simulateQ_romImpl_deriveNamedImpl]

/-- On merged keys, the search game has the same body as the named run on placeholders under the
corresponding hidden keys. -/
private theorem run_searchCallBodyOver_mergePriv (hu : TopPlaceholders D w u) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) (cache : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl (searchCallBodyOver (Tsig.romHash C) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam (mergePriv D w v).term
        (mergePriv D w v).pair)).run' cache =
      (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (searchCallBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run' cache := by
  have hzero : topPlaceMap D u v zeroSeed = zeroSeed := topPlaceMap_of_forall_ne D u v hu.2.2
  have h : searchCallBodyOver (Tsig.romHash C) D (fun t => liftM ((unifSpec + HashSpec).query t)) B
      publicParam (mergePriv D w v).term (mergePriv D w v).pair =
      searchCallBodyOver (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair :=
    flagCallBodyOver_placePriv v hu _ _ _ _ _ (fun _ => rfl)
      (fun pads top st request => searchAnswer_relabelSigner (topPlaceMap D u v) (Tsig.romHash C) D hzero pads top st
        request) B publicParam
  rw [h, ← namedSearchCallBody_eq, simulateQ_romImpl_deriveNamedImpl]

/-- On merged keys, the rows game has the same body as the named run on placeholders under the
corresponding hidden keys. -/
private theorem run_rowsCallBodyOver_mergePriv (hu : TopPlaceholders D w u) (B : TopForger HashSpec C) (spare : Bool)
    (publicParam : BitVec 128) (cache : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl (rowsCallBodyOver (Tsig.romHash C) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B spare publicParam (mergePriv D w v).term
        (mergePriv D w v).pair)).run' cache =
      (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (rowsCallBodyOver (namedOver D u) D forgerOver B spare publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run' cache := by
  have hzero : topPlaceMap D u v zeroSeed = zeroSeed := topPlaceMap_of_forall_ne D u v hu.2.2
  have h : rowsCallBodyOver (Tsig.romHash C) D (fun t => liftM ((unifSpec + HashSpec).query t)) B spare
      publicParam (mergePriv D w v).term (mergePriv D w v).pair =
      rowsCallBodyOver (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B spare publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair :=
    flagCallBodyOver_placePriv v hu _ _ _ _ _ (fun _ => rfl)
      (fun pads top st request => rowsAnswerOver_relabelSigner (topPlaceMap D u v) (Tsig.romHash C) D hzero pads top st
        request) B publicParam
  rw [h, ← namedRowsCallBody_eq, simulateQ_romImpl_deriveNamedImpl]

end GamesPlace

section GamesLift

open EthLib.Cryptography.SufCma (runIn)

variable (D : Coalition C)

/-- A flag game whose body is the flags of a body with the list of the hash calls of the forger,
and whose body on the merged keys is the real run of a named body on the placeholders, is the draw
of the parameter and of the two private values, and the flags of the real run of the named body. -/
private theorem prEvent_flagGame_named (hn : C.n ≤ 32) (game : OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool))
    (flagBody : BitVec 128 → (C.Term → Seed) → (C.Pair → Seed) →
      OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool))
    (body : BitVec 128 → (C.Term → Seed) → (C.Pair → Seed) →
      OracleComp (unifSpec + HashSpec) (Tsig.TopTree × Bool × List (unifSpec + HashSpec).Domain × Bool))
    (named : ({n : KeyName C // Hidden D n} → Seed) → BitVec 128 → SeedPriv C →
      OracleComp (DeriveSpec (TopX C D)) (Tsig.TopTree × Bool × List (unifSpec + HashSpec).Domain × Bool))
    (hgame : game =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun publicParam =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun seeds =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pairKeys =>
      flagBody publicParam (fun T => Tsig.lanes4 (seeds T)) (fun p => Tsig.lanes4 (pairKeys p)))
    (hflag : ∀ publicParam seeds pairKeys, flagBody publicParam seeds pairKeys =
      (fun y => callFlags D ⟨Tsig.lanes2 publicParam, seeds, pairKeys, y.1⟩ y.2) <$>
        body publicParam seeds pairKeys)
    (cache : HashSpec.QueryCache)
    (hbody : ∀ publicParam w v u, TopPlaceholders D w u →
      (simulateQ HashSpec.romImpl (body publicParam (mergePriv D w v).term (mergePriv D w v).pair)).run'
        cache = (simulateQ (deriveRealImpl (topEnc D v)) (named u publicParam w)).run' cache)
    (E : Bool × Bool × Bool → Prop) :
    Pr{let z ← runIn (lazyFrom cache) game}[E z] =
      Pr{let z ← ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= fun w =>
        samplePriv (C := C) >>= fun v =>
          (fun y => callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair,
            y.1⟩ y.2) <$>
          (simulateQ (deriveRealImpl (topEnc D v))
            (named (Classical.choose (exists_topPlaceholders D hn w)) publicParam w)).run' cache)}[E z] := by
  refine (prEvent_split_of_eq_body D game flagBody hgame cache E).trans ?_
  have h : ∀ publicParam w v, (simulateQ HashSpec.romImpl
      (flagBody publicParam (mergePriv D w v).term (mergePriv D w v).pair)).run' cache =
      (fun y => callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair,
        y.1⟩ y.2) <$> (simulateQ (deriveRealImpl (topEnc D v))
          (named (Classical.choose (exists_topPlaceholders D hn w)) publicParam w)).run' cache := by
    intro publicParam w v
    rw [hflag, ← hbody publicParam w v _ (Classical.choose_spec (exists_topPlaceholders D hn w))]
    simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  simp only [h]

/-- **The lift of `partsFlagGame`.** The game is the draw of the parameter and of the two
private values, and the flags of the real run of its named body on a table of placeholders,
within the quorum encoding limit. -/
theorem prEvent_partsFlagGame_named (hn : C.n ≤ 32) (B : TopForger HashSpec C)
    (cache : HashSpec.QueryCache) (E : Bool × Bool × Bool → Prop) :
    Pr{let z ← runIn (lazyFrom cache) (partsFlagGame (Tsig.romHash C) D B)}[E z] =
      Pr{let z ← ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= fun w =>
        samplePriv (C := C) >>= fun v =>
          (fun y => callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair,
            y.1⟩ y.2) <$>
          (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
            (partsCallBodyOver (namedOver D (Classical.choose (exists_topPlaceholders D hn w))) D forgerOver B
              publicParam
              (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).term
              (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).pair))).run'
            cache)}[E z] :=
  prEvent_flagGame_named D hn _ (partsBodyOver (Tsig.romHash C) D
      (fun t => liftM ((unifSpec + HashSpec).query t)) B) _
    (fun u publicParam w => simulateQ deriveOverImpl (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
      (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))
    (partsFlagGame_eq_body (Tsig.romHash C) D B) (partsBodyOver_eq_map _ _ _ _) cache
    (fun publicParam _ v _ hu => run_partsCallBodyOver_mergePriv v hu B publicParam cache) E

/-- **The lift of `searchFlagGame`.** The game is the draw of the parameter and of the two
private values, and the flags of the real run of its named body on a table of placeholders,
within the quorum encoding limit. -/
theorem prEvent_searchFlagGame_named (hn : C.n ≤ 32) (B : TopForger HashSpec C)
    (cache : HashSpec.QueryCache) (E : Bool × Bool × Bool → Prop) :
    Pr{let z ← runIn (lazyFrom cache) (searchFlagGame (Tsig.romHash C) D B)}[E z] =
      Pr{let z ← ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= fun w =>
        samplePriv (C := C) >>= fun v =>
          (fun y => callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair,
            y.1⟩ y.2) <$>
          (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
            (searchCallBodyOver (namedOver D (Classical.choose (exists_topPlaceholders D hn w))) D forgerOver B
              publicParam
              (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).term
              (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).pair))).run'
            cache)}[E z] :=
  prEvent_flagGame_named D hn _ (searchBodyOver (Tsig.romHash C) D
      (fun t => liftM ((unifSpec + HashSpec).query t)) B) _
    (fun u publicParam w => simulateQ deriveOverImpl (searchCallBodyOver (namedOver D u) D forgerOver B publicParam
      (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))
    (searchFlagGame_eq_body (Tsig.romHash C) D B) (searchBodyOver_eq_map _ _ _ _) cache
    (fun publicParam _ v _ hu => run_searchCallBodyOver_mergePriv v hu B publicParam cache) E

/-- **The lift of `rowsFlagGame`.** The game is the draw of the parameter and of the two private
values, and the flags of the real run of its named body on a table of placeholders, within the
quorum encoding limit. -/
theorem prEvent_rowsFlagGame_named (hn : C.n ≤ 32) (B : TopForger HashSpec C) (spare : Bool)
    (cache : HashSpec.QueryCache) (E : Bool × Bool × Bool → Prop) :
    Pr{let z ← runIn (lazyFrom cache) (rowsFlagGame (Tsig.romHash C) D spare B)}[E z] =
      Pr{let z ← ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= fun w =>
        samplePriv (C := C) >>= fun v =>
          (fun y => callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair,
            y.1⟩ y.2) <$>
          (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
            (rowsCallBodyOver (namedOver D (Classical.choose (exists_topPlaceholders D hn w))) D forgerOver B spare
              publicParam
              (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).term
              (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).pair))).run'
            cache)}[E z] :=
  prEvent_flagGame_named D hn _ (rowsBodyOver (Tsig.romHash C) D
      (fun t => liftM ((unifSpec + HashSpec).query t)) spare B) _
    (fun u publicParam w => simulateQ deriveOverImpl (rowsCallBodyOver (namedOver D u) D forgerOver B spare publicParam
      (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))
    (rowsFlagGame_eq_body (Tsig.romHash C) D B spare) (fun publicParam seeds pairKeys => rowsBodyOver_eq_map _ _ _ _ publicParam seeds pairKeys spare) cache
    (fun publicParam _ v _ hu => run_rowsCallBodyOver_mergePriv v hu B spare publicParam cache) E

end GamesLift

end ThresholdLeanXmss.Dkg.TreeGeneration

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.StreamNatural
public import ThresholdLeanXmssDkg.Proofs.OracleSimulation

/-!
# The building blocks of the MPC under the map of the local calls

The map of the local calls by `impl` turns each building block on the hash calls `hash` into the
same building block on the hash calls `mapDkgHash (simulateQ impl) hash`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}
  {κ : Type} {G : OracleSpec κ}

section RunMap

variable (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))

/-- A program on a state with its local calls by `impl`. -/
def mapRun {σ α : Type} (x : StateT σ (PartyM hs C E G) α) : StateT σ (PartyM hs' C E G) α :=
  StateT.mk fun s => mapParty impl (x.run s)

/-- A pure executor result does not depend on the local handler. -/
theorem mapRun_pure {σ α : Type} (a : α) :
    mapRun (C := C) (E := E) (G := G) (σ := σ) impl (pure a) = pure a := by
  apply StateT.ext
  intro s
  simp [mapRun, mapParty_pure]

/-- Changing the local handler commutes with sequencing stateful operator programs. -/
theorem mapRun_bind {σ α β : Type} (x : StateT σ (PartyM hs C E G) α)
    (f : α → StateT σ (PartyM hs C E G) β) :
    mapRun impl (x >>= f) = mapRun impl x >>= fun a => mapRun impl (f a) := by
  apply StateT.ext
  intro s
  simp only [mapRun, StateT.run_bind, StateT.run_mk, mapParty_bind]

private theorem isMonadHom_mapRun {σ : Type} :
    Cslib.IsMonadHom (StateT σ (PartyM hs C E G)) (StateT σ (PartyM hs' C E G)) (mapRun impl) :=
  Cslib.IsMonadHom.mk' (mapRun_pure impl) (mapRun_bind impl)

/-- Mapping a lifted operator program gives the lift of its mapped program. -/
theorem mapRun_lift {σ α : Type} (p : PartyM hs C E G α) :
    mapRun (σ := σ) impl (StateT.lift p) = StateT.lift (mapParty impl p) := by
  apply StateT.ext
  intro s
  simp only [mapRun, StateT.run_mk, StateT.run_lift, mapParty_bind, mapParty_pure]

/-- Changing the local handler preserves state reads. -/
theorem mapRun_get {σ : Type} :
    mapRun (C := C) (E := E) (G := G) impl (get : StateT σ (PartyM hs C E G) σ) = get := by
  apply StateT.ext
  intro s
  simp [mapRun, mapParty_pure]

/-- Changing the local handler preserves state writes. -/
theorem mapRun_set {σ : Type} (s : σ) :
    mapRun (C := C) (E := E) (G := G) impl (set s : StateT σ (PartyM hs C E G) PUnit) = set s := by
  apply StateT.ext
  intro s'
  simp [mapRun, mapParty_pure]

private theorem mapRun_modify {σ : Type} (f : σ → σ) :
    mapRun (C := C) (E := E) (G := G) impl (modify f : StateT σ (PartyM hs C E G) PUnit) =
      modify f := by
  apply StateT.ext
  intro s
  simp [mapRun, mapParty_pure]

private theorem mapRun_modifyGet {σ α : Type} (f : σ → α × σ) :
    mapRun (C := C) (E := E) (G := G) impl (modifyGet f : StateT σ (PartyM hs C E G) α) =
      modifyGet f := by
  apply StateT.ext
  intro s
  exact mapParty_pure impl (f s)

/-- Changing the local handler preserves executor failure. -/
theorem mapRun_failure {σ α : Type} :
    mapRun (C := C) (E := E) (G := G) impl (failure : StateT σ (PartyM hs C E G) α) = failure := by
  apply StateT.ext
  intro s
  simp [mapRun, mapParty_failure]

end RunMap

section Blocks

variable (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
  (hash : Hash C (OracleComp (unifSpec + hs)))

/-- A codec with its draws by `impl`. -/
private def mapCodec {R : Type} (codec : Codec hs C E R) : Codec hs' C E R :=
  { codec with draw := fun name key ρ idx count => simulateQ impl (codec.draw name key ρ idx count) }

private theorem simulateQ_prgBits (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    simulateQ impl (prgBits hash name key ρ idx count) =
      prgBits (mapDkgHash (simulateQ impl) hash) name key ρ idx count := by
  simp only [prgBits, simulateQ_bind, simulateQ_pure,
    (simulateQ_isMonadHom impl).map_listMapM]
  rfl

private theorem bitCodec_mapDkgHash :
    bitCodec (E := E) (mapDkgHash (simulateQ impl) hash) = mapCodec impl (bitCodec hash) := by
  simp only [bitCodec, mapCodec, simulateQ_prgBits]

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

private theorem elementCodec_mapDkgHash :
    elementCodec (mapDkgHash (simulateQ impl) hash) K = mapCodec impl (elementCodec hash K) := by
  simp only [elementCodec, mapCodec, simulateQ_bind, simulateQ_pure, simulateQ_prgBits]

omit [Field E] [Algebra Bit E] in
private theorem mapRun_freshLabel :
    mapRun (C := C) (E := E) (G := G) impl freshLabel = freshLabel :=
  mapRun_modifyGet impl _

omit [Field E] [Algebra Bit E] in
private theorem mapRun_prssRandomness {R : Type} [Zero R] (codec : Codec hs C E R) (idx count : ℕ) :
    mapRun (G := G) impl (prssRandomness ctx codec idx count) =
      prssRandomness ctx (mapCodec impl codec) idx count := by
  simp only [prssRandomness, mapRun_bind, mapRun_freshLabel, mapRun_lift, mapParty_localStep,
    mapRun_pure, (simulateQ_isMonadHom impl).map_listMapM, Function.comp_def,
    apply_ite (simulateQ impl), apply_dite (simulateQ impl), simulateQ_pure]
  rfl

private theorem mapRun_record {R : Type} (codec : Codec hs C E R) (mode : ReshareMode) (z : Shares C R)
    (count : ℕ) :
    mapRun (G := G) impl (record K ctx codec mode z count) =
      record K ctx (mapCodec impl codec) mode z count :=
  mapRun_modify impl _

private theorem mapRun_reshare {R : Type} [Field R] (codec : Codec hs C E R) (randomness : PrssOutput C R)
    (v : ℕ → R) (count : ℕ) :
    mapRun (G := G) impl (reshare K ctx codec randomness v count) =
      reshare K ctx (mapCodec impl codec) randomness v count := by
  simp only [reshare, mapRun_bind, mapRun_lift, mapParty_exchange, mapRun_record, mapRun_pure]
  rfl

private theorem mapRun_reshareExtra {R : Type} [Field R] (codec : Codec hs C E R)
    (randomness : PrssOutput C R) (v : ℕ → R) (count : ℕ) (extra : Mail C E) :
    mapRun (G := G) impl (reshareExtra K ctx codec randomness v count extra) =
      reshareExtra K ctx (mapCodec impl codec) randomness v count extra := by
  simp only [reshareExtra, mapRun_bind, mapRun_lift, mapParty_exchange, mapRun_record, mapRun_pure]
  rfl

private theorem mapRun_reshareCollector (randomness : PrssOutput C Bit) (v : ℕ → Bit) (count : ℕ) :
    mapRun (G := G) impl (reshareCollector hash K ctx randomness v count) =
      reshareCollector (mapDkgHash (simulateQ impl) hash) K ctx randomness v count := by
  simp only [reshareCollector, mapRun_bind, mapRun_lift, mapParty_exchange, mapRun_record,
    mapRun_pure, bitCodec_mapDkgHash]

private theorem mapRun_reshareWith (mode : ReshareMode) (randomness : PrssOutput C Bit) (v : ℕ → Bit)
    (count : ℕ) :
    mapRun (G := G) impl (reshareWith hash K ctx mode randomness v count) =
      reshareWith (mapDkgHash (simulateQ impl) hash) K ctx mode randomness v count := by
  cases mode
  · simp only [reshareWith, mapRun_reshare, bitCodec_mapDkgHash]
  · simp only [reshareWith, mapRun_reshareCollector]

private theorem mapParty_openSh (v : ℕ → E) (count : ℕ) :
    mapParty (G := G) impl (openSh K ctx v count) = openSh K ctx v count := by
  simp only [openSh, mapParty_bind, mapParty_exchange, mapParty_require, mapParty_pure]

private theorem mapRun_coinWith (randomness : PrssOutput C E) (count : ℕ) :
    mapRun (hs := hs) (G := G) impl (coinWith K ctx randomness count) =
      coinWith K ctx randomness count := by
  simp only [coinWith, mapRun_bind, mapRun_lift, mapParty_openSh, mapRun_pure]

private theorem simulateQ_flatMapM_loop {α β : Type} (f : α → OracleComp (unifSpec + hs) (List β)) :
    ∀ (as : List α) (bs : List (List β)),
      simulateQ impl (List.flatMapM.loop f as bs) =
        List.flatMapM.loop (fun a => simulateQ impl (f a)) as bs
  | [], bs => by simp [List.flatMapM.loop]
  | a :: as, bs => by
    simp only [List.flatMapM.loop, simulateQ_bind, simulateQ_flatMapM_loop f as]

private theorem simulateQ_flatMapM {α β : Type} (f : α → OracleComp (unifSpec + hs) (List β))
    (as : List α) :
    simulateQ impl (as.flatMapM f) = as.flatMapM fun a => simulateQ impl (f a) :=
  simulateQ_flatMapM_loop impl f as []

omit [Field E] [Algebra Bit E] in
/-- Handling the local calls of input sharing gives input sharing with the mapped hash. -/
theorem mapParty_inputShares (job : Job) :
    mapParty (E := E) (G := G) impl (inputShares hash ctx job) =
      inputShares (mapDkgHash (simulateQ impl) hash) ctx job := by
  simp only [inputShares, mapParty_bind, mapParty_localStep, mapParty_pure,
    (simulateQ_isMonadHom impl).map_listMapM, Function.comp_def, apply_ite (simulateQ impl),
    simulateQ_pure, simulateQ_flatMapM, simulateQ_map]
  rfl

/-- Handling the local calls of replicated opening gives the same held-copy computation with the
mapped hash. -/
theorem mapParty_openRepHeld (v : Shares C Bit) (count : ℕ) :
    mapParty impl (openRepHeld hash K ctx v count) =
      openRepHeld (mapDkgHash (simulateQ impl) hash) K ctx v count := by
  simp only [openRepHeld, mapParty_bind, mapParty_localStep, mapParty_pure, mapParty_exchange,
    mapParty_require, (simulateQ_isMonadHom impl).map_listMapM, Function.comp_def,
    apply_ite (simulateQ impl), simulateQ_pure]
  rfl

private theorem mapRun_compareMult {d : ℕ} (r : Fin d → E) (products : List (Product C E)) :
    mapRun impl (compareMult hash K ctx r products) =
      compareMult (mapDkgHash (simulateQ impl) hash) K ctx r products := by
  simp only [compareMult, mapRun_bind, mapRun_get, mapRun_prssRandomness, mapRun_reshareExtra,
    mapRun_lift, mapParty_require, mapRun_pure, elementCodec_mapDkgHash]

/-- Mapping real multiplication uses the mapped hash in the same reshare mode. -/
theorem mapRun_realRun_mult (mode : ReshareMode) (x y : Shares C Bit) (count : ℕ) :
    mapRun (G := G) impl ((realRunBuildingBlocks hash K ctx mode).mult x y count) =
      (realRunBuildingBlocks (mapDkgHash (simulateQ impl) hash) K ctx mode).mult x y count := by
  simp only [realRunBuildingBlocks, mapRun_bind, mapRun_prssRandomness, mapRun_reshareWith,
    bitCodec_mapDkgHash]

/-- Mapping real rerandomization uses the mapped hash in the same reshare mode. -/
theorem mapRun_realRun_rerand (mode : ReshareMode) (v : Shares C Bit) (count : ℕ) :
    mapRun (G := G) impl ((realRunBuildingBlocks hash K ctx mode).rerand v count) =
      (realRunBuildingBlocks (mapDkgHash (simulateQ impl) hash) K ctx mode).rerand v count := by
  simp only [realRunBuildingBlocks, mapRun_bind, mapRun_prssRandomness, mapRun_reshare,
    bitCodec_mapDkgHash]

private theorem mapRun_realCheck_coin (count : ℕ) :
    mapRun (G := G) impl ((realCheckBuildingBlocks hash K ctx).coin count) =
      (realCheckBuildingBlocks (mapDkgHash (simulateQ impl) hash) K ctx).coin count := by
  simp only [realCheckBuildingBlocks, mapRun_bind, mapRun_prssRandomness, mapRun_coinWith,
    elementCodec_mapDkgHash]

private theorem mapRun_realCheck_extendMult (products : List (Product C E)) :
    mapRun (G := G) impl ((realCheckBuildingBlocks hash K ctx).extendMult products) =
      (realCheckBuildingBlocks (mapDkgHash (simulateQ impl) hash) K ctx).extendMult products := by
  simp only [realCheckBuildingBlocks, mapRun_bind, mapRun_prssRandomness, mapRun_reshare,
    elementCodec_mapDkgHash]

private theorem mapRun_realCheck_randElements (count : ℕ) :
    mapRun (G := G) impl ((realCheckBuildingBlocks hash K ctx).randElements count) =
      (realCheckBuildingBlocks (mapDkgHash (simulateQ impl) hash) K ctx).randElements count := by
  simp only [realCheckBuildingBlocks, mapRun_prssRandomness, elementCodec_mapDkgHash]

/-- The mapped view comparison uses the mapped hash in its check operations. -/
theorem mapRun_checkViews (tuples : List (Tuple C)) :
    mapRun impl (checkViews hash K ctx (realCheckBuildingBlocks hash K ctx) tuples) =
      checkViews (mapDkgHash (simulateQ impl) hash) K ctx
        (realCheckBuildingBlocks (mapDkgHash (simulateQ impl) hash) K ctx) tuples := by
  simp only [checkViews, mapRun_bind, mapRun_pure, mapRun_lift, mapParty_require, mapParty_openSh,
    apply_ite (mapRun impl), mapRun_realCheck_coin, mapRun_realCheck_extendMult,
    mapRun_realCheck_randElements, mapRun_compareMult, (isMonadHom_mapRun impl).map_listFoldlM]

end Blocks

end ThresholdLeanXmss.Mpc

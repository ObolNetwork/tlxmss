module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.KeyHop

/-!
# The rows at the first read

`rowsDeferred` proves `RowsDeferred C`. For each body of the ideal experiment, the experiment over
`rowSource` and over `deferredSource` has one law (`idealOver_row_deferred`).

1. A row index is a pair of a bottom tree and a key in it (`splitIndex`), so the row table is a
   family of pad slices by tree (`slices`). A uniform row table gives a uniform family
   (`slices_law`).
2. With the slice of each tree in the state, `deferredRead` is `rowRead` (`rowMap`).
3. The sample of a slice at the first read is a fill of the state (`deferredFill`), as
   `fills_readTable` of `Proofs/Unforgeability/Reduction/KeyHopLazy.lean` is for one value of `f`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedRowsProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (IdealKey sampleIdealKey)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedCoupling ThresholdLeanXmss.Reduction.KeyHopProof
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point)

variable {C : Committee}

/-! ## Part 1: the rows by tree -/

theorem size_eq : 2 ^ LAYER_HEIGHT * 2 ^ LAYER_HEIGHT = UInt32.size := by
  norm_num [LAYER_HEIGHT, UInt32.size]

/-- A row index as the pair of its bottom tree and its key in that tree. -/
def splitIndex : Fin (2 ^ LAYER_HEIGHT) × Fin (2 ^ LAYER_HEIGHT) ≃ Fin UInt32.size :=
  finProdFinEquiv.trans (finCongr size_eq)

theorem splitIndex_treeOf (e : UInt32) :
    splitIndex (Tsig.treeOf e, ⟨e.toFin.val % 2 ^ LAYER_HEIGHT, Nat.mod_lt _ (by decide)⟩) = e.toFin := by
  apply Fin.ext
  simp only [splitIndex, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Tsig.treeOf]
  exact Nat.mod_add_div _ _

/-- The pad slices of all bottom trees. -/
abbrev Slices := Fin (2 ^ LAYER_HEIGHT) → PadSlice

/-- The row table as a family of pad slices by tree. -/
def slices (rows : RowTable) : Slices :=
  fun t x => rows (splitIndex (t, x.1), x.2.1, x.2.2)

theorem slices_bijective : Function.Bijective slices := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun g x => g (splitIndex.symm x.1).1 ((splitIndex.symm x.1).2, x.2.1, x.2.2), fun rows => ?_, fun g => ?_⟩
  · funext x
    simp [slices]
  · funext t x
    simp [slices]

theorem padRows_slices (rows : RowTable) (e : UInt32) (i : Fin V) (b : Bool) :
    padRows (slices rows (Tsig.treeOf e)) (e.toFin, i, b) = rows (e.toFin, i, b) := by
  simp only [padRows, slices, splitIndex_treeOf]

/-- The deferred state with the slice of each tree, from a row state. -/
def fullState (st : RowState) : DeferredState :=
  ⟨st.key, fun t => some (slices st.rows t), st.rest⟩

/-- With the slice of each tree in the state, `deferredRead` is `rowRead`. -/
theorem deferredRead_full (st : RowState) (x : Point) :
    (deferredRead x).run (fullState st) = (fun v => (v, fullState st)) <$> rowRead st x := by
  obtain ⟨key, rows, rest⟩ := st
  rcases x with ⟨_ | _, e, i, mu⟩ | ⟨layer, e⟩
  · simp only [deferredRead, fullState, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hmu
    · rw [run_liftM, rowRead_congr key rest (rows' := rows) _ fun e' i' mu' b hx _ _ => ?_]
      · cases hx
        exact padRows_slices rows e i b
    · rw [run_liftM, rowRead_congr key rest (rows' := rows) _ fun e' i' mu' b hx h1 h2 => ?_]
      · cases hx
        exact absurd ⟨h1, h2⟩ hmu
  · simp only [deferredRead, fullState, StateT.run_bind, StateT.run_get, pure_bind]
    rw [run_liftM, rowRead_congr key rest (rows' := rows) (.chain .top e i mu) fun _ _ _ _ hx _ _ => nomatch hx]
  · simp only [deferredRead, fullState, StateT.run_bind, StateT.run_get, pure_bind]
    rw [run_liftM, rowRead_congr key rest (rows' := rows) (.randomizer layer e) fun _ _ _ _ hx _ _ => nomatch hx]

/-- `rowSource` from a row state is `deferredSource` from the state with the slice of each
tree. -/
def deferredMap (c₀ : Cache) : SourceMap c₀ rowSource deferredSource where
  map := fullState
  read x := RunsAs.of_stateMap fun (st : RowState) => by
    show (deferredRead x).run (fullState st) = Prod.map id fullState <$> ((fun v => (v, st)) <$> rowRead st x)
    rw [deferredRead_full, Functor.map_map]
    rfl

/-! ## Part 2: the slice at the first read is a fill -/

/-- The deferred state with the slice `g t` at each tree `t` with no slice. -/
def fillSlices (g : Slices) (st : DeferredState) : DeferredState :=
  { st with rows := fun t => (st.rows t).or (some (g t)) }

theorem fillSlices_update (g : Slices) {st : DeferredState} {t : Fin (2 ^ LAYER_HEIGHT)} (h : st.rows t = none)
    (slice : PadSlice) :
    fillSlices g { st with rows := Function.update st.rows t (some slice) } = fillSlices (Function.update g t slice) st := by
  simp only [fillSlices, DeferredState.mk.injEq, and_true, true_and]
  funext u
  by_cases hu : u = t
  · subst hu
    simp [h]
  · simp [hu]

/-- A uniform family of slices with one fresh uniform slice at one tree is a uniform family. -/
theorem evalDistEq_update_slice {β : Type} (t : Fin (2 ^ LAYER_HEIGHT)) (f : Slices → ProbComp β) :
    ($ᵗ PadSlice >>= fun slice => $ᵗ Slices >>= fun g => f (Function.update g t slice)) =ᵈ ($ᵗ Slices >>= f) := by
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace PadSlice := ⊤
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update _ _ SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample t f)

/-- The sample of the slice of a tree with no slice is a fill. -/
theorem fillsAt_slice (t : Fin (2 ^ LAYER_HEIGHT)) (R : PadSlice → RomComp Digest) (st : DeferredState)
    (h : st.rows t = none) :
    FillsAt (fun g (z : Digest × DeferredState) => (z.1, fillSlices g z.2))
      ((liftM ($ᵗ PadSlice : ProbComp _) : RomComp _) >>= fun slice =>
        (fun v => (v, { st with rows := Function.update st.rows t (some slice) })) <$> R slice)
      (fun g => (fun v => (v, fillSlices g st)) <$> R (g t)) := fun c => by
  have hF := evalDistEq_update_slice t fun g => Tprf.romRun ((fun v => (v, fillSlices g st)) <$> R (g t)) c
  simp only [Function.update_self, ← fillSlices_update _ h] at hF
  refine hF.symm.trans ?_
  rw [romRun_liftM_bind, bind_assoc]
  refine EvalDistEq.bind_right _ fun slice => ?_
  simp only [Tprf.romRun, simulateQ_map, StateT.run_map]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  exact evalDistEq_swap ($ᵗ Slices) _ _

theorem fills_deferredRead (x : Point) : Fills fillSlices (deferredRead x) (deferredRead x) := fun st => by
  obtain ⟨key, rows, rest⟩ := st
  rcases x with ⟨_ | _, e, i, mu⟩ | ⟨layer, e⟩
  · by_cases hmu : 0 < mu.val ∧ mu.val ≤ 2
    · rcases h : rows (Tsig.treeOf e) with _ | slice
      · have hg : ∀ g : Slices, (fillSlices g ⟨key, rows, rest⟩).rows (Tsig.treeOf e) = some (g (Tsig.treeOf e)) :=
          fun g => by simp [fillSlices, h]
        simp only [deferredRead, StateT.run_bind, StateT.run_get, pure_bind, hg, h, hmu, and_self, ite_true]
        simp only [run_liftM, StateT.run_set, bind_map_left, pure_bind]
        exact fillsAt_slice (Tsig.treeOf e) (fun s => rowRead ⟨key, padRows s, rest⟩ (.chain .bottom e i mu))
          ⟨key, rows, rest⟩ h
      · have hg : ∀ g : Slices, (fillSlices g ⟨key, rows, rest⟩).rows (Tsig.treeOf e) = some slice :=
          fun g => by simp [fillSlices, h]
        simp only [deferredRead, StateT.run_bind, StateT.run_get, pure_bind, hg, h, hmu, and_self, ite_true,
          run_liftM]
        exact FillsAt.of_map fun g => by simp only [Functor.map_map]; rfl
    · simp only [deferredRead, StateT.run_bind, StateT.run_get, pure_bind, hmu, ↓reduceIte, run_liftM]
      exact FillsAt.of_map fun g => by simp only [Functor.map_map]; rfl
  · simp only [deferredRead, StateT.run_bind, StateT.run_get, pure_bind, run_liftM]
    exact FillsAt.of_map fun g => by simp only [Functor.map_map]; rfl
  · simp only [deferredRead, StateT.run_bind, StateT.run_get, pure_bind, run_liftM]
    exact FillsAt.of_map fun g => by simp only [Functor.map_map]; rfl
/-- The sample of a slice at the first read is a fill of `deferredSource`. -/
def deferredFill : SourceFill Slices deferredSource where
  fill := fillSlices
  read := fills_deferredRead

/-! ## Part 3: the two sources through the ideal experiment -/

/-- A uniform row table gives a uniform family of slices. -/
theorem slices_law {β : Type} (F : Slices → ProbComp β) : ($ᵗ RowTable >>= fun rows => F (slices rows)) =ᵈ ($ᵗ Slices >>= F) := by
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective slices_bijective).bind_left F
  simpa only [bind_map_left] using h

theorem deferredSource_init : deferredSource.init = ((liftM sampleIdealKey : RomComp _) >>= fun key =>
    (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _) >>= fun rest =>
      Pure.pure (key.publicParam, ⟨key, fun _ => none, rest⟩) : RomComp (PublicParam × deferredSource.State)) := rfl

/-- The ideal experiment over `rowSource` from a cache. -/
theorem romRun_idealOver_rowKey {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) (c : Cache) :
    Tprf.romRun (idealOver rowSource body) c =
      (simulator C).init >>= fun state => sampleIdealKey >>= fun key => $ᵗ RowTable >>= fun rows =>
        $ᵗ (Point → BitVec 128) >>= fun rest =>
          Tprf.romRun ((simulateQ (overOracle rowSource) (body key.publicParam)).run'
            (Log.empty, ⟨key, rows, rest⟩, state)) c := by
  rw [idealOver_eq, rowSource_init]
  simp only [bind_assoc, pure_bind, romRun_liftM_bind]

/-- The ideal experiment over `deferredSource` from a cache. -/
theorem romRun_idealOver_deferred {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) (c : Cache) :
    Tprf.romRun (idealOver deferredSource body) c =
      (simulator C).init >>= fun state => sampleIdealKey >>= fun key => $ᵗ (Point → BitVec 128) >>= fun rest =>
        Tprf.romRun ((simulateQ (overOracle deferredSource) (body key.publicParam)).run'
          (Log.empty, ⟨key, fun _ => none, rest⟩, state)) c := by
  rw [idealOver_eq, deferredSource_init]
  simp only [bind_assoc, pure_bind, romRun_liftM_bind]

/-- The two sources from a cache. -/
theorem idealOver_row_deferred_at {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) (c : Cache) :
    Prod.fst <$> Tprf.romRun (idealOver rowSource body) c =ᵈ
      Prod.fst <$> Tprf.romRun (idealOver deferredSource body) c := by
  rw [romRun_idealOver_rowKey, romRun_idealOver_deferred]
  simp only [map_bind]
  refine EvalDistEq.bind_right _ fun state => EvalDistEq.bind_right _ fun key => ?_
  refine (evalDistEq_swap _ _ _).trans (EvalDistEq.bind_right _ fun rest => ?_)
  let F : Slices → ProbComp α := fun g => Prod.fst <$> Tprf.romRun ((simulateQ (overOracle deferredSource)
    (body key.publicParam)).run' (Log.empty, ⟨key, fun t => some (g t), rest⟩, state)) c
  have hmap : ∀ rows, Prod.fst <$> Tprf.romRun ((simulateQ (overOracle rowSource) (body key.publicParam)).run'
      (Log.empty, ⟨key, rows, rest⟩, state)) c =ᵈ F (slices rows) := fun rows => by
    have h := ((deferredMap c).run (body key.publicParam) (Log.empty, ⟨key, rows, rest⟩, state) c le_rfl).map Prod.fst
    simp only [Functor.map_map, id] at h
    exact h.symm
  have hfill := (deferredFill.run (C := C) (body key.publicParam) (Log.empty, ⟨key, fun _ => none, rest⟩, state) c).map
    Prod.fst
  simp only [map_bind] at hfill
  exact ((EvalDistEq.bind_right _ hmap).trans (slices_law F)).trans hfill

/-- The two sources of `RowsDeferred`. -/
theorem idealOver_row_deferred {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) :
    runIn (randomOracleModel HashSpec) (idealOver rowSource body) =ᵈ
      runIn (randomOracleModel HashSpec) (idealOver deferredSource body) := by
  simp only [EthLib.Cryptography.SufCma.runIn_randomOracleModel, StateT.run'_eq]
  exact idealOver_row_deferred_at body ∅

end ThresholdLeanXmss.Reduction.StagedRowsProof

namespace ThresholdLeanXmss.Reduction

/-- The rows at the first read. -/
theorem rowsDeferred (C : Committee) : StagedCoupling.RowsDeferred C :=
  ⟨fun _ p => (StagedRowsProof.idealOver_row_deferred _).prEvent_eq p, fun _ _ => (StagedRowsProof.idealOver_row_deferred _).prEvent_eq _⟩

end ThresholdLeanXmss.Reduction

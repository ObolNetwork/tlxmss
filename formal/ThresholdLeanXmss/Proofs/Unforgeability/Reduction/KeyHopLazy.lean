module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.KeyHopRun
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Fiber

/-!
# The key hop: the table of `f` sampled at the start

`eagerSource` is `lazySource` with the whole table of `f` sampled at the start. `lazy_eager` proves
that the ideal experiment has one law over the two sources. The read of `f` at its first read is a
fill of the table (`fills_readTable`). `fills_lazyValue` of
`Proofs/Unforgeability/Tprf/LazyValue.lean` is the same fact for a world of the threshold-PRF
experiment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.KeyHopProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open ThresholdLeanXmss.Tprf
open Tsig (Point)

variable {C : Committee}

/-- The source of the threshold-PRF experiment with the whole table of `f` sampled at the start. -/
def eagerSource : TableSource :=
  { lazySource with
    init := do
      let publicParam ← (liftM ($ᵗ BitVec 128 : ProbComp _) : RomComp _)
      let g ← (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _)
      pure (Tsig.lanes2 publicParam, fun x => some (Tsig.lanes2 (g x))) }

theorem lazySource_init : lazySource.init = ((liftM ($ᵗ BitVec 128 : ProbComp _) : RomComp _) >>= fun publicParam =>
    Pure.pure (Tsig.lanes2 publicParam, fun _ => none) : RomComp (PublicParam × lazySource.State)) := rfl

theorem eagerSource_init : eagerSource.init = ((liftM ($ᵗ BitVec 128 : ProbComp _) : RomComp _) >>= fun publicParam =>
    (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _) >>= fun g =>
      Pure.pure (Tsig.lanes2 publicParam, fun x => some (Tsig.lanes2 (g x))) :
        RomComp (PublicParam × eagerSource.State)) := rfl

theorem overOracle_eagerSource : overOracle (C := C) eagerSource = overOracle lazySource := rfl

/-- The table of `f` with the value `g x` at each point `x` that it does not hold. -/
def fillTable (g : Point → BitVec 128) (table : Table) : Table :=
  fun x => (table x).or (some (Tsig.lanes2 (g x)))

theorem readTable_run (x : Point) (table : Table) :
    (readTable x).run table = match table x with
      | some v => Pure.pure (v, table)
      | none => (fun v => (Tsig.lanes2 v, Function.update table x (some (Tsig.lanes2 v)))) <$>
          (liftM ($ᵗ BitVec 128 : ProbComp _) : RomComp _) := by
  simp only [readTable, StateT.run_bind, StateT.run_get, pure_bind]
  rcases h : table x with _ | v <;> simp

theorem fillTable_update (g : Point → BitVec 128) {table : Table} {x : Point} (h : table x = none)
    (v : BitVec 128) :
    fillTable g (Function.update table x (some (Tsig.lanes2 v))) = fillTable (Function.update g x v) table := by
  funext y
  by_cases hy : y = x
  · subst hy
    simp [fillTable, h]
  · simp [fillTable, hy]

/-- `f` at its first read is a fill. The value of the fill at `x` is the value of the read. -/
theorem fills_readTable (x : Point) : Fills fillTable (readTable x) (readTable x) := fun table c => by
  simp only [readTable_run]
  rcases h : table x with _ | v
  · have hf : ∀ g : Point → BitVec 128, fillTable g table x = some (Tsig.lanes2 (g x)) := fun g => by
      simp [fillTable, h]
    simp only [hf, romRun, simulateQ_pure, StateT.run_pure, simulateQ_map, StateT.run_map]
    rw [show (simulateQ HashSpec.romImpl (liftM ($ᵗ BitVec 128 : ProbComp _) : RomComp _)).run c = _ from
      romRun_liftM _ c]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, fillTable_update _ h]
    have hu := evalDistEq_update_cell x fun u : Point → BitVec 128 =>
      (Pure.pure ((Tsig.lanes2 (u x), fillTable u table), c) : ProbComp _)
    simp only [Function.update_self] at hu
    exact hu.symm
  · have hf : ∀ g : Point → BitVec 128, fillTable g table x = some v := fun g => by simp [fillTable, h]
    simp only [hf]
    exact FillsAt.pure (fun g (z : Digest × Table) => (z.1, fillTable g z.2)) (v, table) c

/-- The fill of the source of the threshold-PRF experiment. -/
def lazyFill : SourceFill (Point → BitVec 128) lazySource where
  fill := fillTable
  read := fills_readTable

/-- The ideal experiment has one law over the source of the threshold-PRF experiment and over the
source with the whole table of `f` sampled at the start. -/
theorem lazy_eager {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) :
    runIn (randomOracleModel HashSpec) (idealOver lazySource body) =ᵈ
      runIn (randomOracleModel HashSpec) (idealOver eagerSource body) := by
  rw [idealOver_eq, idealOver_eq, lazySource_init, eagerSource_init, overOracle_eagerSource]
  simp only [bind_assoc, pure_bind, runIn_liftM_bind]
  refine EvalDistEq.bind_right _ fun state => EvalDistEq.bind_right _ fun publicParam => ?_
  have hfill : ∀ g : Point → BitVec 128, (fun x => some (Tsig.lanes2 (g x))) = fillTable g fun _ => none :=
    fun g => funext fun x => by simp [fillTable]
  simp only [EthLib.Cryptography.SufCma.runIn_randomOracleModel, StateT.run'_eq, hfill]
  have h := (lazyFill.run (C := C) (body (Tsig.lanes2 publicParam)) (Log.empty, fun _ => none, state) ∅).map Prod.fst
  simp only [map_bind] at h
  exact h.symm

end ThresholdLeanXmss.Reduction.KeyHopProof

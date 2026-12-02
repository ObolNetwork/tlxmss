module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.KeyHopRead

/-!
# The key hop, part 2: the law of the table of the row source

On a fixed cache `c₀` and a fixed `P`, the table `pureRead c₀ ⟨key, rows, rest⟩` of a uniform key,
uniform rows and a uniform rest is a uniform table (`rowTable_law`). The proof is a change of
coordinates that is a bijection (`coords_bijective`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.KeyHopProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashOutput ofOutputLanes ofDigestLanes truncateHash highDigest
  hashOutputEquivDigestPair first_lanes_ofOutputLanes last_lanes_ofOutputLanes)
open LeanXmssStaged (IdealKey sampleIdealKey StartTable SeedTable)
open ThresholdLeanXmss.Tprf
open Tsig (Point)

/-! ## The key and the indices -/

/-- The ideal key of `sampleIdealKey` from its three draws. -/
def mkKey (publicParam : BitVec 128) (starts : StartTable) (seeds : SeedTable) : IdealKey :=
  ⟨ofDigestLanes publicParam, fun layer e j => ofOutputLanes (starts (LeanXmssStaged.Layer.isTop layer, e.toFin, j)),
    fun layer e => ofDigestLanes (seeds (LeanXmssStaged.Layer.isTop layer, e.toFin))⟩

theorem sampleIdealKey_eq : sampleIdealKey = (do
    let publicParam ← $ᵗ BitVec 128
    let starts ← $ᵗ StartTable
    let seeds ← $ᵗ SeedTable
    pure (mkKey publicParam starts seeds)) := rfl

/-- The layer of an index of the tables. -/
def layerOf (b : Bool) : Layer := if b then .top else .bottom

theorem layerOf_isTop (layer : Layer) : layerOf (LeanXmssStaged.Layer.isTop layer) = layer := by
  cases layer <;> rfl

theorem isTop_layerOf (b : Bool) : LeanXmssStaged.Layer.isTop (layerOf b) = b := by
  cases b <;> rfl

/-- Position 2 of a chain for `true`, and position 1 for `false`. -/
def posOf (b : Bool) : Fin CHAIN_LENGTH := if b then ⟨2, by decide⟩ else ⟨1, by decide⟩

/-- The even chain of a pair. -/
def evenIdx (j : Fin (V / 2)) : Fin V := ⟨2 * j.val, by have := j.isLt; simp only [V] at *; omega⟩

/-- The odd chain of a pair. -/
def oddIdx (j : Fin (V / 2)) : Fin V := ⟨2 * j.val + 1, by have := j.isLt; simp only [V] at *; omega⟩

/-- The pair of a chain. -/
def halfIdx (i : Fin V) : Fin (V / 2) := ⟨i.val / 2, by have := i.isLt; simp only [V] at *; omega⟩

/-- The low half of a chain start for an even chain, and the high half for an odd chain. -/
def halfBits (k : ℕ) (x : HashOutput) : BitVec 128 := if k = 0 then truncateHash x else highDigest x

theorem evenIdx_halfIdx {i : Fin V} (h : i.val % 2 = 0) : evenIdx (halfIdx i) = i := by
  ext
  simp only [evenIdx, halfIdx]
  omega

theorem oddIdx_halfIdx {i : Fin V} (h : ¬i.val % 2 = 0) : oddIdx (halfIdx i) = i := by
  ext
  simp only [oddIdx, halfIdx]
  omega

theorem halfIdx_evenIdx (j : Fin (V / 2)) : halfIdx (evenIdx j) = j := by
  ext
  simp only [evenIdx, halfIdx]
  omega

theorem halfIdx_oddIdx (j : Fin (V / 2)) : halfIdx (oddIdx j) = j := by
  ext
  simp only [oddIdx, halfIdx]
  omega

theorem evenIdx_mod (j : Fin (V / 2)) : (evenIdx j).val % 2 = 0 := by
  simp only [evenIdx]
  omega

theorem oddIdx_mod (j : Fin (V / 2)) : ¬(oddIdx j).val % 2 = 0 := by
  simp only [oddIdx]
  omega

theorem posOf_decide {mu : Fin CHAIN_LENGTH} (h0 : ¬mu.val = 0) (h2 : mu.val ≤ 2) : posOf (decide (mu.val = 2)) = mu := by
  by_cases h : mu.val = 2
  · simp only [h, decide_true, posOf, ite_true]
    exact Fin.ext h.symm
  · simp only [h, decide_false, posOf, Bool.false_eq_true, ite_false]
    exact Fin.ext (by simp only; omega)

theorem halfBits_symm (k : ℕ) (high low : BitVec 128) :
    halfBits k (hashOutputEquivDigestPair.symm (high, low)) = if k = 0 then low else high := by
  have h := hashOutputEquivDigestPair.apply_symm_apply (high, low)
  have hh : highDigest (hashOutputEquivDigestPair.symm (high, low)) = high := congrArg Prod.fst h
  have hl : truncateHash (hashOutputEquivDigestPair.symm (high, low)) = low := congrArg Prod.snd h
  unfold halfBits
  by_cases hk : k = 0
  · simp [hk, hl]
  · simp [hk, hh]

theorem keyStart_mkKey (publicParam : BitVec 128) (starts : StartTable) (seeds : SeedTable) (layer : Layer)
    (e : UInt32) (i : Fin V) :
    keyStart (mkKey publicParam starts seeds) layer e i =
      Tsig.lanes2 (halfBits (i.val % 2) (starts (LeanXmssStaged.Layer.isTop layer, e.toFin, halfIdx i))) := by
  unfold keyStart halfOf halfBits
  by_cases h : i.val % 2 = 0
  · simp only [h, ite_true]
    exact first_lanes_ofOutputLanes _
  · simp only [h, ite_false]
    exact last_lanes_ofOutputLanes _

/-! ## The coordinates of a table -/

/-- The draws of a key and of the rows, other than `P`. -/
abbrev Coords := StartTable × SeedTable × RowTable

/-- The table with the chain starts, the seeds and the rows of `old` at their points, and `g` at
each other point. -/
def restOf (old : Coords) (g : Point → BitVec 128) : Point → BitVec 128
  | .chain layer e i mu =>
      if mu.val = 0 then halfBits (i.val % 2) (old.1 (LeanXmssStaged.Layer.isTop layer, e.toFin, halfIdx i))
      else if layer = .bottom ∧ mu.val ≤ 2 then old.2.2 (e.toFin, i, decide (mu.val = 2))
      else g (.chain layer e i mu)
  | .randomizer layer e => old.2.1 (LeanXmssStaged.Layer.isTop layer, e.toFin)

/-- The chain starts of a table. A chain start is two halves, and each half is the value at
position 0 of one chain. -/
def startsOf (g : Point → BitVec 128) : StartTable := fun s =>
  hashOutputEquivDigestPair.symm (g (.chain (layerOf s.1) (UInt32.ofFin s.2.1) (oddIdx s.2.2) ⟨0, by decide⟩),
    g (.chain (layerOf s.1) (UInt32.ofFin s.2.1) (evenIdx s.2.2) ⟨0, by decide⟩))

/-- The randomizer seeds of a table. -/
def seedsOf (g : Point → BitVec 128) : SeedTable := fun s => g (.randomizer (layerOf s.1) (UInt32.ofFin s.2))

/-- The values of a table at positions 1 and 2 of the bottom chains. -/
def rowRest (g : Point → BitVec 128) : RowTable := fun s => g (.chain .bottom (UInt32.ofFin s.1) s.2.1 (posOf s.2.2))

/-- The coordinates of a table at the points of `restOf`. These values of `rest` go beside the
table, as `fiberLaw` of `Proofs/Unforgeability/Tprf/Fiber.lean` keeps the old low half. -/
def oldOf (g : Point → BitVec 128) : Coords := (startsOf g, seedsOf g, rowRest g)

theorem restOf_oldOf (g : Point → BitVec 128) : restOf (oldOf g) g = g := by
  funext x
  cases x with
  | randomizer layer e => simp [restOf, oldOf, seedsOf, layerOf_isTop]
  | chain layer e i mu =>
    by_cases h0 : mu.val = 0
    · obtain rfl : mu = ⟨0, by decide⟩ := Fin.ext h0
      simp only [restOf, oldOf, startsOf, ite_true, halfBits_symm, layerOf_isTop, UInt32.ofFin_toFin]
      by_cases hi : i.val % 2 = 0
      · simp only [hi, ite_true, evenIdx_halfIdx hi]
      · simp only [hi, ite_false, oddIdx_halfIdx hi]
    · by_cases hb : layer = .bottom ∧ mu.val ≤ 2
      · obtain ⟨rfl, h2⟩ := hb
        simp only [restOf, h0, h2, and_self, ite_true, ite_false, oldOf, rowRest, UInt32.ofFin_toFin, posOf_decide h0 h2]
      · simp only [restOf, h0, hb, ite_false]

theorem startsOf_restOf (old : Coords) (g : Point → BitVec 128) : startsOf (restOf old g) = old.1 := by
  funext ⟨b, e, j⟩
  simp only [startsOf, restOf, ite_true, isTop_layerOf, UInt32.toFin_ofFin, halfIdx_oddIdx, halfIdx_evenIdx, halfBits,
    oddIdx_mod, evenIdx_mod]
  exact hashOutputEquivDigestPair.symm_apply_apply _

theorem seedsOf_restOf (old : Coords) (g : Point → BitVec 128) : seedsOf (restOf old g) = old.2.1 := by
  funext s
  simp [seedsOf, restOf, isTop_layerOf]

theorem rowRest_restOf (old : Coords) (g : Point → BitVec 128) : rowRest (restOf old g) = old.2.2 := by
  funext ⟨e, i, b⟩
  cases b <;> simp [rowRest, restOf, posOf]

theorem oldOf_restOf (old : Coords) (g : Point → BitVec 128) : oldOf (restOf old g) = old := by
  simp only [oldOf, startsOf_restOf, seedsOf_restOf, rowRest_restOf]

theorem restOf_restOf (old old' : Coords) (g : Point → BitVec 128) : restOf old (restOf old' g) = restOf old g := by
  funext x
  cases x with
  | randomizer layer e => rfl
  | chain layer e i mu =>
    simp only [restOf]
    split_ifs <;> rfl

/-! ## The rows -/

/-- The chain step that a row entry is added to. -/
def rowStep (c₀ : Cache) (key : IdealKey) (e : UInt32) (i : Fin V) : Bool → Digest
  | false => stepAt c₀ key.publicParam e i ⟨0, by decide⟩ (keyStart key .bottom e i)
  | true => stepAt c₀ key.publicParam e i ⟨1, by decide⟩
      (stepAt c₀ key.publicParam e i ⟨0, by decide⟩ (keyStart key .bottom e i))

/-- The row entries plus the chain steps. -/
def adjust (c₀ : Cache) (key : IdealKey) (rows : RowTable) : RowTable := fun s =>
  lanes2Equiv.symm (Tsig.xor (Tsig.lanes2 (rows s)) (rowStep c₀ key (UInt32.ofFin s.1) s.2.1 s.2.2))

theorem xor_xor_cancel_right (a b : Digest) : Tsig.xor (Tsig.xor a b) b = a := by
  cases a
  cases b
  simp [Tsig.xor]

/-- At position 1 or 2 of a bottom chain, the value is the row entry plus a chain step. The step
reads only the start and `c₀`, so the sum with it is a bijection of the row entry. -/
theorem adjust_adjust (c₀ : Cache) (key : IdealKey) (rows : RowTable) : adjust c₀ key (adjust c₀ key rows) = rows := by
  funext s
  have h : Tsig.lanes2 (lanes2Equiv.symm (Tsig.xor (Tsig.lanes2 (rows s)) (rowStep c₀ key (UInt32.ofFin s.1) s.2.1 s.2.2))) =
      Tsig.xor (Tsig.lanes2 (rows s)) (rowStep c₀ key (UInt32.ofFin s.1) s.2.1 s.2.2) :=
    lanes2Equiv.apply_symm_apply _
  simp only [adjust, h, xor_xor_cancel_right]
  exact lanes2Equiv.symm_apply_apply (rows s)

/-- The table of `pureRead` as 128-bit values. -/
def gOf (c₀ : Cache) (publicParam : BitVec 128) (a : Coords) (rest : Point → BitVec 128) : Point → BitVec 128 :=
  fun x => lanes2Equiv.symm (pureRead c₀ ⟨mkKey publicParam a.1 a.2.1, a.2.2, rest⟩ x)

theorem gOf_eq (c₀ : Cache) (publicParam : BitVec 128) (a : Coords) (rest : Point → BitVec 128) :
    gOf c₀ publicParam a rest = restOf (a.1, a.2.1, adjust c₀ (mkKey publicParam a.1 a.2.1) a.2.2) rest := by
  funext x
  cases x with
  | randomizer layer e => exact lanes2Equiv.symm_apply_apply _
  | chain layer e i mu =>
    by_cases h0 : mu.val = 0
    · simp only [gOf, pureRead, restOf, h0, ite_true, keyStart_mkKey]
      exact lanes2Equiv.symm_apply_apply _
    · by_cases hb : layer = .bottom ∧ mu.val ≤ 2
      · obtain ⟨rfl, h2⟩ := hb
        by_cases h1 : mu.val = 1
        · simp [gOf, pureRead, restOf, adjust, rowStep, h1]
        · have h2' : mu.val = 2 := by omega
          simp [gOf, pureRead, restOf, adjust, rowStep, h2']
      · simp only [gOf, pureRead, restOf, h0, hb, ite_false]
        exact lanes2Equiv.symm_apply_apply _

/-! ## The law -/

/-- The change of coordinates is a bijection. -/
theorem coords_bijective (c₀ : Cache) (publicParam : BitVec 128) :
    Function.Bijective (Function.uncurry fun (a : Coords) (rest : Point → BitVec 128) =>
      (gOf c₀ publicParam a rest, oldOf rest)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun z => ((startsOf z.1, seedsOf z.1, adjust c₀ (mkKey publicParam (startsOf z.1) (seedsOf z.1)) (rowRest z.1)),
      restOf z.2 z.1), ?_, ?_⟩
  · rintro ⟨⟨starts, seeds, rows⟩, rest⟩
    simp only [Function.uncurry_apply_pair, gOf_eq, startsOf_restOf, seedsOf_restOf, rowRest_restOf, adjust_adjust,
      restOf_restOf, restOf_oldOf]
  · rintro ⟨g, old⟩
    simp only [Function.uncurry_apply_pair, gOf_eq, adjust_adjust, oldOf_restOf, restOf_restOf]
    exact Prod.ext (restOf_oldOf g) rfl

/-- On a fixed cache and a fixed `P`, the table of uniform chain starts, seeds, rows and rest is
uniform. -/
theorem coords_law (c₀ : Cache) (publicParam : BitVec 128) {β : Type} (K : (Point → BitVec 128) → ProbComp β) :
    ($ᵗ StartTable >>= fun starts => $ᵗ SeedTable >>= fun seeds => $ᵗ RowTable >>= fun rows =>
        $ᵗ (Point → BitVec 128) >>= fun rest => K (gOf c₀ publicParam (starts, seeds, rows) rest)) =ᵈ
      ($ᵗ (Point → BitVec 128) >>= K) := by
  have h := (SampleableType.evalDistEq_uniformSample_pair_of_bijective (coords_bijective c₀ publicParam)).bind_left (fun z => K z.1)
  calc ($ᵗ StartTable >>= fun starts => $ᵗ SeedTable >>= fun seeds => $ᵗ RowTable >>= fun rows =>
        $ᵗ (Point → BitVec 128) >>= fun rest => K (gOf c₀ publicParam (starts, seeds, rows) rest))
      = ($ᵗ Coords >>= fun a => $ᵗ (Point → BitVec 128) >>= fun rest => K (gOf c₀ publicParam a rest)) := by
        simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
    _ =ᵈ ($ᵗ ((Point → BitVec 128) × Coords) >>= fun z => K z.1) := by
        simpa only [bind_assoc, pure_bind] using h
    _ = ($ᵗ (Point → BitVec 128) >>= fun g => $ᵗ Coords >>= fun _ => K g) := by
        rw [SampleableType.uniformSample_prod_eq_bind (Point → BitVec 128) Coords]
        simp only [bind_assoc, pure_bind]
    _ =ᵈ ($ᵗ (Point → BitVec 128) >>= K) := EvalDistEq.bind_right _ fun g => evalDistEq_bind_const _ _

/-- On a fixed cache and a fixed `P`, the table `pureRead` of a uniform key, uniform rows and a
uniform rest is the uniform table of `eagerSource`. -/
theorem rowTable_law (c₀ : Cache) (publicParam : BitVec 128) {β : Type} (K : Table → ProbComp β) :
    ($ᵗ StartTable >>= fun starts => $ᵗ SeedTable >>= fun seeds => $ᵗ RowTable >>= fun rows =>
        $ᵗ (Point → BitVec 128) >>= fun rest => K (rowTable c₀ ⟨mkKey publicParam starts seeds, rows, rest⟩)) =ᵈ
      ($ᵗ (Point → BitVec 128) >>= fun g => K fun x => some (Tsig.lanes2 (g x))) := by
  have h : ∀ starts seeds rows rest, rowTable c₀ ⟨mkKey publicParam starts seeds, rows, rest⟩ =
      fun x => some (Tsig.lanes2 (gOf c₀ publicParam (starts, seeds, rows) rest x)) :=
    fun _ _ _ _ => funext fun _ => congrArg some (lanes2Equiv.apply_symm_apply _).symm
  simp only [h]
  exact coords_law c₀ publicParam fun g => K fun x => some (Tsig.lanes2 (g x))

end ThresholdLeanXmss.Reduction.KeyHopProof

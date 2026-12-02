module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.KeyHopLazy

/-!
# The key hop, part 1: the row read on a fixed cache

A read of `rowRead` at position 1 or 2 of a bottom chain makes the hash calls of the first chain
steps. `Covers c₀` says that the cache `c₀` holds the answer of each such call. From each cache
above `c₀` the read makes no new entry, and it is the pure function `pureRead c₀` of the row state
(`romRun_rowRead`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.KeyHopProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes queryLanes)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open ThresholdLeanXmss.Tprf
open Tsig (Point)

/-- The bytes of the input of a step of a bottom chain. -/
def stepInput (publicParam : PublicParam) (e : UInt32) (i : Fin V) (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    HashInput :=
  lanesBytes (thInput publicParam (.chain .bottom e mu) #[value.lo, value.hi, i.val.toUInt64, 0])

/-- A step of a bottom chain with the answer of the cache `c₀`. -/
def stepAt (c₀ : Cache) (publicParam : PublicParam) (e : UInt32) (i : Fin V) (mu : Fin (CHAIN_LENGTH - 1))
    (value : Digest) : Digest :=
  halfOf 0 (ofOutputLanes ((c₀ (stepInput publicParam e i mu value)).getD 0))

/-- `c₀` holds the answer of each step of a bottom chain. -/
def Covers (c₀ : Cache) : Prop :=
  ∀ publicParam e i mu value, (c₀ (stepInput publicParam e i mu value)).isSome

/-- `rowRead` with the answers of `c₀`, the row interface on a fixed cache. -/
def pureRead (c₀ : Cache) (st : RowState) : Point → Digest
  | .randomizer layer e => st.key.seed layer e
  | .chain layer e i mu =>
      if mu.val = 0 then keyStart st.key layer e i
      else if layer = .bottom ∧ mu.val ≤ 2 then
        if mu.val = 1 then
          Tsig.xor (Tsig.lanes2 (st.rows (e.toFin, i, false)))
            (stepAt c₀ st.key.publicParam e i ⟨0, by decide⟩ (keyStart st.key .bottom e i))
        else
          Tsig.xor (Tsig.lanes2 (st.rows (e.toFin, i, true)))
            (stepAt c₀ st.key.publicParam e i ⟨1, by decide⟩
              (stepAt c₀ st.key.publicParam e i ⟨0, by decide⟩ (keyStart st.key .bottom e i)))
      else Tsig.lanes2 (st.rest (.chain layer e i mu))

variable {c₀ c : Cache}

theorem romRun_bind {β γ : Type} (x : RomComp β) (k : β → RomComp γ) (c : Cache) :
    romRun (x >>= k) c = romRun x c >>= fun z => romRun (k z.1) z.2 := by
  simp only [romRun, simulateQ_bind, StateT.run_bind]

theorem romRun_map {β γ : Type} (f : β → γ) (x : RomComp β) (c : Cache) :
    romRun (f <$> x) c = (fun z => (f z.1, z.2)) <$> romRun x c := by
  simp only [romRun, simulateQ_map, StateT.run_map]

/-- A step of a bottom chain from a cache above a covering cache. -/
theorem romRun_chainStep (hc₀ : Covers c₀) (hc : c₀ ≤ c) (publicParam : PublicParam) (e : UInt32) (i : Fin V)
    (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    romRun (chainStep lanesRom publicParam .bottom e i mu value) c = Pure.pure (stepAt c₀ publicParam e i mu value, c) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hc₀ publicParam e i mu value)
  have hcw : c (stepInput publicParam e i mu value) = some w := hc hw
  simp only [stepAt, hw, Option.getD_some]
  simp only [romRun, chainStep, th, lanesRom, queryLanes, HashSig.oracleHash, simulateQ_bind, simulateQ_pure,
    StateT.run_bind]
  have h12 : (simulateQ HashSpec.romImpl (liftM (liftM (OracleSpec.query (stepInput publicParam e i mu value)) :
      OracleComp HashSpec _) : RomComp _)).run c = Pure.pure (w, c) :=
    (congrArg (fun m => StateT.run m c) (QueryImpl.simulateQ_add_liftM_query_right _ _ _)).trans
      (QueryImpl.withCaching_run_some _ hcw)
  simp only [stepInput] at h12
  simp [StateT.run_map, h12]

/-- From a cache above a covering cache, `rowRead` makes no new entry, and its value is
`pureRead c₀`. -/
theorem romRun_rowRead (hc₀ : Covers c₀) (hc : c₀ ≤ c) (st : RowState) (x : Point) :
    romRun (rowRead st x) c = Pure.pure (pureRead c₀ st x, c) := by
  cases x with
  | randomizer layer e => simp [rowRead, pureRead, romRun]
  | chain layer e i mu =>
    by_cases h0 : mu.val = 0
    · simp [rowRead, pureRead, romRun, h0]
    · by_cases hb : layer = .bottom ∧ mu.val ≤ 2
      · obtain ⟨rfl, h2⟩ := hb
        by_cases h1 : mu.val = 1
        · simp [rowRead, pureRead, h1, romRun_map, romRun_chainStep hc₀ hc]
        · simp [rowRead, pureRead, h0, h1, h2, romRun_bind, romRun_map, romRun_chainStep hc₀ hc]
      · simp [rowRead, pureRead, romRun, h0, hb]

/-- The table of `f` that a row state gives on a fixed cache. -/
def rowTable (c₀ : Cache) (st : RowState) : Table := fun x => some (pureRead c₀ st x)

/-- The row source on a covering cache is a table source, with the table `pureRead c₀ st`. -/
def rowMap (hc₀ : Covers c₀) : SourceMap c₀ rowSource eagerSource where
  map := rowTable c₀
  read x := fun (st : RowState) (c : Cache) (hc : c₀ ≤ c) => by
    change romRun ((readTable x).run (rowTable c₀ st)) c =ᵈ
      (fun z => (Prod.map id (rowTable c₀) z.1, z.2)) <$> romRun ((fun value => (value, st)) <$> rowRead st x) c
    rw [readTable_run, romRun_map, romRun_rowRead hc₀ hc]
    simp only [rowTable, romRun, simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.refl _

/-! ## A covering cache -/

/-- The index of a step of a bottom chain. -/
abbrev StepIndex := PublicParam × UInt32 × Fin V × Fin (CHAIN_LENGTH - 1) × Digest

/-- The input of the step with an index. -/
def stepInputOf (s : StepIndex) : HashInput := stepInput s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

open Classical in
/-- An index of the step with this input, if there is one. -/
def stepDecode (input : HashInput) : Option StepIndex :=
  if h : ∃ s, stepInputOf s = input then some h.choose else none

theorem stepInputOf_of_decode {input : HashInput} {s : StepIndex} (h : stepDecode input = some s) :
    stepInputOf s = input := by
  unfold stepDecode at h
  split_ifs at h with hex
  · cases h
    exact hex.choose_spec

theorem stepDecode_eq (input input' : HashInput) (s : StepIndex) (h : stepDecode input = some s)
    (h' : stepDecode input' = some s) : input = input' :=
  (stepInputOf_of_decode h).symm.trans (stepInputOf_of_decode h')

/-- The empty cache with uniform answers at each step of a bottom chain covers these steps.
`prefill` of `Proofs/Unforgeability/Tprf/EagerPrefill.lean` gives such a cache with no change of
the law. -/
theorem covers_overlay (u : StepIndex → HashOutput) : Covers (overlay stepDecode ∅ u) := by
  intro publicParam e i mu value
  have hex : ∃ s, stepInputOf s = stepInput publicParam e i mu value := ⟨(publicParam, e, i, mu, value), rfl⟩
  simp [overlay_apply, stepDecode, hex]

end ThresholdLeanXmss.Reduction.KeyHopProof

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.CouplingRelation
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.KeyHopLaw

/-!
# The key hop

`keyHop` proves `KeyHop C`. For each body of the ideal experiment, the experiment over `lazySource`
and over `rowSource` has one law (`idealOver_lazy_row`).

1. A sample of the whole table of `f` at the start keeps the law (`lazy_eager`).
2. `prefill` at the empty cache puts a uniform answer at each step of a bottom chain. This keeps the
   law of the whole run in the random-oracle model, so it is a common completion of the two runs.
3. From such a cache, `rowSource` is the table source with the table `pureRead c₀ st` (`rowMap`).
4. On that cache and for each `P`, this table is uniform (`rowTable_law`).

A body does not read the source, so both fields of `Runner.Agrees` follow.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.KeyHopProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (sampleIdealKey StartTable SeedTable)
open ThresholdLeanXmss.Tprf
open Tsig (Point)

variable {C : Committee}

theorem romRun_liftM_bind {α β : Type} (pc : ProbComp α) (k : α → RomComp β) (c : Cache) :
    romRun ((liftM pc : RomComp α) >>= k) c = pc >>= fun a => romRun (k a) c := by
  rw [romRun_bind]
  exact (congrArg (· >>= fun z => romRun (k z.1) z.2) (romRun_liftM pc c)).trans (bind_map_left _ _ _)

theorem rowSource_init : rowSource.init = ((liftM sampleIdealKey : RomComp _) >>= fun key =>
    (liftM ($ᵗ RowTable : ProbComp _) : RomComp _) >>= fun rows =>
      (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _) >>= fun rest =>
        Pure.pure (key.publicParam, ⟨key, rows, rest⟩) : RomComp (PublicParam × rowSource.State)) := rfl

/-- The ideal experiment over `eagerSource` from a cache. -/
theorem romRun_idealOver_eager {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) (c : Cache) :
    romRun (idealOver eagerSource body) c =
      (simulator C).init >>= fun state => $ᵗ BitVec 128 >>= fun publicParam => $ᵗ (Point → BitVec 128) >>= fun g =>
        romRun ((simulateQ (overOracle eagerSource) (body (Tsig.lanes2 publicParam))).run'
          (Log.empty, fun x => some (Tsig.lanes2 (g x)), state)) c := by
  rw [idealOver_eq, eagerSource_init]
  simp only [bind_assoc, pure_bind, romRun_liftM_bind]

/-- The ideal experiment over `rowSource` from a cache. -/
theorem romRun_idealOver_row {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) (c : Cache) :
    romRun (idealOver rowSource body) c =
      (simulator C).init >>= fun state => $ᵗ BitVec 128 >>= fun publicParam => $ᵗ StartTable >>= fun starts =>
        $ᵗ SeedTable >>= fun seeds => $ᵗ RowTable >>= fun rows => $ᵗ (Point → BitVec 128) >>= fun rest =>
          romRun ((simulateQ (overOracle rowSource) (body (mkKey publicParam starts seeds).publicParam)).run'
            (Log.empty, ⟨mkKey publicParam starts seeds, rows, rest⟩, state)) c := by
  rw [idealOver_eq, rowSource_init]
  simp only [bind_assoc, pure_bind, romRun_liftM_bind, sampleIdealKey_eq]

/-- The two sources on a covering cache. -/
theorem idealOver_eager_row {c₀ : Cache} (hc₀ : Covers c₀) {α : Type}
    (body : PublicParam → OracleComp (DistinguisherSpec C) α) :
    Prod.fst <$> romRun (idealOver eagerSource body) c₀ =ᵈ Prod.fst <$> romRun (idealOver rowSource body) c₀ := by
  rw [romRun_idealOver_eager, romRun_idealOver_row]
  simp only [map_bind]
  refine EvalDistEq.bind_right _ fun state => EvalDistEq.bind_right _ fun publicParam => ?_
  let F : Table → ProbComp α := fun table => Prod.fst <$>
    romRun ((simulateQ (overOracle eagerSource) (body (Tsig.lanes2 publicParam))).run' (Log.empty, table, state)) c₀
  have hstep : ∀ starts seeds rows rest, Prod.fst <$> romRun ((simulateQ (overOracle rowSource)
      (body (mkKey publicParam starts seeds).publicParam)).run' (Log.empty, ⟨mkKey publicParam starts seeds, rows, rest⟩,
        state)) c₀ =ᵈ F (rowTable c₀ ⟨mkKey publicParam starts seeds, rows, rest⟩) := fun starts seeds rows rest => by
    have h := ((rowMap hc₀).run (body (Tsig.lanes2 publicParam))
      (Log.empty, ⟨mkKey publicParam starts seeds, rows, rest⟩, state) c₀ le_rfl).map Prod.fst
    simp only [Functor.map_map, id] at h
    exact h.symm
  refine ((rowTable_law c₀ publicParam F).symm.trans ?_)
  exact EvalDistEq.bind_right _ fun starts => EvalDistEq.bind_right _ fun seeds => EvalDistEq.bind_right _ fun rows =>
    EvalDistEq.bind_right _ fun rest => (hstep starts seeds rows rest).symm

/-- The ideal experiment of each body has one law over the source of the threshold-PRF experiment
and over the row source. -/
theorem idealOver_lazy_row {α : Type} (body : PublicParam → OracleComp (DistinguisherSpec C) α) :
    runIn (randomOracleModel HashSpec) (idealOver lazySource body) =ᵈ
      runIn (randomOracleModel HashSpec) (idealOver rowSource body) := by
  refine (lazy_eager body).trans ?_
  simp only [EthLib.Cryptography.SufCma.runIn_randomOracleModel]
  refine ((prefill stepDecode stepDecode_eq _ ∅).trans ?_).trans (prefill stepDecode stepDecode_eq _ ∅).symm
  refine EvalDistEq.bind_right _ fun u => ?_
  simpa only [StateT.run'_eq] using idealOver_eager_row (covers_overlay u) body

end ThresholdLeanXmss.Reduction.KeyHopProof

namespace ThresholdLeanXmss.Reduction

/-- The key hop. -/
theorem keyHop (C : Committee) : KeyHop C :=
  ⟨fun _ p => (KeyHopProof.idealOver_lazy_row _).prEvent_eq p, fun _ _ => (KeyHopProof.idealOver_lazy_row _).prEvent_eq _⟩

end ThresholdLeanXmss.Reduction

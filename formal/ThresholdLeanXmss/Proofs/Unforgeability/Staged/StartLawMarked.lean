module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStart
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawStructural

/-!
# Proofs: the marked start in three parts

A start of the model with words sits between the source and the public start.
Part 1 gives the marks of a warm cache from its view, its seeds and its words.
Part 2 is the law of these words. Part 3 compares the model with words and the public start.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.honestKeygen Digest Encoding HashOutput HashSpec Randomness TopIndex)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The start of the model with words -/

/-- The view and the marks of a public start. -/
noncomputable def markedOf (r : RightStart) :=
  (r.view, rightMark r)

/-- The public start of a view, its seeds and its words. The edges are not marks. -/
def startOfWords (v : View) (seeds : SeedTable) (topWords : TopIndex → HashOutput)
    (commitmentWords : Fin UInt32.size → HashOutput) : RightStart :=
  ⟨v, fun _ => 0, seeds, topWords, commitmentWords⟩

/-- The top base of each top word is its first half. -/
noncomputable def topBaseOfWords (topWords : TopIndex → HashOutput) : TopIndex → Randomness :=
  fun b => toRandomness (Xmss.halfOf 0 (HashSig.ofOutputLanes (topWords b)))

/-- The model key generation of an ideal key, with the top bases of the top words. -/
noncomputable def idealWordKeygen (key : IdealKey) (topWords : TopIndex → HashOutput) :
    OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
  Concrete.honestKeygen (idealParameter key) (idealSecret key) (idealTopSecret key)
    fun b _ => pure (topBaseOfWords topWords b)

/-- The start of the model with words. -/
noncomputable def wordStartLaw : ProbComp RightStart := do
  let p ← $ᵗ BitVec 128
  let starts ← $ᵗ StartTable
  let seeds ← $ᵗ SeedTable
  let topWords ← $ᵗ (TopIndex → HashOutput)
  let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
  let run ← (simulateQ randomOracle (idealWordKeygen (keyOf p starts seeds) topWords)).run ∅
  pure (startOfWords (viewOfRun (keyOf p starts seeds) run) seeds topWords commitmentWords)

/-- The view, the seeds and the words of a public start. -/
def startWords (r : RightStart) :=
  (r.view, r.seeds, r.topWords, r.commitmentWords)

/-- The marks of a public start do not read its edges. -/
theorem markedOf_startOfWords (r : RightStart) :
    markedOf (startOfWords r.view r.seeds r.topWords r.commitmentWords) = markedOf r := by
  cases r
  rfl

/-! ## The three parts -/

-- The run is irreducible, so no linter reduces a statement about its support.
/-- The run of the hash part of `WarmKeys` for one ideal key. -/
@[irreducible] noncomputable def warmRun (key : IdealKey) :
    ProbComp ((PublicKeyA × StateA) × QueryCache HashSpec) :=
  (simulateQ randomOracle (warmHash key)).run ∅

theorem warmRun_eq (key : IdealKey) :
    warmRun key = (simulateQ randomOracle (warmHash key)).run ∅ := by
  unfold warmRun
  rfl

/-- The view and the marks of a start of the source. -/
noncomputable def markedSource (x : Input) :=
  (viewOf x, sourceMark (x, viewOf x))

/-- The word of a cache at the top base input of key `b`, at the replayed root. -/
noncomputable def topWordsOf (key : IdealKey) (c : QueryCache HashSpec) : TopIndex → HashOutput :=
  fun b => (c (topBaseInput key (b, replayRoot key c b))).getD 0

/-- The word of a cache at the commitment input of each bottom key. -/
noncomputable def commitmentWordsOf (key : IdealKey) (c : QueryCache HashSpec) :
    Fin UInt32.size → HashOutput :=
  fun e => (c (commitmentInputs key.publicParam key e)).getD 0

/-- Part 1 gives the marks of a warm cache. The marks of each warm run are those of the public
start of its view, its seeds and its words. -/
def SourceMarksOfWords : Prop :=
  ∀ (p : BitVec 128) (starts : StartTable) (seeds : SeedTable),
    ∀ w ∈ support (warmRun (keyOf p starts seeds)),
      markedSource (wrapKeys w.1, w.2) =
        markedOf (startOfWords
          (viewOfRun (keyOf p starts seeds)
            (replayRun w.2 (replayKeygen (keyOf p starts seeds) w.2)))
          seeds (topWordsOf (keyOf p starts seeds) w.2)
          (commitmentWordsOf (keyOf p starts seeds) w.2))

/-- Part 2 is the law of the words of a warm cache. The replay and these words have the law of
uniform words and the model key generation. Its top bases are the first halves of the top words. -/
def SourceWordsLaw : Prop :=
  ∀ key ∈ support sampleIdealKey,
    ((fun w => (replayRun w.2 (replayKeygen key w.2), topWordsOf key w.2,
        commitmentWordsOf key w.2)) <$> warmRun key) =ᵈ
      (do
        let topWords ← $ᵗ (TopIndex → HashOutput)
        let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
        let run ← (simulateQ randomOracle (idealWordKeygen key topWords)).run ∅
        pure (run, topWords, commitmentWords))

/-- Part 3 compares the model with words and the public start. The view, the seeds and the words
of the start of the model with words have the law of those of the public start. -/
def ModelWordsLaw : Prop :=
  (startWords <$> wordStartLaw) =ᵈ (startWords <$> rightStartLaw)

/-! ## The composition -/

/-- Two maps that agree on the support have the same law. -/
theorem evalDist_map_congr_of_support {α β : Type} (x : ProbComp α) (f g : α → β)
    (h : ∀ a ∈ support x, f a = g a) : (f <$> x) =ᵈ (g <$> x) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact OracleComp.EvalDistEq.bind_congr_of_support _ fun a ha =>
    .of_eq (by rw [Function.comp_apply, Function.comp_apply, h a ha])

-- The warm run stays a variable, so no linter reduces a statement about its support.
/-- Parts 1 and 2 give the law of the marks of the source at one key and its seeds. -/
theorem markedAtKey_of_parts (key : IdealKey) (seeds : SeedTable)
    (warm : ProbComp ((PublicKeyA × StateA) × QueryCache HashSpec))
    (hmarks : ∀ w ∈ support warm, markedSource (wrapKeys w.1, w.2) =
      markedOf (startOfWords (viewOfRun key (replayRun w.2 (replayKeygen key w.2))) seeds
        (topWordsOf key w.2) (commitmentWordsOf key w.2)))
    (hwords : ((fun w => (replayRun w.2 (replayKeygen key w.2), topWordsOf key w.2,
        commitmentWordsOf key w.2)) <$> warm) =ᵈ
      (do
        let topWords ← $ᵗ (TopIndex → HashOutput)
        let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
        let run ← (simulateQ randomOracle (idealWordKeygen key topWords)).run ∅
        pure (run, topWords, commitmentWords))) :
    ((fun w => markedSource (wrapKeys w.1, w.2)) <$> warm) =ᵈ
      (do
        let topWords ← $ᵗ (TopIndex → HashOutput)
        let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
        let run ← (simulateQ randomOracle (idealWordKeygen key topWords)).run ∅
        markedOf <$> pure (startOfWords (viewOfRun key run) seeds topWords commitmentWords)) := by
  refine (evalDist_map_congr_of_support warm _ (fun w => markedOf (startOfWords
    (viewOfRun key (replayRun w.2 (replayKeygen key w.2))) seeds (topWordsOf key w.2)
    (commitmentWordsOf key w.2))) hmarks).trans ?_
  have h := hwords.map fun y => markedOf (startOfWords (viewOfRun key y.1) seeds y.2.1 y.2.2)
  rw [Functor.map_map] at h
  refine h.trans (.of_eq ?_)
  simp only [map_bind, map_pure]

/-- An ideal key of three tables is a key of the draw. -/
theorem keyOf_mem_support (p : BitVec 128) (starts : StartTable) (seeds : SeedTable) :
    keyOf p starts seeds ∈ support sampleIdealKey := by
  rw [sampleIdealKey_eq]
  simp only [support_bind, support_uniformSample, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff, Set.mem_univ, exists_const]
  exact ⟨p, starts, seeds, rfl⟩

/-- Parts 1 and 2 give the law of the view and the marks of the source. -/
theorem sourceMarked_of_parts (hmarks : SourceMarksOfWords) (hwords : SourceWordsLaw) :
    (markedSource <$> (simulateQ HashSpec.romImpl WarmKeys).run ∅) =ᵈ
      (markedOf <$> wordStartLaw) := by
  rw [warmKeys_run_eq, map_bind, sampleIdealKey_eq]
  simp only [← warmRun_eq]
  unfold wordStartLaw
  simp only [bind_assoc, pure_bind, map_bind]
  refine EvalDistEq.bind_right _ fun p => EvalDistEq.bind_right _ fun starts =>
    EvalDistEq.bind_right _ fun seeds => ?_
  rw [Functor.map_map]
  exact markedAtKey_of_parts (keyOf p starts seeds) seeds (warmRun (keyOf p starts seeds))
    (hmarks p starts seeds) (hwords (keyOf p starts seeds) (keyOf_mem_support p starts seeds))

/-- The three parts give the marked start of the run of `WarmKeys`. -/
theorem markedStart_of_parts (hmarks : SourceMarksOfWords) (hwords : SourceWordsLaw)
    (hmodel : ModelWordsLaw) :
    MarkedStart ((simulateQ HashSpec.romImpl WarmKeys).run ∅) viewOf := by
  refine (sourceMarked_of_parts hmarks hwords).trans ?_
  have h := hmodel.map fun y => markedOf (startOfWords y.1 y.2.1 y.2.2.1 y.2.2.2)
  rw [Functor.map_map, Functor.map_map] at h
  simp only [startWords, markedOf_startOfWords] at h
  exact h

end LeanXmssStaged.CappedChain

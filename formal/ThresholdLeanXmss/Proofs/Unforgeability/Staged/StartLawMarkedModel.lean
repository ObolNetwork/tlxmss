module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawMarkedSource

/-!
# Proofs: the model with words

At each fixed top base, the model view has the law of the programmed view. Thus the model start
with words and the public start agree in the joint law of the view, the seeds and both word tables.
The model start sets `edgeHigh` to zero. The marked start follows from the law of the warm words.
The proof follows `evalDist_actualGlobalChainKeygen_eq_programmedAllChainTrajectories` and
`evalDist_coupledGlobalChainKeygen_eq_programmedTrajectories` with the top base fixed.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (ChainIndex Concrete.CacheReplay.randomOracle_cache_le Concrete.honestKeygen
    Concrete.honestKeygenFrom Concrete.samplePublicParameter Digest Encoding HashOutput HashSpec
    LeafIndex PublicParameter Randomness TopIndex honestKeygenFrom_coversKeyChains)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The programmed view of a material and a run of key generation. -/
noncomputable def programmedViewOf (parameter : PublicParameter)
    (material : GlobalChainTrajectoryMaterial)
    (run : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec) : View :=
  ({ start := material.1, table := globalChainTrajectoryMaterialTable material, run := run } :
    CoupledGlobalChainKeygenView).toProgrammedView parameter

/-- At one parameter and one top base, the view from fresh chain starts has the law of the
programmed view. -/
theorem keygenView_eq_programmed (parameter : PublicParameter) (topBase : TopIndex → Randomness) :
    (Concrete.sampleChainStarts >>= fun start =>
      (simulateQ randomOracle (Concrete.honestKeygenFrom parameter start topBase)).run ∅ >>=
        fun run =>
        pure (keygenViewOfRun parameter start run)) =ᵈ
      (programmedGlobalChainTrajectoryMaterial parameter >>= fun material =>
        (simulateQ randomOracle (Concrete.honestKeygenFrom parameter material.1 topBase)).run
          material.2.2 >>= fun run => pure (programmedViewOf parameter material run)) := by
  have hview : ∀ material ∈ support (programmedGlobalChainTrajectoryMaterial parameter),
      ∀ run ∈ support ((simulateQ randomOracle
        (Concrete.honestKeygenFrom parameter material.1 topBase)).run material.2.2),
      programmedViewOf parameter material run = keygenViewOfRun parameter material.1 run := by
    intro material hmaterial run hrun
    unfold programmedViewOf CoupledGlobalChainKeygenView.toProgrammedView keygenViewOfRun
    rw [programmedGlobalChainTrajectoryMaterial_table_eq_keygenTable parameter material
      hmaterial run.2 (Concrete.CacheReplay.randomOracle_cache_le _ _ _ hrun) run.1.2]
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_congr_of_support _ fun material hm =>
    OracleComp.EvalDistEq.bind_congr_of_support _ fun run hrun =>
      .of_eq (congrArg pure (hview material hm run hrun))).symm
  unfold programmedGlobalChainTrajectoryMaterial
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun start => ?_
  refine ((evalDist_run_eq_allChainTrajectories_then parameter start _
    (honestKeygenFrom_coversKeyChains parameter start topBase) allChains ∅).bind_left _).trans ?_
  simp only [bind_assoc]
  exact (evalDist_allChainTrajectories_eq_programmed parameter start allChains ∅
    allChains_nodup (by simp [AllChainAddressesAbsent])).bind_left _

/-! ## The view at one top word -/

/-- The ideal key of a parameter and chain starts, with zero seeds. The view does not read seeds. -/
def keyOfStarts (p : BitVec 128) (starts : StartTable) : IdealKey :=
  keyOf p starts fun _ => 0

theorem wordKeygen_keyOf (p : BitVec 128) (starts : StartTable) (seeds : SeedTable)
    (topWords : TopIndex → HashOutput) :
    idealWordKeygen (keyOf p starts seeds) topWords = idealWordKeygen
        (keyOfStarts p starts) topWords :=
  rfl

theorem viewOfRun_keyOf (p : BitVec 128) (starts : StartTable) (seeds : SeedTable) :
    viewOfRun (keyOf p starts seeds) = viewOfRun (keyOfStarts p starts) :=
  rfl

/-- The view of the model with words at one top word. -/
noncomputable def wordView (topWords : TopIndex → HashOutput) : ProbComp View := do
  let p ← $ᵗ BitVec 128
  let starts ← $ᵗ StartTable
  let run ← (simulateQ randomOracle (idealWordKeygen (keyOfStarts p starts) topWords)).run ∅
  pure (viewOfRun (keyOfStarts p starts) run)

/-- The view of the public start at one top word. -/
noncomputable def publicView (topWords : TopIndex → HashOutput) : ProbComp View := do
  let parameter ← Concrete.samplePublicParameter
  let material ← programmedGlobalChainTrajectoryMaterial parameter
  let run ← (simulateQ randomOracle (Concrete.honestKeygenFrom parameter material.1
    (topBaseOfWords topWords))).run material.2.2
  pure (programmedViewOf parameter material run)

/-- At one top word, the model view has the law of the public view. -/
theorem wordView_eq_publicView (topWords : TopIndex → HashOutput) :
    wordView topWords =ᵈ publicView topWords := by
  let F : PublicParameter → (LeafIndex → ChainIndex → Digest) → (TopIndex → ChainIndex → Digest) →
      ProbComp View := fun P s ts =>
    (simulateQ randomOracle (Concrete.honestKeygen P s ts
      fun b _ => pure (topBaseOfWords topWords b))).run ∅ >>= fun run => pure (modelView P s ts run)
  have hkey : wordView topWords =ᵈ
      (sampleIdealKey >>= fun key =>
        F (idealParameter key) (idealSecret key) (idealTopSecret key)) := by
    rw [sampleIdealKey_eq]
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun p => EvalDistEq.bind_right _ fun starts => ?_
    exact (EvalDistEq.bind_const _ _).symm
  refine (hkey.trans (evalDist_idealKey F)).trans ?_
  refine EvalDistEq.bind_right _ fun parameter => ?_
  refine EvalDistEq.trans ?_ (keygenView_eq_programmed parameter (topBaseOfWords topWords))
  unfold Concrete.sampleChainStarts
  simp only [bind_assoc, pure_bind]
  rfl

/-! ## The order of the independent draws -/

/-- One draw moves past two independent draws. -/
theorem bind_swap_two {α β γ δ : Type} (mx : ProbComp α) (C : ProbComp β) (D : ProbComp γ)
    (f : α → β → γ → ProbComp δ) :
    (mx >>= fun a => C >>= fun b => D >>= fun c => f a b c) =ᵈ
      (C >>= fun b => D >>= fun c => mx >>= fun a => f a b c) :=
  (EvalDistEq.bind_bind_swap _ _ _).trans
    (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_bind_swap _ _ _)

/-- One draw moves past three independent draws. -/
theorem bind_swap_three {α β γ δ ε : Type} (mx : ProbComp α) (C : ProbComp β) (D : ProbComp γ)
    (E : ProbComp δ) (f : α → β → γ → δ → ProbComp ε) :
    (mx >>= fun a => C >>= fun b => D >>= fun c => E >>= fun d => f a b c d) =ᵈ
      (C >>= fun b => D >>= fun c => E >>= fun d => mx >>= fun a => f a b c d) :=
  (EvalDistEq.bind_bind_swap _ _ _).trans
    (EvalDistEq.bind_right _ fun _ => bind_swap_two _ _ _ _)

/-- The view, the seeds and the words of the start of the model with words. -/
theorem startWords_wordStartLaw :
    (startWords <$> wordStartLaw) =ᵈ (do
      let seeds ← $ᵗ SeedTable
      let topWords ← $ᵗ (TopIndex → HashOutput)
      let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
      let v ← wordView topWords
      pure (v, seeds, topWords, commitmentWords)) := by
  simp only [wordStartLaw, wordView, startWords, startOfWords, map_bind, map_pure, bind_assoc,
    pure_bind, wordKeygen_keyOf, viewOfRun_keyOf]
  exact (EvalDistEq.bind_right _ fun _ => bind_swap_three _ _ _ _ _).trans
    (bind_swap_three _ _ _ _ _)

/-- The view, the seeds and the words of the public start. -/
theorem startWords_rightStartLaw :
    (startWords <$> rightStartLaw) =ᵈ (do
      let seeds ← $ᵗ SeedTable
      let topWords ← $ᵗ (TopIndex → HashOutput)
      let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
      let v ← publicView topWords
      pure (v, seeds, topWords, commitmentWords)) := by
  simp only [rightStartLaw, publicView, startWords, map_bind, map_pure, bind_assoc, pure_bind]
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_const _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ => bind_swap_two _ _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun _ => bind_swap_three _ _ _ _ _).trans ?_
  exact (bind_swap_three _ _ _ _ _).trans (EvalDistEq.bind_bind_swap _ _ _)

/-- Part 3 of the marked start holds. -/
theorem modelWordsLaw : ModelWordsLaw :=
  (startWords_wordStartLaw.trans (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun t =>
    EvalDistEq.bind_right _ fun _ => (wordView_eq_publicView t).bind_left _)).trans
      startWords_rightStartLaw.symm

/-- The law of the words of a warm cache gives the marked start of the run of `WarmKeys`. -/
theorem markedStart_of_sourceWordsLaw (hwords : SourceWordsLaw) :
    MarkedStart ((simulateQ HashSpec.romImpl WarmKeys).run ∅) viewOf :=
  markedStart_of_parts sourceMarksOfWords hwords modelWordsLaw

end LeanXmssStaged.CappedChain

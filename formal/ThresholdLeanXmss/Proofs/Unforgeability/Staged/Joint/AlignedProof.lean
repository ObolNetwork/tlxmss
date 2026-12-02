module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedRun
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.WinAnalysis

/-!
# The aligned coupling from the step contracts

The middle experiment couples with the joint experiment in four parts.

They are the start, the run of the adversary, the check and the final probes.

A hit of the joint trace on a prefix is a hit of the whole trace, which is within the joint fuel.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec ENNReal OracleComp.ProgramLogic.Relational
open XmssSecurity (Digest HashSpec OracleWorld)
open XmssSecurity.FirstLaneOracleSimulation
open XmssSecurity.CappedChain
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-! ## The joint experiment in the form of the composition -/

/-- A joint table is the joint table of its two halves. -/
theorem jointTable_comp (table : JointIndex → Digest) :
    jointTable (table ∘ Sum.inl) (table ∘ Sum.inr) = table := by
  funext i
  cases i <;> rfl

/-- The joint experiment draws the public start before the table, in law. -/
theorem eagerExperiment_jointProgram (a : AdvD) :
    (do
      let p ← (do
        let r ← jointStartLaw
        let table ← XmssSecurity.RevealProbeOracleSimulation.eagerTableSample (Index := JointIndex)
        pure (r, table))
      let y ← (simulateQ (eagerTraceImpl p.2) (jointInitial p.1)).run
      let w ← (simulateQ (eagerTraceImpl p.2) (do
        let x ← (simulateQ (jointImpl p.1) (withTrace a.main (rightPublicKey p.1 y.1.right))).run
          y.1
        jointFinish p.1 (rightPublicKey p.1 y.1.right) x.1 x.2)).run
      pure (p.2, ((p.1, w.1), y.2 ++ (w.2 ++ (liftGlobalChainTrace
        (jointResultProbes p.1 w.1)).map (LeanXmssStaged.ObservedAction.reindex Sum.inl))))) =ᵈ
      eagerExperiment (jointProgram a) := by
  have hsim : ∀ table : JointIndex → Digest,
      (simulateQ (eagerTraceImpl table) (jointProgram a)).run = (do
        let r ← jointStartLaw
        let y ← (simulateQ (eagerTraceImpl table) (jointInitial r)).run
        let w ← (simulateQ (eagerTraceImpl table) (do
          let x ← (simulateQ (jointImpl r) (withTrace a.main (rightPublicKey r y.1.right))).run y.1
          jointFinish r (rightPublicKey r y.1.right) x.1 x.2)).run
        pure ((r, w.1), y.2 ++ (w.2 ++ (liftGlobalChainTrace (jointResultProbes r w.1)).map
          (LeanXmssStaged.ObservedAction.reindex Sum.inl)))) := fun table => by
    have h := simulate_jointProgram a (table ∘ Sum.inl) (table ∘ Sum.inr)
    rwa [jointTable_comp] at h
  unfold eagerExperiment
  simp only [hsim, bind_assoc, pure_bind]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-! ## The run and the check -/

/-- A pair of computations couples with each post that holds everywhere. -/
theorem relTriple_of_forall {α β : Type} (oa : ProbComp α) (ob : ProbComp β) {R : α → β → Prop}
    (h : ∀ a b, R a b) : RelTriple oa ob R :=
  relTriple_post_mono (relTriple_prod (P := fun _ => True) (Q := fun _ => True)
    (fun _ _ => trivial) fun _ _ => trivial) fun a b _ => h a b

/-- The run of the adversary and the check couple from the contracts. The joint trace has a hit.

Else the traces embed, the final probes are equal and the middle run has no guess of a seed. -/
theorem relTriple_runFinish_of_contracts {r : RightStart} {seeds : SeedTable}
    {chain : GlobalChainValueIndex → Digest} (h : JointContracts r seeds chain)
    (publicKey : PublicKeyA)
    (main : OracleComp AdversarySpec (SufCma.Forgery Xmss.Message AnswerA))
    (left : RightState) (right : JointState) (middle : ActionTrace GlobalChainValueIndex)
    (joint : ActionTrace JointIndex)
    (hrel : RunAligned r seeds publicKey left right middle joint []) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain) (do
        let x ← (simulateQ (rightImpl (r.withSeeds seeds)) ((simulateQ traceImpl main).run)).run
          left
        rightFinishOf (r.withSeeds seeds) publicKey Prod.fst x.1 x.2)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (do
        let x ← (simulateQ (jointImpl r) ((simulateQ traceImpl main).run)).run right
        jointFinish r publicKey x.1 x.2)).run)
      (fun w w' => CombinedHit (jointTable chain seeds) (joint ++ w'.2) ∨
        (Embeds (middle ++ w.2) (joint ++ w'.2) ∧
          rightResultProbes (r.withSeeds seeds) (w.1.1.1, w.1.2) = jointResultProbes r w'.1 ∧
          ¬ MiddleSeedGuess (r.withSeeds seeds, publicKey, w.1))) := by
  rw [eagerTrace_run_bind, eagerTrace_run_bind]
  refine relTriple_bind
    (relTriple_run_of_contracts h.step publicKey main left right middle joint [] hrel) ?_
  rintro ⟨⟨outx, sx⟩, tx⟩ ⟨⟨outy, sy⟩, ty⟩ hpost
  dsimp only at hpost ⊢
  rcases hpost with hhit | ⟨rfl, hrun⟩
  · refine relTriple_map (relTriple_of_forall _ _ fun a c => Or.inl ?_)
    dsimp only
    rw [← List.append_assoc]
    exact CombinedHit.append_of_prefix _ _ _ hhit
  · refine relTriple_map (relTriple_post_mono
      (h.finish publicKey outx sx sy (middle ++ tx) (joint ++ ty) hrun.aligned) ?_)
    rintro ⟨⟨resa, sa⟩, ta⟩ ⟨⟨resc, sc⟩, tc⟩ hfinish
    dsimp only at hfinish ⊢
    rcases hfinish with hhit | ⟨ha, hc, hembeds, hprobes, hopening⟩
    · exact Or.inl (by rw [← List.append_assoc]; exact hhit)
    · refine Or.inr ⟨by rw [← List.append_assoc, ← List.append_assoc]; exact hembeds, hprobes, ?_⟩
      subst ha
      rintro (hguess | hopen)
      · exact hrun.unguessed (by simpa [RightTraced.trace] using hguess)
      · exact hopening hopen

/-! ## The whole experiment -/

/-- The middle experiment couples with the joint experiment, from the contracts.

The joint trace has a hit, or the good case on the line of the post holds. -/
theorem relTriple_jointProgram_of_contracts
    (h : ∀ r ∈ support jointStartLaw, ∀ (seeds : SeedTable)
      (chain : GlobalChainValueIndex → Digest), JointContracts r seeds chain)
    (a : AdvD) :
    RelTriple (eagerExperiment (rightProgramTraced a)) (eagerExperiment (jointProgram a))
      (fun y w => CombinedHit w.1 w.2.2 ∨
        -- The middle table is the left part of the joint table.
        --
        -- The middle trace embeds in the joint trace, and the middle run has no guess of a seed.
        (y.1 = w.1 ∘ Sum.inl ∧ Embeds y.2.2 w.2.2 ∧ ¬ MiddleSeedGuess y.2.1)) := by
  refine relTriple_of_evalDistEq_left (eagerExperiment_rightProgramTraced a).symm
    (relTriple_of_evalDistEq_right (eagerExperiment_jointProgram a) ?_)
  refine relTriple_bind (relTriple_with_support (jointStart_projects_firstLane jointTableSplits)) ?_
  rintro ⟨r', chain⟩ ⟨r, table⟩ ⟨⟨hr, hchain⟩, -, hsupport⟩
  obtain ⟨chain', seeds, rfl⟩ : ∃ chain' seeds, table = jointTable chain' seeds :=
    ⟨_, _, (jointTable_comp table).symm⟩
  have hr' : r' = r.withSeeds seeds := hr
  have hchain' : chain = chain' := hchain
  subst hr' hchain'
  have hstart : r ∈ support jointStartLaw := by
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      Prod.mk.injEq] at hsupport
    obtain ⟨r₀, hr₀, -, -, rfl, -⟩ := hsupport
    exact hr₀
  have hcontracts := h r hstart seeds chain
  dsimp only
  refine relTriple_bind hcontracts.start ?_
  rintro ⟨sl, tl⟩ ⟨sr, tr⟩ ⟨haligned, hnone, hpk⟩
  dsimp only at haligned hnone hpk ⊢
  rw [hpk]
  have hrel : RunAligned r seeds (rightPublicKey r sr.right) sl sr tl tr [] :=
    ⟨haligned, fun i hi => absurd (hnone i) hi, by
      rintro ⟨before, input, output, after, htrace, -⟩
      simp at htrace⟩
  refine relTriple_bind (relTriple_runFinish_of_contracts hcontracts (rightPublicKey r sr.right)
    (a.main (rightPublicKey r sr.right)) sl sr tl tr hrel) ?_
  rintro w w' hpost
  refine relTriple_pure_pure ?_
  dsimp only
  rcases hpost with hhit | ⟨hembeds, hprobes, hguess⟩
  · exact Or.inl (by rw [← List.append_assoc]; exact CombinedHit.append_of_prefix _ _ _ hhit)
  · refine Or.inr ⟨rfl, ?_, hguess⟩
    rw [← List.append_assoc, ← List.append_assoc, hprobes]
    exact hembeds.append (embeds_map_inl _)

/-- The aligned coupling of the middle program with the joint program, from the contracts. -/
theorem jointProgramAligned_of_contracts
    (h : ∀ r ∈ support jointStartLaw, ∀ (seeds : SeedTable)
      (chain : GlobalChainValueIndex → Digest), JointContracts r seeds chain) :
    JointProgramAligned := by
  intro q a hbounded
  refine relTriple_post_mono (relTriple_with_support (relTriple_jointProgram_of_contracts h a)) ?_
  rintro y w ⟨hpost, -, hw⟩
  have hfuel : enforceHazardTrace (q + 172 + 290 + 1) w.2.2 = w.2.2 :=
    enforceHazardTrace_eq_self_of_count_le _ _ (jointProgram_hazardCount_le q a hbounded w hw)
  rw [hfuel]
  rcases hpost with hhit | ⟨htable, hembeds, hguess⟩
  · exact Or.inl hhit
  · exact Or.inr ⟨htable, hembeds, fun hseed => absurd hseed hguess⟩

end LeanXmssStaged.CappedChain

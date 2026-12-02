module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedSteps
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.SignStep

/-!
# The step contracts of the requests

The step theorems of the answers give the contracts of `opening`, `tree`, `sign` and `find`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open XmssSecurity (Digest HashSpec OracleWorld)
open XmssSecurity.FirstLaneOracleSimulation (ActionTrace ObservedAction CombinedHit eagerTraceImpl)
open XmssSecurity.CappedChain
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-- The step contract of `opening` holds. A refusal keeps the seeds of the joint state.

A grant records the true seed with its one reveal. -/
theorem stepCouples_opening (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) (e : Xmss.LeafIndex) (m : Xmss.Message) :
    StepCouples r seeds chain (.inr (.opening e m)) := by
  refine stepCouples_of_answerCouples fun left right pre hcache hopened _ => ?_
  rw [jointAnswer.eq_2]
  refine relTriple_post_mono (jointOpening_couples_disclosure r seeds _ _ chain e m left right
    hcache hopened) ?_
  rintro a c ⟨hreply, hcache', -, -, -, -, hcase⟩
  refine Or.inr ⟨hreply, hcache', ?_⟩
  rcases hcase with ⟨-, -, hkept, htrace⟩ | ⟨-, hanswer, hupdate, htrace⟩
  · exact Or.inl ⟨hkept, htrace⟩
  · exact Or.inr ⟨seedIndex .bottom e, .inl ⟨e, m, rfl, rfl, hanswer⟩, hupdate, htrace⟩

/-- The step contract of `tree` holds.

With a top signature, the joint state records the true top seed with its one reveal. -/
theorem stepCouples_tree (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT)) :
    StepCouples r seeds chain (.inr (.tree b)) := by
  refine stepCouples_of_answerCouples fun left right pre hcache hopened _ => ?_
  rw [jointAnswer.eq_1]
  refine relTriple_post_mono (jointTree_couples r seeds _ _ chain b left right hcache hopened) ?_
  rintro a c ⟨hreply, hcache', -, -, -, -, -, hcase⟩
  refine Or.inr ⟨hreply, hcache', ?_⟩
  rcases hcase with ⟨-, -, -, hright, hleftTrace, hjointTrace⟩ |
    ⟨-, ⟨data, hanswer, -⟩, hupdate, htrace⟩
  · exact Or.inl ⟨by rw [hright], by rw [hleftTrace, hjointTrace]; rfl⟩
  · exact Or.inr ⟨seedIndex .top (ofTopIndex b), .inr ⟨b, data, rfl, rfl, hanswer⟩, hupdate,
      htrace⟩

/-- The step contract of `sign` holds. The reply has no seed. -/
theorem stepCouples_sign (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) (e : Xmss.LeafIndex) (m : Xmss.Message) :
    StepCouples r seeds chain (.inr (.sign e m)) := by
  refine stepCouples_of_answerCouples fun left right pre hcache hopened _ => ?_
  rw [jointAnswer.eq_4]
  refine relTriple_post_mono (jointSign_couples r seeds _ _ chain e m left right hcache hopened)
    ?_
  rintro a c ⟨hreply, hcache', -, hkept, -, -, -, htrace⟩
  exact Or.inr ⟨hreply, hcache', Or.inl ⟨hkept, htrace⟩⟩

/-- The step contract of `find` holds. -/
theorem stepCouples_find (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) (e : Xmss.LeafIndex) (m : Xmss.Message) :
    StepCouples r seeds chain (.inr (.find e m)) := by
  refine stepCouples_of_answerCouples fun left right pre hcache hopened _ => ?_
  refine relTriple_post_mono (jointFind_couples r seeds _ _ chain e m left right hcache hopened)
    ?_
  rintro a c ⟨hreply, hcache', -, -, hright, hleftTrace, hjointTrace⟩
  exact Or.inr ⟨hreply, hcache', Or.inl ⟨by rw [hright], by rw [hleftTrace, hjointTrace]; rfl⟩⟩

end LeanXmssStaged.CappedChain

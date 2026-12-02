module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedProof
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedHandlers
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedRequests
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedFinish

/-!
# The aligned coupling of the middle program with the joint program

Each step contract holds, so the middle experiment couples with the joint experiment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Digest)
open XmssSecurity.CappedChain
open LeanXmssStaged

/-- Each query of the adversary couples. -/
theorem stepCouples (r : RightStart) (seeds : SeedTable) (chain : GlobalChainValueIndex → Digest)
    (t : AdversarySpec.Domain) : StepCouples r seeds chain t := by
  rcases t with (n | x) | (b | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩)
  · exact stepCouples_coin r seeds chain n
  · rcases hc : commitmentParts x with _ | c
    · rcases hb : baseParts x with _ | b
      · exact stepCouples_plainHash r seeds chain x hc hb
      · exact stepCouples_baseHash r seeds chain x (by rw [hb]; rfl)
    · exact stepCouples_commitmentHash r seeds chain x (by rw [hc]; rfl)
  · exact stepCouples_tree r seeds chain b
  · exact stepCouples_opening r seeds chain e m
  · exact stepCouples_find r seeds chain e m
  · exact stepCouples_sign r seeds chain e m

/-- The contracts of the aligned coupling hold at each public start, seed table and chain table.
-/
theorem jointContracts (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) : JointContracts r seeds chain where
  start := startCouples r seeds chain
  coin := fun n => stepCouples r seeds chain (.inl (.inl n))
  commitmentHash := fun x _ => stepCouples r seeds chain (.inl (.inr x))
  baseHash := fun x _ _ => stepCouples r seeds chain (.inl (.inr x))
  plainHash := fun x _ _ => stepCouples r seeds chain (.inl (.inr x))
  tree := fun b => stepCouples r seeds chain (.inr (.tree b))
  opening := fun e m => stepCouples r seeds chain (.inr (.opening e m))
  find := fun e m => stepCouples r seeds chain (.inr (.find e m))
  sign := fun e m => stepCouples r seeds chain (.inr (.sign e m))
  finish := finishCouples_of_steps (stepCouples r seeds chain)

/-- The middle program couples with the joint program. On each pair, the joint trace has a hit.

Else the middle table is the left part of the joint table, and the middle trace embeds in it. -/
-- On the good branch, the middle run also has no guess of a seed.
theorem jointProgramAligned : JointProgramAligned :=
  jointProgramAligned_of_contracts fun r _ seeds chain => jointContracts r seeds chain

end LeanXmssStaged.CappedChain

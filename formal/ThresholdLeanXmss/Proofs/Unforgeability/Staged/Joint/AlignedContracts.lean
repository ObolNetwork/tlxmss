module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedRel

/-!
# The step contracts of the aligned coupling

Each contract couples one step of the middle program with the same step of the joint program.

Each contract starts from aligned states.

Its post is a hit of the joint trace, or equal replies and aligned states.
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

/-- The start couples. The two first states are aligned on their traces.

The two public keys are equal. -/
def StartCouples (r : RightStart) (seeds : SeedTable) (chain : GlobalChainValueIndex → Digest) :
    Prop :=
  RelTriple ((simulateQ (eagerTraceImpl chain) (rightInitial (r.withSeeds seeds))).run)
    ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointInitial r)).run)
    (fun x y => Aligned r seeds x.1 y.1 x.2 y.2 ∧ (∀ i, y.1.opened i = none) ∧
      rightPublicKey (r.withSeeds seeds) x.1 = rightPublicKey r y.1.right)

/-- One query of the adversary couples. It starts from aligned states.

The joint trace has a hit, or the replies are equal and the step is kept. -/
def StepCouples (r : RightStart) (seeds : SeedTable) (chain : GlobalChainValueIndex → Digest)
    (t : AdversarySpec.Domain) : Prop :=
  ∀ (left : RightState) (right : JointState) (middle : ActionTrace GlobalChainValueIndex)
    (joint : ActionTrace JointIndex), Aligned r seeds left right middle joint →
    RelTriple
      ((simulateQ (eagerTraceImpl chain) ((rightImpl (r.withSeeds seeds) t).run left)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) ((jointImpl r t).run right)).run)
      (fun a c => CombinedHit (jointTable chain seeds) (joint ++ c.2) ∨
        (a.1.1 = c.1.1 ∧
          StepKept r seeds right (eventOf t a.1.1) a.1.2 c.1.2 (middle ++ a.2) (joint ++ c.2)))

/-- The finish couples. From aligned states, the joint trace has a hit, or the good case holds.

Each part of the good case has a comment above its line of the post. -/
def FinishCouples (r : RightStart) (seeds : SeedTable) (chain : GlobalChainValueIndex → Digest) :
    Prop :=
  ∀ (pk : PublicKeyA) (y : SufCma.Forgery Xmss.Message AnswerA × List Event) (left : RightState)
    (right : JointState) (middle : ActionTrace GlobalChainValueIndex)
    (joint : ActionTrace JointIndex), Aligned r seeds left right middle joint →
    RelTriple
      ((simulateQ (eagerTraceImpl chain)
        (rightFinishOf (r.withSeeds seeds) pk Prod.fst y left)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointFinish r pk y right)).run)
      (fun a c => CombinedHit (jointTable chain seeds) (joint ++ c.2) ∨
        -- The two checks give one result.
        (a.1.1 = (((y.1, left.log), c.1.1.2), y) ∧ c.1.1.1 = (y, right.right.log) ∧
          -- The traces embed.
          Embeds (middle ++ a.2) (joint ++ c.2) ∧
          -- The final probes are equal.
          rightResultProbes (r.withSeeds seeds) (a.1.1.1, a.1.2) = jointResultProbes r c.1 ∧
          -- The forgery is no winning opening with the true seed.
          ¬ OpeningAtSeed (r.withSeeds seeds).key y.1 c.1.1.2))

/-- The contracts of the aligned coupling, at one public start, seed table and chain table.

The own hash call has a case for a commitment input, a base input and each other input. -/
structure JointContracts (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) : Prop where
  start : StartCouples r seeds chain
  coin : ∀ n, StepCouples r seeds chain (.inl (.inl n))
  commitmentHash : ∀ x, (commitmentParts x).isSome → StepCouples r seeds chain (.inl (.inr x))
  baseHash : ∀ x, commitmentParts x = none → (baseParts x).isSome →
    StepCouples r seeds chain (.inl (.inr x))
  plainHash : ∀ x, commitmentParts x = none → baseParts x = none →
    StepCouples r seeds chain (.inl (.inr x))
  tree : ∀ b, StepCouples r seeds chain (.inr (.tree b))
  opening : ∀ e m, StepCouples r seeds chain (.inr (.opening e m))
  find : ∀ e m, StepCouples r seeds chain (.inr (.find e m))
  sign : ∀ e m, StepCouples r seeds chain (.inr (.sign e m))
  finish : FinishCouples r seeds chain

/-- Each query of the adversary couples, from the contracts. -/
theorem JointContracts.step {r : RightStart} {seeds : SeedTable}
    {chain : GlobalChainValueIndex → Digest} (h : JointContracts r seeds chain)
    (t : AdversarySpec.Domain) : StepCouples r seeds chain t := by
  rcases t with (n | x) | (b | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩)
  · exact h.coin n
  · rcases hc : commitmentParts x with _ | c
    · rcases hb : baseParts x with _ | b
      · exact h.plainHash x hc hb
      · exact h.baseHash x hc (by rw [hb]; rfl)
    · exact h.commitmentHash x (by rw [hc]; rfl)
  · exact h.tree b
  · exact h.opening e m
  · exact h.find e m
  · exact h.sign e m

end LeanXmssStaged.CappedChain

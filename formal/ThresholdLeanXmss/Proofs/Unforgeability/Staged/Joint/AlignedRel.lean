module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Opening
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Run
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.TracedCoupling

/-!
# The relation of the middle program and the joint program

The middle program holds the seeds, and the joint program gets a seed only by a reveal.

The relation ties the two states, the two traces of the monitor and the log of the requests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec
open XmssSecurity (Digest HashSpec OracleWorld)
open XmssSecurity.FirstLaneOracleSimulation (ActionTrace ObservedAction CombinedHit)
open XmssSecurity.CappedChain
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-! ## The relation -/

/-- The state of the middle program and the state of the joint program are aligned.

The relation has one field for each part. -/
structure Aligned (r : RightStart) (seeds : SeedTable) (left : RightState) (right : JointState)
    (middle : ActionTrace GlobalChainValueIndex) (joint : ActionTrace JointIndex) : Prop where
  -- The public parts are equal, and the middle cache is `merged`.
  cache : CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords) left
    right
  -- Each seed of the joint state is the seed of the table.
  opened : OpenedTrue seeds right
  -- The reveal of each seed of the joint state is in the joint trace.
  unrevealed : ∀ i, right.opened i = none →
    ∀ v, ObservedAction.chain (.reveal (Sum.inr i) v) ∉ joint
  -- The log has the true answer of each opened bottom key.
  logged : ∀ e : UInt32, right.opened (seedIndex .bottom e) ≠ none →
    ∃ m, (⟨.opening e m, some (.opening e ((r.withSeeds seeds).key.seed .bottom e))⟩ :
      (_ : RequestA) × Option AnswerA) ∈ left.log
  -- The middle trace embeds in the joint trace.
  embeds : Embeds middle joint

/-- A hash input that names the true seed of index `i`, at each public parameter.

It is a commitment input or a base input with the seed of the table. -/
def NamesTrueSeed (seeds : SeedTable) (x : HashSig.HashInput) (i : SI) : Prop :=
  (∃ (p : Xmss.PublicParam) (e : UInt32), i = seedIndex .bottom e ∧
    x = commitmentInput p e (HashSig.ofDigestLanes (seeds i))) ∨
  ∃ (p : Xmss.PublicParam) (layer : Xmss.Layer) (e : UInt32) (suffix : Array UInt64),
    i = seedIndex layer e ∧ x = baseInput p layer e (HashSig.ofDigestLanes (seeds i)) suffix

/-- The events have a successful request that gives the seed of index `i`.

The request is an opening of a bottom key or the data of a bottom tree. -/
def DisclosedIn (events : List Event) (i : SI) : Prop :=
  (∃ e : UInt32, i = seedIndex .bottom e ∧ Opened events e) ∨
  ∃ b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT),
    i = seedIndex .top (UInt32.ofNat b.val) ∧ TreeGiven events b

/-- The good branch of one step. The new states are aligned.

A new seed of the joint state comes from a disclosure of the step. -/
structure StepKept (r : RightStart) (seeds : SeedTable) (right : JointState)
    (events : List Event) (left' : RightState) (right' : JointState)
    (middle : ActionTrace GlobalChainValueIndex) (joint : ActionTrace JointIndex) : Prop where
  aligned : Aligned r seeds left' right' middle joint
  disclosed : ∀ i, right'.opened i ≠ none → right.opened i ≠ none ∨ DisclosedIn events i
  -- The step has no own hash call that names the true seed of an index with no reveal.
  unguessed : ∀ x output i, Event.hash x output ∈ events → NamesTrueSeed seeds x i →
    right.opened i ≠ none

end LeanXmssStaged.CappedChain

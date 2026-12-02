module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.FirstLaneHazardEnforcement

/-!
# A hit of the first lane is a hit of a trace with seed actions between

A joint trace has the actions of a trace of the first lane, with extra queries, probes and reveals.

The two monitors only gain pending values from the extra actions.

So a hit of the enforced trace of the first lane is a hit of the joint trace within its fuel.
-/

@[expose] public section

set_option autoImplicit false

namespace LeanXmssStaged

open XmssSecurity XmssSecurity.FirstLaneOracleSimulation

variable {I S : Type}

/-! ## The actions of a joint trace at the first lane -/

/-- `Embeds trace joint` says that the joint trace has the actions of `trace` at the left indices.

They are in order, with more queries, more probes and more reveals at the right indices. -/
inductive Embeds : ActionTrace I → ActionTrace (I ⊕ S) → Prop
  | nil : Embeds [] []
  | encoding {trace joint} (action : EncodingMonitor.ObservedAction) :
      Embeds trace joint → Embeds (.encoding action :: trace) (.encoding action :: joint)
  | probe {trace joint} (index : I) (target : Digest) : Embeds trace joint →
      Embeds (.chain (.probe index target) :: trace) (.chain (.probe (.inl index) target) :: joint)
  | reveal {trace joint} (index : I) (value : Digest) : Embeds trace joint →
      Embeds (.chain (.reveal index value) :: trace) (.chain (.reveal (.inl index) value) :: joint)
  | extraQuery {trace joint} (leafIndex : LeafIndex) (output : HashOutput) :
      Embeds trace joint → Embeds trace (.encoding (.query leafIndex output) :: joint)
  | extraProbe {trace joint} (index : I ⊕ S) (target : Digest) :
      Embeds trace joint → Embeds trace (.chain (.probe index target) :: joint)
  | extraReveal {trace joint} (index : S) (value : Digest) :
      Embeds trace joint → Embeds trace (.chain (.reveal (.inr index) value) :: joint)

/-- The enforced trace embeds where the trace embeds.

The enforcement drops only queries and probes. -/
theorem Embeds.enforce {trace : ActionTrace I} {joint : ActionTrace (I ⊕ S)}
    (h : Embeds trace joint) (fuel : ℕ) : Embeds (enforceHazardTrace fuel trace) joint := by
  induction h generalizing fuel with
  | nil => exact .nil
  | encoding action _ ih =>
      rcases action with ⟨leafIndex, output⟩ | ⟨leafIndex, output⟩
      · cases fuel with
        | zero => exact .extraQuery leafIndex output (ih 0)
        | succ fuel => exact .encoding _ (ih fuel)
      · exact .encoding _ (ih fuel)
  | probe index target _ ih =>
      cases fuel with
      | zero => exact .extraProbe _ target (ih 0)
      | succ fuel => exact .probe index target (ih fuel)
  | reveal index value _ ih => exact .reveal index value (ih fuel)
  | extraQuery leafIndex output _ ih => exact .extraQuery leafIndex output (ih fuel)
  | extraProbe index target _ ih => exact .extraProbe index target (ih fuel)
  | extraReveal index value _ ih => exact .extraReveal index value (ih fuel)

/-! ## The encoding monitor -/

/-- `QueriesAdded actions more`: the list `more` is `actions` with more queries between. -/
inductive QueriesAdded : List EncodingMonitor.ObservedAction →
    List EncodingMonitor.ObservedAction → Prop
  | nil : QueriesAdded [] []
  | keep {actions more} (action : EncodingMonitor.ObservedAction) :
      QueriesAdded actions more → QueriesAdded (action :: actions) (action :: more)
  | query {actions more} (leafIndex : LeafIndex) (output : HashOutput) :
      QueriesAdded actions more → QueriesAdded actions (.query leafIndex output :: more)

/-- The encoding actions of an embedded trace have only more queries in the joint trace. -/
theorem queriesAdded_of_embeds {trace : ActionTrace I} {joint : ActionTrace (I ⊕ S)}
    (h : Embeds trace joint) :
    QueriesAdded trace.encodingActions joint.encodingActions := by
  induction h with
  | nil => exact .nil
  | encoding action _ ih => exact .keep action ih
  | probe _ _ _ ih => exact ih
  | reveal _ _ _ ih => exact ih
  | extraQuery leafIndex output _ ih => exact .query leafIndex output ih
  | extraProbe _ _ _ ih => exact ih
  | extraReveal _ _ _ ih => exact ih

/-- The first state has the signed values of the second and fewer pending values. -/
def EncodingBelow (state more : EncodingMonitor.State) : Prop :=
  state.signed = more.signed ∧ ∀ leafIndex, state.pending leafIndex ⊆ more.pending leafIndex

theorem EncodingBelow.addPending {state more : EncodingMonitor.State}
    (h : EncodingBelow state more) (leafIndex : LeafIndex) (digest : Digest) :
    EncodingBelow (state.addPending leafIndex digest) (more.addPending leafIndex digest) := by
  refine ⟨h.1, fun l => ?_⟩
  by_cases hl : l = leafIndex
  · subst hl
    simpa [EncodingMonitor.State.addPending] using Finset.insert_subset_insert digest (h.2 l)
  · simpa [EncodingMonitor.State.addPending, hl] using h.2 l

theorem EncodingBelow.addPending_right {state more : EncodingMonitor.State}
    (h : EncodingBelow state more) (leafIndex : LeafIndex) (digest : Digest) :
    EncodingBelow state (more.addPending leafIndex digest) := by
  refine ⟨h.1, fun l => (h.2 l).trans ?_⟩
  by_cases hl : l = leafIndex
  · subst hl
    simp [EncodingMonitor.State.addPending, Finset.subset_insert]
  · simp [EncodingMonitor.State.addPending, hl]

theorem EncodingBelow.install {state more : EncodingMonitor.State}
    (h : EncodingBelow state more) (leafIndex : LeafIndex) (digest : Digest) :
    EncodingBelow (state.install leafIndex digest) (more.install leafIndex digest) := by
  refine ⟨by simp [EncodingMonitor.State.install, h.1], fun l => ?_⟩
  by_cases hl : l = leafIndex
  · subst hl
    simp [EncodingMonitor.State.install]
  · simpa [EncodingMonitor.State.install, hl] using h.2 l

/-- More queries keep a hit of the encoding monitor. -/
theorem runObserved_of_queriesAdded {actions more : List EncodingMonitor.ObservedAction}
    (h : QueriesAdded actions more) :
    ∀ state stateMore : EncodingMonitor.State, EncodingBelow state stateMore →
      CappedEncodingMonitor.runObserved state actions = true →
      CappedEncodingMonitor.runObserved stateMore more = true := by
  induction h with
  | nil =>
      intro state stateMore _ hrun
      simp [CappedEncodingMonitor.runObserved] at hrun
  | keep action _ ih =>
      intro state stateMore hbelow hrun
      rcases action with ⟨leafIndex, output⟩ | ⟨leafIndex, output⟩
      · have hsigned := congrFun hbelow.1 leafIndex
        simp only [CappedEncodingMonitor.runObserved, CappedEncodingMonitor.State.applyObserved]
          at hrun ⊢
        rw [← hsigned]
        cases hs : state.signed leafIndex with
        | some target =>
            rw [hs] at hrun
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hrun ⊢
            exact hrun.imp id (ih state stateMore hbelow)
        | none =>
            rw [hs] at hrun
            by_cases hv : TargetSum.ValidDigest (truncateHash output)
            · simp only [hv, ↓reduceIte, Bool.false_or] at hrun ⊢
              exact ih _ _ (hbelow.addPending leafIndex _) hrun
            · simp only [hv, ↓reduceIte, Bool.false_or] at hrun ⊢
              exact ih _ _ hbelow hrun
      · have hsigned := congrFun hbelow.1 leafIndex
        simp only [CappedEncodingMonitor.runObserved, CappedEncodingMonitor.State.applyObserved]
          at hrun ⊢
        by_cases hv : TargetSum.ValidDigest (truncateHash output)
        · simp only [hv, ↓reduceIte] at hrun ⊢
          rw [← hsigned]
          cases hs : state.signed leafIndex with
          | some target => rw [hs] at hrun; simp at hrun
          | none =>
              rw [hs] at hrun
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hrun ⊢
              exact hrun.imp (fun hmem => hbelow.2 leafIndex hmem)
                (ih _ _ (hbelow.install leafIndex _))
        · simp only [hv, ↓reduceIte, Bool.false_or] at hrun ⊢
          exact ih _ _ hbelow hrun
  | query leafIndex output _ ih =>
      intro state stateMore hbelow hrun
      simp only [CappedEncodingMonitor.runObserved, CappedEncodingMonitor.State.applyObserved]
      cases hs : stateMore.signed leafIndex with
      | some target =>
          simp only [Bool.or_eq_true]
          exact Or.inr (ih state stateMore hbelow hrun)
      | none =>
          by_cases hv : TargetSum.ValidDigest (truncateHash output)
          · simp only [hv, ↓reduceIte, Bool.false_or]
            exact ih _ _ (hbelow.addPending_right leafIndex _) hrun
          · simp only [hv, ↓reduceIte, Bool.false_or]
            exact ih _ _ hbelow hrun

/-! ## The monitor of the reveals and the probes -/

/-- `ChainAdded actions joint` says that the joint list has the actions at the left indices.

They are in order, with more probes and more reveals at the right indices. -/
inductive ChainAdded : RevealProbeOracleSimulation.ActionTrace I →
    RevealProbeOracleSimulation.ActionTrace (I ⊕ S) → Prop
  | nil : ChainAdded [] []
  | probe {actions joint} (index : I) (target : Digest) : ChainAdded actions joint →
      ChainAdded (.probe index target :: actions) (.probe (.inl index) target :: joint)
  | reveal {actions joint} (index : I) (value : Digest) : ChainAdded actions joint →
      ChainAdded (.reveal index value :: actions) (.reveal (.inl index) value :: joint)
  | extraProbe {actions joint} (index : I ⊕ S) (target : Digest) : ChainAdded actions joint →
      ChainAdded actions (.probe index target :: joint)
  | extraReveal {actions joint} (index : S) (value : Digest) : ChainAdded actions joint →
      ChainAdded actions (.reveal (.inr index) value :: joint)

/-- The chain actions of an embedded trace have only more probes and right reveals. -/
theorem chainAdded_of_embeds {trace : ActionTrace I} {joint : ActionTrace (I ⊕ S)}
    (h : Embeds trace joint) : ChainAdded trace.chainActions joint.chainActions := by
  induction h with
  | nil => exact .nil
  | encoding _ _ ih => exact ih
  | probe index target _ ih => exact .probe index target ih
  | reveal index value _ ih => exact .reveal index value ih
  | extraQuery _ _ _ ih => exact ih
  | extraProbe index target _ ih => exact .extraProbe index target ih
  | extraReveal index value _ ih => exact .extraReveal index value ih

/-- The first state has the reveals of the left indices of the second and fewer pending values. -/
def ChainBelow (state : AdaptiveRevealMonitor.State I)
    (joint : AdaptiveRevealMonitor.State (I ⊕ S)) : Prop :=
  (∀ index, state.revealed index = joint.revealed (.inl index)) ∧
    ∀ index, state.pending index ⊆ joint.pending (.inl index)

section Chain

variable [DecidableEq I] [DecidableEq S]

theorem ChainBelow.addPending {state : AdaptiveRevealMonitor.State I}
    {joint : AdaptiveRevealMonitor.State (I ⊕ S)} (h : ChainBelow state joint) (index : I)
    (target : Digest) :
    ChainBelow (state.addPending index target) (joint.addPending (.inl index) target) := by
  refine ⟨h.1, fun i => ?_⟩
  by_cases hi : i = index
  · subst hi
    simpa [AdaptiveRevealMonitor.State.addPending] using Finset.insert_subset_insert target (h.2 i)
  · simpa [AdaptiveRevealMonitor.State.addPending, hi] using h.2 i

theorem ChainBelow.addPending_right {state : AdaptiveRevealMonitor.State I}
    {joint : AdaptiveRevealMonitor.State (I ⊕ S)} (h : ChainBelow state joint) (index : I ⊕ S)
    (target : Digest) : ChainBelow state (joint.addPending index target) := by
  refine ⟨h.1, fun i => (h.2 i).trans ?_⟩
  by_cases hi : Sum.inl i = index
  · subst hi
    simp [AdaptiveRevealMonitor.State.addPending, Finset.subset_insert]
  · simp [AdaptiveRevealMonitor.State.addPending, hi]

theorem ChainBelow.install {state : AdaptiveRevealMonitor.State I}
    {joint : AdaptiveRevealMonitor.State (I ⊕ S)} (h : ChainBelow state joint) (index : I)
    (value : Digest) :
    ChainBelow (state.install index value) (joint.install (.inl index) value) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : i = index
    · subst hi
      simp [AdaptiveRevealMonitor.State.install]
    · simpa [AdaptiveRevealMonitor.State.install, hi] using h.1 i
  · by_cases hi : i = index
    · subst hi
      simp [AdaptiveRevealMonitor.State.install]
    · simpa [AdaptiveRevealMonitor.State.install, hi] using h.2 i

theorem ChainBelow.install_right {state : AdaptiveRevealMonitor.State I}
    {joint : AdaptiveRevealMonitor.State (I ⊕ S)} (h : ChainBelow state joint) (index : S)
    (value : Digest) : ChainBelow state (joint.install (.inr index) value) :=
  ⟨fun i => by simpa [AdaptiveRevealMonitor.State.install] using h.1 i,
    fun i => by simpa [AdaptiveRevealMonitor.State.install] using h.2 i⟩

variable [Fintype I] [Fintype S]

/-- More probes and right reveals keep a hit of the monitor of the reveals and the probes. -/
theorem runObserved_of_chainAdded (table : I ⊕ S → Digest)
    {actions : RevealProbeOracleSimulation.ActionTrace I}
    {joint : RevealProbeOracleSimulation.ActionTrace (I ⊕ S)} (h : ChainAdded actions joint) :
    ∀ (state : AdaptiveRevealMonitor.State I) (stateJoint : AdaptiveRevealMonitor.State (I ⊕ S)),
      ChainBelow state stateJoint →
      RevealProbeOracleSimulation.runObserved (table ∘ Sum.inl) state actions = true →
      RevealProbeOracleSimulation.runObserved table stateJoint joint = true := by
  induction h with
  | nil =>
      intro state stateJoint hbelow hrun
      simp only [RevealProbeOracleSimulation.runObserved,
        RevealProbeOracleSimulation.tableHits_eq_true_iff] at hrun ⊢
      obtain ⟨index, hmem⟩ := hrun
      exact ⟨.inl index, hbelow.2 index hmem⟩
  | probe index target _ ih =>
      intro state stateJoint hbelow hrun
      simp only [RevealProbeOracleSimulation.runObserved] at hrun ⊢
      rw [← hbelow.1 index]
      cases hr : state.revealed index with
      | some _ => rw [hr] at hrun; exact ih _ _ hbelow hrun
      | none => rw [hr] at hrun; exact ih _ _ (hbelow.addPending index target) hrun
  | reveal index value _ ih =>
      intro state stateJoint hbelow hrun
      simp only [RevealProbeOracleSimulation.runObserved] at hrun ⊢
      rw [← hbelow.1 index]
      cases hr : state.revealed index with
      | some _ => rw [hr] at hrun; exact ih _ _ hbelow hrun
      | none =>
          rw [hr] at hrun
          dsimp only at hrun ⊢
          by_cases hmem : table (.inl index) ∈ stateJoint.pending (.inl index)
          · simp only [hmem, ↓reduceIte]
          · simp only [hmem, ↓reduceIte]
            have hnot : (table ∘ Sum.inl) index ∉ state.pending index :=
              fun h => hmem (hbelow.2 index h)
            simp only [hnot, ↓reduceIte] at hrun
            exact ih _ _ (hbelow.install index _) hrun
  | extraProbe index target _ ih =>
      intro state stateJoint hbelow hrun
      simp only [RevealProbeOracleSimulation.runObserved]
      cases stateJoint.revealed index with
      | some _ => exact ih _ _ hbelow hrun
      | none => exact ih _ _ (hbelow.addPending_right index target) hrun
  | extraReveal index value _ ih =>
      intro state stateJoint hbelow hrun
      simp only [RevealProbeOracleSimulation.runObserved]
      cases stateJoint.revealed (.inr index) with
      | some _ => exact ih _ _ hbelow hrun
      | none =>
          dsimp only
          by_cases hmem : table (.inr index) ∈ stateJoint.pending (.inr index)
          · simp only [hmem, ↓reduceIte]
          · simp only [hmem, ↓reduceIte]
            exact ih _ _ (hbelow.install_right index _) hrun

/-! ## The transfer of a hit -/

/-- A hit of an embedded trace is a hit of the joint trace. -/
theorem combinedHit_of_embeds (table : I ⊕ S → Digest) {trace : ActionTrace I}
    {joint : ActionTrace (I ⊕ S)} (h : Embeds trace joint)
    (hhit : CombinedHit (table ∘ Sum.inl) trace) : CombinedHit table joint := by
  rcases hhit with hencoding | hchain
  · exact Or.inl (runObserved_of_queriesAdded (queriesAdded_of_embeds h) _ _
      ⟨rfl, fun _ => le_rfl⟩ hencoding)
  · exact Or.inr (runObserved_of_chainAdded table (chainAdded_of_embeds h) _ _
      ⟨fun _ => rfl, fun _ => by simp [AdaptiveRevealMonitor.State.empty]⟩ hchain)

/-- A hit of an enforced embedded trace is a hit of the enforced joint trace within its fuel.

The fuel of the embedded trace is any number. -/
theorem combinedHit_enforce_of_embeds (table : I ⊕ S → Digest) {trace : ActionTrace I}
    {joint : ActionTrace (I ⊕ S)} (h : Embeds trace joint) (fuel jointFuel : ℕ)
    (hcount : hazardCount joint ≤ jointFuel)
    (hhit : CombinedHit (table ∘ Sum.inl) (enforceHazardTrace fuel trace)) :
    CombinedHit table (enforceHazardTrace jointFuel joint) := by
  rw [enforceHazardTrace_eq_self_of_count_le _ _ hcount]
  exact combinedHit_of_embeds table (h.enforce fuel) hhit

end Chain

end LeanXmssStaged

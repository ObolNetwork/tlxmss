module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedContracts

/-!
# The run of the adversary in the aligned coupling

The step contracts couple the run of the adversary with its trace in the two programs.

On the good branch, the trace of the adversary has no guess of a hidden seed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open XmssSecurity.FirstLaneOracleSimulation (ActionTrace)

variable {I S : Type}

/-- Embedded traces append. -/
theorem Embeds.append {trace trace' : ActionTrace I} {joint joint' : ActionTrace (I ⊕ S)}
    (h : Embeds trace joint) (h' : Embeds trace' joint') :
    Embeds (trace ++ trace') (joint ++ joint') := by
  induction h with
  | nil => exact h'
  | encoding action _ ih => exact .encoding action ih
  | probe index target _ ih => exact .probe index target ih
  | reveal index value _ ih => exact .reveal index value ih
  | extraQuery leafIndex output _ ih => exact .extraQuery leafIndex output ih
  | extraProbe index target _ ih => exact .extraProbe index target ih
  | extraReveal index value _ ih => exact .extraReveal index value ih

/-- A trace embeds in its move to the left indices. -/
theorem embeds_map_inl (trace : ActionTrace I) :
    Embeds (S := S) trace (trace.map (ObservedAction.reindex Sum.inl)) := by
  induction trace with
  | nil => exact .nil
  | cons action rest ih =>
      rcases action with action | ⟨index, target⟩ | ⟨index, value⟩
      · exact .encoding action ih
      · exact .probe index target ih
      · exact .reveal index value ih

/-- A trace embeds in itself with one reveal of a right index after it. -/
theorem embeds_append_reveal {trace : ActionTrace I} {joint : ActionTrace (I ⊕ S)}
    (h : Embeds trace joint) (index : S) (value : XmssSecurity.Digest) :
    Embeds trace (joint ++ [.chain (.reveal (Sum.inr index) value)]) := by
  simpa using h.append (.extraReveal index value .nil)

end LeanXmssStaged

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open XmssSecurity (Digest HashSpec OracleWorld)
open XmssSecurity.FirstLaneOracleSimulation (ActionTrace ObservedAction CombinedHit eagerTraceImpl)
open XmssSecurity.CappedChain
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-! ## A program with a trace of events -/

/-- The run of a bind on one table is the run of the first part, then the run of the rest.

The trace of the first part comes before the trace of the rest. -/
theorem eagerTrace_run_bind {Index α β : Type} (table : Index → Digest)
    (x : OracleComp (XmssSecurity.FirstLaneOracleSimulation.World Index) α)
    (f : α → OracleComp (XmssSecurity.FirstLaneOracleSimulation.World Index) β) :
    (simulateQ (eagerTraceImpl table) (x >>= f)).run =
      (simulateQ (eagerTraceImpl table) x).run >>= fun a =>
        (fun z => (z.1, a.2 ++ z.2)) <$> (simulateQ (eagerTraceImpl table) (f a.1)).run := by
  rw [simulateQ_bind, WriterT.run_bind']
  rfl

section Traced

variable {ι : Type} {spec : OracleSpec ι}

/-- A program with a trace of events, at one query: the query, its events, then the rest. -/
theorem run_withTraceAppend_query_bind {α : Type}
    (event : (t : spec.Domain) → spec.Range t → List Event) (t : spec.Domain)
    (k : spec.Range t → OracleComp spec α) :
    (simulateQ ((QueryImpl.id' spec).withTraceAppend event) (liftM (spec.query t) >>= k)).run =
      liftM (spec.query t) >>= fun u =>
        (fun z => (z.1, event t u ++ z.2)) <$>
          (simulateQ ((QueryImpl.id' spec).withTraceAppend event) (k u)).run := by
  rw [simulateQ_query_bind, WriterT.run_bind']
  simp
  rfl

/-- A program with a trace of events on a handler with a state, at one query, is the handler step.

Then the rest runs, with the events of the query before its trace. -/
theorem run_simulateQ_traced_query_bind {ι' : Type} {spec' : OracleSpec ι'} {σ α : Type}
    (event : (t : spec.Domain) → spec.Range t → List Event)
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (t : spec.Domain)
    (k : spec.Range t → OracleComp spec α) (s : σ) :
    (simulateQ impl ((simulateQ ((QueryImpl.id' spec).withTraceAppend event)
      (liftM (spec.query t) >>= k)).run)).run s =
      (impl t).run s >>= fun a =>
        (fun z => ((z.1.1, event t a.1 ++ z.1.2), z.2)) <$>
          (simulateQ impl ((simulateQ ((QueryImpl.id' spec).withTraceAppend event)
            (k a.1)).run)).run a.2 := by
  rw [run_withTraceAppend_query_bind]
  simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, simulateQ_map, StateT.run_map]
  rw [bind_map_left]
  rfl

/-- A program with a trace of events couples on two handlers by a step that keeps an invariant.

The joint trace has a hit, or the outputs with their events are equal and the invariant holds. -/
theorem relTriple_traced_of_step {chain : GlobalChainValueIndex → Digest}
    {table : JointIndex → Digest}
    (leftImpl : QueryImpl spec (StateT RightState (OracleComp GlobalFirstLaneWorld)))
    (jointImpl' : QueryImpl spec (StateT JointState (OracleComp JointWorld)))
    (event : (t : spec.Domain) → spec.Range t → List Event)
    -- The invariant holds on the final states, the traces and the events.
    (Inv : RightState → JointState → ActionTrace GlobalChainValueIndex →
      ActionTrace JointIndex → List Event → Prop)
    (hstep : ∀ (t : spec.Domain) (left : RightState) (right : JointState)
      (middle : ActionTrace GlobalChainValueIndex) (joint : ActionTrace JointIndex)
      (events : List Event), Inv left right middle joint events →
      RelTriple ((simulateQ (eagerTraceImpl chain) ((leftImpl t).run left)).run)
        ((simulateQ (eagerTraceImpl table) ((jointImpl' t).run right)).run)
        (fun a c => CombinedHit table (joint ++ c.2) ∨
          (a.1.1 = c.1.1 ∧
            Inv a.1.2 c.1.2 (middle ++ a.2) (joint ++ c.2) (events ++ event t a.1.1))))
    {α : Type} (oa : OracleComp spec α) :
    ∀ (left : RightState) (right : JointState) (middle : ActionTrace GlobalChainValueIndex)
      (joint : ActionTrace JointIndex) (events : List Event),
      Inv left right middle joint events →
      RelTriple
        ((simulateQ (eagerTraceImpl chain) ((simulateQ leftImpl
          ((simulateQ ((QueryImpl.id' spec).withTraceAppend event) oa).run)).run left)).run)
        ((simulateQ (eagerTraceImpl table) ((simulateQ jointImpl'
          ((simulateQ ((QueryImpl.id' spec).withTraceAppend event) oa).run)).run right)).run)
        (fun x y => CombinedHit table (joint ++ y.2) ∨
          (x.1.1 = y.1.1 ∧
            Inv x.1.2 y.1.2 (middle ++ x.2) (joint ++ y.2) (events ++ x.1.1.2))) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro left right middle joint events hrel
      simp only [simulateQ_pure, WriterT.run_pure', StateT.run_pure]
      exact relTriple_pure_pure (Or.inr ⟨rfl, by simpa using hrel⟩)
  | query_bind t k ih =>
      intro left right middle joint events hrel
      rw [run_simulateQ_traced_query_bind, run_simulateQ_traced_query_bind, eagerTrace_run_bind,
        eagerTrace_run_bind]
      refine relTriple_bind (hstep t left right middle joint events hrel) ?_
      rintro ⟨⟨ua, sa⟩, ta⟩ ⟨⟨uc, sc⟩, tc⟩ hpost
      dsimp only at hpost ⊢
      rw [eagerTrace_run_map, eagerTrace_run_map]
      rcases hpost with hhit | ⟨rfl, hkept⟩
      · refine relTriple_map (relTriple_map (relTriple_post_mono (relTriple_prod
          (P := fun _ => True) (Q := fun _ => True) (fun _ _ => trivial) fun _ _ => trivial)
          fun x y _ => Or.inl ?_))
        dsimp only
        rw [← List.append_assoc]
        exact CombinedHit.append_of_prefix _ _ _ hhit
      · refine relTriple_map (relTriple_map (relTriple_post_mono
          (ih ua sa sc (middle ++ ta) (joint ++ tc) (events ++ event t ua) hkept) ?_))
        rintro x y (hhit | ⟨hout, hrun⟩)
        · refine Or.inl ?_
          dsimp only
          rw [← List.append_assoc]
          exact hhit
        · refine Or.inr ⟨?_, ?_⟩
          · dsimp only
            rw [hout]
          · dsimp only
            rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
            exact hrun

end Traced

/-! ## The guesses of a seed in a trace with one more event -/

/-- A hidden guess of a trace with one more event is a hidden guess of the trace, or a new guess.

In the new guess, the last event is a hash call at a seed point that the trace did not disclose. -/
theorem hiddenGuess_append_singleton {key : IdealKey} {publicKey : PublicKeyA}
    {events : List Event} {event : Event} (h : HiddenGuess key publicKey (events ++ [event])) :
    HiddenGuess key publicKey events ∨ ∃ input output, event = .hash input output ∧
      ((∃ e : UInt32, input = commitmentInput publicKey.publicKey.publicParam e
          (key.seed .bottom e) ∧ ¬ Opened events e) ∨
        (∃ (e : UInt32) (suffix : Array UInt64),
          input = baseInput key.publicParam .bottom e (key.seed .bottom e) suffix ∧
            ¬ Opened events e) ∨
        (∃ (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT)) (suffix : Array UInt64),
          input = baseInput publicKey.publicKey.publicParam .top (UInt32.ofNat b.val)
            (key.seed .top (UInt32.ofNat b.val)) suffix ∧ ¬ TreeGiven events b)) := by
  obtain ⟨before, input, output, after, htrace, hguess⟩ := h
  rcases List.append_eq_append_iff.1 htrace with ⟨a', hbefore, hlast⟩ | ⟨c', hevents, hlast⟩
  · rcases a' with _ | ⟨head, tail⟩
    · rw [List.append_nil] at hbefore
      rw [List.nil_append] at hlast
      obtain ⟨hevent, -⟩ := List.cons.inj hlast
      subst hbefore
      exact .inr ⟨input, output, hevent, hguess⟩
    · have hlen := congrArg List.length hlast
      simp at hlen
  · rcases c' with _ | ⟨head, tail⟩
    · rw [List.append_nil] at hevents
      rw [List.nil_append] at hlast
      obtain ⟨hevent, -⟩ := List.cons.inj hlast
      subst hevents
      exact .inr ⟨input, output, hevent.symm, hguess⟩
    · obtain ⟨hhead, -⟩ := List.cons.inj hlast
      subst hhead
      exact .inl ⟨before, input, output, tail, hevents, hguess⟩

theorem DisclosedIn.mono {events events' : List Event} {i : SI}
    (hsub : ∀ event ∈ events, event ∈ events') (h : DisclosedIn events i) :
    DisclosedIn events' i := by
  rcases h with ⟨e, hi, m, answer, hmem⟩ | ⟨b, hi, data, hmem⟩
  · exact .inl ⟨e, hi, m, answer, hsub _ hmem⟩
  · exact .inr ⟨b, hi, data, hsub _ hmem⟩

/-- A disclosure of the seed of a bottom key is an opening of the key. -/
theorem opened_of_disclosedIn {events : List Event} {e : UInt32}
    (h : DisclosedIn events (seedIndex .bottom e)) : Opened events e := by
  rcases h with ⟨e', hi, hopened⟩ | ⟨b, hi, -⟩
  · have he : e = e' := UInt32.toFin_inj.1 (congrArg Prod.snd hi)
    exact he ▸ hopened
  · exact absurd (congrArg Prod.fst hi) (by simp [seedIndex, Layer.isTop])

/-- A disclosure of the seed of a top key is the data of its bottom tree. -/
theorem treeGiven_of_disclosedIn {events : List Event}
    {b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT)}
    (h : DisclosedIn events (seedIndex .top (UInt32.ofNat b.val))) : TreeGiven events b := by
  rcases h with ⟨e', hi, -⟩ | ⟨b', hi, hgiven⟩
  · exact absurd (congrArg Prod.fst hi) (by simp [seedIndex, Layer.isTop])
  · have hb : UInt32.ofNat b.val = UInt32.ofNat b'.val := UInt32.toFin_inj.1 (congrArg Prod.snd hi)
    have hb' : ofTopIndex b = ofTopIndex b' :=
      (ofNat_val_topIndex b).symm.trans (hb.trans (ofNat_val_topIndex b'))
    exact ofTopIndex_injective hb' ▸ hgiven

/-! ## The relation of a run -/

/-- The relation of the run of the adversary. The states are aligned.

Each joint seed has its disclosure in the trace of the adversary, and the trace has no hidden guess.
-/
structure RunAligned (r : RightStart) (seeds : SeedTable) (publicKey : PublicKeyA)
    (left : RightState) (right : JointState) (middle : ActionTrace GlobalChainValueIndex)
    (joint : ActionTrace JointIndex) (events : List Event) : Prop where
  aligned : Aligned r seeds left right middle joint
  disclosed : ∀ i, right.opened i ≠ none → DisclosedIn events i
  unguessed : ¬ HiddenGuess (r.withSeeds seeds).key publicKey events

/-- A kept step keeps the relation of the run. -/
theorem RunAligned.step {r : RightStart} {seeds : SeedTable} {publicKey : PublicKeyA}
    {left left' : RightState} {right right' : JointState}
    {middle middle' : ActionTrace GlobalChainValueIndex} {joint joint' : ActionTrace JointIndex}
    {events : List Event} (h : RunAligned r seeds publicKey left right middle joint events)
    (t : AdversarySpec.Domain) (u : AdversarySpec.Range t)
    (hkept : StepKept r seeds right (eventOf t u) left' right' middle' joint') :
    RunAligned r seeds publicKey left' right' middle' joint' (events ++ eventOf t u) := by
  refine ⟨hkept.aligned, fun i hi => ?_, fun hguess => ?_⟩
  · rcases hkept.disclosed i hi with hold | hnew
    · exact (h.disclosed i hold).mono fun _ hmem => List.mem_append_left _ hmem
    · exact hnew.mono fun _ hmem => List.mem_append_right _ hmem
  · have hseed : ∀ l e, (r.withSeeds seeds).key.seed l e =
        HashSig.ofDigestLanes (seeds (seedIndex l e)) := fun _ _ => rfl
    rcases t with (n | x) | request
    · have hnil : eventOf (Sum.inl (Sum.inl n)) u = [] := rfl
      rw [hnil, List.append_nil] at hguess
      exact h.unguessed hguess
    · rcases hiddenGuess_append_singleton hguess with hold |
        ⟨input, output, hevent, hpoint⟩
      · exact h.unguessed hold
      · obtain ⟨rfl, rfl⟩ : x = input ∧ u = output := by simpa using hevent
        have hopen : ∀ i, NamesTrueSeed seeds x i → DisclosedIn events i := fun i hi =>
          h.disclosed i (hkept.unguessed x u i (List.mem_singleton.2 rfl) hi)
        rcases hpoint with ⟨e, hx, hno⟩ | ⟨e, suffix, hx, hno⟩ | ⟨b, suffix, hx, hno⟩
        · exact hno (opened_of_disclosedIn (hopen _ (.inl ⟨_, e, rfl, by rw [hx, hseed]⟩)))
        · exact hno (opened_of_disclosedIn
            (hopen _ (.inr ⟨_, .bottom, e, suffix, rfl, by rw [hx, hseed]⟩)))
        · exact hno (treeGiven_of_disclosedIn
            (hopen _ (.inr ⟨_, .top, _, suffix, rfl, by rw [hx, hseed]⟩)))
    · rcases hiddenGuess_append_singleton hguess with hold | ⟨input, output, hevent, -⟩
      · exact h.unguessed hold
      · exact absurd hevent (by simp)

/-! ## The run -/

/-- The run of the adversary with its trace couples, from the step contracts.

From related states, the joint trace has a hit, or the outputs with their traces are equal. -/
theorem relTriple_run_of_contracts {r : RightStart} {seeds : SeedTable}
    {chain : GlobalChainValueIndex → Digest} (h : ∀ t, StepCouples r seeds chain t)
    (publicKey : PublicKeyA) {α : Type} (oa : OracleComp AdversarySpec α)
    (left : RightState) (right : JointState) (middle : ActionTrace GlobalChainValueIndex)
    (joint : ActionTrace JointIndex) (events : List Event)
    (hrel : RunAligned r seeds publicKey left right middle joint events) :
    RelTriple
      ((simulateQ (eagerTraceImpl chain) ((simulateQ (rightImpl (r.withSeeds seeds))
        ((simulateQ traceImpl oa).run)).run left)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) ((simulateQ (jointImpl r)
        ((simulateQ traceImpl oa).run)).run right)).run)
      (fun x y => CombinedHit (jointTable chain seeds) (joint ++ y.2) ∨
        -- On the good branch, the final states are related.
        (x.1.1 = y.1.1 ∧ RunAligned r seeds publicKey x.1.2 y.1.2 (middle ++ x.2)
          (joint ++ y.2) (events ++ x.1.1.2))) :=
  relTriple_traced_of_step (rightImpl (r.withSeeds seeds)) (jointImpl r) eventOf
    (RunAligned r seeds publicKey) (fun t left right middle joint _ hrel =>
      relTriple_post_mono (h t left right middle joint hrel.aligned) fun a _ hpost =>
        hpost.imp id fun hkept => ⟨hkept.1, hrel.step t a.1.1 hkept.2⟩)
    oa left right middle joint events hrel

end LeanXmssStaged.CappedChain

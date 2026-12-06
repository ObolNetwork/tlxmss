module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadNet

/-!
# The calls of a phase on the network, for each spec

A phase and a vote make only calls with a property `Pl`, when the honest programs and the rounds of
the network adversary make only such calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc.AnySpec

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E P : Type}

section Ceremony

variable (D : Coalition C) (Pl : (unifSpec + hs).Domain → Prop)

variable {F : MpcFamily C} in
/-- `ProgramOk` grows with the property of the calls. -/
theorem programOk_mono {D : Coalition C} {Pl Pl' : (unifSpec + hs).Domain → Prop}
    (hP : ∀ t, Pl t → Pl' t)
    {program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)}
    (h : ProgramOk D Pl program) : ProgramOk D Pl' program := fun session tree =>
  reach_mono hP (fun _ hps i hi => reach_mono (fun _ ht q e => hP _ (ht q e)) (fun _ h => h) _
    (hps i hi)) _ (h session tree)

variable {D Pl} (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- A ceremony request inherits the query restriction of its honest programs, monitor, votes and
adversary rounds. -/
theorem sessionRequest_reach {α : Type} (hprog : ProgramOk D Pl program)
    (hmon : ∀ keys tree outputs, Reach Pl (fun _ => True) (monitor keys tree outputs))
    (hvote : ∀ publicParam tree t, Reach Pl (fun _ => True) (F.runVote hash publicParam tree t))
    (net : NetAdversary hs C E) (hnet : ∀ state sent, Reach Pl (fun _ => True) (net.round state sent))
    (tree : F.Request) (st : SessionState F net.State α) :
    Reach Pl (fun _ => True)
      ((sessionRequest publicRoles hash mode D sessions program monitor net
        tree).run st) := by
  unfold sessionRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, publicRoles]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine reach_bind _ _ (hprog _ _) fun parties hp => ?_
    refine reach_bind _ _ (executePhase_reach D net hnet _ _ _ hp) fun r _ => ?_
    rcases r with ⟨state, outputs⟩
    refine reach_bind _ _ (hmon _ _ _) fun bad _ => ?_
    refine reach_bind _ _ (voteRound_reach D net hnet _ _ fun j x hx => ?_) fun r' _ => ?_
    · obtain ⟨t, -, hx⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact hvote _ _ _
    · rcases r' with ⟨_, _⟩
      simp only [StateT.run_set, StateT.run_pure, pure_bind]
      exact reach_pure trivial
  · simp only [StateT.run_pure]
    exact reach_pure trivial

/-- The adversary's main computation respects the common query restriction of its own calls,
ceremony handlers and auxiliary answers. -/
theorem mpcImpl_reach (hprog : ProgramOk D Pl program)
    (hmon : ∀ keys tree outputs, Reach Pl (fun _ => True) (monitor keys tree outputs))
    (hvote : ∀ publicParam tree t, Reach Pl (fun _ => True) (F.runVote hash publicParam tree t))
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (hnet : ∀ state sent, Reach Pl (fun _ => True) (A.net.round state sent))
    (hX : ∀ held state x, Reach Pl (fun _ => True) (X.answer held state x))
    (t : ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (ht : ∀ q, t = .inl q → Pl q) (st : SessionState F A.net.State X.State) :
    Reach Pl (fun _ => True)
      ((mpcImpl publicRoles hash mode D sessions program monitor A t).run st) := by
  rcases t with q | (tree | x) | (_ | state)
  · simp only [mpcImpl, publicRoles, StateT.run_lift]
    exact reach_query_bind _ _ (ht q rfl) fun _ => reach_pure trivial
  · exact sessionRequest_reach hash F mode sessions program monitor hprog hmon hvote
      A.net hnet tree st
  · simp only [mpcImpl, mpcAuxRequest, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_lift, bind_assoc, publicRoles]
    refine reach_bind _ _ (hX _ _ _) fun r _ => ?_
    simp only [StateT.run_set, StateT.run_pure, pure_bind]
    exact reach_pure trivial
  · exact reach_pure trivial
  · exact reach_pure trivial

end Ceremony

end ThresholdLeanXmss.Mpc.AnySpec

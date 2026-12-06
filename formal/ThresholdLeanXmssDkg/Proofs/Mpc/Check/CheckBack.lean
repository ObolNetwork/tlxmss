module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckLive

/-!
# Final challenge and product test

Operators reject zero and one as challenges before they exchange shares for the final product
test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-- An entry of the cut after the front of the tail. -/
abbrev FrontEntry (C : Committee) (P E : Type) :=
  (ExecState C P × ((ℕ → E) × (ℕ → E) × E) × RunState C) × ((E × E × E × E) × List E) × RunState C

section Programs

variable [Field E] [Algebra Bit E] (K : Constants C E) (N : ℕ)

/-- The challenge `r` of an entry after the front. -/
def backChallenge (z : FrontEntry C P E) : E := z.2.1.2.getD 0 0

/-- The operator tests locally that the challenge is neither zero nor one. -/
private def backTestAt (z : FrontEntry C P E) : PartyM (StreamWorld hs C) C E RealSpec (FrontEntry C P E) :=
  (fun _ => z) <$> require (backChallenge z ≠ 0 ∧ backChallenge z ≠ 1)

/-- The message of the last `OpenSh` at an entry. -/
def openOutAt (z : FrontEntry C P E) : Mail C E :=
  openShOut z.1.1.ctx (tailOpened z) 3

/-- The state after the last `OpenSh` and the product test, from the inbox. -/
def openNext (z : FrontEntry C P E) (inbox : Mail C E) : Option (ExecState C P) :=
  if openShOk K z.1.1.ctx (tailOpened z) 3 inbox ∧
      openShValue K z.1.1.ctx (tailOpened z) inbox 0 * openShValue K z.1.1.ctx (tailOpened z) inbox 1 =
        openShValue K z.1.1.ctx (tailOpened z) inbox 2
  then some { z.1.1 with run := z.2.2 } else none

/-- The operators exchange the final shares before testing their product locally. -/
def openAt (z : FrontEntry C P E) : PartyM (StreamWorld hs C) C E RealSpec (ExecState C P) :=
  oneRound (pure ()) (fun _ => openOutAt z) fun _ inbox => pure (openNext K z inbox)

omit [Algebra Bit E] in
private theorem timed_backTestAt (z : FrontEntry C P E) : Timed 0 (backTestAt (hs := hs) z) :=
  timed_map _ (timed_require _)

/-- The last `OpenSh` and the product test at an entry is a program of one round. -/
private theorem openAt_eq (z : FrontEntry C P E) :
    (fun y => { z.1.1 with run := y.2 }) <$>
        ((do
          let opened ← StateT.lift (openSh (hs := StreamWorld hs C) (G := RealSpec) K z.1.1.ctx
            (tailOpened z) 3)
          StateT.lift (require (opened 0 * opened 1 = opened 2)) :
            RunM (StreamWorld hs C) C E RealSpec Unit).run z.2.2) =
      openAt K z := by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
  rw [openSh_eq]
  simp only [map_pure, require_bind_pure, liftComp_pure]
  rw [oneRound_bind_mk]
  unfold openAt openOutAt
  congr 1
  funext _ inbox
  unfold openNext
  by_cases ok : openShOk K z.1.1.ctx (tailOpened z) 3 inbox <;> simp [ok]

/-- The back at one entry is the test and the last `OpenSh`. -/
private theorem backAt_eq (z : FrontEntry C P E) :
    (fun y => { z.1.1 with run := y.2 }) <$>
        (tailBack (hs := StreamWorld hs C) K z.1.1.ctx N z.1.2.1.1 z.1.2.1.2.1 z.1.2.1.2.2 z.2.1.1
          z.2.1.2).run z.2.2 =
      backTestAt z >>= openAt K := by
  rw [← funext (openAt_eq (hs := hs) K)]
  unfold tailBack backTestAt
  by_cases test : backChallenge z ≠ 0 ∧ backChallenge z ≠ 1
  · have test' : z.2.1.2.getD 0 0 ≠ 0 ∧ z.2.1.2.getD 0 0 ≠ 1 := test
    simp only [require, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
      map_bind, bind_map_left, map_pure]
    rfl
  · have test' : ¬ (z.2.1.2.getD 0 0 ≠ 0 ∧ z.2.1.2.getD 0 0 ≠ 1) := test
    simp only [require, test', test, ite_false, StateT.run_bind, StateT.run_lift, bind_assoc,
      map_bind, bind_map_left]
    simp only [failure_bind]

end Programs

section Phases

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E]
  (K : Constants C E) (N : ℕ) (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)

/-- **Challenge test.** An entry aborts if the challenge is zero or one. -/
def testCut (c : FrontCut C P E (World hs C) net.State) : FrontCut C P E (World hs C) net.State :=
  ((c.1.1, fun i => if i ∈ D.1 then none else
    (c.1.2 i).filter fun z => backChallenge z ≠ 0 ∧ backChallenge z ≠ 1), c.2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- An entry of the test cut is an honest entry that passed the test. -/
theorem testCut_some {c : FrontCut C P E (World hs C) net.State} {i : C.Party} {z : FrontEntry C P E}
    (h : (testCut D net c).1.2 i = some z) :
    i ∉ D.1 ∧ c.1.2 i = some z ∧ backChallenge z ≠ 0 ∧ backChallenge z ≠ 1 := by
  unfold testCut at h
  by_cases hi : i ∈ D.1
  · simp [hi] at h
  · simp only [hi, ite_false] at h
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
    simp only [decide_eq_true_eq] at h2
    exact ⟨hi, h1, h2⟩

/-- **States after the final opening.** The coalition's messages determine the surviving states.
If no round runs, every entry is empty. -/
def backState (st : C.Party → Option (FrontEntry C P E)) :
    Option (C.Party → C.Party → Option (Msg E)) → C.Party → Option (ExecState C P)
  | none => fun _ => none
  | some sent3 => pureState D openOutAt (openNext K) st sent3

omit [Algebra Bit E] in
/-- The phase of the test has no round and gives the test cut. -/
private theorem cutPhase_backTest (k : ℕ) (c : FrontCut C P E (World hs C) net.State) :
    cutPhase D net k (backTestAt (hs := hs)) c = pure (testCut D net c) := by
  unfold cutPhase executePhase
  rw [startSteps_done D _ (fun i => (c.1.2 i).filter fun z => backChallenge z ≠ 0 ∧ backChallenge z ≠ 1),
    pure_bind, executeRounds_done]
  · have out : (fun i => (if i ∈ D.1 then Step.done none else Step.done ((c.1.2 i).filter
          fun z => backChallenge z ≠ 0 ∧ backChallenge z ≠ 1) :
          Step (StreamWorld hs C) C E RealSpec (FrontEntry C P E)).output) =
        fun i => if i ∈ D.1 then none else
          (c.1.2 i).filter fun z => backChallenge z ≠ 0 ∧ backChallenge z ≠ 1 := by
      funext i
      by_cases hi : i ∈ D.1 <;> simp [hi, Step.output]
    simp only [testCut, StateT.run_pure, out]
  · intro i
    by_cases hi : i ∈ D.1 <;> simp [hi, Step.isDone]
  · intro i _
    cases c.1.2 i with
    | none => rfl
    | some z =>
      show ((fun _ => z) <$> require (backChallenge z ≠ 0 ∧ backChallenge z ≠ 1) :
        PartyM (StreamWorld hs C) C E RealSpec (FrontEntry C P E)).run = _
      rw [map_require]
      by_cases h : backChallenge z ≠ 0 ∧ backChallenge z ≠ 1 <;> simp [h, Option.filter]

/-- The phase of the back is the phase of the last `OpenSh` from the test cut. -/
theorem backPhase_eq (b : ℕ) (f : FrontCut C P E (World hs C) net.State) :
    backPhase K D net N b f =ᵈ cutPhase D net b (openAt (hs := hs) K) (testCut D net f) := by
  have prog : backPhase K D net N b f = cutPhase D net b (fun z => backTestAt z >>= openAt K) f := by
    unfold backPhase cutPhase
    congr 2
    funext i
    cases f.1.2 i with
    | none => rfl
    | some z => exact backAt_eq K N z
  rw [prog, ← zero_add b]
  refine (cutPhase_bind D net 0 b _ _ (fun z => timed_backTestAt z) f).trans ?_
  rw [cutPhase_backTest, pure_bind, zero_add]

omit [Field E] [Algebra Bit E] in
/-- A phase with no round of a program of one round with no local step ends with no state. -/
private theorem cutPhase_zero_pureRound {ρ₀ α : Type} (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (out : ρ₀ → Mail C E) (g : ρ₀ → Mail C E → Option α)
    (hx : ∀ e, prog e = oneRound (pure ()) (fun _ => out e) fun _ inbox => pure (g e inbox))
    (c : (net.State × (C.Party → Option ρ₀)) × World hs C) :
    cutPhase D net 0 prog c = pure ((c.1.1, fun _ => none), c.2) := by
  unfold cutPhase
  have form : (fun i => (c.1.2 i).elim failure prog) =
      roundProgram (cutRound (fun _ => pure ()) (fun e _ => out e)
          (fun e _ inbox => pure (g e inbox)) c.1.2).1
        (cutRound (fun _ : ρ₀ => (pure () : OracleComp (unifSpec + StreamWorld hs C) Unit))
          (fun e _ => out e) (fun e _ inbox => pure (g e inbox)) c.1.2).2.1
        (cutRound (fun _ : ρ₀ => (pure () : OracleComp (unifSpec + StreamWorld hs C) Unit))
          (fun e _ => out e) (fun e _ inbox => pure (g e inbox)) c.1.2).2.2 := by
    funext i
    cases h : c.1.2 i <;> simp [roundProgram, cutRound, h, hx]
  rw [form]
  unfold executePhase
  rw [startSteps_oneRound worldRoles (fun b => by simp [worldRoles]) (fun x f => by simp [worldRoles]),
    bind_assoc]
  have outputs : ∀ rs : C.Party → Option Unit, (fun i => (roundStep
      ((cutRound (fun _ : ρ₀ => (pure () : OracleComp (unifSpec + StreamWorld hs C) Unit))
        (fun e _ => out e) (fun e _ inbox => pure (g e inbox)) c.1.2).2.1 i)
      ((cutRound (fun _ : ρ₀ => (pure () : OracleComp (unifSpec + StreamWorld hs C) Unit))
        (fun e _ => out e) (fun e _ inbox => pure (g e inbox)) c.1.2).2.2 i) (rs i)).output) =
      fun _ => none := by
    intro rs
    funext i
    cases rs i <;> rfl
  have locs : OverPermutation.sequenceFin (roundLocal worldRoles D (cutRound
      (fun _ : ρ₀ => (pure () : OracleComp (unifSpec + StreamWorld hs C) Unit)) (fun e _ => out e)
      (fun e _ inbox => pure (g e inbox)) c.1.2).1) = pure (unitResults D c.1.2) := by
    rw [← ThresholdLeanXmss.Dkg.sequenceFin_pure]
    congr 1
    funext i
    unfold roundLocal cutRound unitResults
    by_cases hi : i ∈ D.1
    · simp [hi]
    · cases h : c.1.2 i with
      | none => simp [hi, h]
      | some e =>
        simp only [hi, ite_false, h, Option.map_some]
        show some <$> simulateQ worldImpl (pure ()) = _
        simp
  simp only [pure_bind, executeRounds, outputs, locs]
  rfl

end Phases

section Coupling

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (R : Run C P) (pre : Program P) (s : Sym) (N : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- An outgoing share for the final opening carries no abort. -/
theorem openOutAt_isAbort [Field E] [Algebra Bit E] (z : FrontEntry C P E) (j : C.Party) :
    Msg.isAbort (openOutAt z j) = false := by
  unfold openOutAt openShOut
  split_ifs <;> rfl

/-- The phase of the last `OpenSh` with `fuel` rounds in the two runs, from two cuts with one state
of the adversary, one cache of the hash oracles, the same live operators and the same messages to
the coalition. With no round, no operator has a state. -/
private theorem openPhase_transports (net₀ : NetAdversary hs C E) (fuel : ℕ) (state : net₀.State)
    (h₀ : hs.QueryCache) (wL wR : (StreamInput C →ₒ Bit).QueryCache)
    (stL stR : C.Party → Option (FrontEntry C P E))
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (messages : ∀ i a b' c', i ∉ R.D.1 → c' ∈ R.D.1 → stL i = some a → stR i = some b' →
      openOutAt a c' = openOutAt b' c') :
    Transports 0 (fun zL zR : Cut C P (World hs C) net₀.State =>
        ∃ (sent3 : Option (C.Party → C.Party → Option (Msg E))) (h : hs.QueryCache),
          zL.1.1 = zR.1.1 ∧ h₀ ≤ h ∧ zL.2 = (h, wL) ∧ zR.2 = (h, wR) ∧
          zL.1.2 = backState K R.D stL sent3 ∧ zR.1.2 = backState K R.D stR sent3)
      (cutPhase R.D (liftNet net₀) fuel (openAt (hs := hs) K) ((state, stL), (h₀, wL)))
      (cutPhase R.D (liftNet net₀) fuel (openAt (hs := hs) K) ((state, stR), (h₀, wR))) := by
  cases fuel with
  | zero =>
    rw [cutPhase_zero_pureRound R.D (liftNet net₀) (openAt K) openOutAt (openNext K) (fun _ => rfl),
      cutPhase_zero_pureRound R.D (liftNet net₀) (openAt K) openOutAt (openNext K) (fun _ => rfl)]
    exact transports_pure _ _ _ ⟨none, h₀, rfl, le_rfl, rfl, rfl, rfl, rfl⟩
  | succ k =>
    refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
      (cutPhase_pureRound_transports R.D net₀ k (openAt K) openOutAt (openNext K) (fun _ => rfl)
        ((state, stL), (h₀, wL)) ((state, stR), (h₀, wR)) rfl live messages rfl)
    rintro zL zR (⟨-, rfl, rfl⟩ | ⟨state', sent3, h', hle, rfl, rfl⟩)
    · exact ⟨none, h₀, rfl, le_rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨some sent3, h', rfl, hle, rfl, rfl, rfl, rfl⟩

/-- **Result of the back of the tail.** Both runs use the same messages from the coalition for the
final opening. -/
def BackOut (net₀ : NetAdversary hs C E) (fL fR : FrontCut C P E (World hs C) net₀.State)
    (zL zR : Cut C P (World hs C) net₀.State) : Prop :=
  ∃ (sent : Option (C.Party → C.Party → Option (Msg E))) (h : hs.QueryCache),
    zL.1.1 = zR.1.1 ∧ fL.2.1 ≤ h ∧ zL.2 = (h, fL.2.2) ∧ zR.2 = (h, fR.2.2) ∧
    zL.1.2 = backState K R.D (testCut R.D (liftNet net₀) fL).1.2 sent ∧
    zR.1.2 = backState K R.D (testCut R.D (liftNet net₀) fR).1.2 sent

/-- Both runs have the same live operators after the challenge test and the same messages for the
final opening. -/
theorem back_facts (net₀ : NetAdversary hs C E) (fL fR : FrontCut C P E (World hs C) net₀.State)
    (hfr : FrontRel real K R pre s N fL fR) :
    (∀ i, ((testCut R.D (liftNet net₀) fL).1.2 i).isSome =
      ((testCut R.D (liftNet net₀) fR).1.2 i).isSome) ∧
    ∀ i a b', (testCut R.D (liftNet net₀) fL).1.2 i = some a →
      (testCut R.D (liftNet net₀) fR).1.2 i = some b' → openOutAt a = openOutAt b' := by
  obtain ⟨cL₀, cR₀, fr, lastEq, -, -, opened, -, -⟩ := hfr
  have selfL : ∀ i e, fL.1.2 i = some e → e.1.1.ctx.self = i := fun i e he => by
    rw [(fr.before.scheduleL i _ (fr.stateL i e he)).1]
    rfl
  have selfR : ∀ i e, fR.1.2 i = some e → e.1.1.ctx.self = i := fun i e he => by
    rw [(fr.before.scheduleR i _ (fr.stateR i e he)).1]
    rfl
  refine ⟨fun i => ?_, fun i a b' ha hb' => ?_⟩
  · unfold testCut
    by_cases hi : i ∈ R.D.1
    · simp [hi]
    · simp only [hi, ite_false]
      have hl := fr.live i
      cases ha : fL.1.2 i <;> cases hb' : fR.1.2 i
      · rfl
      · simp [ha, hb'] at hl
      · simp [ha, hb'] at hl
      · rename_i a b'
        have e : backChallenge a = backChallenge b' := by
          unfold backChallenge
          rw [lastEq i a b' ha hb']
        simp only [Option.filter, e]
        split_ifs <;> rfl
  · obtain ⟨-, fa, c0, c1⟩ := testCut_some R.D (liftNet net₀) ha
    obtain ⟨-, fb, -⟩ := testCut_some R.D (liftNet net₀) hb'
    unfold openOutAt openShOut
    rw [selfL i a fa, selfR i b' fb, opened i a b' fa fb c0 c1]

/-- From cuts that satisfy `FrontRel`, the back of the tail gives `BackOut` with no error. Both
runs see the same messages from the coalition. -/
theorem backPhase_transports (net₀ : NetAdversary hs C E) (b : ℕ)
    (fL fR : FrontCut C P E (World hs C) net₀.State) (hfr : FrontRel real K R pre s N fL fR) :
    Transports 0 (BackOut K R net₀ fL fR)
      (backPhase K R.D (liftNet net₀) N b fL) (backPhase K R.D (liftNet net₀) N b fR) := by
  obtain ⟨tLive, openEq⟩ := back_facts real K R pre s N net₀ fL fR hfr
  have fr := hfr.choose_spec.choose_spec.1
  refine transports_of_evalDistEq (backPhase_eq K N R.D (liftNet net₀) b fL)
    (backPhase_eq K N R.D (liftNet net₀) b fR) ?_
  have wR : (testCut R.D (liftNet net₀) fR).2 = (fL.2.1, fR.2.2) := Prod.ext fr.hash.symm rfl
  have tR : testCut R.D (liftNet net₀) fR =
      ((fL.1.1, (testCut R.D (liftNet net₀) fR).1.2), (fL.2.1, fR.2.2)) := by
    rw [← wR]
    exact Prod.ext (Prod.ext fr.adversary.symm rfl) rfl
  rw [tR]
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (openPhase_transports K R net₀ b fL.1.1 fL.2.1 fL.2.2 fR.2.2 _ _ tLive
      fun i a b' c' _ _ ha hb' => congrFun (openEq i a b' ha hb') c')
  rintro zL zR ⟨sent, h, adv, hle, wL, wR', sL, sR⟩
  exact ⟨sent, h, adv, hle, wL, wR', sL, sR⟩

end Coupling

end ThresholdLeanXmss.Mpc

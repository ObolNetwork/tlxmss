module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Settled

/-!
# The rest of a round

The step of an admitted adversary is one computation in the two runs when the caches of the hash
oracles are equal.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P ρ : Type}

/-- Facts that hold on each path of two computations hold for each pair that a transport relates. -/
theorem transports_support {α β : Type} {ε : ℝ≥0∞} {R : α → β → Prop} {x : ProbComp α}
    {y : ProbComp β} (h : Transports ε R x y) (U : α → Prop) (V : β → Prop)
    (hU : ∀ a ∈ support x, U a) (hV : ∀ b ∈ support y, V b) :
    Transports ε (fun a b => R a b ∧ U a ∧ V b) x y := by
  intro p q hpq
  rw [prEvent_congr_of_support x p (fun a => p a ∧ U a)
      (fun a ha => ⟨fun hp => ⟨hp, hU a ha⟩, fun h => h.1⟩),
    prEvent_congr_of_support y q (fun b => q b ∨ ¬ V b)
      (fun b hb => ⟨Or.inl, fun h => h.elim id fun nv => absurd (hV b hb) nv⟩)]
  refine h _ _ fun a b hab hp => ?_
  by_cases hv : V b
  · exact Or.inl (hpq a b ⟨hab, hp.2, hv⟩ hp.1)
  · exact Or.inr hv

/-- From equal hash caches, a computation without stream calls returns equal results and equal
extended hash caches. It preserves each stream cache. -/
theorem transports_liftStreams {β : Type} (oa : OracleComp (unifSpec + hs) β)
    (wL wR : World hs C) (h : wL.1 = wR.1) :
    Transports 0
      (fun a b : β × World hs C =>
        a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = wL.2 ∧ b.2.2 = wR.2 ∧ wL.1 ≤ a.2.1)
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) oa)).run wL)
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) oa)).run wR) := by
  have base : Transports 0
      (fun a b : β × World hs C => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = wL.2 ∧ b.2.2 = wR.2)
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) oa)).run wL)
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) oa)).run wR) := by
    rw [simulateQ_liftStreams, simulateQ_liftStreams, h]
    refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
      (transports_map_map (ThresholdLeanXmss.Mpc.transports_of_eq _) _ _)
    rintro a b ⟨a₀, b₀, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (transports_support base (fun a => wL ≤ a.2) (fun _ => True)
      (fun a ha => run_support_le _ _ _ ha) (fun _ _ => trivial))
  rintro a b ⟨⟨h1, h2, h3, h4⟩, h5, _⟩
  exact ⟨h1, h2, h3, h4, h5.1⟩

/-- The messages of the honest operators to the coalition in a round, from the results `rs` of
the local steps. -/
def roundMessages {ρ₀ α : Type} (D : Coalition C)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E →
      OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (st : C.Party → Option ρ₀) (rs : C.Party → Option ρ) :
    C.Party → C.Party → Option (Msg E) := fun c' i =>
  if c' ∈ D.1 ∧ i ∉ D.1 then
    (roundStep ((cutRound loc out post st).2.1 i) ((cutRound loc out post st).2.2 i)
      (rs i)).outbox c'
  else none

/-- The new state of operator `j` after a round with last steps `g` that have no oracle call,
from the results `rs` of the local steps and the messages `sent` of the coalition. -/
def roundState {ρ₀ α : Type} (D : Coalition C)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ρ₀ → ρ → Mail C E)
    (g : ρ₀ → ρ → Mail C E → Option α)
    (st : C.Party → Option ρ₀) (rs : C.Party → Option ρ)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Option α :=
  let inbox := roundInbox D sent (fun k => roundStep ((cutRound loc out
    (fun s r inbox => pure (g s r inbox)) st).2.1 k) ((cutRound loc out
    (fun s r inbox => pure (g s r inbox)) st).2.2 k) (rs k)) j
  match rs j, st j with
  | some r, some s =>
      if j ∈ D.1 then none
      else if C.parties.any fun k => Msg.isAbort (inbox k) then none
      else g s r inbox
  | _, _ => none

/-- With an admitted adversary and oracle-free final steps, matching live operators, messages,
adversary states and hash caches give a common adversary response or no surviving state. -/
theorem roundRest_transports {ρ₀ α : Type} (D : Coalition C) (net₀ : NetAdversary hs C E)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ρ₀ → ρ → Mail C E)
    (g : ρ₀ → ρ → Mail C E → Option α)
    (state : net₀.State) (stL stR : C.Party → Option ρ₀)
    (rsL rsR : C.Party → Option ρ) (wL wR : World hs C)
    (live : (∀ i, i ∉ D.1 → rsL i = none) ↔ ∀ i, i ∉ D.1 → rsR i = none)
    (messages : roundMessages D loc out (fun s r inbox => pure (g s r inbox)) stL rsL =
      roundMessages (E := E) D loc out (fun s r inbox => pure (g s r inbox)) stR rsR)
    (hash : wL.1 = wR.1) :
    Transports 0
      (fun a b : (net₀.State × (C.Party → Option α)) × World hs C =>
        ((∀ i, i ∉ D.1 → rsL i = none) ∧ a = ((state, fun _ => none), wL) ∧
          b = ((state, fun _ => none), wR)) ∨
        ∃ state' sent h', wL.1 ≤ h' ∧
          a = ((state', roundState D loc out g stL rsL sent), (h', wL.2)) ∧
          b = ((state', roundState D loc out g stR rsR sent), (h', wR.2)))
      ((roundRest D (liftNet net₀) loc out (fun s r inbox => pure (g s r inbox)) state stL
        rsL).run wL)
      ((roundRest D (liftNet net₀) loc out (fun s r inbox => pure (g s r inbox)) state stR
        rsR).run wR) := by
  have finish : ∀ (st : C.Party → Option ρ₀) (rs : C.Party → Option ρ)
      (sent : C.Party → C.Party → Option (Msg E)),
      OverPermutation.sequenceFin (fun j =>
        roundFinish worldRoles D (cutRound loc out (fun s r inbox => pure (g s r inbox)) st).2.2 j
          (roundInbox D sent (fun k => roundStep ((cutRound loc out
            (fun s r inbox => pure (g s r inbox)) st).2.1 k) ((cutRound loc out
            (fun s r inbox => pure (g s r inbox)) st).2.2 k) (rs k)) j) (rs j)) =
        (pure (roundState D loc out g st rs sent) :
          StateT (World hs C) ProbComp (C.Party → Option α)) := by
    intro st rs sent
    rw [← sequenceFin_pure]
    congr 1
    funext j
    unfold roundState roundFinish
    cases hr : rs j with
    | none => simp
    | some r =>
      cases hs' : st j with
      | none =>
        by_cases hj : j ∈ D.1
        · simp [hj]
        · simp only [hj, ite_false]
          split_ifs
          · rfl
          · simp [cutRound, hs', worldRoles]
      | some s =>
        by_cases hj : j ∈ D.1
        · simp [hj]
        · simp only [hj, ite_false]
          split_ifs
          · rfl
          · simp [cutRound, hs', worldRoles]
  unfold roundRest
  by_cases dead : ∀ i, i ∉ D.1 → rsL i = none
  · rw [ite_eq_left dead, ite_eq_left (live.1 dead)]
    exact transports_pure _ _ _ (Or.inl ⟨dead, rfl, rfl⟩)
  · rw [ite_eq_right dead, ite_eq_right (mt live.2 dead)]
    have step := transports_bind_run (ε' := 0)
      (S := fun (a b : (net₀.State × (C.Party → Option α)) × World hs C) =>
        ((∀ i, i ∉ D.1 → rsL i = none) ∧ a = ((state, fun _ => none), wL) ∧
          b = ((state, fun _ => none), wR)) ∨
        ∃ state' sent h', wL.1 ≤ h' ∧
          a = ((state', roundState D loc out g stL rsL sent), (h', wL.2)) ∧
          b = ((state', roundState D loc out g stR rsR sent), (h', wR.2)))
      (transports_liftStreams (net₀.round state
        (roundMessages D loc out (fun s r inbox => pure (g s r inbox)) stL rsL)) wL wR hash)
      (f := fun y => OverPermutation.sequenceFin (fun j =>
        roundFinish worldRoles D (cutRound loc out (fun s r inbox => pure (g s r inbox)) stL).2.2
          j (roundInbox D y.2 (fun k => roundStep ((cutRound loc out
            (fun s r inbox => pure (g s r inbox)) stL).2.1 k) ((cutRound loc out
            (fun s r inbox => pure (g s r inbox)) stL).2.2 k) (rsL k)) j) (rsL j)) >>=
          fun os => pure (y.1, os))
      (g := fun y => OverPermutation.sequenceFin (fun j =>
        roundFinish worldRoles D (cutRound loc out (fun s r inbox => pure (g s r inbox)) stR).2.2
          j (roundInbox D y.2 (fun k => roundStep ((cutRound loc out
            (fun s r inbox => pure (g s r inbox)) stR).2.1 k) ((cutRound loc out
            (fun s r inbox => pure (g s r inbox)) stR).2.2 k) (rsR k)) j) (rsR j)) >>=
          fun os => pure (y.1, os))
      (fun a b hab => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hab
        rw [finish, finish]
        simp only [pure_bind, StateT.run_pure]
        refine transports_pure _ _ _ (Or.inr ⟨a.1.1, a.1.2, a.2.1, h5, ?_, ?_⟩)
        · rw [← h3]
        · rw [h1, h2, ← h4])
    rw [zero_add] at step
    show Transports 0 _
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) (net₀.round state
        (roundMessages D loc out (fun s r inbox => pure (g s r inbox)) stL rsL))) >>= _).run wL)
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) (net₀.round state
        (roundMessages D loc out (fun s r inbox => pure (g s r inbox)) stR rsR))) >>= _).run wR)
    rw [← messages]
    exact step

/-! ## Rerandomization from the coupling of the draws -/

section Rerandomization

variable [Field E] [Fintype E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) (mode : ReshareMode)

/-- If the draws establish `Mid`, the visible messages and caches agree, and every common
adversary response gives related cuts, rerandomization preserves the relation. -/
theorem rerand_of_draws (R : Run C P) (pre : Program P) (net₀ : NetAdversary hs C E) (fuel : ℕ)
    (cL cR : Cut C P (World hs C) net₀.State)
    (Mid : (C.Party → Option (PrssOutput C Bit)) × World hs C →
      (C.Party → Option (PrssOutput C Bit)) × World hs C → Prop)
    (state : cL.1.1 = cR.1.1)
    (draws : Transports 0 Mid ((rerandLocals (E := E) real K R.D cL.1.2).run cL.2)
      ((rerandLocals (E := E) real K R.D cR.1.2).run cR.2))
    (live : ∀ a b, Mid a b →
      ((∀ i, i ∉ R.D.1 → a.1 i = none) ↔ ∀ i, i ∉ R.D.1 → b.1 i = none))
    (messages : ∀ a b, Mid a b →
      roundMessages R.D
          (fun s => rerandDraws (E := E) (hiddenHash real R.D) s.ctx s.run.label s.pending.2)
          (rerandOut (hiddenHash real R.D) K)
          (fun s rz inbox => pure (some (rerandState (hiddenHash real R.D) K s rz inbox)))
          cL.1.2 a.1 =
        roundMessages R.D
          (fun s => rerandDraws (E := E) (hiddenHash real R.D) s.ctx s.run.label s.pending.2)
          (rerandOut (hiddenHash real R.D) K)
          (fun s rz inbox => pure (some (rerandState (hiddenHash real R.D) K s rz inbox)))
          cR.1.2 b.1)
    (hash : ∀ a b, Mid a b → a.2.1 = b.2.1)
    (dead : ∀ a b, Mid a b → (∀ i, i ∉ R.D.1 → a.1 i = none) →
      R.Rel real net₀.State (pre ++ [.rerand]) ((cL.1.1, fun _ => none), a.2)
        ((cL.1.1, fun _ => none), b.2))
    (after : ∀ a b, Mid a b → ∀ state' sent h', a.2.1 ≤ h' →
      R.Rel real net₀.State (pre ++ [.rerand])
        ((state', roundState R.D
          (fun s => rerandDraws (E := E) (hiddenHash real R.D) s.ctx s.run.label s.pending.2)
          (rerandOut (hiddenHash real R.D) K)
          (fun s rz inbox => some (rerandState (hiddenHash real R.D) K s rz inbox))
          cL.1.2 a.1 sent), (h', a.2.2))
        ((state', roundState R.D
          (fun s => rerandDraws (E := E) (hiddenHash real R.D) s.ctx s.run.label s.pending.2)
          (rerandOut (hiddenHash real R.D) K)
          (fun s rz inbox => some (rerandState (hiddenHash real R.D) K s rz inbox))
          cR.1.2 b.1 sent), (h', b.2.2))) :
    Transports 0 (R.Rel real net₀.State (pre ++ [.rerand]))
      (phase worldRoles R.D (liftNet net₀) (fuel + 1)
        (Program.exec (hiddenHash real R.D) K mode none ([.rerand] : Program P)) cL)
      (phase worldRoles R.D (liftNet net₀) (fuel + 1)
        (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) ([.rerand] : Program P))
        cR) := by
  refine rerand_of_steps real K mode R pre (liftNet net₀) fuel cL cR Mid draws fun a b hab => ?_
  have base := roundRest_transports R.D net₀
    (fun s => rerandDraws (E := E) (hiddenHash real R.D) s.ctx s.run.label s.pending.2)
    (rerandOut (hiddenHash real R.D) K)
    (fun s rz inbox => some (rerandState (hiddenHash real R.D) K s rz inbox))
    cL.1.1 cL.1.2 cR.1.2 a.1 b.1 a.2 b.2 (live a b hab) (messages a b hab) (hash a b hab)
  unfold rerandRest
  rw [← state]
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_ base
  rintro x y (⟨hd, rfl, rfl⟩ | ⟨state', sent, h', hle, rfl, rfl⟩)
  · exact dead a b hab hd
  · exact after a b hab state' sent h' hle

end Rerandomization

end ThresholdLeanXmss.Mpc

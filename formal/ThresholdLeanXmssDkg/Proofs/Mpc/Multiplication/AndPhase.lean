module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndPads

/-!
# The two collector exchanges

After the PRSS draws, matching messages to the coalition and matching survivors let the two runs
use the same adversary responses.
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
  {C : Committee} {E P ρ : Type}

/-- With an admitted adversary and oracle-free final steps, matching visible messages, live
operators, adversary states and hash caches couple both exchanges, including aborts. -/
theorem twoRest_transports (D : Coalition C) (net₀ : NetAdversary hs C E)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out1 : ExecState C P → ρ → Mail C E) (out2 : ExecState C P → ρ × Mail C E → Mail C E)
    (g : ExecState C P → ρ × Mail C E → Mail C E → Option (ExecState C P))
    (state : net₀.State) (stL stR : C.Party → Option (ExecState C P))
    (rsL rsR : C.Party → Option ρ) (wL wR : World hs C)
    (live1 : (∀ i, i ∉ D.1 → rsL i = none) ↔ ∀ i, i ∉ D.1 → rsR i = none)
    (messages1 : firstMessages D loc out1 stL rsL = firstMessages (E := E) D loc out1 stR rsR)
    (hash : wL.1 = wR.1)
    (live2 : ∀ sent, (∀ i, i ∉ D.1 → firstMids D loc out1 stL rsL sent i = none) ↔
      ∀ i, i ∉ D.1 → firstMids D loc out1 stR rsR sent i = none)
    (messages2 : ∀ sent, roundMessages D (secondLoc loc) out2
        (fun s r inbox => pure (g s r inbox)) stL (firstMids D loc out1 stL rsL sent) =
      roundMessages D (secondLoc loc) out2 (fun s r inbox => pure (g s r inbox)) stR
        (firstMids D loc out1 stR rsR sent)) :
    Transports 0
      (fun a b : (net₀.State × (C.Party → Option (ExecState C P))) × World hs C =>
        ((∀ i, i ∉ D.1 → rsL i = none) ∧ a = ((state, fun _ => none), wL) ∧
          b = ((state, fun _ => none), wR)) ∨
        ∃ state1 sent1 h1, wL.1 ≤ h1 ∧
          (((∀ i, i ∉ D.1 → firstMids D loc out1 stL rsL sent1 i = none) ∧
              a = ((state1, fun _ => none), (h1, wL.2)) ∧
              b = ((state1, fun _ => none), (h1, wR.2))) ∨
            ∃ state2 sent2 h2, h1 ≤ h2 ∧
              a = ((state2, roundState D (secondLoc loc) out2 g stL
                (firstMids D loc out1 stL rsL sent1) sent2), (h2, wL.2)) ∧
              b = ((state2, roundState D (secondLoc loc) out2 g stR
                (firstMids D loc out1 stR rsR sent1) sent2), (h2, wR.2))))
      ((twoRest D (liftNet net₀) loc out1 out2 (fun s r inbox => pure (g s r inbox)) state stL
        rsL).run wL)
      ((twoRest D (liftNet net₀) loc out1 out2 (fun s r inbox => pure (g s r inbox)) state stR
        rsR).run wR) := by
  unfold twoRest
  by_cases dead : ∀ i, i ∉ D.1 → rsL i = none
  · rw [ite_eq_left dead, ite_eq_left (live1.1 dead)]
    exact transports_pure _ _ _ (Or.inl ⟨dead, rfl, rfl⟩)
  · rw [ite_eq_right dead, ite_eq_right (mt live1.2 dead)]
    have step := transports_bind_run (ε' := 0)
      (S := fun a b : (net₀.State × (C.Party → Option (ExecState C P))) × World hs C =>
        ((∀ i, i ∉ D.1 → rsL i = none) ∧ a = ((state, fun _ => none), wL) ∧
          b = ((state, fun _ => none), wR)) ∨
        ∃ state1 sent1 h1, wL.1 ≤ h1 ∧
          (((∀ i, i ∉ D.1 → firstMids D loc out1 stL rsL sent1 i = none) ∧
              a = ((state1, fun _ => none), (h1, wL.2)) ∧
              b = ((state1, fun _ => none), (h1, wR.2))) ∨
            ∃ state2 sent2 h2, h1 ≤ h2 ∧
              a = ((state2, roundState D (secondLoc loc) out2 g stL
                (firstMids D loc out1 stL rsL sent1) sent2), (h2, wL.2)) ∧
              b = ((state2, roundState D (secondLoc loc) out2 g stR
                (firstMids D loc out1 stR rsR sent1) sent2), (h2, wR.2))))
      (transports_liftStreams (net₀.round state (firstMessages D loc out1 stL rsL)) wL wR hash)
      (f := fun y => roundRest D (liftNet net₀) (secondLoc loc) out2
        (fun s r inbox => pure (g s r inbox)) y.1 stL (firstMids D loc out1 stL rsL y.2))
      (g := fun y => roundRest D (liftNet net₀) (secondLoc loc) out2
        (fun s r inbox => pure (g s r inbox)) y.1 stR (firstMids D loc out1 stR rsR y.2))
      (fun a b hab => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hab
        rw [← h1]
        have base := roundRest_transports D net₀ (secondLoc loc) out2 g a.1.1 stL stR
          (firstMids D loc out1 stL rsL a.1.2) (firstMids D loc out1 stR rsR a.1.2) a.2 b.2
          (live2 a.1.2) (messages2 a.1.2) h2
        refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_ base
        rintro x x' (⟨hd, rfl, rfl⟩ | ⟨state', sent, h', hle, rfl, rfl⟩)
        · exact Or.inr ⟨a.1.1, a.1.2, a.2.1, h5, Or.inl ⟨hd, by rw [← h3], by rw [← h4, h2]⟩⟩
        · exact Or.inr ⟨a.1.1, a.1.2, a.2.1, h5, Or.inr ⟨state', sent, h', hle,
            by rw [← h3], by rw [← h4]⟩⟩)
    rw [zero_add] at step
    show Transports 0 _
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) (net₀.round state
        (firstMessages D loc out1 stL rsL))) >>= _).run wL)
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) (net₀.round state
        (firstMessages D loc out1 stR rsR))) >>= _).run wR)
    rw [← messages1]
    exact step

section Collector

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The local steps of `and` at one operator. -/
def andLoc (D : Coalition C) (s : ExecState C P) :
    OracleComp (unifSpec + StreamWorld hs C) (PrssOutput C Bit) :=
  rerandDraws (E := E) (hiddenHash real D) s.ctx s.run.label (andCount s)

/-- The last step of `and` in the collector mode at one operator. -/
def andPost (D : Coalition C) (s : ExecState C P) (m : PrssOutput C Bit × Mail C E)
    (inbox2 : Mail C E) : Option (ExecState C P) :=
  some (andState (hiddenHash real D) K .collector s (andZ K s m.1 m.2 inbox2))

/-- The new states after the two rounds of `and` in the collector mode, from the draws `rs`, the
messages `sent1` and `sent2` of the coalition. -/
def andNew (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C Bit)) (sent1 sent2 : C.Party → C.Party → Option (Msg E)) :
    C.Party → Option (ExecState C P) :=
  roundState D (secondLoc (andLoc (E := E) real D)) (andOut2 K) (andPost real K D) st
    (firstMids D (andLoc (E := E) real D) (andOut1 K) st rs sent1) sent2

/-- Below the circuit depth, a coupling of the draws and matching views of both exchanges give
the collector phase contract if the resulting cuts satisfy the relation. -/
theorem and_collector_of_steps (R : Run C P) {pre : Program P}
    (net₀ : NetAdversary hs C E) (fuel : ℕ) (cL cR : Cut C P (World hs C) net₀.State)
    (layL : ∀ i a, cL.1.2 i = some a → a.layer < depth a.circuits)
    (layR : ∀ i a, cR.1.2 i = some a → a.layer < depth a.circuits)
    (Mid : (C.Party → Option (PrssOutput C Bit)) × World hs C →
      (C.Party → Option (PrssOutput C Bit)) × World hs C → Prop)
    (state : cL.1.1 = cR.1.1)
    (draws : Transports 0 Mid ((andLocals (E := E) real K R.D cL.1.2).run cL.2)
      ((andLocals (E := E) real K R.D cR.1.2).run cR.2))
    (live1 : ∀ a b, Mid a b →
      ((∀ i, i ∉ R.D.1 → a.1 i = none) ↔ ∀ i, i ∉ R.D.1 → b.1 i = none))
    (messages1 : ∀ a b, Mid a b →
      firstMessages R.D (andLoc (E := E) real R.D) (andOut1 K) cL.1.2 a.1 =
        firstMessages R.D (andLoc (E := E) real R.D) (andOut1 K) cR.1.2 b.1)
    (hash : ∀ a b, Mid a b → a.2.1 = b.2.1)
    (live2 : ∀ a b, Mid a b → ∀ sent,
      (∀ i, i ∉ R.D.1 → firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cL.1.2 a.1 sent i =
        none) ↔
      ∀ i, i ∉ R.D.1 → firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cR.1.2 b.1 sent i =
        none)
    (messages2 : ∀ a b, Mid a b → ∀ sent,
      roundMessages R.D (secondLoc (andLoc (E := E) real R.D)) (andOut2 K)
          (fun s r inbox => pure (andPost real K R.D s r inbox)) cL.1.2
          (firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cL.1.2 a.1 sent) =
        roundMessages R.D (secondLoc (andLoc (E := E) real R.D)) (andOut2 K)
          (fun s r inbox => pure (andPost real K R.D s r inbox)) cR.1.2
          (firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cR.1.2 b.1 sent))
    (dead1 : ∀ a b, Mid a b → (∀ i, i ∉ R.D.1 → a.1 i = none) →
      R.Rel real net₀.State (pre ++ [.and]) ((cL.1.1, fun _ => none), a.2)
        ((cL.1.1, fun _ => none), b.2))
    (dead2 : ∀ a b, Mid a b → ∀ state1 sent1 h1, a.2.1 ≤ h1 →
      (∀ i, i ∉ R.D.1 →
        firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cL.1.2 a.1 sent1 i = none) →
      R.Rel real net₀.State (pre ++ [.and]) ((state1, fun _ => none), (h1, a.2.2))
        ((state1, fun _ => none), (h1, b.2.2)))
    (after : ∀ a b, Mid a b → ∀ sent1 h1 state2 sent2 h2, a.2.1 ≤ h1 → h1 ≤ h2 →
      R.Rel real net₀.State (pre ++ [.and])
        ((state2, andNew real K R.D cL.1.2 a.1 sent1 sent2), (h2, a.2.2))
        ((state2, andNew real K R.D cR.1.2 b.1 sent1 sent2), (h2, b.2.2))) :
    Transports 0 (R.Rel real net₀.State (pre ++ [.and]))
      (phase worldRoles R.D (liftNet net₀) (fuel + 2)
        (Program.exec (hiddenHash real R.D) K .collector none ([.and] : Program P)) cL)
      (phase worldRoles R.D (liftNet net₀) (fuel + 2)
        (Program.exec (hiddenHash real R.D) K .collector (some ⟨R.D, R.shifts⟩)
          ([.and] : Program P)) cR) := by
  rw [phase_twoRound R.D (liftNet net₀) fuel _ (andLoc real R.D) (andOut1 K) (andOut2 K)
      (fun s m inbox2 => pure (andPost real K R.D s m inbox2)) cL
      (fun i a ha => exec_and_collector _ K none a (layL i a ha)),
    phase_twoRound R.D (liftNet net₀) fuel _ (andLoc real R.D) (andOut1 K) (andOut2 K)
      (fun s m inbox2 => pure (andPost real K R.D s m inbox2)) cR
      (fun i a ha => exec_and_collector _ K _ a (layR i a ha))]
  rw [← state]
  have h := transports_bind_run draws (S := R.Rel real net₀.State (pre ++ [.and]))
    (f := twoRest R.D (liftNet net₀) (andLoc real R.D) (andOut1 K) (andOut2 K)
      (fun s m inbox2 => pure (andPost real K R.D s m inbox2)) cL.1.1 cL.1.2)
    (g := twoRest R.D (liftNet net₀) (andLoc real R.D) (andOut1 K) (andOut2 K)
      (fun s m inbox2 => pure (andPost real K R.D s m inbox2)) cL.1.1 cR.1.2)
    (fun a b hab => by
    have base := twoRest_transports R.D net₀ (andLoc (E := E) real R.D) (andOut1 K) (andOut2 K)
      (andPost real K R.D) cL.1.1 cL.1.2 cR.1.2 a.1 b.1 a.2 b.2 (live1 a b hab)
      (messages1 a b hab) (hash a b hab) (live2 a b hab) (messages2 a b hab)
    refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_ base
    rintro x y (⟨hd, rfl, rfl⟩ | ⟨state1, sent1, h1, hle1,
      (⟨hd, rfl, rfl⟩ | ⟨state2, sent2, h2, hle2, rfl, rfl⟩)⟩)
    · exact dead1 a b hab hd
    · exact dead2 a b hab state1 sent1 h1 hle1 hd
    · exact after a b hab sent1 h1 state2 sent2 h2 hle1 hle2)
  rw [zero_add] at h
  exact h

end Collector

end ThresholdLeanXmss.Mpc

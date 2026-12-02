module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingState
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ExposureMain
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.KeyHop
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MonitorErasure

/-!
# The contracts of the staged hop at `hopInduction C`

`hopInduction C` is the invariant of the pending-query induction, and each contract of the staged
hop holds at this value. `idealLeShadow_of_contracts` proves `IdealLeShadow C` from
`Contracts (hopInduction C)`, with the pending-query induction, the key hop and the erasure of the
monitor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open Tsig (Point)

variable {C : Committee}

/-- The invariant of the staged hop, namely the proved pending-query induction. -/
abbrev hopInduction (C : Committee) : PendingInduction C :=
  ExposureProof.pendingInduction

/-- The contracts at the invariant of the pending-query induction give `IdealLeShadow C`, with the
key hop and the erasure of the monitor. -/
theorem idealLeShadow_of_contracts (h : Contracts (hopInduction C)) : IdealLeShadow C :=
  idealLeShadow_of_hops MonitorErasureProof.monitorErasure (keyHop C) ExposureProof.readFDefined (stagedHop h)

section Targets

variable (d : PendingInduction C)

/-- The step of the facts of the staged side over an exposed read. -/
def ExposedReadStep : Prop :=
  ∀ (answers : Answers) (pk : PublicKeyA) (pending : Pending C) (next : Log C) (w : StagedRun.World C) (x : Point),
    Inner answers pk pending next w → d.Inv pk pending next (ExposureProof.withBit false w) → next.Exposed x →
      ∀ z ∈ support (rightRun answers (readF x) w),
        Inner answers pk pending next z.2 ∧ d.Inv pk pending next (ExposureProof.withBit false z.2)

/-- With no stop, the verification and the full optional honest result of the dealer of `D` are
the verification and the signature of the staged signer. -/
def TerminalValues : Prop :=
  ∀ (answers : Answers) (pk : PublicKeyA) (forgery : Tsig.Forgery) (s : LeftWorld C) (w : StagedRun.World C),
    Rel d answers pk s w → w.r.alternative = none →
      RelTriple
        (Prod.fst <$> leftRun answers (do
          let verified ← liftM (verifyWith (hashD C).lanes pk.publicKey forgery.message forgery.signature)
          let honest ← liftM (Tsig.honestSignature (hashD C) (dealerOf pk) forgery.signature.leafIndex forgery.message)
          pure (verified, honest)) s)
        (rightCheck answers pk forgery w) fun x y => x = y

end Targets

variable {d : PendingInduction C}

/-- The terminal values give the terminal comparison. -/
theorem terminalContract_of_values (h : TerminalValues d) : TerminalContract d := by
  intro answers pk forgery s w hrel hstop
  let fresh : Option Signature → Bool := fun honest =>
    decide ((Tsig.signersAt w.r.operatorLog forgery.signature.leafIndex forgery.message).card < C.t) ||
      decide (honest ≠ some forgery.signature)
  have hmap := relTriple_bind (h answers pk forgery s w hrel hstop) fun a b (hab : a = b) =>
    relTriple_pure_pure (a := a.1 && fresh a.2) (b := b)
      (R := fun x y => (completionOf pk forgery w y).result = x) (by subst hab; rfl)
  rw [bind_pure] at hmap
  refine relTriple_of_evalDistEq_left ?_ hmap
  unfold leftCheck checkD
  rw [hrel.synced.operatorLog]
  by_cases hc : (Tsig.signersAt w.r.operatorLog forgery.signature.leafIndex forgery.message).card < C.t
  · simp only [hc, fresh, ite_true, liftM, monadLift_bind, monadLift_pure, leftRun_bind, leftRun_pure, map_bind,
      map_pure, bind_assoc, pure_bind, decide_true, Bool.true_or]
    exact EvalDistEq.bind_right _ fun z => (EvalDistEq.bind_const _ _).symm
  · simp only [hc, fresh, ite_false, liftM, monadLift_bind, monadLift_pure, leftRun_bind, leftRun_pure, map_bind,
      map_pure, bind_assoc, pure_bind, decide_false, Bool.false_or]
    exact EvalDistEq.refl _

end ThresholdLeanXmss.Reduction.StagedCoupling

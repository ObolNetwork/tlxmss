module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Hops

/-!
# The ideal process for ceremony requests

In the ideal process of Goldwasser and Lindell, honest operators all keep the dealer tree or all
abort. The simulator for a ceremony receives only its output.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- A passed vote has a vote that is not `abort` from each honest operator. An honest operator with
no output votes `abort` (`voteRound`), so after a passed vote each honest operator keeps an output,
and `deliverOutput` gives all honest operators the tree. -/
theorem decision_broadcast_honest {D : Coalition C} {honest : C.Party → Msg E}
    {sent : C.Party → C.Party → Option (Msg E)} (h : decision (broadcast D honest sent) = true)
    {j : C.Party} (hj : j ∉ D.1) : honest j ≠ Msg.abort := by
  unfold decision at h
  obtain ⟨v, hv, hall⟩ := of_decide_eq_true h
  have hj' := hall j
  simp only [broadcast, hj, ite_false, Option.some.injEq] at hj'
  rw [hj']
  exact hv

section Claims

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

/-- The delivery changes the real game only after a ceremony with an honest kept output that is not
the tree of the held seeds. That event sets the flag of `mpcFaultGame`. -/
def MpcDeliveryGap : Prop :=
  ∀ (D : Coalition C) (X : MpcAux HashSpec F) (A : MpcAdversary HashSpec F E X),
    |streamAccepts (baseCache Th)
        (mpcGame F (hiddenHash (romHash C aes) D) K mode D sessions
          A.liftStreams) -
      streamAccepts (baseCache Th)
        (mpcDeliveredGame F (hiddenHash (romHash C aes) D) K mode D sessions
          A.liftStreams)| ≤
      streamAccepts (baseCache Th)
        (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode D sessions
          A.liftStreams)

/-- In the hidden-stream world the delivered real game and the ideal process differ in acceptance
by at most the fixed emulation error. -/
def MpcDeliveredIdeal : Prop :=
  C.n ≤ 32 → ∀ (D : Coalition C) (X : MpcAux HashSpec F) (A : MpcAdversary HashSpec F E X)
        (q : ℕ), MpcHashBounded mode sessions A q →
          |streamAccepts (baseCache Th)
              (mpcDeliveredGame F (hiddenHash (romHash C aes) D) K mode D
                sessions A.liftStreams) -
            streamAccepts (baseCache Th)
              (mpcIdealGame F (hiddenHash (romHash C aes) D) K mode D sessions
                A.liftStreams)| ≤
            mpcEmulationError F E sessions q

omit [DecidableEq E] in
/-- `MpcSecurityHidden` from the gap of the delivery, the emulation of the delivered games and
`MpcCorrectnessHidden`. -/
theorem MpcSecurityHidden.of_parts (gap : MpcDeliveryGap aes Th K F mode sessions)
    (emulation : MpcDeliveredIdeal aes Th K F mode sessions)
    (correct : MpcCorrectnessHidden F aes Th K mode sessions) :
    MpcSecurityHidden F aes Th K mode sessions := by
  intro sep _ operators D X A q budget
  have h₁ := gap D X A
  have h₂ := emulation operators D X A q budget
  have h₃ := correct sep operators D X A q budget
  have h₄ := abs_sub_le
    (streamAccepts (baseCache Th)
      (mpcGame F (hiddenHash (romHash C aes) D) K mode D sessions A.liftStreams))
    (streamAccepts (baseCache Th)
      (mpcDeliveredGame F (hiddenHash (romHash C aes) D) K mode D sessions
        A.liftStreams))
    (streamAccepts (baseCache Th)
      (mpcIdealGame F (hiddenHash (romHash C aes) D) K mode D sessions
        A.liftStreams))
  unfold mpcSecurityError
  linarith

end Claims

end ThresholdLeanXmss.Mpc

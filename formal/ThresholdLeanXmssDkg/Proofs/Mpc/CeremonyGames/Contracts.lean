module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ProgramContracts
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.DeliveryHops
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Correctness
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.DealerLaw

/-!
# Correctness and security of a program family

The program contracts and seed generation bounds control the fault game. For a family that opens
only its output, the delivery comparison gives the security bound against the ideal process.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashInput HashOutput)

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  [SampleableType E]

/-- For a separated family with hidden streams, the correctness error bounds the probability that
the fault game detects inconsistent seeds, a wrong output or disagreement after a vote. -/
theorem mpcCorrectnessHidden (aes : Aes)
    (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (sep : F.Separated)
    (mode : ReshareMode) (sessions : ℕ) :
    MpcCorrectnessHidden F aes Th K mode sessions :=
  fun _ => mpcCorrectnessHidden_tight aes Th K F sep mode sessions (two_lt_card K)

/-- For a separated family that opens only its output, the security error bounds the real-to-ideal
acceptance gap with hidden streams, a static coalition and a hash-bounded adversary under the
committee cap. -/
theorem mpcSecurityHidden (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ) :
    MpcSecurityHidden F aes Th K mode sessions := fun sep opens =>
  MpcSecurityHidden.of_seedPhase aes K F mode sessions sep Th (sep.hiddenPartiesLawEq opens aes K mode)
    (checkContract K (romHash C aes) (two_lt_card K) mode) (seedPhaseResamples aes Th)
    (mpcCorrectnessHidden aes Th K F sep mode sessions) sep opens

end ThresholdLeanXmss.Mpc

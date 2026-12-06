module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.DealerGames
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Contracts

/-!
# Ceremony security with hidden streams

Instantiating the generic MPC security theorem with tree generation bounds the difference
between the real ceremony game and its ideal process.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- In the hidden stream model the difference between the real DKG game and the ideal process is
at most `ceremonyIdealError`. -/
theorem dkgSecurityHidden [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E]
    [SampleableType E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (circuits : TreeGeneration.RowCircuits) (settings : Settings) (ceremonies : ℕ) :
    TreeGeneration.DkgSecurityHidden aes Th K circuits settings ceremonies :=
  dkgSecurityHidden_of_mpcSecurityHidden circuits settings aes Th K ceremonies fun _ =>
    mpcSecurityHidden aes Th K _ settings.mode ceremonies

end ThresholdLeanXmss.Dkg

module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Theorem
public import ThresholdLeanXmssDkg.Proofs.TreeSecurity.Theorem
public import ThresholdLeanXmssDkg.Proofs.Correctness.Theorem
public import ThresholdLeanXmssDkg.Proofs.Completeness.Theorem

/-!
# The four DKG theorems at their claims

Each example applies the theorem to the statement of its claim.
-/

namespace ThresholdLeanXmss.Dkg

open TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashInput HashOutput)

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable [SampleableType E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

example : DkgTreeSecurity aes Th K circuits settings ceremonies :=
  dkgTreeSecurity aes Th K circuits settings ceremonies

example : DkgCorrectness aes Th K circuits settings ceremonies :=
  dkgCorrectness aes Th K circuits settings ceremonies

example : DkgCompleteness aes Th K circuits settings :=
  dkgCompleteness aes Th K circuits settings

example : DkgSecurityPreservation aes Th K circuits settings ceremonies :=
  dkgSecurityPreservation aes Th K circuits settings ceremonies

end ThresholdLeanXmss.Dkg

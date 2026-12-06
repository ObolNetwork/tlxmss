module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.FrontContract
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseEchoBad

/-!
# The claim on the seed generation

The seed generation resamples the hidden seeds (`seedPhaseResamples`), and a field of the constants
has more than two elements.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashInput HashOutput)

variable {C : Committee} {E : Type} [fieldE : Field E] [finiteField : Fintype E] [DecidableEq E] [bitAlgebra : Algebra Bit E]
  [sampleField : SampleableType E]

omit [DecidableEq E] [SampleableType E] in
/-- The bit representation of field elements gives the field cardinality `2 ^ elementBits`,
which exceeds two. -/
theorem two_lt_card (K : Constants C E) : 2 < Fintype.card E := by
  rw [Fintype.card_congr K.encode, Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_fin]
  have h : Nat.card Bit = 2 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [h]
  norm_num [elementBits]

omit [DecidableEq E] in
/-- **The claim on the seed generation.** The seed phase with the hidden held seeds drawn again is
close to the seed phase, for each rest with counted calls at the cells of the seed generation. -/
theorem seedPhaseResamples
    {C : Committee} {E : Type} [Field E] [Fintype E] [Algebra Bit E] [SampleableType E] (aes : Aes) (Th : HashInput → HashOutput) :
    SeedPhaseResamples C E aes Th :=
  seedPhaseResamples_of_counted aes Th (seedPhaseIdealResamplesCounted aes Th)

end ThresholdLeanXmss.Mpc

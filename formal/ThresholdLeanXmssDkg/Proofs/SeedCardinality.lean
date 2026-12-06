module

public import ThresholdLeanXmssDkg.Proofs.Reduction
public import VCVio.ProgramLogic.Relational.Basic

/-!
# Number of possible seeds

The seed type is equivalent to the product of its Keccak lanes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational

attribute [local instance] Classical.propDecidable

/-! ## Counts -/

/-- A seed has four independent lanes of 64 bits, so it has `2^256` possible values. -/
theorem card_seed : Fintype.card Seed = 2 ^ 256 := by
  rw [Fintype.card_congr EthLib.Cryptography.Hash.Keccak.lanes4Equiv, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
  norm_num

end ThresholdLeanXmss.Dkg

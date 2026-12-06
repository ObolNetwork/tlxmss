module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedGlue

/-!
# Security preservation from seed generation failure bounds

The reduction combines the seed query count and failure bounds with top-session emulation and
the reduction's hash bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The setup event bounds imply `DkgSecurityPreservation` given the continuation query bound,
top-session emulation and the hash bound for `dkgReductionTop`. -/
theorem coupleProgrammedDkgSecurityPreservation_of_events [SampleableType E]
    (counted : IdealRestSeedGenCounted aes K circuits settings ceremonies)
    (e1 : TwoOpeningsRareTargets aes Th K circuits settings ceremonies)
    (e2 : LateOpeningRareRaw aes Th K circuits settings ceremonies)
    (e3 : EarlyCellRare aes Th K circuits settings ceremonies)
    (e4 : CellsCollideRare aes Th K circuits settings ceremonies)
    (top : C.n ≤ 32 → topSessionEmulation (C := C) Th)
    (hash : DkgReductionTopHash aes K circuits settings ceremonies) :
    DkgSecurityPreservation aes Th K circuits settings ceremonies :=
  dkgSecurityPreservation_of_seedFree aes Th K circuits settings ceremonies counted
    (coupleProgrammedIdealSeedFreeForgeryIsTop_of_events aes Th K circuits settings ceremonies e1 e2 e3 e4)
    top hash

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

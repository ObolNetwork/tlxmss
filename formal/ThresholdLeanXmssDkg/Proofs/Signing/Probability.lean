module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedTop
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableLogged
public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointLaw
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Theorem

/-!
# Security preservation with top signing sessions

The PRAWNS parts comparison and joint binding law handle top sessions. Seed opening and query
bounds give security preservation as in Gurkan and others, Definition 8.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- Top session emulation with the fixed binding game and error, within the quorum encoding
limit, from the joint identity and the top parts law of PRAWNS Game 2. -/
private theorem topSessionEmulation_of_hops (Th : HashInput → HashOutput) (operators : C.n ≤ 32) :
    topSessionEmulation (C := C) Th :=
  TopMask.emulation Th operators (JointDistribution.topJointIdentity Th)

/-- The security preservation claim of Gurkan and others, Definition 8, for the named reduction,
from the two seed opening bounds, the ideal seed-cell count and the reduction's hash count. -/
theorem securityPreservation_of_seedEvents [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
    [SampleableType E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
    (e1 : TwoOpeningsRareTargets aes Th K circuits settings ceremonies)
    (e2 : LateOpeningRareRaw aes Th K circuits settings ceremonies)
    (counted : IdealRestSeedGenCounted aes K circuits settings ceremonies)
    (hash : DkgReductionTopHash aes K circuits settings ceremonies) :
    DkgSecurityPreservation aes Th K circuits settings ceremonies := by
  intro computes bounded two operators
  have hn : C.n ≤ 256 := operators.trans (by decide : 32 ≤ 256)
  exact coupleProgrammedDkgSecurityPreservation_of_events aes Th K circuits settings ceremonies counted
    e1 e2 (earlyCellRare aes Th K circuits settings ceremonies hn)
    (cellsCollideRare aes Th K circuits settings ceremonies hn)
    (topSessionEmulation_of_hops Th) hash computes bounded two operators

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

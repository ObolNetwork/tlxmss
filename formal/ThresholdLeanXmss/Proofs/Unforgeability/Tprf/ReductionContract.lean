module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Simulation
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Scheme

/-!
# The reduction contract, as statements

`ReductionContract C sim` takes the staged target at 127 bits and the simulation claim for the
simulator `sim`, and it gives the end claim at 127 bits.
The reduction runs the handlers of `sim` as code and answers each read of `f` from the staged signer.
The proof uses `ReductionContract C (simulator C)`, and `SimulationClaim C` gives its premise.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel)
open LeanXmssStaged (TargetJoint)

variable {C : Committee}

/-- Threshold leanXMSS in the random-oracle model on bytes. -/
def schemeRom (C : Committee) : Tsig.Scheme HashSpec C (Tsig.SignerState C) :=
  Tsig.scheme C (hashRom C)

/-- The simulation claim as the reduction contract takes it, for at most 32 operators and for the
simulator `sim`. -/
def SimulationPremise (C : Committee) (sim : Simulator C) : Prop :=
  C.n ≤ 32 → Simulates true sim

/-- `SimulationClaim` gives the premise of the reduction contract for the simulator `simulator
C`. -/
theorem SimulationClaim.forSigning (h : SimulationClaim C) : SimulationPremise C (simulator C) := fun _ => h

/-- The reduction contract in the random-oracle model. The staged target at 127 bits and the
simulation claim for `sim` give the threshold claim at 127 bits in the random-oracle model on bytes.
One unit of slack stays for the transfer. -/
def ReductionContractRom (C : Committee) (sim : Simulator C) : Prop :=
  TargetJoint → SimulationPremise C sim → C.n ≤ 32 → ∀ maxRequests ≤ 2 ^ 64,
    Tsig.StronglyUnforgeable (schemeRom C) (randomOracleModel HashSpec) maxRequests
      (securitySlack C maxRequests - 1) 127

/-- The reduction contract. The staged target at 127 bits and the simulation claim for `sim`
give the end claim at 127 bits in the random-permutation model. -/
def ReductionContract (C : Committee) (sim : Simulator C) : Prop :=
  TargetJoint → SimulationPremise C sim → ThresholdLeanXmssStronglyUnforgeable C 127

end ThresholdLeanXmss.Tprf

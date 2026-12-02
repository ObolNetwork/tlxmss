module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Attach
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Split
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Eager
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Fiber
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyLawComplete
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Bytes
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.ChargeShadow
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.ChargeCollision

/-!
# The simulation claim

`simulationClaim` proves `SimulationClaim C` by `simulationClaim_of_hops` from the two ends, the five hops and the charge of the
stop.
-/

@[expose] public section

set_option autoImplicit false

namespace ThresholdLeanXmss.Tprf

/-- The fixed simulator with one context simulates the real experiment. -/
theorem simulationClaim (C : Committee) : SimulationClaim C :=
  simulationClaim_of_hops (realStopped C) (splitHop C) (eagerHop C) (fiberHop C) (lazyHop C) (bytesHop C) (idealStopped C)
    (Charge.firstHit C) (seedCollision C)

end ThresholdLeanXmss.Tprf

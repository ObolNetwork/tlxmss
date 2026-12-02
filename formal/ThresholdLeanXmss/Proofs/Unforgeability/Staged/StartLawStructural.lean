module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawEncoding
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStructural

/-!
# Proofs: the canonical start is clean

The structural target fixes each input at no address of the model key generation.
So the warm cache adds no fresh collision against the structural target of the view.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Digest Encoding HashInput HashSpec Randomness
    Rom.AdaptiveFreshDigestCollisionWith SecretKey TopIndex
    adaptiveFreshTopCollision_implies_structural keygenStructuralTargetInput)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The structural target -/

/-- The structural target fixes each input at no address of the model. -/
theorem keygenStructuralTargetInput_of_unaddressed (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (u : HashInput)
    (hu : ¬ KeygenAddressedHashInput secretKey.parameter u) :
    keygenStructuralTargetInput secretKey cache u = u :=
  structuralTarget_eq_self secretKey cache hu

/-! ## The clean start -/

/-- The parameter of the view of a replay is the parameter of the ideal key. -/
theorem viewOfRun_parameter (key : IdealKey)
    (r : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec) :
    (viewOfRun key r).secretKey.parameter = idealParameter key := by
  rfl

/-- A cache with the entries of a replay and the extra inputs has no fresh collision against the
structural target of the view. -/
theorem not_collision_viewOfRun (key : IdealKey) (warm : QueryCache HashSpec)
    (r : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec)
    (hentries : ∀ y, warm y ≠ none → r.2 y ≠ none ∨ WarmExtra key warm y) :
    ¬ Rom.AdaptiveFreshDigestCollisionWith (viewOfRun key r).cache warm
      (keygenStructuralTargetInput (viewOfRun key r).secretKey (viewOfRun key r).cache) := by
  rintro ⟨u, o, t, hwarm, hview, htarget, -⟩
  rcases hentries u (by rw [hwarm]; exact Option.some_ne_none o) with h | h
  · exact h hview
  · have hu : ¬ KeygenAddressedHashInput (viewOfRun key r).secretKey.parameter u := by
      rw [viewOfRun_parameter]
      exact not_keygenAddressed_warmExtra key warm h
    -- The output `t` leaves first, since its type names the target input.
    have hsome : (viewOfRun key r).cache
        (keygenStructuralTargetInput (viewOfRun key r).secretKey (viewOfRun key r).cache u) ≠
          none := by
      rw [htarget]
      exact Option.some_ne_none t
    rw [keygenStructuralTargetInput_of_unaddressed (viewOfRun key r).secretKey
      (viewOfRun key r).cache u hu] at hsome
    exact hsome hview

-- The replay stays a variable after `generalize`, so the kernel never runs it.
/-- The warm cache of a start adds no fresh collision against the structural target of its view. -/
theorem not_collision_viewOf (x : Input)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) :
    ¬ Rom.AdaptiveFreshDigestCollisionWith (viewOf x).cache x.2
      (keygenStructuralTargetInput (viewOf x).secretKey (viewOf x).cache) := by
  have hentries := warmCache_entries x hx
  unfold viewOf
  generalize replayRun x.2 (replayKeygen x.1.2.key x.2) = r at hentries ⊢
  exact not_collision_viewOfRun x.1.2.key x.2 r hentries

/-- The canonical start law is clean for the structural target. -/
theorem cleanStructuralWarmStart_startLaw : CleanStructuralWarmStart startLaw := by
  intro z hz
  unfold startLaw at hz
  rw [support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact not_collision_viewOf x hx

end LeanXmssStaged.CappedChain

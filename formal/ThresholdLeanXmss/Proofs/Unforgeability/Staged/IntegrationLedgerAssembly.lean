module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedger
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStart
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Assembly

/-!
# Proofs: the two lane events of the instrumented run

A signature win with no guess of a seed is in the first lane or in the second lane.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (chainLength digestBits numChains winternitzBits)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The two lane events -/

/-- The event of the first lane. A winning signature has a hidden value, or a returned-encoding
collision that no binding of the ledger selected from its cache. -/
def firstLane (x : Instrumented) : Prop := HiddenWin x.1 ∨ uncachedWin (x.1, x.2.1)

/-- The event of the second lane. A winning signature has a cached selection with no guess of
a seed, or a structural collision. -/
def secondLane (x : Instrumented) : Prop :=
  x.1.1.1.2.2 = true ∧ ((CachedSelection x ∧ NoSeedGuess x) ∨ StructuralCollision x)

/-- A signature win with no guess of the instrumented run is in one of the two lanes. -/
theorem lanes_of_win {j : StartLaw} (hj : Starts j) (a : AdvD) (x : Instrumented)
    (hx : x ∈ support (instrumentedRun j a)) (hwin : x.1.1.1.2.2 = true) (s : Xmss.Signature)
    (hsig : x.1.1.1.2.1.1.signature = .signature s) (hguess : NoSeedGuess x) :
    firstLane x ∨ secondLane x := by
  have hz : (x.1, x.2.1) ∈ support
      (ledgerPreparedRun j a.main (SufCma.checkForgery schemeEager)) := by
    rw [← instrumentedRun_ledger, support_map]
    exact ⟨x, hx, rfl⟩
  obtain ⟨-, bot, enc, hbot, -, hlanes⟩ := twoLanes_ledgerPreparedRun hj a _ hz s hwin hsig
  rcases hlanes with ((⟨i, -, hvalue, hhidden⟩ | ⟨i, -, hvalue, hhidden⟩) | ⟨hencoding, hnot⟩) |
    (⟨-, t, ht, hcached⟩ | hstructural)
  · exact Or.inl (Or.inl ⟨hwin, s, bot, _, hsig, hbot, Or.inl ⟨i, rfl, hvalue⟩, hhidden⟩)
  · exact Or.inl (Or.inl ⟨hwin, s, bot, _, hsig, hbot, Or.inr ⟨i, enc i, rfl, hvalue⟩, hhidden⟩)
  · exact Or.inl (Or.inr ⟨hwin, ⟨s, hsig, hencoding⟩, fun h => hnot ⟨hencoding, h⟩⟩)
  · exact Or.inr ⟨hwin, Or.inl ⟨⟨t, ht, hcached⟩, hguess⟩⟩
  · exact Or.inr ⟨hwin, Or.inr hstructural⟩

end LeanXmssStaged.CappedChain

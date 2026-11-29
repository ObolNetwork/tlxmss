import ThresholdLeanXmssSecurity.Proof.SigningCost
import XmssSecurity.Scan.Frame

/-!
# The hit lane of the signing core

The logged state of the hit lane.

* A win with a hit on `exposedRun` is the same event on `loggedRun` (`winHit_logged`).
* `NoProgramQuery` says that `finalRun` asks no programming query. After such a query the run uses
  the potential `0` (`guarded`).
-/

set_option pp.deepTerms false
set_option pp.maxSteps 2000

open OracleComp OracleSpec HashSig LeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

open ThresholdLeanXmss

namespace SigningHitLaneProof

open SigningDescentProof SigningCacheProof SigningCostProof

variable {C : Committee} (prims : Primitives)
attribute [local irreducible] MonadAttach.support

/-- The state of `loggedRun`. -/
abbrev LoggedState (C : Committee) := (HashCache C × ℕ) × QueryLog (WorldSpec C)

/-- The initial state of `loggedRun`. -/
def loggedInit : LoggedState C := (((∅ : HashCache C), 0), [])

/-- A query of the programming oracle. `finalRun` never asks it. -/
def IsProgram : (WorldSpec C).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- A log that holds a query of the programming oracle. -/
def Programmed (log : QueryLog (WorldSpec C)) : Prop := ∃ entry ∈ log, IsProgram entry.1

/-- The second open stage of the hit lane. `finalRun` asks no programming query, because the forger
and the honest operators use only the local oracles. -/
def NoProgramQuery (prims : Primitives) (C : Committee) : Prop :=
  ∀ (A : TsigAdversary C) (x : SigningSecurityProof.Keys3 C), ∀ z ∈ support (loggedRun prims A x), ¬Programmed z.2.2

/-- A win with a hit on `exposedRun` is the same event on `loggedRun`. -/
theorem winHit_logged (A : TsigAdversary C) (x : SigningSecurityProof.Keys3 C) :
    Pr{let z ← exposedRun prims A x}[WinHit prims x z] = Pr{let z ← loggedRun prims A x}[WinHit prims x (z.1, z.2.1)] := by
  rw [← loggedRun_forget, prEvent_map]

/-- A call of `loggedImpl` appends itself to the log. -/
theorem loggedImpl_log (t : (WorldSpec C).Domain) (s : LoggedState C)
    (r : (WorldSpec C).Range t × LoggedState C) (hr : r ∈ support ((loggedImpl prims t).run s)) :
    r.2.2 = s.2.logQuery t r.1 := by
  simp only [loggedImpl, countImpl, SeedHitProof.withCount, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨z, ⟨w, -, rfl⟩, rfl⟩ := hr
  rfl

theorem programmed_logQuery (log : QueryLog (WorldSpec C)) (t : (WorldSpec C).Domain) (u : (WorldSpec C).Range t) :
    Programmed (log.logQuery t u) ↔ Programmed log ∨ IsProgram t := by
  simp [Programmed, QueryLog.logQuery, QueryLog.singleton, or_and_right, exists_or]

/-- The potential that is `0` after a programming query. -/
def guarded (f : LoggedState C → ℝ≥0∞) (s : LoggedState C) : ℝ≥0∞ :=
  open Classical in if Programmed s.2 then 0 else f s

end SigningHitLaneProof

end ThresholdLeanXmssSecurity

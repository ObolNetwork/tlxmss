module

public import ThresholdLeanXmssDkg.Proofs.Dealer.Compose

/-!
# The tables of the forger against the stream world

A computation of the stream world in the world of the forger on bytes, with its own table, under the
lazy byte oracle, has the law of the same computation in the stream world.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee}

/-- **Combined oracle world**. Setup inputs use the forger's table. Other inputs use the outer
byte cache. The forger supplies the streams. -/
def tableWorld (cache : HashSpec.QueryCache) (s : TableState C) : World HashSpec C :=
  (QueryCache.ofFn fun x => if ∃ q : SetupQuery C, setupBytes q = x then s.table x else cache x,
    s.streams)

/-- At a setup input, the combined world reads the forger's setup table. -/
theorem tableWorld_setup {cache : HashSpec.QueryCache} {s : TableState C} {x : HashInput}
    (hx : ∃ q : SetupQuery C, setupBytes q = x) : (tableWorld cache s).1 x = s.table x := by
  simp [tableWorld, hx]

/-- At every other byte input, the combined world reads the outer oracle cache. -/
theorem tableWorld_other {cache : HashSpec.QueryCache} {s : TableState C} {x : HashInput}
    (hx : ¬ ∃ q : SetupQuery C, setupBytes q = x) : (tableWorld cache s).1 x = cache x := by
  simp [tableWorld, hx]

/-- The empty table on the cache of `Th` is the world of `streamAccepts`. -/
theorem tableWorld_baseCache (Th : HashInput → HashOutput) :
    tableWorld (baseCache Th) (⟨∅, ∅, ∅, [], []⟩ : TableState C) = (baseCache Th, ∅) := by
  refine Prod.ext (QueryCache.ext fun x => ?_) rfl
  by_cases hx : ∃ q : SetupQuery C, setupBytes q = x
  · obtain ⟨q, rfl⟩ := hx
    rw [tableWorld_setup ⟨q, rfl⟩, baseCache_setupBytes]
    rfl
  · rw [tableWorld_other hx]

/-- The combined world uses the streams from the forger's table state. -/
@[simp]
theorem tableWorld_snd (cache : HashSpec.QueryCache) (s : TableState C) :
    (tableWorld cache s).2 = s.streams := rfl

private theorem tableWorld_streams (cache : HashSpec.QueryCache) (s : TableState C)
    (streams : (StreamInput C →ₒ Bit).QueryCache) :
    tableWorld cache { s with streams := streams } = ((tableWorld cache s).1, streams) := rfl

/-- Updating a setup input in the table updates the same cell in the combined world. -/
theorem tableWorld_cacheTable {cache : HashSpec.QueryCache} {s : TableState C} {x : HashInput}
    (hx : ∃ q : SetupQuery C, setupBytes q = x) (u : HashOutput) :
    tableWorld cache { s with table := s.table.cacheQuery x u } =
      ((tableWorld cache s).1.cacheQuery x u, s.streams) := by
  refine Prod.ext (QueryCache.ext fun y => ?_) rfl
  by_cases hy : y = x
  · subst hy
    simp [tableWorld, hx]
  · by_cases hy' : ∃ q : SetupQuery C, setupBytes q = y
    · simp [tableWorld, hy, hy']
    · simp [tableWorld, hy, hy']

/-- Updating a non-setup input in the outer cache updates the same cell in the combined world. -/
theorem tableWorld_cacheOther {cache : HashSpec.QueryCache} {s : TableState C} {x : HashInput}
    (hx : ¬ ∃ q : SetupQuery C, setupBytes q = x) (u : HashOutput) :
    tableWorld (cache.cacheQuery x u) s = ((tableWorld cache s).1.cacheQuery x u, s.streams) := by
  refine Prod.ext (QueryCache.ext fun y => ?_) rfl
  by_cases hy : y = x
  · subst hy
    simp [tableWorld, hx]
  · by_cases hy' : ∃ q : SetupQuery C, setupBytes q = y
    · simp [tableWorld, hy, hy']
    · simp [tableWorld, hy, hy']

/-- One call of the world of the forger, under the lazy byte oracle, is one call of
the stream world on the world of the forger tables. -/
theorem run_tableWorld_query (aes : Aes) (logged : Bool)
    (t : (unifSpec + StreamWorld HashSpec C).Domain) (s : TableState C)
    (cache : HashSpec.QueryCache) :
    (fun z => (z.1.1, tableWorld z.2 z.1.2)) <$>
        (simulateQ HashSpec.romImpl (((byteWorld (C := C) aes).streamCall logged t).run s)).run
          cache =
      (worldImpl t).run (tableWorld cache s) := by
  rcases t with n | x | x
  · have e := unifFwdImpl.simulateQ_run (hashSpec := HashSpec)
      (unifSpec.query n : ProbComp (Fin (n + 1))) cache
    simp only [ForgerWorld.streamCall, byteWorld, byteCall, forwardCall, worldImpl,
      StateT.run_lift]
    simp at e
    simp [e]
  · by_cases hx : ∃ q : SetupQuery C, setupBytes q = x
    · simp only [ForgerWorld.streamCall, byteWorld, byteCall, hx, ite_true, tableCall, worldImpl,
        StateT.run_mk]
      simp only [StateT.run_bind, StateT.run_mk, simulateQ_bind, StateT.run_bind,
        simulateQ_romImpl_liftM_run]
      rw [randomOracle.run_eq, randomOracle.run_eq, tableWorld_setup hx]
      cases hs : s.table x with
      | some u => cases logged <;> simp <;> rfl
      | none =>
        cases logged <;> simp <;>
          exact congrArg (fun f => f <$> ($ᵗ HashSpec.Range x))
            (funext fun a => Prod.ext rfl (tableWorld_cacheTable hx a))
    · simp only [ForgerWorld.streamCall, byteWorld, byteCall, hx, ite_false, forwardCall,
        worldImpl, StateT.run_mk, StateT.run_lift]
      simp only [simulateQ_bind, StateT.run_bind]
      simp only [simulateQ_spec_query, romImpl_apply_inr]
      rw [randomOracle.run_eq, randomOracle.run_eq, tableWorld_other hx]
      cases hc : cache x with
      | some u => simp; rfl
      | none => simp [tableWorld_cacheOther hx]
  · simp only [ForgerWorld.streamCall, worldImpl, StateT.run_mk, simulateQ_bind, StateT.run_bind,
      simulateQ_romImpl_liftM_run]
    simp [tableWorld_streams]

/-- A computation of the stream world in the world of the forger, under the lazy byte oracle,
has the law of the same computation in the stream world on the world of the forger tables,
with the state map `tableWorld`. -/
theorem run_tableWorld (aes : Aes) (logged : Bool) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (s : TableState C)
    (cache : HashSpec.QueryCache) :
    (fun z => (z.1.1, tableWorld z.2 z.1.2)) <$>
        (simulateQ HashSpec.romImpl
          ((simulateQ ((byteWorld (C := C) aes).streamCall logged) oa).run s)).run cache =
      (simulateQ worldImpl oa).run (tableWorld cache s) := by
  induction oa using OracleComp.inductionOn generalizing s cache with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← run_tableWorld_query aes logged t s cache, bind_map_left]
    exact bind_congr fun z => ih z.1.1 z.1.2 z.2

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

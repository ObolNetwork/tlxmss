module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneBound
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.FirstLaneEagerBound
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneFull

/-!
# Proofs: the simulator of the hidden seeds

The simulator runs the eager signer with a key of zero seeds and a private table of the bases.
An own hash call that names a seed of an index with no reveal is a guess.
The simulator reveals a seed only at a successful `opening` or a successful `tree`.
-/
@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib.Cryptography.Xmss hiding hash
open EthLib EthLib.Cryptography

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation

/-- The index of a seed. The first index is true for the top layer. -/
abbrev SI := Bool × Fin UInt32.size

/-- A base input with no seed: `P`, the layer, the key and the signed lanes. -/
abbrev BaseKey := PublicParam × Layer × UInt32 × Array UInt64

/-- The base input of a key with a seed. -/
def BaseKey.input (k : BaseKey) (seed : Digest) : HashInput :=
  baseInput k.1 k.2.1 k.2.2.1 seed k.2.2.2

/-- The index of the seed of key `e` of a layer. -/
def seedIndex (layer : Layer) (e : UInt32) : SI := (Layer.isTop layer, e.toFin)

/-- The bits of a seed, for a guess. -/
def seedBits (seed : Digest) : BitVec 128 :=
  if h : ∃ t : BitVec 128, ofDigestLanes t = seed then Classical.choose h else 0

/-- The monad of the simulator, over the oracles of the experiment. -/
abbrev SimM (σ : Type) := StateT σ (OracleComp (World SI))

/-- The two caches of the hash of the simulator. -/
structure SimHash where
  cache : XmssSecurity.HashSpec.QueryCache
  derived : BaseKey → Option HashOutput

/-- A uniform full answer. -/
def freshOutput {σ : Type} : SimM σ HashOutput :=
  StateT.lift (liftProbComp ($ᵗ HashOutput))

/-- A call of the public cache. -/
def publicHash (x : HashInput) : SimM SimHash HashOutput := do
  match (← get).cache x with
  | some y => pure y
  | none => do
      let y ← freshOutput
      modify fun h => { h with cache := h.cache.cacheQuery x y }
      pure y

/-- A call of the private table at a base input with no seed. -/
def derivedHash (k : BaseKey) : SimM SimHash HashOutput := do
  match (← get).derived k with
  | some y => pure y
  | none => do
      let y ← freshOutput
      modify fun h => { h with derived := Function.update h.derived k (some y) }
      pure y

open Classical in
/-- The parts of a commitment input. -/
@[irreducible] def commitmentParts (x : HashInput) : Option (PublicParam × UInt32 × Digest) :=
  if h : ∃ r : PublicParam × UInt32 × Digest, x = commitmentInput r.1 r.2.1 r.2.2 then
    some (Classical.choose h)
  else none

open Classical in
/-- The parts of a base input. -/
@[irreducible] def baseParts (x : HashInput) : Option (BaseKey × Digest) :=
  if h : ∃ r : BaseKey × Digest, x = r.1.input r.2 then some (Classical.choose h) else none

/-! ## The guesses of the simulator -/

section Guesses

-- Unfolding the tree height would build the whole tree when a bound is checked.
attribute [local irreducible] LAYER_HEIGHT

/-- A computation of the experiment with no guess. -/
abbrev NoGuess {β : Type} (oa : OracleComp (World SI) β) : Prop := IsQueryBoundP oa IsHazardQuery 0

theorem noGuess_liftProbComp {β : Type} (oa : ProbComp β) :
    NoGuess (liftProbComp (Index := SI) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact isQueryBoundP_pure _ _ _
  | query_bind n k ih =>
      rw [liftProbComp, simulateQ_query_bind]
      change IsQueryBoundP (uniformQuery n >>= fun u => liftProbComp (k u)) IsHazardQuery 0
      rw [uniformQuery, isQueryBoundP_query_bind_iff]
      exact ⟨by simp [IsHazardQuery], fun u => by simpa [IsHazardQuery] using ih u⟩

theorem noGuess_publicHash (x : HashInput) (h : SimHash) : NoGuess ((publicHash x).run h) := by
  simp only [publicHash, freshOutput, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact isQueryBoundP_pure _ _ _
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, bind_assoc, pure_bind,
      StateT.run_pure]
    exact isQueryBoundP_bind_zero _ _ (noGuess_liftProbComp _) fun _ => isQueryBoundP_pure _ _ _

theorem noGuess_derivedHash (k : BaseKey) (h : SimHash) : NoGuess ((derivedHash k).run h) := by
  simp only [derivedHash, freshOutput, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact isQueryBoundP_pure _ _ _
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, bind_assoc, pure_bind,
      StateT.run_pure]
    exact isQueryBoundP_bind_zero _ _ (noGuess_liftProbComp _) fun _ => isQueryBoundP_pure _ _ _

end Guesses

end LeanXmssStaged

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatchRun
public import EthLib.Cryptography.Proofs.HashSig.ProgrammedTable

/-!
# Proofs: the commitment inputs of the bottom keys

Distinct bottom keys have distinct commitment inputs.
A run of the random oracle with no call at a set of points caches no point of the set.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (Lanes4 lanesBytes)

/-! ## Planted commitments -/

/-- The commitment input of each bottom key. -/
def commitmentInputs (publicParam : PublicParam) (key : IdealKey) : Fin UInt32.size → HashInput :=
  fun e => commitmentInput publicParam (UInt32.ofNat e.val) (key.seed .bottom (UInt32.ofNat e.val))

/-! ## Planted commitments at fresh inputs -/

section Planted

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-- Distinct bottom keys have distinct commitment inputs. -/
theorem commitmentInputs_injective (publicParam : PublicParam) (key : IdealKey) :
    Function.Injective (commitmentInputs publicParam key) := by
  intro i j h
  obtain ⟨he, -⟩ := commitmentInput_inj h
  have := congrArg UInt32.toNat he
  rw [UInt32.toNat_ofNat_of_lt' i.isLt, UInt32.toNat_ofNat_of_lt' j.isLt] at this
  exact Fin.ext this

/-- A run of the random oracle with no call at a point of `p` caches no point of `p`. -/
theorem cache_eq_none_of_mem_support_randomOracle {β : Type} (p : HashInput → Prop)
    [DecidablePred p] (oa : OracleComp XmssSecurity.HashSpec β) (h : IsQueryBoundP oa p 0)
    (cache : XmssSecurity.HashSpec.QueryCache) (hcache : ∀ x, p x → cache x = none)
    (z : β × XmssSecurity.HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle oa).run cache)) :
    ∀ x, p x → z.2 x = none := by
  induction oa using OracleComp.inductionOn generalizing cache z with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hcache
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      obtain ⟨ht, hk⟩ := h
      have ht : ¬ p t := by simpa using ht
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨u, c'⟩, hu, hz⟩ := hz
      have hc' : c' = cache.cacheQuery t u :=
        QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl (t := t) (z := (u, c')) hu
      refine ih u (by simpa [ht] using hk u) c' (fun x hx => ?_) z hz
      have hne : x ≠ t := fun hxt => ht (hxt ▸ hx)
      rw [hc', QueryCache.cacheQuery_of_ne _ _ hne]
      exact hcache x hx

end Planted

end LeanXmssStaged

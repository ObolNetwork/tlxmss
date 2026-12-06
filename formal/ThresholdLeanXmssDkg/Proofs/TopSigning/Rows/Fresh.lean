module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Terms

/-!
# Fresh top mask cells after building the signing tree

The signing top tree reads randomizer and chain start values. It leaves the interior chain masks
unread.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section Table

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- A run that never calls the cell `y` keeps the table at `y`. -/
theorem deriveIdeal_run_table_noCall (y : X) {α : Type} (oa : OracleComp (DeriveSpec X) α)
    (h : IsQueryBoundP oa (fun t => t = .inr y) 0) (s : DeriveState X) :
    ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s), z.2.table y = s.table y := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : t ≠ .inr y := h.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) (fun t => t = .inr y) 0 := fun u => by
      simpa [ht] using h.2 u
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [ih w.1 (hk w.1) w.2 z hz]
    rcases t with (n | b) | x
    · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hw
      obtain ⟨_, -, rfl⟩ := hw
      rfl
    · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hw
      obtain ⟨_, -, rfl⟩ := hw
      rfl
    · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      exact randomOracle_run_other x s.table hr y fun e => ht (e ▸ rfl)

end Table

variable {C : Committee} {m : Type → Type} [Monad m] {hash hash' : Tsig.Hash C m}

private theorem topTree_congr_offTopMask (h : AgreeOffTopMask hash hash') (publicParam : PublicParam)
    (seeds : C.Term → Seed) :
    Tsig.topTree hash publicParam seeds = Tsig.topTree hash' publicParam seeds := by
  simp only [Tsig.topTree, Tsig.chainEnds, Tsig.treeRoot, thresholdPrf_congr_offTopMask h seeds, h.1]

variable (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)

private theorem namedOver_topTree_noTopMask (publicParam : PublicParam) (seeds : C.Term → Seed) :
    NoTopMaskRead D (Tsig.topTree (namedOver D u) publicParam seeds) :=
  noTopMaskRead_of_killed u (fun hash => Tsig.topTree hash publicParam seeds)
    (topTree_congr_offTopMask (agreeOffTopMask_topMaskKilled u) publicParam seeds)
    (Reduction.MapMonad.topTree_map_monad (simulateQ (topMaskKillImpl D)) (simulateQ_pure _)
      (simulateQ_bind _) _ publicParam seeds)

/-- **The top mask cells are fresh after the signing top tree.** In the ideal world on the matched
cells, from a state with an empty table, each matched top mask cell has no value after the
signing top tree. -/
theorem topTree_topMask_fresh (enc : TopX C D → HashInput) (Dset : Set HashInput)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (cache : HashSpec.QueryCache) (log : List HashInput)
    (y : {x : TopX C D // TopMatched D x}) (hy : IsMatchedTopMask D y) :
    ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc (TopMatched D))
        (simulateQ deriveOverImpl (Tsig.topTree (namedOver D u) publicParam seeds)))).run ⟨cache, ∅, log⟩),
      z.2.table y = none := by
  intro z hz
  have hcall := OracleComp.IsQueryBoundP.of_imp (fun t (ht : t = .inr y) => by subst ht; exact hy)
    (noTopMaskRead_restrict enc _ (namedOver_topTree_noTopMask D u publicParam seeds))
  rw [deriveIdeal_run_table_noCall y _ (by convert hcall) _ z hz]
  rfl

end ThresholdLeanXmss.Dkg.TreeGeneration

module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Commit
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Draws

/-!
# The chain steps of a row make no logged call

On the merged keys, the chain start and steps avoid charged byte inputs in the world on matched
cells.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed) (w : SeedPriv C)
  (enc : TopX C D → HashInput)

private theorem rowSteps_freeByte (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) (f₀ : Digest) :
    IsQueryBoundP (rowSteps D u publicParam layer e i f₀) (fun t => ¬ IsFreeByte D w t) 0 := by
  have hstep : ∀ mu v, IsQueryBoundP (chainStep (namedOver D u).lanes publicParam layer e i mu v)
      (fun t => ¬ IsFreeByte D w t) 0 := fun mu v => by
    unfold chainStep th
    exact isQueryBoundP_bind_zero _ _ (namedOver_lanes_freeByte D u w _ (lanesBytes_thInput_byte _ _ _))
      fun _ => isQueryBoundP_pure _ _ _
  unfold rowSteps
  exact isQueryBoundP_bind_zero _ _ (hstep _ _) fun _ => isQueryBoundP_bind_zero _ _ (hstep _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (hstep _ _) fun _ => isQueryBoundP_pure _ _ _

variable {D u w}

/-- **The chain of a row makes no logged call** on the matched cells. -/
theorem rowRead_noLogged (hn : C.n ≤ 32) (hu : TopPlaceholders D w u) (publicParam : PublicParam)
    (layer : Layer) (e : UInt32) (i : Fin V) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (Tsig.F (namedOver D u) (mergePriv D w (placePriv D u)).term (.chain layer e i ⟨0, by decide⟩) >>=
        rowSteps D u publicParam layer e i))) (IsLoggedCall (topDset D w)) 0 := by
  simp only [simulateQ_bind]
  rw [namedOver_F_restrict D u enc]
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
    (isQueryBoundP_mapM_zero_of_mem _ _ fun q hq => ?_) fun _ => isQueryBoundP_pure _ _ _) fun f₀ => ?_
  · obtain ⟨T, -, rfl⟩ := List.mem_map.1 hq
    by_cases hT : Hidden D (.term T)
    · rw [prfCell_hidden hu T hT]
      exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim)
    · rw [(prfCell_open hu T hT _).1]
      exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun hb =>
        (keyCell_not_mem_topDset D w hn (prfCell_open (enc := enc) hu T hT (.chain layer e i ⟨0, by decide⟩)).2 _ hb).elim)
  · have h := freeCalls_restrict D w enc _ (rowSteps_freeByte D u w publicParam layer e i f₀)
    refine OracleComp.IsQueryBoundP.of_imp (p' := fun t => ¬ IsFreeCall (topDset D w) t) (fun t ht => ?_) (by convert h)
    rcases t with (n | b) | x
    · exact (ht : False).elim
    · exact fun hfree => hfree ht
    · exact (ht : False).elim

end ThresholdLeanXmss.Dkg.TreeGeneration

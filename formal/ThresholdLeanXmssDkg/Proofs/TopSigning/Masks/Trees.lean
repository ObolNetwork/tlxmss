module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Table

/-! # The bottom root is fixed before the mask columns are sampled -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Tprf (lowHalf)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {D : Coalition C} (E : Tables D) (f : Cell D → HashOutput)

private def plain : QueryImpl (DeriveOverSpec (TopX C D)) Id :=
  deriveReadImpl E.bytes f ∘ₛ deriveRestrictImpl E.enc (TopMatched D) ∘ₛ deriveOverImpl

private theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl

private theorem answers_step (t : (DeriveOverSpec (TopX C D)).Domain) (ht : ¬ IsOverCoin t) :
    Answers (lower E f t) (plain E f t) := by
  rcases t with n | b | x
  · exact (ht trivial).elim
  · simpa [lower,plain,QueryImpl.compose,deriveOverImpl,deriveRestrictImpl,record,deriveReadImpl,id_pure]
      using answers_byte E b
  · by_cases m : TopMatched D x
    · simp [lower,plain,QueryImpl.compose,deriveOverImpl,deriveRestrictImpl,record,deriveReadImpl,m,Answers,id_pure]
    · simpa [lower,plain,QueryImpl.compose,deriveOverImpl,deriveRestrictImpl,record,deriveReadImpl,m,id_pure]
        using answers_byte E (E.enc x)

private theorem answers_noCoin {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α)
    (hq : IsQueryBoundP oa IsOverCoin 0) : Answers (simulateQ (lower E f) oa) (simulateQ (plain E f) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [Answers,id_pure]
  | query_bind t k ih =>
    obtain ⟨ht,hk⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hq
    have h := ht.resolve_right (lt_irrefl 0)
    intro r hr
    rw [simulateQ_query_bind,mem_support_bind_iff] at hr
    obtain ⟨v,hv,hr⟩ := hr
    rw [simulateQ_query_bind]
    exact (answers_step E f t h v hv) ▸ ih v (by simpa [h] using hk v) r hr

private theorem plain_hash :
    Reduction.MapMonad.mapHash (simulateQ (plain E f)) (namedOver D E.u) = valueHash E f := by
  refine Tsig.Hash.mk.injEq .. |>.mpr ?_
  refine ⟨funext fun a => ?_, funext fun seed => funext fun x => ?_,
    funext fun key => funext fun x => funext fun m => funext fun J => ?_⟩
  · simp only [namedOver, namedTsig, Mpc.mapHash, Reduction.MapMonad.mapHash, Tsig.romHash,
      Tsig.Hash.ofBytes, HashSig.queryLanes, HashSig.oracleHash, simulateQ_map]
    rfl
  · change simulateQ (plain E f) ((namedOver D E.u).prf seed x) = _
    simp only [plain,QueryImpl.simulateQ_compose,namedOver_prf_restrict]
    rcases h : prfCell D E.u E.enc seed x with b | y <;> simp [cellCall,deriveReadImpl] <;> rfl
  · change simulateQ (plain E f) ((namedOver D E.u).mask key x m J) = _
    simp only [plain,QueryImpl.simulateQ_compose,namedOver_mask_restrict]
    rcases h : maskCell D E.u E.enc key x m J with b | y <;> simp [cellCall,deriveReadImpl] <;> rfl

/-- The recorded hash gives the same top tree as the fixed hash. -/
theorem top_answers (publicParam : PublicParam) (seeds : C.Term → Seed) :
    Answers (Tsig.topTree (markedHash E f) publicParam seeds) (Tsig.topTree (valueHash E f) publicParam seeds) := by
  have h := answers_noCoin E f _ (namedOver_topTree_noCoin D E.u publicParam seeds)
  simp only [Reduction.MapMonad.topTree_map_monad (simulateQ _) (simulateQ_pure _) (simulateQ_bind _),
    plain_hash] at h
  exact h

/-- The recorded hash gives the same bottom tree result as the fixed hash, including failure. -/
theorem bottom_answers (d : Tsig.Dealer C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Answers (Tsig.bottomTree (markedHash E f) d.publicParam d.seeds d.top b)
      (Tsig.bottomTree (valueHash E f) d.publicParam d.seeds d.top b) := by
  have h := answers_noCoin E f _ (namedOver_bottomTree_noCoin D E.u d.publicParam d.seeds d.top b)
  simp only [Reduction.MapMonad.bottomTree_map_monad (simulateQ _) (simulateQ_pure _) (simulateQ_bind _),
    plain_hash] at h
  exact h

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

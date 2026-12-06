module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Reduction

/-!
# The hash counts of the reduction at one operator

A hash count with an extra term for one operator bounds `dkgReductionTop` for each committee.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local irreducible] Xmss.Constants.LAYER_HEIGHT Xmss.Constants.MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E]
variable (aes : Aes) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- A hash count that adds `2^16 - 2` calls for each ceremony at one operator only.
The extra calls are the two roots and the top vote. -/
def DkgReductionTopHashSingletonCorrection : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      ∀ pub, IsQueryBoundP ((dkgReductionTop D K circuits settings ceremonies aes A).main pub)
        (IsTopForgerHash HashSpec C)
        (q + ceremonies * (genReductionCalls C + if C.n = 1 then 2 ^ Xmss.Constants.LAYER_HEIGHT - 2 else 0))

/-- The hash count with the extra term for one operator bounds `dkgReductionTop` for each
committee. -/
theorem singletonCorrection : DkgReductionTopHashSingletonCorrection aes K circuits settings ceremonies := by
  intro D A q hq pub
  refine (reduction_count aes D K circuits settings ceremonies A q hq pub).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  by_cases h : C.n = 1
  · obtain ⟨_, hg, hc, _⟩ := singleton_count C h
    rw [ite_eq_left h, hg, hc]
    unfold Xmss.Constants.LAYER_HEIGHT
    decide
  · have hn : 1 ≤ C.n := by have := C.one_le_t; unfold Committee.n; omega
    rw [ite_eq_right h, Nat.add_zero]
    exact ceremonyCalls_le (by omega)

/-- A single counted query in the body of an admitted ceremony violates its zero-call budget. -/
theorem extra_call_not_zero {ι : Type} {hs : OracleSpec ι} (p : ι → Prop) [DecidablePred p]
    (t : ι) (ht : p t) : ¬ IsQueryBoundP (liftM (hs.query t) : OracleComp hs _) p 0 := by
  intro h
  exact Nat.not_lt_zero _ ((isQueryBoundP_query_iff _ _ _).1 h ht)

/-- Making only setup calls spends zero forwarded hashes, also when the forger logs each call. -/
theorem setupOnly (logged : Bool) (qs : List (SetupQuery C)) (u : TableState C) :
    IsQueryBoundP ((qs.mapM fun q => byteCall logged (.inr (setupBytes q))).run u) (IsNetHash HashSpec) 0 := by
  induction qs generalizing u with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons q qs ih =>
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure]
    refine isQueryBoundP_bind_zero _ _ (byteCall_setup logged q u) fun r => ?_
    exact isQueryBoundP_bind_zero _ _ (ih r.2) fun _ => isQueryBoundP_pure _ _ _

/-- `dkgReduction` adds the commitments of its start and `topRequestCalls` for each top request to
the hash calls of `dkgReductionTop`. -/
theorem wrapped_count (D : Coalition C) (A : DkgForger HashSpec C E) (q r s : ℕ)
    (hq : DkgForgerHashBounded circuits settings ceremonies A q)
    (hr : DkgForgerRequestBounded A r) (hs : DkgForgerTopBounded A s) (out : Tsig.PublicOutput) :
    IsQueryBoundP ((dkgReduction D K circuits settings ceremonies aes A).main out)
      (Tsig.IsAdversaryHash HashSpec C)
      (q + ceremonies * ceremonyCalls C + 2 ^ Xmss.Constants.LAYER_HEIGHT + s * topRequestCalls C) := by
  apply topReduction_hash D _ (q + ceremonies * ceremonyCalls C) s _ _ out
  · exact reduction_count aes D K circuits settings ceremonies A q hq
  · exact dkgReductionTopIn_top (byteWorld aes) D K circuits settings ceremonies A r s hr hs

/-- For at least two operators, `dkgReduction` meets the hash clause of `DkgSecurityPreservation`. -/
theorem wrapped_of_two_le (hn : 2 ≤ C.n) (D : Coalition C) (A : DkgForger HashSpec C E) (q r s : ℕ)
    (hq : DkgForgerHashBounded circuits settings ceremonies A q)
    (hr : DkgForgerRequestBounded A r) (hs : DkgForgerTopBounded A s) (out : Tsig.PublicOutput) :
    IsQueryBoundP ((dkgReduction D K circuits settings ceremonies aes A).main out)
      (Tsig.IsAdversaryHash HashSpec C) (q + dkgOverhead C ceremonies + s * topRequestCalls C) :=
  dkgReduction_hash_of_top D K circuits settings ceremonies aes A q r s hr hs
    (dkgReductionTopHash_of_two_le aes K circuits settings ceremonies hn D A q hq) out

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

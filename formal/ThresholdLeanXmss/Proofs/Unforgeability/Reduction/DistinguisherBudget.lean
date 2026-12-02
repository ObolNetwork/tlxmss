module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.DistinguisherBudgetWalk
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Statements
public import ThresholdLeanXmss.Proofs.Bytes.Bytes
public import EthLib.Cryptography.Proofs.ChargeBound

/-!
# The budget of `D A` (`DistinguisherBudget`)

The tagged hash calls of `D A` are the tagged hash calls of `A`. The code of the scheme in `D`
makes no tagged call (`DistinguisherBudgetWalk.lean`). Each own query of `A` is one query of `D`,
and only a hash call of `A` can be tagged.

The models are `tagged_ne_of_lane3` of `Proofs/Bytes/Bytes.lean` and EthLib `QueryAvoidance.lean`
and `isChargeBound_run_simulateQ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open ThresholdLeanXmss.Tprf
open Tsig (Point Hash Keys Dealer SignerState OperatorSpec)

variable {C : Committee}

namespace DistinguisherBudget

/-- No lane hash with lane 3 zero is tagged. Its byte 24 is zero, and no tag block of the
threshold-PRF experiment has a zero byte. -/
theorem untagged_lanes (input : Array UInt64) (h : input[3]? = some 0) : ¬Tagged (lanesBytes input) := by
  have hsplit : ∀ name, (lanesBytes input).take 32 = Tsig.tag name →
      Tsig.tag name ++ (lanesBytes input).drop 32 = lanesBytes input := fun name htag => by
    rw [← htag, List.take_append_drop]
  rintro (htag | htag)
  · exact Tsig.tagged_ne_of_lane3 _ (by decide +kernel) (by decide +kernel) _ input h (hsplit _ htag)
  · exact Tsig.tagged_ne_of_lane3 _ (by decide +kernel) (by decide +kernel) _ input h (hsplit _ htag)

theorem lanes_zero (input : Array UInt64) (h : input[3]? = some 0) :
    IsQueryBoundP ((hashD C).lanes input) (IsDistinguisherHash C) 0 := by
  simp only [hashD, lanesRom, HashSig.queryLanes, HashSig.oracleHash, _root_.liftM_map, isQueryBoundP_map_iff]
  change IsQueryBoundP (liftM (OracleSpec.query (spec := DistinguisherSpec C) (.inl (.inr (lanesBytes input)))) :
    OracleComp (DistinguisherSpec C) _) _ 0
  rw [isQueryBoundP_query_iff]
  exact fun htag => absurd htag (untagged_lanes input h)

/-- A query to the threshold-PRF experiment is no hash call. -/
theorem askB_zero (request : Tprf.Request C) : IsQueryBoundP (askB request) (IsDistinguisherHash C) 0 :=
  (isQueryBoundP_query_iff (spec := DistinguisherSpec C) _ (.inr request) 0).2 False.elim

theorem prf_zero (seed : Seed) (x : Point) : IsQueryBoundP ((hashD C).prf seed x) (IsDistinguisherHash C) 0 := by
  by_cases hseed : seed = ⟨1, 0, 0, 0⟩
  · simp only [hashD, hseed]
    exact askB_zero _
  · simp only [hashD, hseed]
    exact isQueryBoundP_pure _ _ _

theorem shareD_zero (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    IsQueryBoundP (shareD i J x ec) (IsDistinguisherHash C) 0 :=
  (isQueryBoundP_map_iff _ _ _).2 (askB_zero _)

theorem keysD_zero (publicParam : PublicParam) (i : C.Party) :
    IsQueryBoundP (keysD publicParam i) (IsDistinguisherHash C) 0 :=
  (isQueryBoundP_map_iff _ _ _).2 (askB_zero _)

/-- Coins are no hash calls. -/
theorem liftM_prob_zero {α : Type} (x : ProbComp α) :
    IsQueryBoundP (liftM x : OracleComp (DistinguisherSpec C) α) (IsDistinguisherHash C) 0 := by
  induction x using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind n k ih =>
      simp only [liftM_bind]
      exact isQueryBoundP_bind_zero _ _
        ((isQueryBoundP_query_iff (spec := DistinguisherSpec C) _ (.inl (.inl n)) 0).2 False.elim) ih

/-- The tagged calls of the run of `A` with the operators of `D` are at most the hash calls of
`A`. A coin and a hash call of `A` are the same query of `D`, and the operators make no tagged
call. -/
theorem run_bound (A : Tsig.Adversary HashSpec C) {q : ℕ} (out : Tsig.PublicOutput)
    (hq : IsQueryBoundP (A.main out) (Tsig.IsAdversaryHash HashSpec C) q) (publicParam : PublicParam)
    (st : SignerState C) :
    IsQueryBoundP ((simulateQ (ownD (C := C) + operatorD (C := C) publicParam) (A.main out)).run st).run
      (IsDistinguisherHash C) q := by
  rw [isQueryBoundP_iff_isChargeBound] at hq ⊢
  refine isChargeBound_run_simulateQ _ (fun t s => ?_) hq st
  rw [← isQueryBoundP_iff_isChargeBound]
  rcases t with (n | input) | request
  · simp [ownD, IsDistinguisherHash]
  · simp [ownD, Tsig.IsAdversaryHash]
  · simp only [QueryImpl.add_apply_inr, operatorD, StateT.run_mk, WriterT.run_mk, isQueryBoundP_map_iff]
    exact DistinguisherBudget.answerWith_zero _ lanes_zero prf_zero shareD_zero (keysD_zero _) _ _

/-- The dealer and the run of `A` with the operators. -/
theorem runD_bound (A : Tsig.Adversary HashSpec C) {q : ℕ}
    (hq : ∀ out, IsQueryBoundP (A.main out) (Tsig.IsAdversaryHash HashSpec C) q) :
    IsQueryBoundP (runD A) (IsDistinguisherHash C) q := by
  unfold runD
  refine (isQueryBoundP_bind (liftM_prob_zero _) fun publicParam _ =>
    isQueryBoundP_bind (topTree_zero _ lanes_zero prf_zero _ _) fun top _ =>
      isQueryBoundP_bind (run_bound A _ (hq _) _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
  simp

/-- The verification and the check of the canonical signature make no tagged call. -/
theorem checkD_zero (x : DRun C) : IsQueryBoundP (checkD x) (IsDistinguisherHash C) 0 := by
  unfold checkD
  refine isQueryBoundP_bind_zero _ _ (verifyWith_zero _ lanes_zero _ _ _) fun _ => ?_
  dsimp only
  split
  · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_pure _ _ _) fun _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (honestSignature_zero _ lanes_zero prf_zero _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (isQueryBoundP_pure _ _ _) fun _ => isQueryBoundP_pure _ _ _

end DistinguisherBudget

open DistinguisherBudget in
/-- On each reply path, the tagged hash calls of `D A` are at most the `q` hash calls of `A`. -/
theorem distinguisherBudget : DistinguisherBudget C := fun _ A hq =>
  (isQueryBoundP_bind (runD_bound A hq) fun x _ => checkD_zero x).mono (Nat.add_zero _).le

end ThresholdLeanXmss.Reduction

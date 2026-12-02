module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReductionBudget

/-!
# The two budgets of the reduction

`reductionRequestBudget` and `reductionHashBudget` prove `ReductionRequestBudget C` and
`ReductionHashBudget C` on each reply path of the staged signer, also on a reply with another
constructor than the expected one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (RequestA AnswerA PublicKeyA maxRequestsA)
open ThresholdLeanXmss.Tprf
open ReductionBudget

variable {C : Committee}

namespace ReductionBudget

/-- A request of the reduction to the staged signer. -/
abbrev IsRequest : StagedSpec.Domain → Prop := SufCma.IsAdversaryRequest HashSpec RequestA AnswerA

/-- An own hash call of the reduction. -/
abbrev IsHash : StagedSpec.Domain → Prop := SufCma.IsAdversaryHash HashSpec RequestA AnswerA

/-- A request that `p` does not mark costs nothing. -/
theorem within_requestA_unmarked {p : StagedSpec.Domain → Prop} [DecidablePred p] {n : ℕ} {f : RState C → ℕ}
    {s : RState C} {γ : Type} (request : RequestA) (hp : ¬p (Sum.inr request)) {h : Option AnswerA → RM C γ}
    (hh : ∀ a, Within p n f s (h a)) : Within p n f s (requestA request >>= h) := by
  rw [← Nat.zero_add n]
  exact within_query (Sum.inr request) (fun h => absurd h hp) hh

/-- A request that `p` marks costs one. -/
theorem within_requestA_marked {p : StagedSpec.Domain → Prop} [DecidablePred p] {n : ℕ} {f : RState C → ℕ}
    {s : RState C} {γ : Type} (request : RequestA) {h : Option AnswerA → RM C γ}
    (hh : ∀ a, Within p n f s (h a)) : Within p (n + 1) f s (requestA request >>= h) := by
  rw [Nat.add_comm]
  exact within_query (Sum.inr request) (fun _ => Nat.one_pos) hh

/-! ## The requests: the count of the empty slots

A request fills an empty slot of a cache, and no step empties a slot. -/

/-- The count of the empty slots of the four caches. At the start there are `2^16` empty slots for
`tree` and `2^32` for each of `opening`, `find` and `sign`, which is `maxRequestsA`. -/
def emptySlots (caches : Caches) : ℕ :=
  emptyCount caches.1 + emptyCount caches.2.1 + emptyCount caches.2.2.1 + emptyCount caches.2.2.2

theorem emptySlots_init (sim : SimulatorState C) : potential emptySlots (RState.init sim) = maxRequestsA := by
  simp only [potential, cachesOf, emptySlots, RState.init, emptyCount_none, Fintype.card_fin]
  have h : Fintype.card LeafIndex = 2 ^ 32 := by rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32]
  rw [h, maxRequestsA, LOG_LIFETIME, LAYER_HEIGHT]
  norm_num

theorem emptySlots_fill_trees (s : RState C) (b : Fin (2 ^ LAYER_HEIGHT)) (v : Option (Tsig.BottomTree × Digest))
    (h : s.trees b = none) :
    potential emptySlots { s with trees := Function.update s.trees b (some v) } + 1 = potential emptySlots s := by
  have := emptyCount_update s.trees b v h
  simp only [potential, cachesOf, emptySlots] at this ⊢
  omega

theorem emptySlots_fill_openings (s : RState C) (e : LeafIndex) (v : Option Digest) (h : s.openings e = none) :
    potential emptySlots { s with openings := Function.update s.openings e (some v) } + 1 =
      potential emptySlots s := by
  have := emptyCount_update s.openings e v h
  simp only [potential, cachesOf, emptySlots] at this ⊢
  omega

theorem emptySlots_fill_finds (s : RState C) (e : LeafIndex)
    (v : Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) (h : s.finds e = none) :
    potential emptySlots { s with finds := Function.update s.finds e (some v) } + 1 = potential emptySlots s := by
  have := emptyCount_update s.finds e v h
  simp only [potential, cachesOf, emptySlots] at this ⊢
  omega

theorem emptySlots_fill_signs (s : RState C) (e : LeafIndex) (v : Option Signature) (h : s.signs e = none) :
    potential emptySlots { s with signs := Function.update s.signs e (some v) } + 1 = potential emptySlots s := by
  have := emptyCount_update s.signs e v h
  simp only [potential, cachesOf, emptySlots] at this ⊢
  omega

/-- The requests fill the slots. Each cached request spends one empty slot. -/
theorem accounting_request : Accounting C IsRequest emptySlots where
  coin _ h := h
  askOpening e s := by
    unfold askOpening
    refine within_get ?_
    rcases ho : s.openings e with _ | seed
    · rcases hb : s.bound e with _ | message
      · exact within_pure _ le_rfl
      · obtain ⟨k, hk⟩ : ∃ k, potential emptySlots s = k + 1 := ⟨_, (emptySlots_fill_openings s e none ho).symm⟩
        rw [hk]
        exact within_requestA_marked _ fun a => within_modify _ (within_pure _
          (Nat.le_of_succ_le_succ ((emptySlots_fill_openings s e _ ho).trans hk).le))
    · exact within_pure _ le_rfl
  askFind e s := by
    unfold askFind
    refine within_get ?_
    rcases ho : s.finds e with _ | found
    · rcases hb : s.bound e with _ | message
      · exact within_pure _ le_rfl
      · obtain ⟨k, hk⟩ : ∃ k, potential emptySlots s = k + 1 := ⟨_, (emptySlots_fill_finds s e none ho).symm⟩
        rw [hk]
        exact within_requestA_marked _ fun a => within_modify _ (within_pure _
          (Nat.le_of_succ_le_succ ((emptySlots_fill_finds s e _ ho).trans hk).le))
    · exact within_pure _ le_rfl
  askSign e s := by
    unfold askSign
    refine within_get ?_
    rcases ho : s.signs e with _ | signature
    · rcases hb : s.bound e with _ | message
      · exact within_pure _ le_rfl
      · obtain ⟨k, hk⟩ : ∃ k, potential emptySlots s = k + 1 := ⟨_, (emptySlots_fill_signs s e none ho).symm⟩
        rw [hk]
        exact within_requestA_marked _ fun a => within_modify _ (within_pure _
          (Nat.le_of_succ_le_succ ((emptySlots_fill_signs s e _ ho).trans hk).le))
    · exact within_pure _ le_rfl
  treeR pk b s := by
    unfold treeR
    refine within_get ?_
    rcases ho : s.trees b with _ | tree
    · obtain ⟨k, hk⟩ : ∃ k, potential emptySlots s = k + 1 := ⟨_, (emptySlots_fill_trees s b none ho).symm⟩
      rw [hk]
      refine within_requestA_marked _ fun a => ?_
      have hfill := fun v => Nat.le_of_succ_le_succ ((emptySlots_fill_trees s b v ho).trans hk).le
      dsimp only
      split
      · rw [← Nat.zero_add k]
        refine within_lift _ (isQueryBoundP_liftM_probComp IsRequest (fun _ h => h) _) fun pads => ?_
        simp only [pure_bind]
        exact within_modify _ (within_pure _ (hfill _))
      · simp only [pure_bind]
        exact within_modify _ (within_pure _ (hfill _))
    · exact within_pure _ le_rfl

/-! ## The own hash calls: a constant potential

An own hash call of `R A` is a hash call of `A` with no tag, or the one commitment of a round 2. -/

/-- The cached requests make no own hash call. -/
theorem accounting_hash (k : ℕ) : Accounting C IsHash fun _ => k where
  coin _ h := h
  askOpening e s := by
    unfold askOpening
    refine within_get ?_
    rcases s.openings e with _ | seed
    · rcases s.bound e with _ | message
      · exact within_pure _ le_rfl
      · exact within_requestA_unmarked _ (fun h => h) fun a => within_modify _ (within_pure _ le_rfl)
    · exact within_pure _ le_rfl
  askFind e s := by
    unfold askFind
    refine within_get ?_
    rcases s.finds e with _ | found
    · rcases s.bound e with _ | message
      · exact within_pure _ le_rfl
      · exact within_requestA_unmarked _ (fun h => h) fun a => within_modify _ (within_pure _ le_rfl)
    · exact within_pure _ le_rfl
  askSign e s := by
    unfold askSign
    refine within_get ?_
    rcases s.signs e with _ | signature
    · rcases s.bound e with _ | message
      · exact within_pure _ le_rfl
      · exact within_requestA_unmarked _ (fun h => h) fun a => within_modify _ (within_pure _ le_rfl)
    · exact within_pure _ le_rfl
  treeR pk b s := by
    unfold treeR
    refine within_get ?_
    rcases s.trees b with _ | tree
    · refine within_requestA_unmarked _ (fun h => h) fun a => ?_
      dsimp only
      split
      · rw [← Nat.zero_add (potential _ s)]
        refine within_lift _ (isQueryBoundP_liftM_probComp IsHash (fun _ h => h) _) fun pads => ?_
        simp only [pure_bind]
        exact within_modify _ (within_pure _ le_rfl)
      · simp only [pure_bind]
        exact within_modify _ (within_pure _ le_rfl)
    · exact within_pure _ le_rfl

/-! ## The queries of the threshold adversary -/

/-- One query to the operators, with the stop by the flag. -/
theorem within_operatorR {p : StagedSpec.Domain → Prop} [DecidablePred p] {F G : Caches → ℕ} {c : ℕ}
    (hA : Accounting C p F) (hA' : Accounting C p G) (hG : ∀ x, F x + c ≤ G x)
    (hc : ∀ x, p (Sum.inl (Sum.inr x)) → 0 < c) (pk : PublicKeyA) (request : Tsig.Request C) (s : RState C) :
    Within p (potential G s) (potential F) s (operatorR pk request) := by
  refine within_get ?_
  dsimp only
  exact within_ite
    (fun _ => within_bind (g := potential F) (within_pure _ ((Nat.le_add_right _ c).trans (hG _))) fun _ _ =>
      within_modify _ (within_pure _ le_rfl))
    fun _ => within_bind (g := potential F) (within_answerR hA hA' hG hc pk request s) fun _ _ =>
      within_modify _ (within_pure _ le_rfl)

/-- The answers of `R A` to the threshold adversary spend empty slots for each request. -/
theorem spends_impl (pk : PublicKeyA) (t : ((unifSpec + HashSpec) + Tsig.OperatorSpec C).Domain) :
    Spends IsRequest (potential emptySlots) ((ownR (C := C) + operatorR (C := C) pk) t) := by
  intro s
  rcases t with (n | input) | request
  · rw [← Nat.zero_add (potential emptySlots s)]
    exact within_liftM (c := 0) (n := potential emptySlots s) _
      ((isQueryBoundP_query_iff (spec := StagedSpec) IsRequest _ 0).2 fun h => (h : False).elim) le_rfl
  · refine within_ite (fun _ => within_get (spends_runSim accounting_request _ _ s)) fun _ => ?_
    rw [← Nat.zero_add (potential emptySlots s)]
    exact within_liftM (c := 0) (n := potential emptySlots s) _
      ((isQueryBoundP_query_iff (spec := StagedSpec) IsRequest _ 0).2 fun h => (h : False).elim) le_rfl
  · exact within_operatorR (c := 0) accounting_request accounting_request (fun x => (Nat.add_zero _).le)
      (fun _ h => (h : False).elim) pk request s

/-- A query of the threshold adversary that `R A` may answer with an own hash call. -/
def IsCounted : ((unifSpec + HashSpec) + Tsig.OperatorSpec C).Domain → Prop :=
  fun t => Tsig.IsAdversaryHash HashSpec C t ∨ Tsig.IsAdversaryRequest HashSpec C t

instance : DecidablePred (IsCounted (C := C)) := fun t =>
  inferInstanceAs (Decidable (Tsig.IsAdversaryHash HashSpec C t ∨ Tsig.IsAdversaryRequest HashSpec C t))

/-- Each answer of `R A` to a hash call or to a query to the operators has at most one own hash
call. Each answer to a coin has none. -/
theorem isQueryBoundP_impl (pk : PublicKeyA) (t : ((unifSpec + HashSpec) + Tsig.OperatorSpec C).Domain)
    (s : RState C) :
    IsQueryBoundP (((ownR (C := C) + operatorR (C := C) pk) t).run s) IsHash (if IsCounted t then 1 else 0) := by
  rcases t with (n | input) | request
  · exact (within_liftM (c := 0) (n := 0) (f := potential fun _ => 0) (s := s) _
      ((isQueryBoundP_query_iff (spec := StagedSpec) IsHash _ 0).2 fun h => (h : False).elim) le_rfl).run
  · refine (within_ite (n := 1) (f := potential fun _ => 0)
      (fun _ => within_get (((spends_runSim (accounting_hash 0) _ _) s).mono (Nat.zero_le 1)))
      fun _ => within_liftM (c := 1) (n := 0) _
        ((isQueryBoundP_query_iff (spec := StagedSpec) IsHash _ 1).2 fun _ => Nat.one_pos) le_rfl).run
  · exact (within_operatorR (accounting_hash 0) (accounting_hash 1) (fun _ => le_rfl) (fun _ _ => Nat.one_pos) pk
      request s).run

end ReductionBudget

open ReductionBudget

/-- On each reply path, also with a wrong reply constructor, `R A` makes at most one request for
each cache slot, so at most `maxRequestsA` requests. -/
theorem reductionRequestBudget : ReductionRequestBudget C := by
  intro A pk
  show IsQueryBoundP (outputR <$> runR A pk) _ _
  rw [isQueryBoundP_map_iff]
  unfold runR
  rw [← Nat.zero_add maxRequestsA]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_probComp _ (fun _ h => h) _) fun sim _ => ?_
  rw [← emptySlots_init sim]
  exact (spends_simulateQ (spends_impl pk) _ (RState.init sim)).run

/-- On each reply path, the own hash calls of `R A` are the hash calls of `A` with no tag and at
most one commitment for each query to the operators. So they are at most `q + r`. -/
theorem reductionHashBudget : ReductionHashBudget C := by
  intro q r A hq hr pk
  show IsQueryBoundP (outputR <$> runR A pk) _ _
  rw [isQueryBoundP_map_iff]
  unfold runR
  rw [← Nat.zero_add (q + r)]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_probComp _ (fun _ h => h) _) fun sim _ => ?_
  exact ((hq _).or (hr _)).simulateQ_run_StateT_of_step (isQueryBoundP_impl pk) _

end ThresholdLeanXmss.Reduction

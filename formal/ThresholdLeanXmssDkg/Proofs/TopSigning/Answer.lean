module

public import ThresholdLeanXmssDkg.Proofs.Signing.ForgeryGame
public import ThresholdLeanXmssDkg.Proofs.Signing.AnswerBound

/-!
# Hash calls of the signing oracle with top sessions

The bound includes key calls for signing requests, top sessions and the forgery test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

section Parts

variable (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4)
  (hlanes : ∀ x, IsQueryBoundP (lanes x) (IsNetHash hs) 1)

include hlanes in
private theorem isQueryBoundP_topCodeword_keyed (publicParam : PublicParam) (e : UInt32) (root ρ : Digest) :
    IsQueryBoundP (topCodeword (publicStepHash lanes) publicParam e root ρ)
      (IsKeyedCall (hs := hs) (C := C)) (1 + MAX_RANDOMIZER_TRIALS) := by
  unfold topCodeword
  exact isQueryBoundP_bind (isQueryBoundP_liftLanes lanes hlanes _) fun _ _ =>
    isQueryBoundP_findCodeword (isQueryBoundP_liftLanes lanes hlanes) _ _ _ _ _ _ _

include hlanes in
private theorem isQueryBoundP_topSignRound2_keyed (evalPart : Tsig.Point → KeyM hs C Digest)
    (search : Digest → KeyM hs C (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V))) (k s : ℕ)
    (hEval : ∀ x, IsQueryBoundP (evalPart x) (IsKeyedCall (hs := hs) (C := C)) k)
    (hSearch : ∀ ρ, IsQueryBoundP (search ρ) (IsKeyedCall (hs := hs) (C := C)) s)
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) :
    IsQueryBoundP (topSignRound2 (publicStepHash lanes) evalPart search publicParam J i top b parts)
      (IsKeyedCall (hs := hs) (C := C)) (k + (1 + (s + V * k))) := by
  simp only [topSignRound2]
  refine isQueryBoundP_bind (hEval _) fun own _ => ?_
  refine isQueryBoundP_bind ((isQueryBoundP_bind (n := 1) (m := 0)
    (isQueryBoundP_liftLanes lanes hlanes _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega))
    fun c _ => ?_
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind (hSearch _) fun r _ => ?_
    split
    · refine (isQueryBoundP_bind (m := 0) (isQueryBoundP_ofFnInOrder (n := k) V _ fun l => ?_)
        fun _ _ => isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (by omega)
      split_ifs
      · exact isQueryBoundP_map_of _ (hEval _)
      · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

include hlanes in
/-- An answer to a top request costs at most the calls of one request of the forgery claim. -/
private theorem isQueryBoundP_topRequestAnswer (D : Coalition C) (pub : HeldPublic C) (st : SignState C)
    (request : TopRequest C) :
    IsQueryBoundP (topRequestAnswer lanes D pub st request) (IsKeyedCall (hs := hs) (C := C))
      (roundCalls C) := by
  cases request with
  | round1 i J b =>
    simp only [topRequestAnswer]
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · refine (isQueryBoundP_bind (m := C.terms.length + C.n)
        (isQueryBoundP_signBottomOnce lanes hlanes D pub st b) fun found _ => ?_).mono
        (by unfold roundCalls; omega)
      obtain ⟨tree, st'⟩ := found
      dsimp only
      rcases tree with _ | ⟨tree, _⟩
      · exact isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_keyedEval _ _ _ _) fun _ _ =>
          isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (by omega)
  | round2 i J b parts =>
    simp only [topRequestAnswer]
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · split
      · refine (isQueryBoundP_bind (m := C.terms.length + C.n + (1 + (1 + MAX_RANDOMIZER_TRIALS +
          V * (C.terms.length + C.n))))
          (isQueryBoundP_signBottomOnce lanes hlanes D pub st b) fun found _ => ?_).mono
          (by unfold roundCalls; omega)
        obtain ⟨tree, st'⟩ := found
        dsimp only
        rcases tree with _ | ⟨tree, _⟩
        · exact isQueryBoundP_pure _ _ _
        · exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_topSignRound2_keyed lanes hlanes _ _ _ _
            (fun x => isQueryBoundP_keyedEval _ _ _ _)
            (isQueryBoundP_topCodeword_keyed lanes hlanes _ _ _) _ J i _ b parts) fun _ _ =>
            isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (by omega)
      · exact isQueryBoundP_pure _ _ _

end Parts

/-- Each signing answer uses at most `signAnswerCalls C` hash calls after simulation of its key
calls. -/
private def SignAnswerBounded (aes : Aes) : Prop :=
  ∀ (D : Coalition C) (held : Held C) (st : SignState C) (x : SignQuery C),
    IsQueryBoundP ((signOracle (romHash C aes).toHash D).answer held st x)
      (IsNetHash HashSpec) (signAnswerCalls C)

/-- **The signing answer bound** includes the byte calls that answer key queries. -/
private theorem signAnswerBounded (aes : Aes) : SignAnswerBounded (C := C) aes := by
  intro D held st x
  have hlanes := isQueryBoundP_romHash_lanes (C := C) aes
  have keyed : IsQueryBoundP ((signAux (romHash C aes).toHash.lanes D).answer held.public st x)
      (IsKeyedCall (hs := HashSpec) (C := C)) (signAnswerCalls C) := by
    cases x with
    | request r =>
      exact (isQueryBoundP_bind (m := 0)
        (isQueryBoundP_signRequestAnswer _ hlanes D held.public st r) fun _ _ =>
          isQueryBoundP_pure _ _ 0).mono (by have := roundCalls_le (C := C); omega)
    | top r =>
      exact (isQueryBoundP_topRequestAnswer _ hlanes D held.public st r).mono roundCalls_le
    | test forgery =>
      exact (isQueryBoundP_bind (m := 0)
        (isQueryBoundP_signTest _ hlanes D held.public st forgery) fun _ _ =>
          isQueryBoundP_pure _ _ 0).mono (by have := testCalls_le (C := C); omega)
  exact isQueryBoundP_simulateQ_keyImpl aes held _ _ keyed

/-- The ceremony game charges signing requests and top requests to the same signing budget. -/
def ForgerBudgetLifts [Field E] [Algebra Bit E] (aes : Aes) (circuits : RowCircuits)
    (settings : Settings) (ceremonies : ℕ) : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q r s : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → DkgForgerRequestBounded A r →
    DkgForgerTopBounded A s →
      CeremonyHashBounded circuits settings ceremonies (A.toCeremony (romHash C aes).toHash D)
        (signBudget C q (r + s))

/-- A program with at most `n₁` queries of one class and at most `n₂` queries of another class has
at most `n₁ + n₂` queries of the union. -/
private theorem isQueryBoundP_or {κ α : Type} {spec : OracleSpec κ} {p₁ p₂ : κ → Prop}
    [DecidablePred p₁] [DecidablePred p₂] {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h₁ : IsQueryBoundP oa p₁ n₁) (h₂ : IsQueryBoundP oa p₂ n₂) :
    IsQueryBoundP oa (fun t => p₁ t ∨ p₂ t) (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    have hpos₁ : p₁ t → 0 < n₁ := fun hp => h₁.1.resolve_left (not_not.mpr hp)
    have hpos₂ : p₂ t → 0 < n₂ := fun hp => h₂.1.resolve_left (not_not.mpr hp)
    refine ⟨?_, fun u => (ih u (h₁.2 u) (h₂.2 u)).mono ?_⟩
    · by_cases hp₁ : p₁ t
      · exact Or.inr (by have := hpos₁ hp₁; omega)
      · by_cases hp₂ : p₂ t
        · exact Or.inr (by have := hpos₂ hp₂; omega)
        · exact Or.inl (by tauto)
    · by_cases hp₁ : p₁ t <;> by_cases hp₂ : p₂ t
      · have := hpos₁ hp₁
        have := hpos₂ hp₂
        simp only [hp₁, hp₂, ↓reduceIte, or_self]
        omega
      · have := hpos₁ hp₁
        simp only [hp₁, hp₂, ↓reduceIte, true_or]
        omega
      · have := hpos₂ hp₂
        simp only [hp₁, hp₂, ↓reduceIte, or_true]
        omega
      · simp only [hp₁, hp₂, ↓reduceIte, or_self]
        omega

attribute [local instance] Classical.propDecidable in
/-- The signing budget covers the forger's hash calls, each operator request and the final
forgery test. -/
theorem forgerBudgetLifts [Field E] [Algebra Bit E] (aes : Aes) (circuits : RowCircuits)
    (settings : Settings) (ceremonies : ℕ) :
    ForgerBudgetLifts (C := C) (E := E) aes circuits settings ceremonies := by
  intro D A q r s ⟨start, step, main, hsum, hstart, hstep, hmain⟩ hr hs
  refine ⟨start, step, main, r + s + 1, signAnswerCalls C, ?_, hstart, hstep, ?_, ?_,
    signAnswerBounded aes D⟩
  · unfold signBudget
    nlinarith
  · refine (isQueryBoundP_bind (m := 0) (isQueryBoundP_simulateQ_of_step _
      (IsForgerHash HashSpec C A.net.State) _ (fun t => ?_) A.main main hmain) fun _ _ => ?_).mono
      (Nat.add_zero _).le
    · rcases t with (n | x) | ((tree | (request | request)) | t)
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
      · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsForgerHash]
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · refine isQueryBoundP_bind (isQueryBoundP_simulateQ_of_step _
      (fun t => IsForgerRequest HashSpec C A.net.State t ∨ IsForgerTop HashSpec C A.net.State t) _
      (fun t => ?_) A.main (r + s) (by convert isQueryBoundP_or hr hs)) fun _ _ => ?_
    · rcases t with (n | x) | ((tree | (request | request)) | t)
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
      · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsForgerRequest]
      · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsForgerTop]
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

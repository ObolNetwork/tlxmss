module

public import ThresholdLeanXmssDkg.Proofs.Signing.ForgeryGame
public import ThresholdLeanXmssDkg.Proofs.ReductionCost

/-!
# The cost of `topReduction`

`topReduction` makes one corruption for each operator of the coalition, one tree request for each
bottom tree, and one request for each signing request of `B`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (IsHashCall)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

private theorem isQueryBoundP_mapM' {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] (f : α → OracleComp spec β) (n : α → ℕ) (hf : ∀ a, IsQueryBoundP (f a) p (n a)) :
    ∀ xs : List α, IsQueryBoundP (xs.mapM f) p (xs.map n).sum
  | [] => isQueryBoundP_pure _ _ _
  | a :: xs => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    exact isQueryBoundP_bind (hf a) fun _ _ => (isQueryBoundP_bind (isQueryBoundP_mapM' f n hf xs)
      fun _ _ => isQueryBoundP_pure p _ 0).mono (by omega)

/-- A step of the game lifted into the forger of the signing game makes no request. -/
private theorem reductionLift_request {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    IsQueryBoundP (ReductionM.lift (C := C) oa) (Tsig.IsAdversaryRequest hs C) 0 := by
  have h := IsQueryBoundP.liftComp_subSpec (superSpec := (unifSpec + hs) + Tsig.OperatorSpec C)
    (p := fun _ => False) (q := Tsig.IsAdversaryRequest hs C) (fun _ => Iff.rfl)
    (Dkg.isQueryBoundP_false oa)
  convert h using 1
  exact liftComp_inst_irrel (fun t => by rcases t with i | i <;> rfl) oa

/-- Each oracle of `topReduction` makes at most one request on a signing request of `B`, and none on
each other query. -/
private theorem topReductionImpl_request (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (data : Dealt C) (publicParam : PublicParam)
    (t : ((unifSpec + hs) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain) (s : Bool) :
    IsQueryBoundP ((topReductionImpl hash D data publicParam t).run s) (Tsig.IsAdversaryRequest hs C)
      (if IsTopForgerSignRequest hs C t then 1 else 0) := by
  rcases t with t | (request | request)
  · simp only [topReductionImpl, StateT.run_lift, IsTopForgerSignRequest]
    exact (isQueryBoundP_bind (m := 0)
      ((isQueryBoundP_query_iff (spec := (unifSpec + hs) + Tsig.OperatorSpec C) _ (.inl t) 0).2
        fun h => h.elim) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
  · cases request <;> simp only [IsTopForgerSignRequest, ↓reduceIte, topReductionImpl, StateT.run_lift]
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
    all_goals exact (isQueryBoundP_bind (m := 0)
      ((isQueryBoundP_query_iff (spec := (unifSpec + hs) + Tsig.OperatorSpec C) _ (.inr _) 1).2
        fun _ => Nat.one_pos) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  · simp only [topReductionImpl, StateT.run_mk, IsTopForgerSignRequest]
    exact (isQueryBoundP_bind (m := 0) (reductionLift_request _)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)

/-- The reduction adds one corruption per coalition operator and one tree request per bottom
tree to the forger's signing requests. -/
private theorem topReduction_request (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (B : TopForger hs C) (r : ℕ) (hr : ∀ out, IsQueryBoundP (B.main out) (IsTopForgerSignRequest hs C) r)
    (out : Tsig.PublicOutput) :
    IsQueryBoundP ((topReduction hash D B).main out) (Tsig.IsAdversaryRequest hs C)
      (r + (C.t - 1) + 2 ^ LAYER_HEIGHT) := by
  simp only [topReduction, isQueryBoundP_map_iff, topReductionRun]
  have hsum : (C.parties.map fun i => if i ∈ D.1 then 1 else 0).sum = D.1.card := by
    rw [Committee.parties, ← Fin.sum_univ_def]
    simp
  have hcorrupt := isQueryBoundP_mapM' (p := Tsig.IsAdversaryRequest hs C)
    (fun i => if i ∈ D.1 then operatorQuery (hs := hs) (.corrupt i) else pure none)
    (fun i => if i ∈ D.1 then 1 else 0) (fun i => by
      by_cases hi : i ∈ D.1
      · simp only [hi, ↓reduceIte, operatorQuery]
        exact (isQueryBoundP_query_iff (spec := (unifSpec + hs) + Tsig.OperatorSpec C) _
          (.inr (.corrupt i)) 1).2 fun _ => Nat.one_pos
      · simp only [hi, ↓reduceIte]
        exact isQueryBoundP_pure _ _ _) C.parties
  rw [hsum] at hcorrupt
  have htrees := isQueryBoundP_mapM' (p := Tsig.IsAdversaryRequest hs C)
    (fun b => operatorQuery (hs := hs) (C := C) (.tree b)) (fun _ => 1) (fun b =>
      (isQueryBoundP_query_iff (spec := (unifSpec + hs) + Tsig.OperatorSpec C) _
        (.inr (.tree b)) 1).2 fun _ => Nat.one_pos) (List.finRange (2 ^ LAYER_HEIGHT))
  simp only [List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, mul_one] at htrees
  refine (isQueryBoundP_bind (m := 2 ^ LAYER_HEIGHT + r) hcorrupt fun _ _ => ?_).mono
    (by have := D.2; omega)
  refine isQueryBoundP_bind htrees fun _ _ => ?_
  refine (isQueryBoundP_bind (m := r) (reductionLift_request _) fun _ _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (m := r) (reductionLift_request _) fun _ _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (m := r) (reductionLift_request _) fun _ _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (m := r) (reductionLift_request _) fun _ _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (m := r) (reductionLift_request _) fun _ _ => ?_).mono (by omega)
  exact (hr _).simulateQ_run_StateT_of_step (topReductionImpl_request hash D _ _) false

/-! ## The hash calls of the simulator -/

section Hash

local notation "romH" => Tsig.romHash C

private theorem isQueryBoundP_liftM_hashSpec {α : Type} {p : (unifSpec + HashSpec).Domain → Prop}
    [DecidablePred p] {n : ℕ} :
    ∀ (oa : OracleComp HashSpec α), IsQueryBoundP oa (fun x => p (.inr x)) n →
      IsQueryBoundP (liftM oa : OracleComp (unifSpec + HashSpec) α) p n := by
  intro oa h
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [liftM_bind]
    refine (isQueryBoundP_bind (n := if p (.inr t) then 1 else 0) ?_
      fun u _ => ih u (h.2 u)).mono ?_
    · exact (isQueryBoundP_query_iff (spec := unifSpec + HashSpec) _ (.inr t) _).2 fun hp => by simp [hp]
    · split_ifs with hp
      · have := h.1.resolve_left (not_not_intro hp)
        omega
      · omega

private theorem isQueryBoundP_liftM_hash {α : Type} {n : ℕ} (oa : OracleComp HashSpec α)
    (h : IsQueryBoundP oa (fun _ => True) n) :
    IsQueryBoundP (liftM oa : OracleComp (unifSpec + HashSpec) α) (IsHashCall HashSpec) n :=
  isQueryBoundP_liftM_hashSpec oa (by simpa [IsHashCall] using h)

private theorem isQueryBoundP_query_one (t : HashSpec.Domain) :
    IsQueryBoundP (liftM (HashSpec.query t) : OracleComp HashSpec _) (fun _ => True) 1 :=
  (isQueryBoundP_query_iff (spec := HashSpec) _ t 1).2 fun _ => Nat.one_pos

/-- A lane call of the byte oracle is one hash call. -/
private theorem romHash_lanes_hash (x : Array UInt64) : IsQueryBoundP ((romH).lanes x) (IsHashCall HashSpec) 1 := by
  simp only [Tsig.romHash, Tsig.Hash.ofBytes, EthLib.Cryptography.HashSig.queryLanes,
    EthLib.Cryptography.HashSig.oracleHash]
  exact isQueryBoundP_liftM_hash _ ((isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_query_one _))

/-- A PRF call of the byte oracle is one hash call. -/
private theorem romHash_prf_hash (seed : Seed) (x : Tsig.Point) :
    IsQueryBoundP ((romH).prf seed x) (IsHashCall HashSpec) 1 := by
  simp only [Tsig.romHash, Tsig.Hash.ofBytes, isQueryBoundP_map_iff]
  exact isQueryBoundP_liftM_hash _ (isQueryBoundP_query_one _)

/-- A mask call of the byte oracle is one hash call. -/
private theorem romHash_mask_hash (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    IsQueryBoundP ((romH).mask key x message J) (IsHashCall HashSpec) 1 := by
  simp only [Tsig.romHash, Tsig.Hash.ofBytes, isQueryBoundP_map_iff]
  exact isQueryBoundP_liftM_hash _ (isQueryBoundP_query_one _)

/-- `Eval'` of operator `j` on the byte oracle makes one call for each term of `L_j` and one for
each other operator. -/
private theorem eval_hash (keys : Tsig.Keys C) (j : C.Party) (J : C.Quorum) (x : Tsig.Point)
    (message : Message) :
    IsQueryBoundP (Tsig.eval romH keys j J x message) (IsHashCall HashSpec)
      ((C.terms.filter (· ∈ Tsig.L J j)).length + C.n) := by
  have hterms := isQueryBoundP_mapM' (p := IsHashCall HashSpec)
    (fun T => (romH).prf (keys.seed T) x) (fun _ => 1) (fun T => romHash_prf_hash _ x)
    (C.terms.filter (· ∈ Tsig.L J j))
  have hmasks := isQueryBoundP_mapM' (p := IsHashCall HashSpec)
    (fun j' => (romH).mask (keys.pairKey j') x message J) (fun _ => 1)
    (fun j' => romHash_mask_hash _ x message J) (C.parties.filter fun j' => j' ∈ J.1 ∧ j' ≠ j)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hterms hmasks
  have hlength : (C.parties.filter fun j' => decide (j' ∈ J.1 ∧ j' ≠ j)).length ≤ C.n :=
    (List.length_filter_le _ _).trans (by simp [Committee.parties])
  simp only [Tsig.eval]
  exact (isQueryBoundP_bind hterms fun _ _ => (isQueryBoundP_bind hmasks fun _ _ =>
    isQueryBoundP_pure _ _ 0).mono (by omega)).mono (by omega)

private theorem sum_indicator_le_one {β : Type} (ms : List β) (q : β → Bool) (hms : ms.Nodup)
    (hq : ∀ j j', q j → q j' → j = j') : (ms.map fun j => if q j then 1 else 0).sum ≤ 1 := by
  induction ms with
  | nil => simp
  | cons j ms ih =>
    rw [List.nodup_cons] at hms
    by_cases hj : q j
    · have hzero : (ms.map fun j' => if q j' then 1 else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hx
        have : ¬ q j' := fun h => hms.1 (hq j j' hj h ▸ hj')
        simp [this]
      simp [hj, hzero]
    · simpa [hj] using ih hms.2

private theorem sum_countP_le {α β : Type} (ms : List β) (P : β → α → Bool) (hms : ms.Nodup)
    (hdisj : ∀ t j j', P j t → P j' t → j = j') :
    ∀ ts : List α, (ms.map fun j => ts.countP (P j)).sum ≤ ts.length
  | [] => by simp
  | t :: ts => by
    have h1 := sum_indicator_le_one ms (fun j => P j t) hms (hdisj t)
    have h2 := sum_countP_le ms P hms hdisj ts
    simp only [List.countP_cons, List.length_cons, List.sum_map_add]
    omega

/-- Disjoint term sets and at most one mask per other quorum operator bound the coalition's
calls at a point by `termCount C + C.n ^ 2`. -/
private theorem coalitionParts_hash (D : Coalition C) (corrupt : C.Party → Option (Tsig.Keys C))
    (J : C.Quorum) (root : Digest) (x : Tsig.Point) :
    IsQueryBoundP (coalitionParts (romH) D corrupt J root x) (IsHashCall HashSpec)
      (termCount C + C.n ^ 2) := by
  set ms := C.parties.filter fun j => decide (j ∈ J.1 ∧ j ∈ D.1)
  have hbound := isQueryBoundP_mapM' (p := IsHashCall HashSpec)
    (fun j => match corrupt j with
      | some keys => Tsig.eval romH keys j J x (rootMessage root)
      | none => pure ⟨0, 0⟩)
    (fun j => (C.terms.filter (· ∈ Tsig.L J j)).length + C.n) (fun j => by
      cases corrupt j with
      | some keys => exact eval_hash keys j J x _
      | none => exact isQueryBoundP_pure _ _ _) ms
  refine hbound.mono ?_
  have hnodup : ms.Nodup := (List.nodup_finRange C.n).filter _
  have hdisj : ∀ (T : C.Term) (j j' : C.Party), decide (T ∈ Tsig.L J j) →
      decide (T ∈ Tsig.L J j') → j = j' := by
    intro T j j' h h'
    simp only [decide_eq_true_eq, Tsig.L, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    exact WithTop.coe_injective (h.symm.trans h')
  have hterms := sum_countP_le ms (fun j T => decide (T ∈ Tsig.L J j)) hnodup hdisj C.terms
  have hlength : C.terms.length = termCount C := by simp [Committee.terms, termCount]
  have hms : ms.length ≤ C.n := (List.length_filter_le _ _).trans (by simp [Committee.parties])
  simp only [← List.countP_eq_length_filter, List.sum_map_add, List.map_const', List.sum_replicate,
    smul_eq_mul] at hterms ⊢
  have : ms.length * C.n ≤ C.n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hms
  omega

/-- A simulated part makes at most the calls of the parts of the coalition. -/
private theorem topSimulatedPart_hash (D : Coalition C) (corrupt : C.Party → Option (Tsig.Keys C))
    (J : C.Quorum) (root : Digest) (pad : C.Party → Digest) (target : Digest) (i : C.Party)
    (x : Tsig.Point) :
    IsQueryBoundP (topSimulatedPart (romH) D corrupt J root pad target i x) (IsHashCall HashSpec)
      (termCount C + C.n ^ 2) := by
  unfold topSimulatedPart
  split
  · exact isQueryBoundP_pure _ _ _
  · split_ifs
    · exact (isQueryBoundP_bind (coalitionParts_hash D corrupt J root x) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)
    · exact isQueryBoundP_pure _ _ _

private theorem topSimulatedEval_hash (D : Coalition C) (data : Dealt C) (b : Fin (2 ^ LAYER_HEIGHT))
    (J : C.Quorum) (root : Digest) (i : C.Party) (x : Tsig.Point) :
    IsQueryBoundP (topSimulatedEval (romH) D data b J root i x) (IsHashCall HashSpec)
      (termCount C + C.n ^ 2) := by
  cases x <;> simp only [topSimulatedEval] <;> split <;>
    first | exact topSimulatedPart_hash .. | exact isQueryBoundP_pure _ _ _

private theorem commitmentAt_hash (publicParam : PublicParam) (layer : Layer) (e : UInt32) (ρ : Digest) :
    IsQueryBoundP (commitmentAt (romH) publicParam layer e ρ) (IsHashCall HashSpec) 1 :=
  (isQueryBoundP_bind (romHash_lanes_hash _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem topDealtSearch_hash (data : Dealt C) (publicParam : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT))
    (root ρ : Digest) :
    IsQueryBoundP (topDealtSearch (romH) data publicParam b root ρ) (IsHashCall HashSpec) 1 := by
  unfold topDealtSearch
  split
  · split_ifs
    · exact (isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_bind (n := 1) (m := 0)
        (romHash_lanes_hash _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)
    · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- Round 2 makes the calls of `V + 1` parts, the commitment and the search. -/
private theorem topSignRound2_hash (evalPart : Tsig.Point → OracleComp (unifSpec + HashSpec) Digest)
    (search : Digest → OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) (n : ℕ)
    (hEval : ∀ x, IsQueryBoundP (evalPart x) (IsHashCall HashSpec) n)
    (hSearch : ∀ ρ, IsQueryBoundP (search ρ) (IsHashCall HashSpec) 1) :
    IsQueryBoundP (topSignRound2 (romH) evalPart search publicParam J i top b parts)
      (IsHashCall HashSpec) ((V + 1) * n + 2) := by
  simp only [topSignRound2]
  refine (isQueryBoundP_bind (m := 1 + (1 + V * n)) (hEval _) fun own _ => ?_).mono
    (by rw [Nat.add_mul, Nat.one_mul]; omega)
  refine isQueryBoundP_bind (commitmentAt_hash _ _ _ _) fun c _ => ?_
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind (hSearch _) fun r _ => ?_
    split
    · refine (isQueryBoundP_bind (EthLib.Cryptography.Xmss.isQueryBoundP_ofFnInOrder (n := n) V _ fun l => ?_)
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
      split_ifs
      · exact (isQueryBoundP_map_iff _ _ _).2 (hEval _)
      · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

/-- **A simulated top request makes at most `topRequestCalls` hash calls.** -/
private theorem simulatedTopAnswer_hash (D : Coalition C) (data : Dealt C) (publicParam : PublicParam)
    (request : TopRequest C) :
    IsQueryBoundP (simulatedTopAnswer (romH) D data publicParam request) (IsHashCall HashSpec)
      (topRequestCalls C) := by
  unfold topRequestCalls
  cases request with
  | round1 i J b =>
      simp only [simulatedTopAnswer]
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · split
        · exact isQueryBoundP_pure _ _ _
        · refine (isQueryBoundP_bind (topSimulatedEval_hash D data b J _ i _) fun _ _ =>
            isQueryBoundP_pure _ _ 0).mono ?_
          rw [Nat.add_mul]
          omega
  | round2 i J b parts =>
      simp only [simulatedTopAnswer]
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · split
        · exact isQueryBoundP_pure _ _ _
        · refine (isQueryBoundP_bind (topSimulatedEval_hash D data b J _ i _) fun _ _ =>
            isQueryBoundP_bind (commitmentAt_hash _ _ _ _) fun _ _ =>
            isQueryBoundP_bind (topSignRound2_hash _ _ _ J i _ b parts _
              (topSimulatedEval_hash D data b J _ i) (topDealtSearch_hash data _ b _)) fun _ _ =>
            isQueryBoundP_pure _ _ 0).mono ?_
          simp only [Nat.add_mul, Nat.one_mul, Nat.add_zero]
          omega

/-- A step of the game lifted into the forger of the signing game keeps its hash calls. -/
private theorem reductionLift_hash {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) {n : ℕ}
    (h : IsQueryBoundP oa (IsHashCall HashSpec) n) :
    IsQueryBoundP (ReductionM.lift (C := C) oa) (Tsig.IsAdversaryHash HashSpec C) n := by
  have h' := IsQueryBoundP.liftComp_subSpec (superSpec := (unifSpec + HashSpec) + Tsig.OperatorSpec C)
    (p := IsHashCall HashSpec) (q := Tsig.IsAdversaryHash HashSpec C)
    (fun t => by
      rcases t with t | t
      · exact Iff.intro (fun h => by simp [IsHashCall] at h) (fun h => False.elim h)
      · exact Iff.intro (fun _ => trivial) (fun _ => rfl)) h
  convert h' using 1
  exact liftComp_inst_irrel (fun t => by rcases t with i | i <;> rfl) oa

/-- The top tree of `topReduction` makes one hash call for each commitment. -/
private theorem forgerTop_hash (publicParam : PublicParam) (top : Tsig.TopTree)
    (first second : Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) (ρ : Fin (2 ^ LAYER_HEIGHT) → Digest) :
    IsQueryBoundP (forgerTop (romH) publicParam top first second ρ) (IsHashCall HashSpec)
      (2 ^ LAYER_HEIGHT) := by
  simp only [forgerTop]
  exact (isQueryBoundP_bind (EthLib.Cryptography.Xmss.isQueryBoundP_ofFnInOrder (n := 1) _ _
    fun b => commitmentAt_hash _ _ _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem isQueryBoundP_run_simulateQ_two {κ₀ κ₁ σ α : Type} {sp₀ : OracleSpec κ₀}
    {sp₁ : OracleSpec κ₁} {p₁ p₂ : κ₀ → Prop} [DecidablePred p₁] [DecidablePred p₂]
    {q : κ₁ → Prop} [DecidablePred q] {impl : QueryImpl sp₀ (StateT σ (OracleComp sp₁))}
    {oa : OracleComp sp₀ α} {n₁ n₂ c : ℕ}
    (h₁ : IsQueryBoundP oa p₁ n₁) (h₂ : IsQueryBoundP oa p₂ n₂) (hdisjoint : ∀ t, p₁ t → ¬ p₂ t)
    (step₁ : ∀ t, p₁ t → ∀ s, IsQueryBoundP ((impl t).run s) q 1)
    (step₂ : ∀ t, p₂ t → ∀ s, IsQueryBoundP ((impl t).run s) q c)
    (step₀ : ∀ t, ¬ p₁ t → ¬ p₂ t → ∀ s, IsQueryBoundP ((impl t).run s) q 0) (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run s) q (n₁ + n₂ * c) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ s with
  | pure value => simp
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    rw [simulateQ_query_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, id_eq]
    by_cases hp₁ : p₁ t
    · have hp₂ := hdisjoint t hp₁
      have hn : 0 < n₁ := h₁.1.resolve_left (not_not.mpr hp₁)
      have hbound := isQueryBoundP_bind (step₁ t hp₁ s) (fun output _ =>
        ih output.1 (n₁ := n₁ - 1) (n₂ := n₂) (by simpa [hp₁] using h₁.2 output.1)
          (by simpa [hp₂] using h₂.2 output.1) output.2)
      have : 1 + (n₁ - 1 + n₂ * c) = n₁ + n₂ * c := by omega
      simpa only [this] using hbound
    · by_cases hp₂ : p₂ t
      · have hn : 0 < n₂ := h₂.1.resolve_left (not_not.mpr hp₂)
        have hbound := isQueryBoundP_bind (step₂ t hp₂ s) (fun output _ =>
          ih output.1 (n₁ := n₁) (n₂ := n₂ - 1) (by simpa [hp₁] using h₁.2 output.1)
            (by simpa [hp₂] using h₂.2 output.1) output.2)
        have : c + (n₁ + (n₂ - 1) * c) = n₁ + n₂ * c := by
          obtain ⟨k, rfl⟩ : ∃ k, n₂ = k + 1 := ⟨n₂ - 1, by omega⟩
          simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
          omega
        simpa only [this] using hbound
      · simpa using isQueryBoundP_bind (step₀ t hp₁ hp₂ s) (fun output _ =>
          ih output.1 (n₁ := n₁) (n₂ := n₂) (by simpa [hp₁] using h₁.2 output.1)
            (by simpa [hp₂] using h₂.2 output.1) output.2)

/-- The hash budget adds a commitment per bottom tree and the simulator's calls per top request
to the forger's own calls. -/
theorem topReduction_hash (D : Coalition C) (B : TopForger HashSpec C) (q s : ℕ)
    (hq : ∀ out, IsQueryBoundP (B.main out) (IsTopForgerHash HashSpec C) q)
    (hs : ∀ out, IsQueryBoundP (B.main out) (IsTopForgerTop HashSpec C) s) (out : Tsig.PublicOutput) :
    IsQueryBoundP ((topReduction (romH) D B).main out) (Tsig.IsAdversaryHash HashSpec C)
      (q + 2 ^ LAYER_HEIGHT + s * topRequestCalls C) := by
  simp only [topReduction, isQueryBoundP_map_iff, topReductionRun]
  have hoperator : ∀ request : Tsig.Request C,
      IsQueryBoundP (operatorQuery (hs := HashSpec) request) (Tsig.IsAdversaryHash HashSpec C) 0 :=
    fun request => (isQueryBoundP_query_iff (spec := (unifSpec + HashSpec) + Tsig.OperatorSpec C) _
      (.inr request) 0).2 fun h => h.elim
  have hcorrupt := isQueryBoundP_mapM' (p := Tsig.IsAdversaryHash HashSpec C)
    (fun i => if i ∈ D.1 then operatorQuery (hs := HashSpec) (.corrupt i) else pure none)
    (fun _ => 0) (fun i => by
      by_cases hi : i ∈ D.1
      · simp only [hi, ↓reduceIte]
        exact hoperator _
      · simp only [hi, ↓reduceIte]
        exact isQueryBoundP_pure _ _ _) C.parties
  have htrees := isQueryBoundP_mapM' (p := Tsig.IsAdversaryHash HashSpec C)
    (fun b => operatorQuery (hs := HashSpec) (C := C) (.tree b)) (fun _ => 0)
    (fun b => hoperator _) (List.finRange (2 ^ LAYER_HEIGHT))
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_zero] at hcorrupt htrees
  have hcoins : ∀ {β : Type} (pc : ProbComp β),
      IsQueryBoundP (ReductionM.lift (C := C) (liftM pc : OracleComp (unifSpec + HashSpec) β))
        (Tsig.IsAdversaryHash HashSpec C) 0 :=
    fun pc => reductionLift_hash _ (isQueryBoundP_liftM_isRight pc)
  refine (isQueryBoundP_bind hcorrupt fun _ _ => ?_).mono (n := 0 + (0 + (0 + (0 + (0 + (0 +
    (2 ^ LAYER_HEIGHT + (q + s * topRequestCalls C)))))))) (by omega)
  refine isQueryBoundP_bind htrees fun _ _ => ?_
  refine isQueryBoundP_bind (hcoins _) fun _ _ => ?_
  refine isQueryBoundP_bind (hcoins _) fun _ _ => ?_
  refine isQueryBoundP_bind (hcoins _) fun _ _ => ?_
  refine isQueryBoundP_bind (hcoins _) fun _ _ => ?_
  refine isQueryBoundP_bind (reductionLift_hash _ (forgerTop_hash _ _ _ _ _)) fun _ _ => ?_
  refine isQueryBoundP_run_simulateQ_two (hq _) (hs _) ?_ ?_ ?_ ?_ false
  · rintro ((_ | _) | (_ | _)) h₁ h₂ <;> simp_all [IsTopForgerHash, IsTopForgerTop]
  · rintro ((_ | t) | (_ | _)) h₁ s' <;> simp only [IsTopForgerHash] at h₁
    simp only [topReductionImpl, StateT.run_lift]
    exact (isQueryBoundP_bind (m := 0)
      ((isQueryBoundP_query_iff (spec := (unifSpec + HashSpec) + Tsig.OperatorSpec C) _
        (.inl (.inr t)) 1).2 fun _ => Nat.one_pos) fun _ _ => isQueryBoundP_pure _ _ 0).mono
      (by omega)
  · rintro ((_ | _) | (_ | request)) h₂ s' <;> simp only [IsTopForgerTop] at h₂
    simp only [topReductionImpl, StateT.run_mk]
    exact (isQueryBoundP_bind (m := 0) (reductionLift_hash _ (simulatedTopAnswer_hash D _ _ request))
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  · rintro ((n | t) | (request | request)) h₁ h₂ s'
    · simp only [topReductionImpl, StateT.run_lift]
      exact (isQueryBoundP_bind (m := 0)
        ((isQueryBoundP_query_iff (spec := (unifSpec + HashSpec) + Tsig.OperatorSpec C) _
          (.inl (.inl n)) 0).2 fun h => h.elim) fun _ _ => isQueryBoundP_pure _ _ 0).mono
        (by omega)
    · exact absurd trivial h₁
    · cases request <;> simp only [topReductionImpl, StateT.run_lift]
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
      all_goals exact (isQueryBoundP_bind (m := 0) (hoperator _) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)
    · exact absurd trivial h₂

end Hash

/-! ## The requests of `dkgReductionTop` -/

section ReductionTop

/-- A round-1 or round-2 request of the forger of the signing game. -/
private def IsRoundRequest : (ForgerSpec C).Domain → Prop
  | .inr (.round1 ..) => True
  | .inr (.round2 ..) => True
  | _ => False

/-- A step of the forger of the signing game keeps its round requests as signing requests. -/
private theorem liftTable_sign {α : Type} (x : TableM C α) (n : ℕ)
    (h : ∀ u, IsQueryBoundP (x.run u) (IsRoundRequest (C := C)) n) (u : TableState C) :
    IsQueryBoundP ((liftTable x).run u) (IsTopForgerSignRequest HashSpec C) n := by
  simp only [liftTable, StateT.run_mk]
  refine isQueryBoundP_simulateQ_of_step _ (IsRoundRequest (C := C)) _ (fun t => ?_) _ n (h u)
  rcases t with t | request
  · exact (isQueryBoundP_query_iff (spec := TopForgerSpec C) _ (.inl t) _).2 fun h => h.elim
  · cases request <;> simp only [IsRoundRequest, ↓reduceIte, toTopForger]
    · exact (isQueryBoundP_query_iff (spec := TopForgerSpec C) _ (.inr (.inl _)) _).2
        fun h => h.elim
    · exact (isQueryBoundP_query_iff (spec := TopForgerSpec C) _ (.inr (.inl _)) _).2
        fun h => h.elim
    · exact (isQueryBoundP_query_iff (spec := TopForgerSpec C) _ (.inr (.inl _)) _).2
        fun _ => Nat.one_pos
    · exact (isQueryBoundP_query_iff (spec := TopForgerSpec C) _ (.inr (.inl _)) _).2
        fun _ => Nat.one_pos

/-- A step of the forger of the signing game makes no top request. -/
private theorem liftTable_top {α : Type} (x : TableM C α) (u : TableState C) :
    IsQueryBoundP ((liftTable x).run u) (IsTopForgerTop HashSpec C) 0 := by
  simp only [liftTable, StateT.run_mk]
  refine isQueryBoundP_simulateQ_of_step _ (fun _ => False) _ (fun t => ?_) _ 0
    (by convert Dkg.isQueryBoundP_false (x.run u))
  rcases t with t | request
  · exact (isQueryBoundP_query_iff (spec := TopForgerSpec C) _ (.inl t) _).2 fun h => h.elim
  · exact (isQueryBoundP_query_iff (spec := TopForgerSpec C) _ (.inr (.inl request)) _).2
      fun h => h.elim

private theorem liftSetup_round {α : Type} (x : SetupM C α) (u : TableState C) :
    IsQueryBoundP ((liftSetup x).run u) (IsRoundRequest (C := C)) 0 :=
  IsQueryBoundP.simulateQ_of_step (Dkg.isQueryBoundP_false _) (fun _ h => h.elim)
    fun t _ => (isQueryBoundP_query_iff (spec := ForgerSpec C) _ (.inl t) 0).2 fun h => h.elim

private theorem operatorCall_round (request : Tsig.Request C) (u : TableState C) :
    IsQueryBoundP ((operatorCall request).run u) (IsRoundRequest (C := C)) 1 :=
  (isQueryBoundP_bind (m := 0)
    ((isQueryBoundP_query_iff (spec := ForgerSpec C) _ (.inr request) 1).2 fun _ => Nat.one_pos)
    fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem treePhase_round (u : TableState C) :
    IsQueryBoundP ((treePhase (C := C)).run u) (IsRoundRequest (C := C)) 0 := by
  simp only [treePhase, StateT.run_bind, StateT.run_pure]
  have h := isQueryBoundP_run_mapM (q := IsRoundRequest (C := C))
    (fun b => (operatorCall (.tree b) : TableM C (Option (Tsig.BottomTree × Digest))))
    (fun _ => 0) (fun b u => (isQueryBoundP_bind (m := 0)
      ((isQueryBoundP_query_iff (spec := ForgerSpec C) _ (.inr (.tree b)) 0).2 fun h => h.elim)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)) (List.finRange (2 ^ LAYER_HEIGHT)) u
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_zero] at h
  exact (isQueryBoundP_bind h fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem forgerSignRequest_round (D : Coalition C) {σ : Type} (data : Dealt C)
    (s : CeremonyState C σ Unit) (request : Tsig.Request C) (u : TableState C) :
    IsQueryBoundP ((forgerSignRequest D data s request).run u) (IsRoundRequest (C := C)) 1 := by
  cases request <;> simp only [forgerSignRequest] <;> (try split) <;>
    first | exact operatorCall_round _ u | exact isQueryBoundP_pure _ _ _

private theorem topCall_sign (request : TopRequest C) (u : TableState C) :
    IsQueryBoundP ((topCall request).run u) (IsTopForgerSignRequest HashSpec C) 0 :=
  (isQueryBoundP_bind (m := 0)
    ((isQueryBoundP_query_iff (spec := TopForgerSpec C) _ (.inr (.inr request)) 0).2
      fun h => h.elim) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem topCall_top (request : TopRequest C) (u : TableState C) :
    IsQueryBoundP ((topCall request).run u) (IsTopForgerTop HashSpec C) 1 :=
  (isQueryBoundP_bind (m := 0)
    ((isQueryBoundP_query_iff (spec := TopForgerSpec C) _ (.inr (.inr request)) 1).2
      fun _ => Nat.one_pos) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem forgerTopRequest_bound (D : Coalition C) {σ : Type} (s : CeremonyState C σ Unit)
    {q : (TopForgerSpec C).Domain → Prop} [DecidablePred q] {c : ℕ}
    (hcall : ∀ request u, IsQueryBoundP ((topCall request).run u) q c)
    (request : TopRequest C) (u : TableState C) :
    IsQueryBoundP ((forgerTopRequest D s request).run u) q c := by
  cases request <;> simp only [forgerTopRequest] <;> split_ifs <;>
    first | exact hcall _ u | exact isQueryBoundP_pure _ _ _

private theorem run_lift_bound {σ α : Type} {q : (TopForgerSpec C).Domain → Prop} [DecidablePred q]
    {x : TopTableM C α} {n : ℕ} (h : ∀ u, IsQueryBoundP (x.run u) q n) (s : σ) (u : TableState C) :
    IsQueryBoundP (((StateT.lift x : StateT σ (TopTableM C) α).run s).run u) q n := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure]
  exact (isQueryBoundP_bind (h u) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

/-- Discarding the final state preserves the query bound. -/
theorem run'_run_bound {σ α : Type} {q : (TopForgerSpec C).Domain → Prop} [DecidablePred q]
    {x : StateT σ (TopTableM C) α} {s : σ} {u : TableState C} {n : ℕ}
    (h : IsQueryBoundP ((x.run s).run u) q n) : IsQueryBoundP ((x.run' s).run u) q n := by
  rw [StateT.run'_eq, StateT.run_map, isQueryBoundP_map_iff]
  exact h

/-- A handler with two states uses at most `c₁` counted queries for each query of the first class,
at most `c₂` for each query of the second class, and none for each other query. Then a program
with at most `n₁` and `n₂` queries of the two classes uses at most `n₁ * c₁ + n₂ * c₂`. -/
private theorem isQueryBoundP_run_run_simulateQ_costs {κ₀ κ₁ : Type} {sp₀ : OracleSpec κ₀}
    {sp₁ : OracleSpec κ₁} {σ τ α : Type}
    {p₁ p₂ : κ₀ → Prop} [DecidablePred p₁] [DecidablePred p₂] {q : κ₁ → Prop} [DecidablePred q]
    {impl : QueryImpl sp₀ (StateT σ (StateT τ (OracleComp sp₁)))} {oa : OracleComp sp₀ α}
    {n₁ n₂ c₁ c₂ : ℕ}
    (h₁ : IsQueryBoundP oa p₁ n₁) (h₂ : IsQueryBoundP oa p₂ n₂) (hdisjoint : ∀ t, p₁ t → ¬ p₂ t)
    (step₁ : ∀ t, p₁ t → ∀ s u, IsQueryBoundP (((impl t).run s).run u) q c₁)
    (step₂ : ∀ t, p₂ t → ∀ s u, IsQueryBoundP (((impl t).run s).run u) q c₂)
    (step₀ : ∀ t, ¬ p₁ t → ¬ p₂ t → ∀ s u, IsQueryBoundP (((impl t).run s).run u) q 0) (s : σ)
    (u : τ) :
    IsQueryBoundP (((simulateQ impl oa).run s).run u) q (n₁ * c₁ + n₂ * c₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ s u with
  | pure value => simp
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    rw [simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, id_eq]
    by_cases hp₁ : p₁ t
    · have hp₂ := hdisjoint t hp₁
      obtain ⟨k, rfl⟩ : ∃ k, n₁ = k + 1 := ⟨n₁ - 1, by have := h₁.1.resolve_left (not_not.mpr hp₁); omega⟩
      have hbound := isQueryBoundP_bind (step₁ t hp₁ s u) (fun output _ =>
        ih output.1.1 (n₁ := k) (n₂ := n₂) (by simpa [hp₁] using h₁.2 output.1.1)
          (by simpa [hp₂] using h₂.2 output.1.1) output.1.2 output.2)
      have : c₁ + (k * c₁ + n₂ * c₂) = (k + 1) * c₁ + n₂ * c₂ := by ring
      simpa only [this] using hbound
    · by_cases hp₂ : p₂ t
      · obtain ⟨k, rfl⟩ : ∃ k, n₂ = k + 1 :=
          ⟨n₂ - 1, by have := h₂.1.resolve_left (not_not.mpr hp₂); omega⟩
        have hbound := isQueryBoundP_bind (step₂ t hp₂ s u) (fun output _ =>
          ih output.1.1 (n₁ := n₁) (n₂ := k) (by simpa [hp₁] using h₁.2 output.1.1)
            (by simpa [hp₂] using h₂.2 output.1.1) output.1.2 output.2)
        have : c₂ + (n₁ * c₁ + k * c₂) = n₁ * c₁ + (k + 1) * c₂ := by ring
        simpa only [this] using hbound
      · simpa using isQueryBoundP_bind (step₀ t hp₁ hp₂ s u) (fun output _ =>
          ih output.1.1 (n₁ := n₁) (n₂ := n₂) (by simpa [hp₁] using h₁.2 output.1.1)
            (by simpa [hp₂] using h₂.2 output.1.1) output.1.2 output.2)

variable (w : ForgerWorld HashSpec C) (D : Coalition C) {E : Type} [Field E] [Algebra Bit E]
  (K : Constants C E) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- The oracles of `dkgReductionTop` make at most `a` requests of a class `q` for each request of
the forgery claim of the forger of the adversary, at most `c` for each of its top requests, and
none for each other query, when each piece does so. -/
private theorem forgerTopImpl_bound (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (A : DkgForger HashSpec C E)
    {q : (TopForgerSpec C).Domain → Prop} [DecidablePred q] (a c : ℕ)
    (hsetup : ∀ {β : Type} (x : SetupM C β) u, IsQueryBoundP ((liftTable (liftSetup x)).run u) q 0)
    (hsign : ∀ {σ : Type} (s : CeremonyState C σ Unit) request u,
      IsQueryBoundP ((liftTable (forgerSignRequest D data s request)).run u) q a)
    (hcall : ∀ request u, IsQueryBoundP ((topCall request).run u) q c) {α : Type}
    (oa : OracleComp ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C +
      TopSessionSpec C)) + StateSpec A.net.State)) α) (r s : ℕ)
    (hr : IsQueryBoundP oa (IsForgerRequest HashSpec C A.net.State) r)
    (hs : IsQueryBoundP oa (IsForgerTop HashSpec C A.net.State) s)
    (st : CeremonyState C A.net.State Unit) (u : TableState C) :
    IsQueryBoundP
      (((simulateQ (forgerTopImpl w D K circuits settings ceremonies data seeds keys A) oa).run st).run
        u) q (r * a + s * c) := by
  refine isQueryBoundP_run_run_simulateQ_costs
    (impl := forgerTopImpl w D K circuits settings ceremonies data seeds keys A)
    (p₁ := IsForgerRequest HashSpec C A.net.State) (p₂ := IsForgerTop HashSpec C A.net.State)
    (q := q) hr hs ?_ ?_ ?_ ?_ st u
  · rintro ((n | input) | ((tree | (request | request)) | (read | write))) h₁ h₂ <;>
      simp_all [IsForgerRequest, IsForgerTop]
  · rintro ((n | input) | ((tree | (request | request)) | (read | write))) ht st u
    · exact ht.elim
    · exact ht.elim
    · exact ht.elim
    · simp only [forgerTopImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact run_lift_bound (fun u => hsign st request u) st u
    · exact ht.elim
    · exact ht.elim
    · exact ht.elim
  · rintro ((n | input) | ((tree | (request | request)) | (read | write))) ht st u
    · exact ht.elim
    · exact ht.elim
    · exact ht.elim
    · exact ht.elim
    · simp only [forgerTopImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact run_lift_bound (fun u => forgerTopRequest_bound D st hcall request u) st u
    · exact ht.elim
    · exact ht.elim
  · rintro ((n | input) | ((tree | (request | request)) | (read | write))) h₁ h₂ st u
    · exact run_lift_bound (fun u => hsetup _ u) st u
    · exact run_lift_bound (fun u => hsetup _ u) st u
    · simp only [forgerTopImpl, StateT.run_mk]
      exact hsetup _ u
    · exact absurd trivial h₁
    · exact absurd trivial h₂
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

/-- `dkgReductionTop` makes at most `r * a + s * c` requests of a class `q`, when each piece does
so and the tree requests are not in `q`. -/
private theorem dkgReductionTopIn_bound (A : DkgForger HashSpec C E) (r s : ℕ)
    (hr : DkgForgerRequestBounded A r) (hs : DkgForgerTopBounded A s) (pub : TopPublic C)
    {q : (TopForgerSpec C).Domain → Prop} [DecidablePred q] (a c : ℕ)
    (htree : ∀ u, IsQueryBoundP ((liftTable (treePhase (C := C))).run u) q 0)
    (hsetup : ∀ {β : Type} (x : SetupM C β) u, IsQueryBoundP ((liftTable (liftSetup x)).run u) q 0)
    (hsign : ∀ (data : Dealt C) {σ : Type} (s : CeremonyState C σ Unit) request u,
      IsQueryBoundP ((liftTable (forgerSignRequest D data s request)).run u) q a)
    (hcall : ∀ request u, IsQueryBoundP ((topCall request).run u) q c) :
    IsQueryBoundP ((dkgReductionTopIn w D K circuits settings ceremonies A).main pub) q
      (r * a + s * c) := by
  classical
  simp only [dkgReductionTopIn, StateT.run'_eq, StateT.run_bind, isQueryBoundP_map_iff]
  refine (isQueryBoundP_bind (n := 0) (m := r * a + s * c) (htree _) fun y _ => ?_).mono
    (by omega)
  refine (isQueryBoundP_bind (n := 0) (m := r * a + s * c) (hsetup _ _) fun v _ => ?_).mono
    (by omega)
  obtain ⟨⟨data, seeds, keys, st⟩, u⟩ := v
  exact run'_run_bound (forgerTopImpl_bound w D K circuits settings ceremonies data seeds keys A a c
    hsetup (hsign data) hcall A.main r s hr hs st u)

/-- The signing requests of `dkgReductionTop` are at most the requests of the forgery claim of the
forger. -/
private theorem dkgReductionTopIn_sign (A : DkgForger HashSpec C E) (r s : ℕ)
    (hr : DkgForgerRequestBounded A r) (hs : DkgForgerTopBounded A s) (pub : TopPublic C) :
    IsQueryBoundP ((dkgReductionTopIn w D K circuits settings ceremonies A).main pub)
      (IsTopForgerSignRequest HashSpec C) r := by
  have h := dkgReductionTopIn_bound w D K circuits settings ceremonies A r s hr hs pub 1 0
    (fun u => liftTable_sign _ 0 treePhase_round u)
    (fun x u => liftTable_sign _ 0 (liftSetup_round x) u)
    (fun data _ s request u => liftTable_sign _ 1 (forgerSignRequest_round D data s request) u)
    topCall_sign
  simpa using h

/-- The top requests of `dkgReductionTop` are at most the top requests of the forger. -/
theorem dkgReductionTopIn_top (A : DkgForger HashSpec C E) (r s : ℕ)
    (hr : DkgForgerRequestBounded A r) (hs : DkgForgerTopBounded A s) (pub : TopPublic C) :
    IsQueryBoundP ((dkgReductionTopIn w D K circuits settings ceremonies A).main pub)
      (IsTopForgerTop HashSpec C) s := by
  have h := dkgReductionTopIn_bound w D K circuits settings ceremonies A r s hr hs pub 0 1
    (fun u => liftTable_top _ u) (fun x u => liftTable_top _ u)
    (fun _ _ _ _ u => liftTable_top _ u) topCall_top
  simpa using h

/-- **The request clause of `DkgSecurityPreservation`.** `dkgReduction A` makes at most
`r + dkgRequestOverhead` requests. -/
theorem dkgReduction_request (aes : Aes) (A : DkgForger HashSpec C E) (r s : ℕ)
    (hr : DkgForgerRequestBounded A r) (hs : DkgForgerTopBounded A s) (out : Tsig.PublicOutput) :
    IsQueryBoundP ((dkgReduction D K circuits settings ceremonies aes A).main out)
      (Tsig.IsAdversaryRequest HashSpec C) (r + dkgRequestOverhead C) := by
  have h := topReduction_request (Tsig.romHash C) D
    (dkgReductionTop D K circuits settings ceremonies aes A) r
    (fun pub => dkgReductionTopIn_sign (byteWorld aes) D K circuits settings ceremonies A r s hr hs
      pub) out
  unfold dkgRequestOverhead
  exact h.mono (by omega)

/-- The hash budget covers the forger's calls and the simulated ceremonies of `dkgReductionTop`.
-/
theorem dkgReduction_hash_of_top (aes : Aes) (A : DkgForger HashSpec C E) (q r s : ℕ)
    (hr : DkgForgerRequestBounded A r) (hs : DkgForgerTopBounded A s)
    (htop : ∀ pub, IsQueryBoundP ((dkgReductionTop D K circuits settings ceremonies aes A).main pub)
      (IsTopForgerHash HashSpec C) (q + ceremonies * genReductionCalls C))
    (out : Tsig.PublicOutput) :
    IsQueryBoundP ((dkgReduction D K circuits settings ceremonies aes A).main out)
      (Tsig.IsAdversaryHash HashSpec C) (q + dkgOverhead C ceremonies + s * topRequestCalls C) := by
  have h := topReduction_hash D (dkgReductionTop D K circuits settings ceremonies aes A)
    (q + ceremonies * genReductionCalls C) s htop
    (fun pub => dkgReductionTopIn_top (byteWorld aes) D K circuits settings ceremonies A r s hr hs
      pub) out
  unfold dkgOverhead
  exact h.mono (by omega)

end ReductionTop

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

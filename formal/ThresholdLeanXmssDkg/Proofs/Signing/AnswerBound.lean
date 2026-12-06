module

public import ThresholdLeanXmssDkg.Proofs.Signing.Contracts
public import ThresholdLeanXmssDkg.Proofs.Signing.Budget

/-!
# Hash budget for a signing answer

The bound counts public hash calls and the calls that implement the keyed oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-- A hash call or a key call of a keyed oracle. Each costs one hash call on the byte oracle. -/
def IsKeyedCall : ((unifSpec + hs) + KeySpec C).Domain → Prop
  | .inl (.inr _) => True
  | .inr _ => True
  | .inl (.inl _) => False

/-- The query tag distinguishes counted key and hash calls from coins. -/
instance : DecidablePred (IsKeyedCall (hs := hs) (C := C)) := fun t => by
  rcases t with (_ | _) | _ <;> simp only [IsKeyedCall] <;> infer_instance

/-- One call of `keyImpl` on the byte oracle costs one hash call if it is a hash call or a key
call, and none otherwise. -/
private theorem isQueryBoundP_keyImpl (aes : Aes) (held : Held C) (t : ((unifSpec + HashSpec) + KeySpec C).Domain) :
    IsQueryBoundP (keyImpl (romHash C aes).toHash held t) (IsNetHash HashSpec)
      (if IsKeyedCall t then 1 else 0) := by
  rcases t with (k | x) | (⟨i, T, x⟩ | ⟨i, j, x, message, J⟩)
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · show IsQueryBoundP _ _ 1
    simp only [keyImpl]
    split
    · rw [romHash_prf_eq]
      exact isQueryBoundP_map_of _
        ((isQueryBoundP_query_iff (spec := unifSpec + HashSpec) (IsNetHash HashSpec) (Sum.inr _) 1).2
          fun _ => Nat.one_pos)
    · exact isQueryBoundP_pure _ _ _
  · show IsQueryBoundP _ _ 1
    simp only [keyImpl]
    split
    · rw [romHash_mask_eq]
      exact isQueryBoundP_map_of _
        ((isQueryBoundP_query_iff (spec := unifSpec + HashSpec) (IsNetHash HashSpec) (Sum.inr _) 1).2
          fun _ => Nat.one_pos)
    · exact isQueryBoundP_pure _ _ _

/-- The key calls on the byte oracle cost one hash call each. -/
theorem isQueryBoundP_simulateQ_keyImpl (aes : Aes) (held : Held C) {α : Type}
    (oa : KeyM HashSpec C α) :
    ∀ n, IsQueryBoundP oa (IsKeyedCall (hs := HashSpec)) n →
      IsQueryBoundP (simulateQ (keyImpl (romHash C aes).toHash held) oa) (IsNetHash HashSpec) n := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun _ _ => isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro n h
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_query_bind]
    refine (isQueryBoundP_bind (isQueryBoundP_keyImpl aes held t) fun u _ =>
      ih u _ (h.2 u)).mono ?_
    by_cases hp : IsKeyedCall t
    · have := h.1.resolve_left (not_not.2 hp)
      simp only [hp, ite_true]
      omega
    · simp [hp]

/-! ## The parts of an answer in the monad of a keyed oracle -/

section Parts

variable (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4)
  (hlanes : ∀ x, IsQueryBoundP (lanes x) (IsNetHash hs) 1)

private theorem isQueryBoundP_lift_of {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    ∀ n, IsQueryBoundP oa (IsNetHash hs) n →
      IsQueryBoundP (KeyM.lift (C := C) oa) (IsKeyedCall (hs := hs)) n := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun _ _ => isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro n h
    rw [isQueryBoundP_query_bind_iff] at h
    have e : KeyM.lift (C := C) (liftM ((unifSpec + hs).query t) >>= k) =
        liftM (((unifSpec + hs) + KeySpec C).query (.inl t)) >>= fun u => KeyM.lift (k u) := by
      simp only [KeyM.lift, liftComp_bind, liftComp_query]
      rcases t with m | x <;> rfl
    rw [e, isQueryBoundP_query_bind_iff]
    rcases t with m | x
    · exact ⟨Or.inl id, fun u => ih u _ (h.2 u)⟩
    · exact ⟨Or.inr (h.1.resolve_left (not_not.2 trivial)), fun u => ih u _ (h.2 u)⟩

private theorem isQueryBoundP_keyPrf (i : C.Party) (T : C.Term) (x : Tsig.Point) :
    IsQueryBoundP (keyPrf (hs := hs) i T x) (IsKeyedCall (hs := hs)) 1 :=
  (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

private theorem isQueryBoundP_keyF (D : Coalition C) (pub : HeldPublic C) (x : Tsig.Point) :
    IsQueryBoundP (keyF (hs := hs) D pub x) (IsKeyedCall (hs := hs)) C.terms.length := by
  unfold keyF
  refine (isQueryBoundP_bind (m := 0) (isQueryBoundP_mapM_one _ (fun T => ?_) C.terms)
    fun _ _ => isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (Nat.add_zero _).le
  split
  · exact isQueryBoundP_keyPrf _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- The part of a quorum operator costs at most one call per term and one mask per operator. -/
theorem isQueryBoundP_keyedEval (i : C.Party) (J : C.Quorum) (x : Tsig.Point) (message : Message) :
    IsQueryBoundP (keyedEval (hs := hs) i J x message) (IsKeyedCall (hs := hs))
      (C.terms.length + C.n) := by
  unfold keyedEval
  refine (isQueryBoundP_bind (isQueryBoundP_mapM_one _ (fun T => ?_) _) fun _ _ =>
      isQueryBoundP_bind (m := 0) (isQueryBoundP_mapM_one _ (fun j => ?_) _) fun _ _ =>
        isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono ?_
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  simp only [Nat.add_zero]
  exact Nat.add_le_add (List.length_filter_le _ _)
    ((List.length_filter_le _ _).trans (by simp [Committee.parties]))

include hlanes in
/-- Lifting the lane hash to the keyed oracle preserves its single-query bound. -/
theorem isQueryBoundP_liftLanes (x : Array UInt64) :
    IsQueryBoundP (KeyM.lift (C := C) (lanes x)) (IsKeyedCall (hs := hs)) 1 :=
  isQueryBoundP_lift_of _ _ (hlanes x)

include hlanes in
private theorem isQueryBoundP_prfFrom (prf : Tsig.Point → KeyM hs C Digest) (k : ℕ)
    (hprf : ∀ x, IsQueryBoundP (prf x) (IsKeyedCall (hs := hs)) k) (publicParam : PublicParam)
    (address : Address) (suffix : Array UInt64) :
    IsQueryBoundP (prfFrom (fun x => KeyM.lift (lanes x)) prf publicParam address suffix)
      (IsKeyedCall (hs := hs)) (2 * k + 1) := by
  cases address <;> simp only [prfFrom]
  · exact (isQueryBoundP_bind (hprf _) fun _ _ => isQueryBoundP_bind (m := 0) (hprf _) fun _ _ =>
      isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (by omega)
  all_goals first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_bind (hprf _) fun _ _ =>
        isQueryBoundP_liftLanes lanes hlanes _).mono (by omega)

include hlanes in
private theorem isQueryBoundP_chains (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (x : Vector (Fin CHAIN_LENGTH) V) (starts : Vector Digest V) :
    IsQueryBoundP (ofFnInOrder V fun i => chain (fun y => KeyM.lift (C := C) (lanes y)) publicParam
      layer e i 0 x[i] (by simp) starts[i]) (IsKeyedCall (hs := hs)) (V * 3) :=
  isQueryBoundP_ofFnInOrder V _ fun i =>
    (isQueryBoundP_xmssChain (isQueryBoundP_liftLanes lanes hlanes) _ _ _ _ _ _ _ _).mono
      (by have := x[i].isLt; simp only [CHAIN_LENGTH] at this; omega)

include hlanes in
private theorem isQueryBoundP_otsSign_of (prf : SeedPrf (KeyM hs C)) (k : ℕ)
    (hprf : ∀ publicParam address suffix, IsQueryBoundP (prf publicParam address suffix)
      (IsKeyedCall (hs := hs)) k)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (otsSign (fun x => KeyM.lift (lanes x)) publicParam prf layer e msg)
      (IsKeyedCall (hs := hs)) (k + MAX_RANDOMIZER_TRIALS + (V / 2 * k + V * 3)) := by
  unfold otsSign Internal.otsSignTrials randomizerBase
  refine (isQueryBoundP_bind (m := MAX_RANDOMIZER_TRIALS + (V / 2 * k + V * 3))
    (isQueryBoundP_bind (m := 0) (hprf _ _ _) fun _ _ =>
      isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0) fun base _ =>
      isQueryBoundP_bind (m := V / 2 * k + V * 3)
        (isQueryBoundP_findCodeword (isQueryBoundP_liftLanes lanes hlanes) _ _ _ _ _ _ _)
        fun found _ => ?_).mono (by omega)
  rcases found with _ | ⟨rho, x⟩
  · exact isQueryBoundP_pure _ _ _
  · refine (isQueryBoundP_bind (isQueryBoundP_bind (m := 0)
      (isQueryBoundP_ofFnInOrder (V / 2) _ fun j => hprf _ _ _) fun _ _ =>
        isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0) fun starts _ =>
      isQueryBoundP_bind (m := 0) (isQueryBoundP_chains lanes hlanes _ _ _ x starts) fun _ _ =>
        isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (by omega)

include hlanes in
private theorem isQueryBoundP_treePath (publicParam : PublicParam) (layer : Layer)
    (ends : ℕ → Vector Digest V) (e : ℕ) :
    IsQueryBoundP (Tsig.treePath (publicStepHash lanes) publicParam layer ends e)
      (IsKeyedCall (hs := hs) (C := C)) (2 * 2 ^ LAYER_HEIGHT) := by
  unfold Tsig.treePath Merkle.path
  rw [isQueryBoundP_iff_isChargeBound]
  refine (Merkle.isChargeBound_siblings (L := 1) (h := 1) (fun j => ?_) (fun q a b => ?_) ⟨0, e⟩
    LAYER_HEIGHT).mono ?_
  · rw [← isQueryBoundP_iff_isChargeBound]
    exact isQueryBoundP_th (isQueryBoundP_liftLanes lanes hlanes) _ _ _
  · rw [← isQueryBoundP_iff_isChargeBound]
    exact isQueryBoundP_th (isQueryBoundP_liftLanes lanes hlanes) _ _ _
  · simp only [Nat.zero_add, pow_zero]
    omega

include hlanes in
private theorem isQueryBoundP_signCodeword (publicParam : PublicParam) (c : Digest) (e : UInt32)
    (message : Message) (ρ : Digest) :
    IsQueryBoundP (Tsig.signCodeword (publicStepHash lanes) publicParam c e message ρ)
      (IsKeyedCall (hs := hs) (C := C)) (MAX_RANDOMIZER_TRIALS + 2) := by
  unfold Tsig.signCodeword Tsig.commitment
  refine (isQueryBoundP_bind (m := MAX_RANDOMIZER_TRIALS + 1) (isQueryBoundP_bind (m := 0)
    (isQueryBoundP_liftLanes lanes hlanes _) fun _ _ =>
      isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0) fun v _ => ?_).mono (by omega)
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  · exact (isQueryBoundP_bind (isQueryBoundP_liftLanes lanes hlanes _) fun _ _ =>
      isQueryBoundP_findCodeword (isQueryBoundP_liftLanes lanes hlanes) _ _ _ _ _ _ _).mono
        (by omega)

include hlanes in
private theorem isQueryBoundP_topSignFrom (prf : Tsig.Point → KeyM hs C Digest) (k : ℕ)
    (hprf : ∀ x, IsQueryBoundP (prf x) (IsKeyedCall (hs := hs)) k) (publicParam : PublicParam)
    (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT)) (root : Digest) :
    IsQueryBoundP (topSignFrom (fun x => KeyM.lift (lanes x)) prf publicParam top b root)
      (IsKeyedCall (hs := hs)) (k + 2 + MAX_RANDOMIZER_TRIALS + V * k) := by
  unfold topSignFrom
  refine (isQueryBoundP_bind (m := 2 + MAX_RANDOMIZER_TRIALS + V * k) (hprf _) fun ρ _ => ?_).mono
    (by omega)
  dsimp only
  refine (isQueryBoundP_bind (m := 1 + MAX_RANDOMIZER_TRIALS + V * k)
    (isQueryBoundP_liftLanes lanes hlanes _) fun c _ => ?_).mono (by omega)
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  · refine (isQueryBoundP_bind (m := MAX_RANDOMIZER_TRIALS + V * k)
      (isQueryBoundP_liftLanes lanes hlanes _) fun w _ => ?_).mono (by omega)
    refine (isQueryBoundP_bind (m := V * k)
      (isQueryBoundP_findCodeword (isQueryBoundP_liftLanes lanes hlanes) _ _ _ _ _ _ _)
      fun found _ => ?_).mono (by omega)
    rcases found with _ | ⟨randomizer, x⟩
    · exact isQueryBoundP_pure _ _ _
    · exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_ofFnInOrder V _ fun l => hprf _)
        fun _ _ => isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (by omega)

include hlanes in
private theorem isQueryBoundP_keyedRound2 (i : C.Party) (J : C.Quorum) (publicParam : PublicParam)
    (c : Digest) (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) :
    IsQueryBoundP (keyedRound2 lanes i J publicParam c leafIndex message parts)
      (IsKeyedCall (hs := hs) (C := C))
      (C.terms.length + C.n + (MAX_RANDOMIZER_TRIALS + 2 + V * (C.terms.length + C.n))) := by
  unfold keyedRound2
  refine isQueryBoundP_bind (isQueryBoundP_keyedEval _ _ _ _) fun own _ =>
    isQueryBoundP_bind (isQueryBoundP_signCodeword lanes hlanes _ _ _ _ _) fun found _ => ?_
  rcases found with _ | ⟨_, x⟩
  · exact isQueryBoundP_pure _ _ _
  · refine (isQueryBoundP_bind (m := 0)
      (isQueryBoundP_ofFnInOrder (n := C.terms.length + C.n) V _ fun l => ?_) fun _ _ =>
      isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (by omega)
    split_ifs
    · exact isQueryBoundP_map_of _ (isQueryBoundP_keyedEval _ _ _ _)
    · exact isQueryBoundP_pure _ _ _

/-- The hash calls of the first build of a bottom tree. -/
def bottomCalls (C : Committee) : ℕ :=
  C.terms.length + 2 + MAX_RANDOMIZER_TRIALS + V * C.terms.length + C.terms.length +
    2 * 2 ^ LAYER_HEIGHT

include hlanes in
/-- Reading or building a bottom tree fits the bottom tree call budget. -/
theorem isQueryBoundP_signBottomOnce (D : Coalition C) (pub : HeldPublic C) (st : SignState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    IsQueryBoundP (signBottomOnce lanes D pub st b) (IsKeyedCall (hs := hs) (C := C))
      (bottomCalls C) := by
  unfold signBottomOnce
  split
  · exact isQueryBoundP_pure _ _ _
  · split
    · refine (isQueryBoundP_bind (m := C.terms.length + 2 * 2 ^ LAYER_HEIGHT)
        (isQueryBoundP_topSignFrom lanes hlanes _ _ (isQueryBoundP_keyF D pub) _ _ _ _)
        fun signature _ => ?_).mono (by unfold bottomCalls; omega)
      dsimp only
      rcases signature with _ | ⟨randomizer, chainValues⟩
      · simp only [pure_bind]
        exact isQueryBoundP_pure _ _ _
      · refine (isQueryBoundP_bind (isQueryBoundP_keyF D pub _) fun _ _ =>
          isQueryBoundP_bind (m := 0) (isQueryBoundP_treePath lanes hlanes _ _ _ _) fun _ _ =>
            ?_).mono (by omega)
        simp only [pure_bind]
        exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

/-- A request pays for building a bottom tree and answering a second-round query from one
operator. -/
def roundCalls (C : Committee) : ℕ :=
  bottomCalls C + (C.terms.length + C.n + (MAX_RANDOMIZER_TRIALS + 2 + V * (C.terms.length + C.n)))

include hlanes in
/-- Each operator request fits the signing round budget. -/
theorem isQueryBoundP_signRequestAnswer (D : Coalition C) (pub : HeldPublic C) (st : SignState C)
    (request : Tsig.Request C) :
    IsQueryBoundP (signRequestAnswer lanes D pub st request) (IsKeyedCall (hs := hs) (C := C))
      (roundCalls C) := by
  cases request with
  | corrupt i => exact isQueryBoundP_pure _ _ _
  | tree b =>
    exact (isQueryBoundP_signBottomOnce lanes hlanes D pub st b).mono (by unfold roundCalls; omega)
  | round1 i J leafIndex message =>
    simp only [signRequestAnswer]
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_keyedEval _ _ _ _) fun _ _ =>
        isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono
          (by unfold roundCalls; omega)
  | round2 i J leafIndex message parts =>
    simp only [signRequestAnswer]
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · split
      · exact isQueryBoundP_pure _ _ _
      · refine (isQueryBoundP_bind
          (m := C.terms.length + C.n + (MAX_RANDOMIZER_TRIALS + 2 + V * (C.terms.length + C.n)))
          (isQueryBoundP_signBottomOnce lanes hlanes D pub st _) fun found _ => ?_).mono
            (by unfold roundCalls; omega)
        obtain ⟨tree, st'⟩ := found
        dsimp only
        rcases tree with _ | ⟨tree, _⟩
        · exact isQueryBoundP_pure _ _ _
        · exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_keyedRound2 lanes hlanes _ _ _ _ _ _ _)
            fun _ _ => isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (by omega)

/-- The forgery test pays for verification, a bottom tree, the honest one-time signature and its
path. -/
def testCalls (C : Committee) : ℕ :=
  172 + bottomCalls C + (2 * C.terms.length + 1 + MAX_RANDOMIZER_TRIALS +
    (V / 2 * (2 * C.terms.length + 1) + V * 3)) + 2 * 2 ^ LAYER_HEIGHT

include hlanes in
/-- Computing the forgery test fits the test budget. -/
theorem isQueryBoundP_signTest (D : Coalition C) (pub : HeldPublic C) (st : SignState C)
    (forgery : Tsig.Forgery) :
    IsQueryBoundP (signTest lanes D pub st forgery) (IsKeyedCall (hs := hs) (C := C))
      (testCalls C) := by
  unfold signTest
  split
  · refine (isQueryBoundP_bind (m := bottomCalls C + (2 * C.terms.length + 1 +
      MAX_RANDOMIZER_TRIALS + (V / 2 * (2 * C.terms.length + 1) + V * 3)) + 2 * 2 ^ LAYER_HEIGHT)
      (isQueryBoundP_lift_of _ 172 (isQueryBoundP_verifyWith hlanes _ _ _))
      fun verified _ => ?_).mono (by unfold testCalls; omega)
    dsimp only
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · refine (isQueryBoundP_bind (m := 2 * C.terms.length + 1 + MAX_RANDOMIZER_TRIALS +
        (V / 2 * (2 * C.terms.length + 1) + V * 3) + 2 * 2 ^ LAYER_HEIGHT)
        (isQueryBoundP_signBottomOnce lanes hlanes D pub st _) fun found _ => ?_).mono (by omega)
      obtain ⟨tree, st'⟩ := found
      dsimp only
      rcases tree with _ | ⟨tree, _⟩
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind (isQueryBoundP_otsSign_of lanes hlanes _ _
          (isQueryBoundP_prfFrom lanes hlanes _ _ (isQueryBoundP_keyF D pub)) _ _ _ _)
            fun ots _ => ?_
        rcases ots with _ | ⟨randomizer, chainValues⟩
        · exact isQueryBoundP_pure _ _ _
        · exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_treePath lanes hlanes _ _ _ _)
            fun _ _ => isQueryBoundP_pure (IsKeyedCall (hs := hs) (C := C)) _ 0).mono (by omega)
  · exact isQueryBoundP_pure _ _ _

end Parts

/-! ## The bound of one answer -/

/-- The signing answer budget covers an operator request. -/
theorem roundCalls_le : roundCalls C ≤ signAnswerCalls C := by
  have hM : MAX_RANDOMIZER_TRIALS = 2 ^ 32 := by unfold MAX_RANDOMIZER_TRIALS; rfl
  have hL : LAYER_HEIGHT = 16 := by unfold LAYER_HEIGHT; rfl
  unfold roundCalls bottomCalls signAnswerCalls
  rw [terms_length_eq, hM, hL]
  simp only [V]
  omega

/-- The signing answer budget covers the forgery test. -/
theorem testCalls_le : testCalls C ≤ signAnswerCalls C := by
  have hM : MAX_RANDOMIZER_TRIALS = 2 ^ 32 := by unfold MAX_RANDOMIZER_TRIALS; rfl
  have hL : LAYER_HEIGHT = 16 := by unfold LAYER_HEIGHT; rfl
  unfold testCalls bottomCalls signAnswerCalls
  rw [terms_length_eq, hM, hL]
  simp only [V]
  omega

/-- A lane hash encodes its input for a single byte query. -/
theorem isQueryBoundP_romHash_lanes (aes : Aes) (x : Array UInt64) :
    IsQueryBoundP ((romHash C aes).toHash.lanes x) (IsNetHash HashSpec) 1 := by
  rw [show (romHash C aes).toHash.lanes x = (romHash C aes).lanes x from rfl, romHash_lanes_eq]
  exact isQueryBoundP_map_of _
    ((isQueryBoundP_query_iff (spec := unifSpec + HashSpec) (IsNetHash HashSpec) (Sum.inr _) 1).2
      fun _ => Nat.one_pos)

end ThresholdLeanXmss.Dkg.TreeGeneration

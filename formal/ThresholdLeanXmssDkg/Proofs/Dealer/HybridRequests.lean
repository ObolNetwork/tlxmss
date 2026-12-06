module

public import ThresholdLeanXmssDkg.Proofs.Dealer.HybridGame

/-!
# Shared state for signing requests in the dealer hybrid

The guarded dealer and the oracle on held keys use related signing states and logs. Their tree
requests build missing bottom trees on demand.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

section Guards

variable {ι : Type} {hs : OracleSpec ι}

/-- The forger's signing and top-session requests to the honest operators. -/
abbrev RequestSpec (C : Committee) := Tsig.OperatorSpec C + TopSessionSpec C

/-- **Signing state in the hybrid game**. It contains the state of `signAux` and the game log. -/
abbrev SignSide (C : Committee) := SignState C × QueryLog (Tsig.OperatorSpec C)

/-- **Dealer state in the hybrid game**. It contains the dealer's signing state and the game
log. -/
abbrev DealerSide (C : Committee) := Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)

/-- The dealer handles a signing request only if the required data are held. The guard refuses
corruptions. -/
def requestGuard (D : Coalition C) (pub : HeldPublic C) : Tsig.Request C → Prop
  | .corrupt _ => False
  | .tree b => (heldParam D pub).isSome ∧ (heldTree D pub .top).isSome ∧
      (heldTree D pub (.bottom b)).isSome
  | .round1 i _ _ _ => (pub.publicParam i).isSome
  | .round2 i _ leafIndex _ _ => (pub.publicParam i).isSome ∧ (heldParam D pub).isSome ∧
      (heldTree D pub .top).isSome ∧ (heldTree D pub (.bottom (Tsig.treeOf leafIndex))).isSome

/-- The guard of `forgerTopRequest`. -/
def topGuard (D : Coalition C) (pub : HeldPublic C) : TopRequest C → Prop
  | .round1 i _ b => (pub.publicParam i).isSome ∧ (heldParam D pub).isSome ∧
      (heldTree D pub .top).isSome ∧ (heldTree D pub (.bottom b)).isSome
  | .round2 i _ b _ => (pub.publicParam i).isSome ∧ (heldParam D pub).isSome ∧
      (heldTree D pub .top).isSome ∧ (heldTree D pub (.bottom b)).isSome

/-- No answer to a request of the forgery claim. -/
def noAnswer : (request : Tsig.Request C) → Tsig.OperatorSpec C request
  | .corrupt _ => none
  | .tree _ => none
  | .round1 .. => none
  | .round2 .. => none

/-- No answer to a request of a top session. -/
def noTopAnswer : (request : TopRequest C) → TopSessionSpec C request
  | .round1 .. => none
  | .round2 .. => none

/-- The game appends the request and its answer when the request passes its guard. -/
def gameLogAfter (D : Coalition C) (pub : HeldPublic C) (log : QueryLog (Tsig.OperatorSpec C))
    (request : Tsig.Request C) (answer : Tsig.OperatorSpec C request) :
    QueryLog (Tsig.OperatorSpec C) :=
  if requestGuard D pub request then log ++ [⟨request, answer⟩] else log

/-- The state of the hybrid game on the side of the dealer from the state on the side of
`signAux`. -/
def hybridStateOf (stD : Tsig.SignerState C) (s : SignSide C) : DealerSide C :=
  (dealerStateOf stD s.1, s.2)

/-- Appending a refusal to the log releases no additional operator. -/
theorem signersAt_append_noAnswer (log : QueryLog (Tsig.OperatorSpec C)) (request : Tsig.Request C)
    (leafIndex : LeafIndex) (message : Message) :
    Tsig.signersAt (log ++ [⟨request, noAnswer request⟩]) leafIndex message =
      Tsig.signersAt log leafIndex message := by
  cases request <;> simp [Tsig.signersAt, Tsig.signerOf, noAnswer, List.filterMap_append]

/-- A tree that `signAux` keeps is a held tree. -/
def CachedHeld (D : Coalition C) (pub : HeldPublic C) (st : SignState C) : Prop :=
  ∀ b, (st.trees b).isSome → (heldTree D pub (.bottom b)).isSome

end Guards

section Programs

variable {ι : Type} {hs : OracleSpec ι} (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4)
  (D : Coalition C) (pub : HeldPublic C)

private theorem support_signBottomOnce (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    ∀ x ∈ support (signBottomOnce lanes D pub st b), x.2.log = st.log ∧
      ∀ b', (x.2.trees b').isSome → (st.trees b').isSome ∨ (heldTree D pub (.bottom b')).isSome := by
  intro x hx
  rcases hst : st.trees b with _ | tree
  · rcases hp : heldParam D pub with _ | publicParam <;>
      rcases ht : heldTree D pub .top with _ | top <;>
      rcases hb : heldTree D pub (.bottom b) with _ | gen <;>
      simp only [signBottomOnce, hst, hp, ht, hb, support_pure, Set.mem_singleton_iff] at hx <;>
      try (subst hx; exact ⟨rfl, fun b' h => Or.inl h⟩)
    have final : ∀ tree : Option (Tsig.BottomTree × Digest),
        x = (tree, { st with trees := Function.update st.trees b (some tree) }) →
        x.2.log = st.log ∧ ∀ b', (x.2.trees b').isSome →
          (st.trees b').isSome ∨ (heldTree D pub (.bottom b')).isSome := by
      rintro tree rfl
      refine ⟨rfl, fun b' h => ?_⟩
      by_cases e : b' = b
      · subst e
        exact Or.inr (by simp [hb])
      · simp only [ne_eq, e, not_false_eq_true, Function.update_of_ne] at h
        exact Or.inl h
    obtain ⟨sig, -, hx⟩ := (mem_support_bind_iff _ _ _).1 hx
    rcases sig with _ | ⟨randomizer, chainValues⟩
    · simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hx
      exact final _ hx
    · simp only [pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
      obtain ⟨_, -, _, -, hx⟩ := hx
      exact final _ hx
  · simp only [signBottomOnce, hst, support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, fun b' h => Or.inl h⟩

private theorem signBottomOnce_of_not_held (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (cached : CachedHeld D pub st) (heldBottom : heldTree D pub (.bottom b) = none) :
    signBottomOnce lanes D pub st b = pure (none, st) := by
  have miss : st.trees b = none := by
    rcases h : st.trees b with _ | tree
    · rfl
    · have := cached b (by simp [h])
      simp [heldBottom] at this
  rcases hp : heldParam D pub with _ | publicParam <;>
    rcases ht : heldTree D pub .top with _ | top <;>
    simp [signBottomOnce, miss, hp, ht, heldBottom]

private theorem keepState {α : Type} (st : SignState C) (P : Fin (2 ^ LAYER_HEIGHT) → Prop)
    (y : α × SignState C) (h : y.2 = st) :
    y.2.log = st.log ∧ ∀ b', (y.2.trees b').isSome → (st.trees b').isSome ∨ P b' := by
  rw [h]
  exact ⟨rfl, fun b' h' => Or.inl h'⟩

/-- A signing answer preserves the stored log and can cache only a previously cached or held
bottom tree. -/
theorem support_signRequestAnswer (st : SignState C) (request : Tsig.Request C) :
    ∀ x ∈ support (signRequestAnswer lanes D pub st request), x.2.log = st.log ∧
      ∀ b', (x.2.trees b').isSome → (st.trees b').isSome ∨ (heldTree D pub (.bottom b')).isSome := by
  intro x hx
  have trivial_ := fun {α : Type} (y : α × SignState C) (h : y.2 = st) =>
    keepState st (fun b' => (heldTree D pub (.bottom b')).isSome) y h
  cases request with
  | corrupt i =>
    simp only [signRequestAnswer, support_pure, Set.mem_singleton_iff] at hx
    exact trivial_ x (by rw [hx])
  | tree b => exact support_signBottomOnce lanes D pub st b x hx
  | round1 i J leafIndex message =>
    simp only [signRequestAnswer] at hx
    split_ifs at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx
      exact trivial_ x (by rw [hx])
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
      obtain ⟨_, -, rfl⟩ := hx
      exact ⟨rfl, fun b' h => Or.inl h⟩
  | round2 i J leafIndex message parts =>
    simp only [signRequestAnswer] at hx
    split_ifs at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx
      exact trivial_ x (by rw [hx])
    · rcases hp : pub.publicParam i with _ | publicParam
      · simp only [hp, support_pure, Set.mem_singleton_iff] at hx
        exact trivial_ x (by rw [hx])
      · simp only [hp, support_bind, Set.mem_iUnion] at hx
        obtain ⟨y, hy, hx⟩ := hx
        have hy' := support_signBottomOnce lanes D pub st _ y hy
        rcases y with ⟨_ | ⟨tree, ρ⟩, st'⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hx
          subst hx
          exact hy'
        · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
          obtain ⟨_, -, rfl⟩ := hx
          exact hy'

/-- A top-session answer preserves the stored log and can cache only a previously cached or
held bottom tree. -/
theorem support_topRequestAnswer (st : SignState C) (request : TopRequest C) :
    ∀ x ∈ support (topRequestAnswer lanes D pub st request), x.2.log = st.log ∧
      ∀ b', (x.2.trees b').isSome → (st.trees b').isSome ∨ (heldTree D pub (.bottom b')).isSome := by
  intro x hx
  have trivial_ := fun {α : Type} (y : α × SignState C) (h : y.2 = st) =>
    keepState st (fun b' => (heldTree D pub (.bottom b')).isSome) y h
  cases request with
  | round1 i J b =>
    simp only [topRequestAnswer] at hx
    split_ifs at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx
      exact trivial_ x (by rw [hx])
    · simp only [support_bind, Set.mem_iUnion] at hx
      obtain ⟨y, hy, hx⟩ := hx
      have hy' := support_signBottomOnce lanes D pub st _ y hy
      rcases y with ⟨_ | ⟨tree, ρ⟩, st'⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact hy'
      · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
        obtain ⟨_, -, rfl⟩ := hx
        exact hy'
  | round2 i J b parts =>
    simp only [topRequestAnswer] at hx
    split_ifs at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx
      exact trivial_ x (by rw [hx])
    · rcases hp : pub.publicParam i with _ | publicParam <;>
        rcases ht : heldTree D pub .top with _ | top <;>
        simp only [hp, ht, support_pure, Set.mem_singleton_iff] at hx <;>
        try exact trivial_ x (by rw [hx])
      simp only [support_bind, Set.mem_iUnion] at hx
      obtain ⟨y, hy, hx⟩ := hx
      have hy' := support_signBottomOnce lanes D pub st _ y hy
      rcases y with ⟨_ | ⟨tree, ρ⟩, st'⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact hy'
      · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
        obtain ⟨_, -, rfl⟩ := hx
        exact hy'

variable {pub}

/-- A request that fails its guard gets no answer from `signAux` and keeps its state, when the
parameter and the top tree are held. -/
theorem signRequestAnswer_of_not_guard (st : SignState C) (request : Tsig.Request C)
    (cached : CachedHeld D pub st) (param : (heldParam D pub).isSome)
    (top : (heldTree D pub .top).isSome) (guard : ¬ requestGuard D pub request) :
    signRequestAnswer lanes D pub st request = pure (noAnswer request, st) := by
  cases request with
  | corrupt i => rfl
  | tree b =>
    have hb : heldTree D pub (.bottom b) = none := by
      simp only [requestGuard, param, top, true_and, Option.isSome_iff_ne_none, ne_eq,
        not_not] at guard
      exact guard
    exact signBottomOnce_of_not_held lanes D pub st b cached hb
  | round1 i J leafIndex message =>
    have hp : pub.publicParam i = none := by
      simpa [requestGuard, Option.isSome_iff_ne_none] using guard
    simp [signRequestAnswer, hp, noAnswer]
  | round2 i J leafIndex message parts =>
    simp only [signRequestAnswer]
    split_ifs
    · rfl
    · rcases hp : pub.publicParam i with _ | publicParam
      · rfl
      · have hb : heldTree D pub (.bottom (Tsig.treeOf leafIndex)) = none := by
          simpa [requestGuard, hp, param, top, Option.isSome_iff_ne_none] using guard
        simp [signBottomOnce_of_not_held lanes D pub st _ cached hb, noAnswer]

/-- A top request that fails its guard gets no answer from `signAux` and keeps its state, when the
parameter and the top tree are held. -/
theorem topRequestAnswer_of_not_guard (st : SignState C) (request : TopRequest C)
    (cached : CachedHeld D pub st) (param : (heldParam D pub).isSome)
    (top : (heldTree D pub .top).isSome) (guard : ¬ topGuard D pub request) :
    topRequestAnswer lanes D pub st request = pure (noTopAnswer request, st) := by
  cases request with
  | round1 i J b =>
    simp only [topRequestAnswer]
    split_ifs with hc
    · rfl
    · have hp : (pub.publicParam i).isSome := by
        simpa [Option.isSome_iff_ne_none] using fun h => hc (Or.inr (Or.inr (by simp [h])))
      have hb : heldTree D pub (.bottom b) = none := by
        simpa [topGuard, hp, param, top, Option.isSome_iff_ne_none] using guard
      simp [signBottomOnce_of_not_held lanes D pub st b cached hb, noTopAnswer]
  | round2 i J b parts =>
    simp only [topRequestAnswer]
    split_ifs
    · rfl
    · obtain ⟨topTree, ht⟩ := Option.isSome_iff_exists.1 top
      rcases hp : pub.publicParam i with _ | publicParam
      · simp [noTopAnswer]
      · have hb : heldTree D pub (.bottom b) = none := by
          simpa [topGuard, hp, param, top, Option.isSome_iff_ne_none] using guard
        simp [ht, signBottomOnce_of_not_held lanes D pub st b cached hb, noTopAnswer]

end Programs

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

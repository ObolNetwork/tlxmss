module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Part

/-! # The locked root in the operator state, through ordinary and top requests -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashOutput)
open OracleComp OracleSpec TopParts
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {D : Coalition C}
/-- A bottom root for each top key. -/
abbrev Roots := Fin (2 ^ LAYER_HEIGHT) → Digest

/-- **Locked roots** fix the dealer and the root of each bottom tree in the operator cache. -/
def Locked (d : Tsig.Dealer C) (root : Roots) (st : Tsig.SignerState C) : Prop :=
  st.dealer = d ∧ ∀ b t, st.trees b = some (some t) → t.root = root b

/-- Every successful bottom tree build gives the specified root for its key. -/
def Builds (h : Tsig.Hash C (OracleComp Recorded)) (d : Tsig.Dealer C) (root : Roots) : Prop :=
  ∀ b t, some t ∈ support (Tsig.bottomTree h d.publicParam d.seeds d.top b) → t.root = root b

variable {h k : Tsig.Hash C (OracleComp Recorded)} {d : Tsig.Dealer C} {root : Roots}

private theorem bottom_locked (hb : Builds h d root) (b : Fin (2 ^ LAYER_HEIGHT)) {st : Tsig.SignerState C}
    (hs : Locked d root st) {z} (hz : z ∈ support (Tsig.bottomOnce h st b)) :
    Locked d root z.2 ∧ ∀ t, z.1 = some t → t.root = root b := by
  unfold Tsig.bottomOnce at hz
  cases eqn : st.trees b with
  | some v =>
    simp only [eqn,support_pure,Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs,fun t et => hs.2 b t (et ▸ eqn)⟩
  | none =>
    simp only [eqn,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨v,hv,rfl⟩ := hz
    have lock : ∀ t, v = some t → t.root = root b := by
      rintro t rfl
      rw [hs.1] at hv
      exact hb b t hv
    refine ⟨⟨hs.1,fun b' t ht => ?_⟩,lock⟩
    by_cases eb : b' = b
    · subst b'
      exact lock t (by simpa using ht)
    · exact hs.2 b' t (by simpa [Function.update_of_ne eb] using ht)

/-- An ordinary signing request preserves locked roots when every build gives its specified
root. -/
theorem answer_locked (hb : Builds h d root) {st : Tsig.SignerState C} (hs : Locked d root st)
    (request : Tsig.Request C) {z} (hz : z ∈ support (Tsig.answer h st request)) : Locked d root z.2 := by
  cases request with
  | corrupt i =>
    simp only [Tsig.answer] at hz
    split at hz <;> simp only [support_pure,Set.mem_singleton_iff] at hz <;> subst hz <;> exact hs
  | tree b =>
    simp only [Tsig.answer,mem_support_bind_iff] at hz
    obtain ⟨⟨v,s⟩,hv,hz⟩ := hz
    have h := (bottom_locked hb b hs hv).1
    cases v <;> simp at hz
    · subst hz; exact h
    · obtain ⟨_,_,rfl⟩ := hz; exact h
  | round1 i J e m =>
    simp only [Tsig.answer] at hz
    split at hz <;> simp at hz
    · subst hz; exact hs
    · obtain ⟨_,_,rfl⟩ := hz; exact hs
  | round2 i J e m parts =>
    simp only [Tsig.answer] at hz
    split at hz
    · simp only [support_pure,Set.mem_singleton_iff] at hz
      subst hz; exact hs
    · obtain ⟨⟨v,s⟩,hv,hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have h := (bottom_locked hb _ hs hv).1
      cases v <;> simp at hz
      · subst hz; exact h
      · obtain ⟨_,_,_,_,rfl⟩ := hz; exact h

/-- The computation of one operator's part at a point in a top session. -/
abbrev Part (C : Committee) := Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) →
  Tsig.BottomTree → Tsig.Point → OracleComp Recorded Digest

/-- A top session preserves locked roots when each successful build gives its specified root. -/
theorem top_locked (hb : Builds h d root) {st : Tsig.SignerState C} (hs : Locked d root st)
    (p : Part C) (top : GenTree) (r : TopRequest C) {z}
    (hz : z ∈ support (topFlagAnswerOver h D p (realTopSearch h) top st r)) : Locked d root z.2 := by
  cases r with
  | round1 i J b =>
    simp only [topFlagAnswerOver,support_map,Set.mem_image] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    simp only [topAnswerWith] at hy
    split at hy
    · simp only [support_pure,Set.mem_singleton_iff] at hy
      subst hy; exact hs
    · obtain ⟨⟨v,s⟩,hv,hy⟩ := (mem_support_bind_iff _ _ _).1 hy
      have h := (bottom_locked hb b hs hv).1
      cases v <;> simp at hy
      · subst hy; exact h
      · obtain ⟨_,_,rfl⟩ := hy; exact h
  | round2 i J b parts =>
    simp only [topFlagAnswerOver] at hz
    split at hz
    · simp only [support_pure,Set.mem_singleton_iff] at hz
      subst hz; exact hs
    · obtain ⟨⟨v,s⟩,hv,hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have h := (bottom_locked hb b hs hv).1
      cases v <;> simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
      · subst hz; exact h
      · obtain ⟨_,_,_,_,_,_,rfl⟩ := hz; exact h

/-- On a top request every part is evaluated at a point of its own key. -/
private theorem round_eq (ag : Agree h k) {b : Fin (2 ^ LAYER_HEIGHT)} {p q : Tsig.Point → OracleComp Recorded Digest}
    (e : ∀ c, p (padPoint b c) = q (padPoint b c)) (search) (P : PublicParam) (J : C.Quorum)
    (i : C.Party) (top : GenTree) (parts : C.Party → Digest) :
    topSignRound2 h p search P J i top b parts = topSignRound2 k q search P J i top b parts := by
  have hchain := fun l mu => e (some (l,mu))
  simp only [padPoint] at hchain
  simp only [topSignRound2, show p (.randomizer .top (topKey b)) = q (.randomizer .top (topKey b)) from e none,
    commitmentAt, ag.lanes, hchain]

/-- Top answers agree when the hashes agree outside top masks and the parts agree on locked
roots. -/
theorem top_eq (ag : Agree h k) (hb : Builds h d root) {st : Tsig.SignerState C} (hs : Locked d root st)
    (p q : Part C) (he : ∀ s, s.dealer = d → ∀ i J, i ∉ D.1 → i ∈ J.1 → ∀ b (t : Tsig.BottomTree),
      t.root = root b → ∀ c, p s i J b t (padPoint b c) = q s i J b t (padPoint b c))
    (top : GenTree) (r : TopRequest C) :
    topFlagAnswerOver h D p (realTopSearch h) top st r = topFlagAnswerOver k D q (realTopSearch k) top st r := by
  have hbottom : ∀ b, Tsig.bottomOnce h st b = Tsig.bottomOnce k st b := by
    intro b
    simp only [Tsig.bottomOnce, ag.tree st.dealer]
  have search : realTopSearch h = realTopSearch k := by
    rcases h with ⟨lh,ph,mh⟩
    rcases k with ⟨lk,pk,mk⟩
    have hl := ag.lanes
    change lh = lk at hl
    subst lk
    rfl
  cases r with
  | round1 i J b =>
    simp only [topFlagAnswerOver,topAnswerWith, ← hbottom b]
    split_ifs with refused
    · rfl
    · congr 1
      apply bind_congr_of_forall_mem_support
      rintro ⟨v,s⟩ hv
      have H := bottom_locked hb b hs hv
      rcases v with _ | t
      · rfl
      · dsimp only
        rw [show p s i J b t (.randomizer .top (topKey b)) = q s i J b t (.randomizer .top (topKey b)) from
            he s H.1.1 i J (not_or.1 refused).1 (not_not.1 (not_or.1 refused).2) b t (H.2 t rfl) none]
  | round2 i J b parts =>
    simp only [topFlagAnswerOver, ← hbottom b,search]
    split_ifs with refused
    · rfl
    · apply bind_congr_of_forall_mem_support
      rintro ⟨v,s⟩ hv
      have H := bottom_locked hb b hs hv
      rcases v with _ | t
      · rfl
      · have e := he s H.1.1 i J (not_or.1 refused).1 (not_not.1 (not_or.1 refused).2) b t (H.2 t rfl)
        simp only [round_eq ag e,bindingEventOver,commitmentAt,ag.lanes,Tsig.F,ag.prf,
          show p s i J b t (.randomizer .top (topKey b)) = q s i J b t (.randomizer .top (topKey b)) from e none]

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

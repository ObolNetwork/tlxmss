module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MarkedCuts

/-!
# The walk of a round 2

The own randomizer share runs with no operator in work. It can cross the threshold of the
randomizer point also when the commitment check or the search then fails. Its read is the kept
`opening`. After the genuine-seed comparison, the successful `find` and the insertion into
`released`, the chain shares run with `pending = .release i e m` (`entry_release`). The answer is
then `some values`, and its append discharges `i`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ExposureProof

open OracleComp OracleSpec ENNReal DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA answerA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.ReplayFacts
open Tsig (Point OperatorSpec)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-- `treeR` keeps the invariant with no operator in work, the log and the binding. -/
theorem treeR_inv {pk : PublicKeyA} {J : Joint C} (hJ : Inv pk .idle J.state.log J) (b : Fin (2 ^ LAYER_HEIGHT))
    (bit : Bool) {y : Option (Tsig.BottomTree × Digest) × StagedRun.World C}
    (hy : y ∈ support (runW (treeR pk b : RM C _) (dropBit J))) :
    Inv pk .idle y.2.r.log (withBit bit y.2) ∧ y.2.r.log = J.state.log ∧ y.2.r.bound = J.state.bound ∧
      y.2.r.trees b = some y.1 := by
  obtain ⟨hst, hkept⟩ := treeR_state pk b hy
  have hlog : y.2.r.log = J.state.log ∧ y.2.r.bound = J.state.bound := by
    rcases hst with h | ⟨-, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩
  refine ⟨⟨((replayObligations pk).tree b (dropBit J) hJ.1 y hy).1, ?_⟩, hlog.1, hlog.2, hkept⟩
  show Core _ y.2.r.log y.2.r
  rw [hlog.1]
  refine hJ.2.fill ?_
  rcases hst with h | ⟨hb, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨b, _, hb, h⟩)

/-- `askFind` keeps the invariant with no operator in work, the log, the binding and the trees. -/
theorem askFind_inv {pk : PublicKeyA} {J : Joint C} (hJ : Inv pk .idle J.state.log J) (e : LeafIndex)
    (bit : Bool) {y : Option (Randomizer × Vector (Fin CHAIN_LENGTH) V) × StagedRun.World C}
    (hy : y ∈ support (runW (askFind e : RM C _) (dropBit J))) :
    Inv pk .idle y.2.r.log (withBit bit y.2) ∧ y.2.r.log = J.state.log ∧ y.2.r.bound = J.state.bound ∧
      y.2.r.trees = J.state.trees ∧ ∀ f, y.1 = some f → y.2.r.finds e = some (some f) := by
  obtain ⟨hst, hkept⟩ := askFind_state e hy
  have hlog : y.2.r.log = J.state.log ∧ y.2.r.bound = J.state.bound ∧ y.2.r.trees = J.state.trees := by
    rcases hst with h | ⟨-, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨triple_both' (logInv_find pk e) (replay_find e) (dropBit J) hJ.1 y hy, ?_⟩, hlog.1, hlog.2.1, hlog.2.2, hkept⟩
  show Core _ y.2.r.log y.2.r
  rw [hlog.1]
  refine hJ.2.fill ?_
  rcases hst with h | ⟨hb, h⟩
  · exact .inl h
  · exact .inr (.inr ⟨e, _, hb, h⟩)

/-- The walk of a round 2. -/
theorem round2_core {pk : PublicKeyA} {J : Joint C} (hJ : Inv pk .idle J.state.log J) (hbit : J.usedReadDefault = false)
    (i : C.Party) (Q : C.Quorum) (e : LeafIndex) (m : Message) (parts : C.Party → Digest) {z : _ × Joint C}
    (hz : z ∈ support (runFrom (answerRMarked pk (.round2 i Q e m parts)) J)) :
    z.2.usedReadDefault = false ∧
      Core (fun e' m' => Tsig.signersAt [⟨.round2 i Q e m parts, z.1⟩] e' m') z.2.state.log z.2.state := by
  have noneExit : ∀ (J' : Joint C) z',
      z' ∈ support (runFrom (pure none : MarkedM C (Option (Vector (Option Digest) V))) J') →
      J'.usedReadDefault = false → Core (Pending.idle (C := C)).signers J'.state.log J'.state →
        z'.2.usedReadDefault = false ∧
          Core (fun e' m' => Tsig.signersAt [⟨.round2 i Q e m parts, z'.1⟩] e' m') z'.2.state.log z'.2.state := by
    intro J' z' hz' h₁ h₂
    obtain rfl := mem_support_runFrom_pure hz'
    exact ⟨h₁, h₂.more (idle_sub _)⟩
  simp only [answerRMarked] at hz
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
  rw [mem_support_runW_get] at hy'
  subst hy'
  dsimp only [dropBit, withBit] at hz
  by_cases hguard : i ∈ J.state.log.corrupt ∨ i ∉ Q.1 ∨ J.state.bound e ≠ some m
  · simp only [hguard, ↓reduceIte] at hz
    exact noneExit J z hz hbit hJ.2
  simp only [hguard, ↓reduceIte] at hz
  have hb : J.state.bound e = some m := by
    by_contra h
    exact hguard (.inr (.inr h))
  -- The tree.
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨⟨tree?, w₁⟩, hy₁, rfl⟩ := mem_support_runFrom_keep hy
  obtain ⟨hJ₁, hlog₁, hb₁, ht₁⟩ := treeR_inv hJ _ J.usedReadDefault hy₁
  dsimp only at hJ₁ hlog₁ hb₁ ht₁ hz
  rcases tree? with _ | ⟨tree, s⟩
  · simp only at hz
    exact noneExit (withBit J.usedReadDefault w₁) z hz hbit hJ₁.2
  dsimp only at hz ht₁
  -- The own randomizer share, with no operator in work.
  have hb₁' : (withBit J.usedReadDefault w₁).state.bound e = some m := by
    show w₁.r.bound e = some m
    rw [hb₁]
    exact hb
  obtain ⟨⟨own?, J₂⟩, hy₂, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨hbit₂, hJ₂, hso₂⟩ := evalR_inv hJ₁ hbit ⟨e, hb₁', .inl rfl⟩ hy₂
  rcases own? with _ | own
  · simp only at hz
    exact noneExit J₂ z hz hbit₂ hJ₂.2
  dsimp only at hz
  -- The commitment of the combined seed.
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨⟨c, w₃⟩, hy₃, rfl⟩ := mem_support_runFrom_keep hy
  have hw₃ := (commitmentR_cached _ _ _ _ _ hy₃).1
  have hR₃ := keeps_commitmentR (replayObligations pk) _ _ _ (dropBit J₂) hJ₂.1 _ hy₃
  have hst₃ : w₃.r = J₂.state := congrArg StagedRun.World.r hw₃
  have hJ₃ : Inv pk .idle (withBit J₂.usedReadDefault w₃).state.log (withBit J₂.usedReadDefault w₃) :=
    ⟨hR₃, by show Core _ w₃.r.log w₃.r; rw [hst₃]; exact hJ₂.2⟩
  dsimp only at hz
  split_ifs at hz with hc
  · exact noneExit (withBit J₂.usedReadDefault w₃) z hz hbit₂ hJ₃.2
  -- The kept seed of `opening`.
  have hb₃ : w₃.r.bound e = some m := by
    rw [hst₃, hso₂.1]
    exact hb₁'
  obtain ⟨seed, hopen⟩ := hJ₃.2.opening e m hb₃
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y₄, hy₄, rfl⟩ := mem_support_runFrom_keep hy
  obtain rfl := askOpening_cached (w := w₃) hopen hy₄
  dsimp only at hz
  split_ifs at hz with hne
  · obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
    obtain ⟨y₅, hy₅, rfl⟩ := mem_support_runFrom_keep hy
    rw [mem_support_runW_modify] at hy₅
    subst hy₅
    exact noneExit _ z hz hbit₂ (hJ₃.2.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
  -- The search.
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨⟨found?, w₅⟩, hy₅, rfl⟩ := mem_support_runFrom_keep hy
  obtain ⟨hJ₅, hlog₅, hb₅, ht₅, hf₅⟩ := askFind_inv hJ₃ e J₂.usedReadDefault hy₅
  dsimp only at hJ₅ hlog₅ hb₅ ht₅ hf₅ hz
  rcases found? with _ | ⟨r, codeword⟩
  · simp only at hz
    exact noneExit (withBit J₂.usedReadDefault w₅) z hz hbit₂ hJ₅.2
  dsimp only at hz
  -- The insertion into `released`, then the chain shares with the release in work.
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y₆, hy₆, rfl⟩ := mem_support_runFrom_keep hy
  rw [mem_support_runW_modify] at hy₆
  subst hy₆
  obtain ⟨⟨values, J₇⟩, hy₇, hz⟩ := mem_support_runFrom_bind hz
  obtain rfl := mem_support_runFrom_pure hz
  have hstart : J₂.usedReadDefault = false ∧
      Inv pk (.release i e m) w₅.r.log (withBit J₂.usedReadDefault
        { w₅ with r := { w₅.r with released := Function.update w₅.r.released e (insert i (w₅.r.released e)) } }) ∧
      w₅.r.bound e = some m ∧ w₅.r.finds e = some (some (r, codeword)) ∧
      w₅.r.trees (Tsig.treeOf e) = some (some (tree, s)) ∧
      i ∈ Function.update w₅.r.released e (insert i (w₅.r.released e)) e := by
    refine ⟨hbit₂, ⟨(replayObligations pk).frame _ _ hJ₅.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      entry_release hJ₅.2 i e m _ fun e' => ?_⟩, by rw [hb₅]; exact hb₃, hf₅ _ rfl, ?_, by simp⟩
    · show w₅.r.released e' ⊆ _
      by_cases he : e' = e
      · subst he
        simp
      · simp [Function.update_of_ne he]
    · rw [ht₅, show (withBit J₂.usedReadDefault w₃).state = w₃.r from rfl, hst₃, hso₂.2.1]
      exact ht₁
  have hloop := runFrom_ofFnInOrder_inv
    (fun J' => J'.usedReadDefault = false ∧ Inv pk (.release i e m) J'.state.log J' ∧ J'.state.bound e = some m ∧
      J'.state.finds e = some (some (r, codeword)) ∧ J'.state.trees (Tsig.treeOf e) = some (some (tree, s)) ∧
      i ∈ J'.state.released e)
    V _ (fun l J' hJ' z' hz' => ?_) _ hstart _ hy₇
  · refine ⟨hloop.1, hloop.2.1.2.more fun e' m' => ?_⟩
    have := signersAt_append_release [] i Q e m parts values e' m'
    simp only [List.nil_append] at this
    rw [this]
    exact Finset.subset_union_right
  · obtain ⟨hbit', hJ', hb', hf', ht', hr'⟩ := hJ'
    split_ifs at hz' with hlt
    · obtain ⟨h₁, h₂, hso⟩ := evalR_inv hJ' hbit'
        ⟨e, hb', .inr ⟨l, codeword[l], rfl, ⟨(r, codeword), (tree, s), hf', rfl, hlt, ht'⟩, by simp [Pending.signers],
          hr'⟩⟩ hz'
      exact ⟨h₁, h₂, by rw [hso.1]; exact hb', by rw [hso.2.2.2.1]; exact hf', by rw [hso.2.1]; exact ht',
        by rw [hso.2.2.2.2.2]; exact hr'⟩
    · obtain rfl := mem_support_runFrom_pure hz'
      exact ⟨hbit', hJ', hb', hf', ht', hr'⟩

end ThresholdLeanXmss.Reduction.ExposureProof

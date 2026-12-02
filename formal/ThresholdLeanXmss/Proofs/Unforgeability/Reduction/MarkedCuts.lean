module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Exposure

/-!
# The inner cuts of the marked handler

The adversary cannot cut inside `runSim next`, inside the sweep of an accepted corruption, or
inside a round 2 after the insertion into `released`. This file has the entry of `Inv` at each of
these cuts and its step over each fragment, on the actual marked handler.

- A share in `runSim next` has `entry_eval` (in `Exposure.lean`) and `evalR_inv`.
- The sweep of an accepted corruption of `i` has `entry_corrupt` and `corrupt_inv`, with
  `pending = .corrupt i`.
- A round 2 of `i` after the insertion into `released` has `entry_release` and `round2_inv` (in
  `MarkedCutsRound2.lean`), with `pending = .release i e m`.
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

/-! ## The operators of an answer -/

theorem signersAt_append (log : QueryLog (OperatorSpec C)) (entry : (request : Tsig.Request C) × OperatorSpec C request)
    (e : LeafIndex) (m : Message) :
    Tsig.signersAt (log ++ [entry]) e m = Tsig.signersAt log e m ∪ Tsig.signersAt [entry] e m := by
  simp [Tsig.signersAt, List.filterMap_append, List.toFinset_append]

/-- The answer of a query adds the operators `signersAt [⟨request, answer⟩]` to the log of the
game. Each walk ends with `Core` for these operators. After the append of the answer, this is
`Core` with no operator in work. -/
theorem Core.append {next : Log C} {st : RState C} {entry : (request : Tsig.Request C) × OperatorSpec C request}
    (h : Core (fun e m => Tsig.signersAt [entry] e m) next st) :
    Core (Pending.idle (C := C)).signers next { st with operatorLog := st.operatorLog ++ [entry] } :=
  h.weaken (fun e m => by simp [signers, Pending.signers, signersAt_append]) rfl rfl (fun _ _ h => h) (fun _ _ h => h)
    (fun _ => subset_rfl) fun _ h => .inl h

/-- `Core` with more operators in work. -/
theorem Core.more {pending : Pending C} {extra : LeafIndex → Message → Finset C.Party} {next : Log C} {st : RState C}
    (h : Core pending.signers next st) (hsub : ∀ e m, pending.signers e m ⊆ extra e m) : Core extra next st :=
  h.weaken (fun e m => Finset.union_subset_union subset_rfl (hsub e m)) rfl rfl (fun _ _ h => h) (fun _ _ h => h)
    (fun _ => subset_rfl) fun _ h => .inl h

theorem idle_sub (extra : LeafIndex → Message → Finset C.Party) (e : LeafIndex) (m : Message) :
    (Pending.idle (C := C)).signers e m ⊆ extra e m := by
  simp [Pending.signers]

/-! ## The entries of the sweep and of the release -/

/-- The entry at the cut inside the sweep of an accepted corruption of `i`. -/
theorem entry_corrupt {log next : Log C} {st : RState C} (h : Core (Pending.idle (C := C)).signers log st)
    {i : C.Party} (hstep : log.step true (.corrupt i) = some next) : Core (Pending.corrupt i).signers next st := by
  simp only [Log.step] at hstep
  split_ifs at hstep with hcap
  obtain rfl := Option.some.inj hstep.symm
  refine ⟨by show (insert i log.corrupt).card ≤ C.t - 1; omega, fun j hj e m => ?_, h.shares,
    fun e l mu ec j hj => ?_, fun e hs => ?_, h.opening, h.unopened, h.chainReleased, h.signReleased⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · simp [signers, Pending.signers]
    · have := h.corrupt j hj e m
      simp only [signers, Pending.signers, Finset.union_empty] at this
      exact Finset.mem_union_left _ this
  · have := h.chainSigners e l mu ec j hj
    simp only [signers, Pending.signers, Finset.union_empty] at this
    exact Finset.mem_union_left _ this
  · obtain ⟨m, hb, hcard⟩ := h.exposure e hs
    exact ⟨m, hb, hcard.trans (Finset.card_le_card (by simp [signers, Pending.signers]))⟩

/-- The entry at the cut inside a round 2 of `i` after the insertion into `released`. -/
theorem entry_release {next : Log C} {st : RState C} (h : Core (Pending.idle (C := C)).signers next st)
    (i : C.Party) (e : LeafIndex) (m : Message) (released : LeafIndex → Finset C.Party)
    (hrel : ∀ e', st.released e' ⊆ released e') :
    Core (Pending.release i e m).signers next { st with released } :=
  h.weaken (fun e m => Finset.union_subset_union subset_rfl (idle_sub _ e m)) rfl rfl (fun _ _ h => h)
    (fun _ _ h => h) hrel fun _ h => .inl h

/-! ## The plain steps of a walk -/

/-- `treeR` fills only its own empty entry of `trees`. -/
theorem treeR_state (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) {w : StagedRun.World C}
    {z : Option (Tsig.BottomTree × Digest) × StagedRun.World C} (hz : z ∈ support (runW (treeR pk b : RM C _) w)) :
    (z.2.r = w.r ∨ (w.r.trees b = none ∧ z.2.r = { w.r with trees := Function.update w.r.trees b (some z.1) })) ∧
      z.2.r.trees b = some z.1 := by
  unfold treeR at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · rename_i tree htree
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨.inl rfl, htree⟩
  · rename_i htree
    obtain ⟨y₁, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, -, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy₁
    split at hz
    · obtain ⟨y₂, hy₂, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      have h₂ := runW_probComp _ _ _ hy₂
      obtain ⟨y₃, hy₃, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      obtain rfl := eq_of_mem_support_runW_pure hy₃
      obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      rw [mem_support_runW_modify] at hy'
      subst hy'
      obtain rfl := eq_of_mem_support_runW_pure hz
      exact ⟨.inr ⟨htree, by rw [h₂, hw₁]⟩, by simp⟩
    · obtain ⟨y₃, hy₃, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      obtain rfl := eq_of_mem_support_runW_pure hy₃
      obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      rw [mem_support_runW_modify] at hy'
      subst hy'
      obtain rfl := eq_of_mem_support_runW_pure hz
      exact ⟨.inr ⟨htree, by rw [hw₁]⟩, by simp⟩

/-- `askFind` fills only its own empty entry of `finds`. -/
theorem askFind_state (e : LeafIndex) {w : StagedRun.World C}
    {z : Option (Randomizer × Vector (Fin CHAIN_LENGTH) V) × StagedRun.World C}
    (hz : z ∈ support (runW (askFind e : RM C _) w)) :
    (z.2.r = w.r ∨ (w.r.finds e = none ∧ z.2.r = { w.r with finds := Function.update w.r.finds e (some z.1) })) ∧
      ∀ f, z.1 = some f → z.2.r.finds e = some (some f) := by
  unfold askFind at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · rename_i found hfound
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨.inl rfl, fun f hf => by simp only at hf; rw [hfound, hf]⟩
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨.inl rfl, fun f hf => by cases hf⟩
  · rename_i m hfound hb
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, -, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hz
    subst hw₁
    obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy'
    subst hy'
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨.inr ⟨hfound, rfl⟩, fun f hf => by simp only at hf ⊢; rw [Function.update_self, hf]⟩

/-- `Core` holds after a step that fills one empty entry of `trees` or of `finds`. -/
theorem Core.fill {extra : LeafIndex → Message → Finset C.Party} {next : Log C} {st st' : RState C}
    (h : Core extra next st) (hst : st' = st ∨
      (∃ b x, st.trees b = none ∧ st' = { st with trees := Function.update st.trees b x }) ∨
      (∃ e x, st.finds e = none ∧ st' = { st with finds := Function.update st.finds e x })) :
    Core extra next st' := by
  rcases hst with rfl | ⟨b, x, hb, rfl⟩ | ⟨e, x, he, rfl⟩
  · exact h
  · refine h.weaken (fun _ _ => subset_rfl) rfl rfl (fun _ _ h => h) (fun b' x' h' => ?_) (fun _ => subset_rfl)
      fun _ h => .inl h
    by_cases hb' : b' = b
    · subst hb'
      rw [hb] at h'
      cases h'
    · simpa [Function.update_of_ne hb'] using h'
  · refine h.weaken (fun _ _ => subset_rfl) rfl rfl (fun e' f h' => ?_) (fun _ _ h => h) (fun _ => subset_rfl)
      fun _ h => .inl h
    by_cases he' : e' = e
    · subst he'
      rw [he] at h'
      cases h'
    · simpa [Function.update_of_ne he'] using h'

/-- The binding of round 1 at an unbound leaf index with its new seed of `opening`. -/
theorem Core.bindOpen {extra : LeafIndex → Message → Finset C.Party} {next : Log C} {st : RState C}
    (h : Core extra next st) {e : LeafIndex} (hb : st.bound e = none) (m : Message) (seed : Digest) :
    Core extra next { st with bound := Function.update st.bound e (some m),
                              openings := Function.update st.openings e (some (some seed)) } where
  cap := h.cap
  corrupt := h.corrupt
  shares x ec hne := by
    obtain ⟨e', hb', hx⟩ := h.shares x ec hne
    have he : e' ≠ e := fun he => by rw [he, hb] at hb'; cases hb'
    exact ⟨e', by simpa [Function.update_of_ne he] using hb', hx⟩
  chainSigners := h.chainSigners
  exposure e' hs := by
    obtain ⟨m', hb', hcard⟩ := h.exposure e' hs
    have he : e' ≠ e := fun he => by rw [he, hb] at hb'; cases hb'
    exact ⟨m', by simpa [Function.update_of_ne he] using hb', hcard⟩
  opening e' m' hb' := by
    by_cases he : e' = e
    · subst he
      exact ⟨seed, by simp⟩
    · simp only [Function.update_of_ne he] at hb' ⊢
      exact h.opening e' m' hb'
  unopened e' hb' := by
    by_cases he : e' = e
    · subst he
      simp at hb'
    · simp only [Function.update_of_ne he] at hb' ⊢
      exact h.unopened e' hb'
  chainReleased := h.chainReleased
  signReleased := h.signReleased

/-- After the binding of round 1 and its `opening`, the leaf index is bound and `Core` holds. -/
theorem round1_open {pk : PublicKeyA} {extra : LeafIndex → Message → Finset C.Party} {next : Log C}
    {w : StagedRun.World C} (hw : LogInv pk w) (h : Core extra next w.r) {e : LeafIndex} {m : Message}
    (hm : ∀ m', w.r.bound e = some m' → m' = m) {z : Option Digest × StagedRun.World C}
    (hz : z ∈ support (runW (askOpening e : RM C _) { w with r := { w.r with bound := Function.update w.r.bound e (some m) } })) :
    Core extra next z.2.r ∧ z.2.r.bound e = some m ∧ z.2.r.log = w.r.log := by
  rcases hb : w.r.bound e with _ | m'
  · have hopen := h.unopened e hb
    unfold askOpening at hz
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_get] at hy
    subst hy
    simp only [hopen, Function.update_self] at hz
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ _ _).1 hy
    obtain ⟨-, hans⟩ := sign_facts _ _ _ _ _ _ hrun
    have hsb : w.signer.bound e = none := by
      rcases hw.signer e with h' | h'
      · exact h'
      · rw [h', hb]
    have hr : w.signer.refuses e m = false := by simp [StateA.refuses, hsb]
    simp only [answerA, hr, Bool.false_eq_true, ite_false, mem_support_pure_iff, Prod.mk.injEq] at hans
    obtain ⟨rfl, -⟩ := hans
    dsimp only at hw₁ hz
    subst hw₁
    obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy'
    subst hy'
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨h.bindOpen hb m _, by simp, rfl⟩
  · obtain rfl := hm m' hb
    obtain ⟨seed, hopen⟩ := h.opening e m' hb
    obtain rfl := askOpening_cached
      (w := { w with r := { w.r with bound := Function.update w.r.bound e (some m') } }) hopen hz
    have hupd : Function.update w.r.bound e (some m') = w.r.bound := by
      rw [← hb, Function.update_eq_self]
    refine ⟨h.weaken (fun _ _ => subset_rfl) hupd rfl (fun _ _ h => h) (fun _ _ h => h) (fun _ => subset_rfl)
      fun _ h => .inl h, ?_, rfl⟩
    simp

/-! ## The walks of the answers with no inner cut but `runSim` -/

/-- A coin of the adversary changes no part of the world. -/
theorem ownCoin_world (n : ℕ) {w : StagedRun.World C} {z : _ × StagedRun.World C}
    (hz : z ∈ support (runW (ownR (C := C) (.inl n)) w)) : z.2 = w := by
  obtain ⟨c, hc, hz2⟩ := (mem_support_runW_query (.inl n) w z).1 hz
  have hc' := unifFwdImpl.snd_eq_of_mem_support_run n w.cache hc
  simp only at hc'
  rw [hz2, hc']

/-- A coin or a hash call of the adversary keeps the bit and `Core`. -/
theorem own_core {pk : PublicKeyA} {J : Joint C} (hJ : Inv pk .idle J.state.log J) (hbit : J.usedReadDefault = false)
    (t : (unifSpec + HashSpec).Domain) {z : _ × Joint C} (hz : z ∈ support (runFrom (ownRMarked (C := C) t) J)) :
    z.2.usedReadDefault = false ∧ Core (Pending.idle (C := C)).signers z.2.state.log z.2.state := by
  rcases t with n | input
  · obtain ⟨y, hy, rfl⟩ := mem_support_runFrom_keep hz
    rw [ownCoin_world n hy]
    exact ⟨hbit, hJ.2⟩
  · simp only [ownRMarked] at hz
    split_ifs at hz with htag
    · obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
      obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
      rw [mem_support_runW_get] at hy'
      subst hy'
      obtain ⟨h₁, h₂, -, h₄⟩ := runSim_inv _ hJ hbit hz
      exact ⟨h₁, by rw [h₄]; exact h₂.2⟩
    · obtain ⟨y, hy, rfl⟩ := mem_support_runFrom_keep hz
      simp only [ownR, htag, ite_false] at hy
      obtain ⟨c, -, hy2⟩ := (mem_support_runW_query (.inr input) _ y).1 hy
      rw [hy2]
      exact ⟨hbit, hJ.2⟩

/-- In the walk of a corruption, the sweep runs under `pending = .corrupt i`, and an accepted
corruption ends with keys. -/
theorem corrupt_core {pk : PublicKeyA} {J : Joint C} (hJ : Inv pk .idle J.state.log J) (hbit : J.usedReadDefault = false)
    (i : C.Party) {z : _ × Joint C} (hz : z ∈ support (runFrom (answerRMarked pk (.corrupt i)) J)) :
    z.2.usedReadDefault = false ∧ Core (fun e m => Tsig.signersAt [⟨.corrupt i, z.1⟩] e m) z.2.state.log z.2.state := by
  simp only [answerRMarked] at hz
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
  rw [mem_support_runW_get] at hy'
  subst hy'
  dsimp only [dropBit, withBit] at hz
  generalize hstep : J.state.log.step true (.corrupt i) = s at hz
  rcases s with _ | next
  · obtain rfl := mem_support_runFrom_pure hz
    exact ⟨hbit, hJ.2.more (idle_sub _)⟩
  · obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
    obtain rfl := mem_support_runFrom_pure hz
    obtain ⟨h₁, h₂, -, h₄⟩ := runSim_inv _ ⟨hJ.1, entry_corrupt hJ.2 hstep⟩ hbit hy
    refine ⟨h₁, h₄ ▸ h₂.2.more fun e m => ?_⟩
    have := signersAt_append_corrupt [] i (y.1.withParam pk.publicKey.publicParam) e m
    simp only [List.nil_append] at this
    rw [this]
    exact Finset.subset_union_right

/-- The walk of a tree. -/
theorem tree_core {pk : PublicKeyA} {J : Joint C} (hJ : Inv pk .idle J.state.log J) (hbit : J.usedReadDefault = false)
    (b : Fin (2 ^ LAYER_HEIGHT)) {z : _ × Joint C} (hz : z ∈ support (runFrom (answerRMarked pk (.tree b)) J)) :
    z.2.usedReadDefault = false ∧ Core (fun e m => Tsig.signersAt [⟨.tree b, z.1⟩] e m) z.2.state.log z.2.state := by
  simp only [answerRMarked] at hz
  obtain ⟨y, hy, rfl⟩ := mem_support_runFrom_keep hz
  obtain ⟨hst, -⟩ := treeR_state pk b hy
  have hlog : y.2.r.log = J.state.log := by
    rcases hst with h | ⟨-, h⟩ <;> rw [h] <;> rfl
  refine ⟨hbit, ?_⟩
  show Core _ y.2.r.log y.2.r
  rw [hlog]
  refine (hJ.2.fill ?_).more (idle_sub _)
  rcases hst with h | ⟨hb, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨b, _, hb, h⟩)

/-- In the walk of a round 1, the share runs after the binding and the `opening`. -/
theorem round1_core {pk : PublicKeyA} {J : Joint C} (hJ : Inv pk .idle J.state.log J) (hbit : J.usedReadDefault = false)
    (i : C.Party) (Q : C.Quorum) (e : LeafIndex) (m : Message) {z : _ × Joint C}
    (hz : z ∈ support (runFrom (answerRMarked pk (.round1 i Q e m)) J)) :
    z.2.usedReadDefault = false ∧
      Core (fun e' m' => Tsig.signersAt [⟨.round1 i Q e m, z.1⟩] e' m') z.2.state.log z.2.state := by
  simp only [answerRMarked] at hz
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
  rw [mem_support_runW_get] at hy'
  subst hy'
  dsimp only [dropBit, withBit] at hz
  by_cases hguard : i ∈ J.state.log.corrupt ∨ i ∉ Q.1 ∨ (J.state.bound e).any (· ≠ m) = true
  · simp only [hguard, ↓reduceIte] at hz
    obtain rfl := mem_support_runFrom_pure hz
    exact ⟨hbit, hJ.2.more (idle_sub _)⟩
  simp only [hguard, ↓reduceIte] at hz
  have hm : ∀ m', J.state.bound e = some m' → m' = m := fun m' hm' => by
    by_contra hne
    exact hguard (.inr (.inr (by simp [hm', hne])))
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
  rw [mem_support_runW_modify] at hy'
  subst hy'
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
  have h₁ := (replayObligations pk).bind (dropBit J) e m hJ.1 hm
  have h₂ := (replayObligations pk).opening e _ h₁ y' hy'
  obtain ⟨hcore, hb, hlog⟩ := round1_open hJ.1.1 hJ.2 hm hy'
  have hJ₂ : Inv pk .idle (withBit J.usedReadDefault y'.2).state.log (withBit J.usedReadDefault y'.2) :=
    ⟨h₂, by show Core _ y'.2.r.log y'.2.r; rw [hlog]; exact hcore⟩
  obtain ⟨h₁, h₂, -⟩ := evalR_inv hJ₂ hbit ⟨e, hb, .inl rfl⟩ hz
  exact ⟨h₁, h₂.2.more (idle_sub _)⟩

end ThresholdLeanXmss.Reduction.ExposureProof

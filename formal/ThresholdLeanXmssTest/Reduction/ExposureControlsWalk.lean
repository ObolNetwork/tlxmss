module

public import ThresholdLeanXmssTest.Reduction.ExposureControlsCore

/-!
# The walks of the answers of `R` for the two-leaf control

- In the phase of the releases (`Quiet`), no chain point is exposed. So a share reads no chain
  value, and the simulator keeps the point of each chain share in `points` (`evalR_quiet`).
- `round1_walk` and `round2_walk` give what a round 1 and a round 2 change. A round 2 with a share
  leaves `Released`, the facts that a later corruption uses to read a chain value at the leaf.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ExposureControls

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA signedLeaf)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open Tsig (Point OperatorSpec)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The phase of the releases -/

/-- The parts of the state of `R` that a share and a step of the simulator keep. -/
def fixedPart (st : RState C) :=
  (st.bound, st.finds, st.trees, st.released, st.alternative, st.operatorLog)

/-- The state of `R` while operator `i` releases: no corruption, only `i` has shares at chain
points, and no `sign`. -/
structure Quiet (i : C.Party) (st : RState C) : Prop where
  corrupt : st.log.corrupt = ∅
  chain : ∀ e l mu ec, st.log.queried (.chain .bottom e l mu) ec ⊆ {i}
  signs : ∀ e, st.signs e = none

theorem eval_step {log next : Log C} {p : C.Party} {J : C.Quorum} {x : Point} {ec : Message}
    (h : log.step true (.eval p J x ec) = some next) :
    next.corrupt = log.corrupt ∧ p ∈ next.queried x ec ∧
      ∀ y ec', log.queried y ec' ⊆ next.queried y ec' ∧ next.queried y ec' ⊆ insert p (log.queried y ec') ∧
        (y ≠ x → next.queried y ec' = log.queried y ec') := by
  simp only [Log.step] at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, by simp, fun y ec' => ?_⟩
    by_cases hy : y = x
    · subst hy
      by_cases he : ec' = ec
      · subst he
        simp [Finset.subset_insert]
      · simp [Function.update_of_ne he, Finset.subset_insert]
    · simp [Function.update_of_ne hy]

/-- With `t = 2`, no corruption and the shares of one operator, no chain point is exposed. -/
theorem not_exposed_chain (ht : C.t = 2) {i : C.Party} {log : Log C} (hc : log.corrupt = ∅)
    (hq : ∀ e l mu ec, log.queried (.chain .bottom e l mu) ec ⊆ {i}) (e : LeafIndex) (l : Fin V)
    (mu : Fin CHAIN_LENGTH) : ¬log.Exposed (.chain .bottom e l mu) := by
  rintro ⟨ec, h⟩
  rw [hc, Finset.empty_union] at h
  have := Finset.card_le_card (hq e l mu ec)
  rw [Finset.card_singleton] at this
  omega

/-- Under a log with no exposed chain point, a query of the simulator keeps `fixedPart` and no
`sign`. -/
theorem quiet_oracle {log : Log C} (hlog : ∀ e l mu, ¬log.Exposed (.chain .bottom e l mu))
    (X : _) (q : SimulatorSpec.Domain) :
    Triple (fun w => fixedPart w.r = X ∧ ∀ e, w.r.signs e = none) (simulatorOracle log q)
      fun _ w => fixedPart w.r = X ∧ ∀ e, w.r.signs e = none := by
  rintro w ⟨hX, hs⟩ z hz
  obtain ⟨openings, signs, hr, hch, -⟩ := simulatorOracle_state log q hz
  rw [hr]
  refine ⟨hX, fun e => ?_⟩
  by_contra h
  rw [← hs e] at h
  obtain ⟨⟨l, mu, -, hexp⟩, -⟩ := hch e h
  exact hlog e l mu hexp

/-- A share in the phase of the releases keeps `Quiet` and `fixedPart`, and it adds to `points` and
to the shares. An accepted share of a chain point leaves the point in `points`. -/
theorem evalR_quiet (ht : C.t = 2) {i p : C.Party} {J : C.Quorum} {x : Point} {ec : Message}
    (hp : ∀ e l mu, x = .chain .bottom e l mu → p = i) {w : StagedRun.World C} (hw : Quiet i w.r)
    {z : Option Digest × StagedRun.World C} (hz : z ∈ support (runW (evalR p J x ec : RM C _) w)) :
    Quiet i z.2.r ∧ fixedPart z.2.r = fixedPart w.r ∧ w.r.sim.points ⊆ z.2.r.sim.points ∧
      (∀ y ec', w.r.log.queried y ec' ⊆ z.2.r.log.queried y ec') ∧
      (z.1.isSome → p ∈ z.2.r.log.queried x ec ∧ ∀ e l mu, x = .chain .bottom e l mu → x ∈ z.2.r.sim.points) := by
  unfold evalR at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨hw, rfl, fun _ h => h, fun _ _ => subset_rfl, fun h => by cases h⟩
  rename_i next hstep
  obtain ⟨y, hy, rfl⟩ := (mem_support_runW_map _ _ _ _).1 hz
  obtain ⟨hc, hpx, hq⟩ := eval_step hstep
  have hchain : ∀ e l mu ec', next.queried (.chain .bottom e l mu) ec' ⊆ {i} := fun e l mu ec' => by
    by_cases hy : Point.chain .bottom e l mu = x
    · refine ((hq _ ec').2.1).trans ?_
      rw [hp e l mu hy.symm]
      exact Finset.insert_subset (Finset.mem_singleton_self i) (hw.chain e l mu ec')
    · rw [(hq _ ec').2.2 hy]
      exact hw.chain e l mu ec'
  have hnext : ∀ e l mu, ¬next.Exposed (.chain .bottom e l mu) :=
    not_exposed_chain ht (hc.trans hw.corrupt) hchain
  have hinv := quiet_oracle hnext (fixedPart w.r)
  have hpre : fixedPart w.r = fixedPart w.r ∧ ∀ e, w.r.signs e = none := ⟨rfl, hw.signs⟩
  have tail : ∀ (w' : StagedRun.World C) (sim : SimulatorState C), fixedPart w'.r = fixedPart w.r →
      (∀ e, w'.r.signs e = none) → w.r.sim.points ⊆ sim.points →
      Quiet i { w'.r with sim, log := next } ∧ fixedPart { w'.r with sim, log := next } = fixedPart w.r ∧
        w.r.sim.points ⊆ sim.points ∧ ∀ y ec', w.r.log.queried y ec' ⊆ next.queried y ec' :=
    fun w' sim hX hs hp => ⟨⟨hc.trans hw.corrupt, hchain, hs⟩, hX, hp, fun y ec' => (hq y ec').1⟩
  by_cases hx : ∃ e l mu, x = .chain .bottom e l mu
  · obtain ⟨w', sim, ⟨hX, hs⟩, hsup, hz⟩ := runSim_state next _ _ hinv hpre _
      (eval_unexposed (by obtain ⟨e, l, mu, rfl⟩ := hx; exact hnext e l mu) _) hy
    have hpts := kept_evalShare _ _ _ _ _ _ _ hsup
    simp only at hpts
    rw [hz]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := tail w' sim hX hs (by rw [hpts]; exact List.subset_cons_self _ _)
    exact ⟨h₁, h₂, h₃, h₄, fun _ => ⟨hpx, fun _ _ _ _ => by simp only; rw [hpts]; exact List.mem_cons_self⟩⟩
  · obtain ⟨w', sim, ⟨hX, hs⟩, hsup, hz⟩ := runSim_state next _ _ hinv hpre _ rfl hy
    rw [hz]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := tail w' sim hX hs (by
      rcases eval_points _ _ _ _ _ _ hsup with h | h <;> rw [h]
      exact List.subset_cons_self _ _)
    exact ⟨h₁, h₂, h₃, h₄, fun _ => ⟨hpx, fun e l mu h => absurd ⟨e, l, mu, h⟩ hx⟩⟩

/-- The parts of the state of `R` that only grow in the phase of the releases. -/
structure Grow (st st' : RState C) : Prop where
  finds : ∀ e f, st.finds e = some f → st'.finds e = some f
  trees : ∀ b t, st.trees b = some t → st'.trees b = some t
  bound : ∀ e m, st.bound e = some m → st'.bound e = some m
  points : st.sim.points ⊆ st'.sim.points
  queried : ∀ y ec, st.log.queried y ec ⊆ st'.log.queried y ec

theorem Grow.refl (st : RState C) : Grow st st :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ => subset_rfl⟩

theorem Grow.trans {st st' st'' : RState C} (h : Grow st st') (h' : Grow st' st'') : Grow st st'' :=
  ⟨fun e f hf => h'.finds e f (h.finds e f hf), fun b t ht => h'.trees b t (h.trees b t ht),
    fun e m hb => h'.bound e m (h.bound e m hb), fun _ hx => h'.points (h.points hx),
    fun y ec => (h.queried y ec).trans (h'.queried y ec)⟩

theorem Grow.of_fixed {st st' : RState C} (h : fixedPart st' = fixedPart st) (hp : st.sim.points ⊆ st'.sim.points)
    (hq : ∀ y ec, st.log.queried y ec ⊆ st'.log.queried y ec) : Grow st st' := by
  simp only [fixedPart, Prod.mk.injEq] at h
  obtain ⟨hb, hf, ht, -⟩ := h
  exact ⟨fun e f h => by rw [hf]; exact h, fun b t h => by rw [ht]; exact h, fun e m h => by rw [hb]; exact h, hp, hq⟩

/-- The facts after a round 2 of `i` with a share at leaf `e` for message `m`. A later corruption of
another operator exposes the chain point and reads its chain value with a `sign`. -/
def Released (i : C.Party) (e : LeafIndex) (m : Message) (st : RState C) : Prop :=
  ∃ l mu found tree, st.finds e = some (some found) ∧ found.2[l] = mu ∧ mu.val < CHAIN_LENGTH - 1 ∧
    st.trees (Tsig.treeOf e) = some (some tree) ∧ st.bound e = some m ∧
    Point.chain .bottom e l mu ∈ st.sim.points ∧ i ∈ st.log.queried (.chain .bottom e l mu) m

theorem Released.grow {i : C.Party} {e : LeafIndex} {m : Message} {st st' : RState C} (h : Released i e m st)
    (hg : Grow st st') : Released i e m st' := by
  obtain ⟨l, mu, found, tree, hf, hl, hmu, ht, hb, hp, hq⟩ := h
  exact ⟨l, mu, found, tree, hg.finds _ _ hf, hl, hmu, hg.trees _ _ ht, hg.bound _ _ hb, hg.points hp, hg.queried _ _ hq⟩

/-- A round 1 in the phase of the releases keeps `Quiet`, the finds, the alternative opening and
the log of the operators. The state only grows. -/
theorem round1_walk (ht : C.t = 2) (pk : PublicKeyA) {i p : C.Party} {J : C.Quorum} {e : LeafIndex} {m : Message}
    {w : StagedRun.World C} (hw : Quiet i w.r) {z : Option Digest × StagedRun.World C}
    (hz : z ∈ support (runW (answerR pk (.round1 p J e m)) w)) :
    Quiet i z.2.r ∧ Grow w.r z.2.r ∧ z.2.r.finds = w.r.finds ∧ z.2.r.alternative = w.r.alternative ∧
      z.2.r.operatorLog = w.r.operatorLog := by
  simp only [answerR] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  by_cases hguard : p ∈ w.r.log.corrupt ∨ p ∉ J.1 ∨ (w.r.bound e).any (· ≠ m) = true
  · simp only [hguard, ↓reduceIte] at hz
    obtain rfl := eq_of_mem_support_runW_pure (α := Option Digest) hz
    exact ⟨hw, Grow.refl _, rfl, rfl, rfl⟩
  simp only [hguard, ↓reduceIte] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_modify] at hy
  subst hy
  obtain ⟨y₁, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨openings, hr₁⟩ := askOpening_state e hy₁
  have hq₁ : Quiet i y₁.2.r := by
    rw [hr₁]
    exact ⟨hw.corrupt, hw.chain, hw.signs⟩
  obtain ⟨hq, hfix, hp, hqu, -⟩ := evalR_quiet ht (fun _ _ _ h => by cases h) hq₁ hz
  have hg₁ : Grow w.r y₁.2.r := by
    rw [hr₁]
    refine ⟨fun _ _ h => h, fun _ _ h => h, fun e' m' h => ?_, fun _ h => h, fun _ _ => subset_rfl⟩
    dsimp only
    by_cases he : e' = e
    · subst he
      rw [Function.update_self, Option.some.injEq]
      by_contra hne
      exact hguard (.inr (.inr (by simp [h, Ne.symm hne])))
    · rw [Function.update_of_ne he]
      exact h
  have hfix' := hfix
  simp only [fixedPart, hr₁, Prod.mk.injEq] at hfix'
  obtain ⟨-, hf, -, -, halt, hop⟩ := hfix'
  exact ⟨hq, hg₁.trans (Grow.of_fixed hfix hp hqu), hf, halt, hop⟩

/-- The leaves with a kept `find` are in `D`. -/
def FindsIn (D : LeafIndex → Prop) (st : RState C) : Prop := ∀ e, (st.finds e).isSome → D e

/-- The facts that each step of a round 2 of `i` keeps from the world `w`. -/
def Kept2 (i : C.Party) (D : LeafIndex → Prop) (w w' : StagedRun.World C) : Prop :=
  Quiet i w'.r ∧ FindsIn D w'.r ∧ Grow w.r w'.r ∧ w'.r.operatorLog = w.r.operatorLog ∧
    w'.r.alternative = w.r.alternative

theorem Kept2.fixed {i : C.Party} {D : LeafIndex → Prop} {w w' w'' : StagedRun.World C} (h : Kept2 i D w w')
    (hq : Quiet i w''.r) (hfix : fixedPart w''.r = fixedPart w'.r) (hp : w'.r.sim.points ⊆ w''.r.sim.points)
    (hqu : ∀ y ec, w'.r.log.queried y ec ⊆ w''.r.log.queried y ec) : Kept2 i D w w'' := by
  have hfix' := hfix
  simp only [fixedPart, Prod.mk.injEq] at hfix'
  obtain ⟨-, hf, -, -, halt, hop⟩ := hfix'
  exact ⟨hq, fun e he => h.2.1 e (by rw [← hf]; exact he), h.2.2.1.trans (Grow.of_fixed hfix hp hqu),
    hop.trans h.2.2.2.1, halt.trans h.2.2.2.2⟩

/-- A round 2 of `i` in the phase of the releases keeps `Quiet`, the log of the operators and the
leaves of the finds in `D`. The state only grows. With a share, it leaves `Released` and keeps the
alternative opening. -/
theorem round2_walk (ht : C.t = 2) (pk : PublicKeyA) {i : C.Party} {J : C.Quorum} {e : LeafIndex} {m : Message}
    {parts : C.Party → Digest} {D : LeafIndex → Prop} (hD : D e) {w : StagedRun.World C} (hw : Quiet i w.r)
    (hf : FindsIn D w.r) {z : Option (Vector (Option Digest) V) × StagedRun.World C}
    (hz : z ∈ support (runW (answerR pk (.round2 i J e m parts)) w)) :
    Quiet i z.2.r ∧ FindsIn D z.2.r ∧ Grow w.r z.2.r ∧ z.2.r.operatorLog = w.r.operatorLog ∧
      (HasShare (C := C) (.round2 i J e m parts) z.1 → Released i e m z.2.r ∧ z.2.r.alternative = w.r.alternative) := by
  have exit : ∀ w', Kept2 i D w w' → Quiet i w'.r ∧ FindsIn D w'.r ∧ Grow w.r w'.r ∧
      w'.r.operatorLog = w.r.operatorLog ∧ (HasShare (C := C) (.round2 i J e m parts) none →
        Released i e m w'.r ∧ w'.r.alternative = w.r.alternative) :=
    fun w' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hs => by simp [HasShare] at hs⟩
  simp only [answerR] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact exit w ⟨hw, hf, Grow.refl _, rfl, rfl⟩
  rename_i hguard
  have hb : w.r.bound e = some m := by
    by_contra h
    exact hguard (.inr (.inr h))
  obtain ⟨⟨tree?, w₁⟩, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨hr₁, ht₁⟩ := ExposureProof.treeR_state pk _ hy₁
  dsimp only at hr₁ ht₁
  have k₁ : Kept2 i D w w₁ := by
    unfold Kept2
    rcases hr₁ with hr₁ | ⟨hnone, hr₁⟩ <;> rw [hr₁]
    · exact ⟨hw, hf, Grow.refl _, rfl, rfl⟩
    · refine ⟨⟨hw.corrupt, hw.chain, hw.signs⟩, hf, ⟨fun _ _ h => h, fun b t h => ?_, fun _ _ h => h,
        fun _ h => h, fun _ _ => subset_rfl⟩, rfl, rfl⟩
      dsimp only
      by_cases hbt : b = Tsig.treeOf e
      · subst hbt
        rw [hnone] at h
        cases h
      · rw [Function.update_of_ne hbt]
        exact h
  rcases tree? with _ | ⟨tree, s⟩
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact exit w₁ k₁
  dsimp only at hz ht₁
  obtain ⟨⟨own?, w₂⟩, hy₂, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨hq₂, hfix₂, hp₂, hqu₂, -⟩ := evalR_quiet ht (fun _ _ _ h => by cases h) k₁.1 hy₂
  have k₂ := k₁.fixed hq₂ hfix₂ hp₂ hqu₂
  rcases own? with _ | own
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact exit w₂ k₂
  dsimp only at hz
  obtain ⟨⟨c, w₃⟩, hy₃, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨hw₃, -⟩ := commitmentR_cached _ _ _ w₂ _ hy₃
  dsimp only at hw₃
  have k₃ : Kept2 i D w w₃ := by
    rw [hw₃]
    exact k₂
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact exit w₃ k₃
  obtain ⟨⟨seed?, w₄⟩, hy₄, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨openings, hr₄⟩ := askOpening_state e hy₄
  dsimp only at hr₄
  have k₄ : Kept2 i D w w₄ := by
    unfold Kept2
    rw [hr₄]
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := k₃.2.2.1
    exact ⟨⟨k₃.1.corrupt, k₃.1.chain, k₃.1.signs⟩, k₃.2.1, ⟨g₁, g₂, g₃, g₄, g₅⟩, k₃.2.2.2.1, k₃.2.2.2.2⟩
  rcases seed? with _ | seed
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact exit w₄ k₄
  dsimp only at hz
  split at hz
  · obtain ⟨y₅, hy₅, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy₅
    subst hy₅
    obtain rfl := eq_of_mem_support_runW_pure hz
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := k₄.2.2.1
    exact ⟨⟨k₄.1.corrupt, k₄.1.chain, k₄.1.signs⟩, k₄.2.1, ⟨g₁, g₂, g₃, g₄, g₅⟩, k₄.2.2.2.1,
      fun hs => by simp [HasShare] at hs⟩
  obtain ⟨⟨found?, w₅⟩, hy₅, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨hr₅, hfound⟩ := ExposureProof.askFind_state e hy₅
  dsimp only at hr₅ hfound
  have k₅ : Kept2 i D w w₅ := by
    unfold Kept2
    rcases hr₅ with hr₅ | ⟨hnone, hr₅⟩ <;> rw [hr₅]
    · exact k₄
    · refine ⟨⟨k₄.1.corrupt, k₄.1.chain, k₄.1.signs⟩, fun e' he' => ?_, ?_, k₄.2.2.2.1, k₄.2.2.2.2⟩
      · by_cases hee : e' = e
        · rw [hee]
          exact hD
        · simp only [Function.update_of_ne hee] at he'
          exact k₄.2.1 e' he'
      · refine k₄.2.2.1.trans ⟨fun e' f h => ?_, fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ => subset_rfl⟩
        dsimp only
        by_cases hee : e' = e
        · subst hee
          rw [hnone] at h
          cases h
        · rw [Function.update_of_ne hee]
          exact h
  rcases found? with _ | ⟨randomizer, codeword⟩
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact exit w₅ k₅
  dsimp only at hz
  obtain ⟨y₆, hy₆, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_modify] at hy₆
  subst hy₆
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := k₅.2.2.1
  have k₆ : Kept2 i D w { w₅ with r := { w₅.r with
      released := Function.update w₅.r.released e (insert i (w₅.r.released e)) } } :=
    ⟨⟨k₅.1.corrupt, k₅.1.chain, k₅.1.signs⟩, k₅.2.1, ⟨g₁, g₂, g₃, g₄, g₅⟩, k₅.2.2.2.1, k₅.2.2.2.2⟩
  obtain ⟨⟨values, w₇⟩, hy₇, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain rfl := eq_of_mem_support_runW_pure hz
  obtain ⟨⟨k₇, hfix₇⟩, hP⟩ := ofFnInOrder_walk (inv := fun W => Kept2 i D w W ∧ fixedPart W.r = fixedPart
      ({ w₅.r with released := Function.update w₅.r.released e (insert i (w₅.r.released e)) } : RState C)) _
    (fun l a W => a.isSome → codeword[l].val < CHAIN_LENGTH - 1 ∧ Point.chain .bottom e l codeword[l] ∈ W.r.sim.points ∧
      i ∈ W.r.log.queried (.chain .bottom e l codeword[l]) m)
    (fun l => by
      split
      · rename_i hmu
        intro W hW z' hz'
        obtain ⟨hq, hfix, hp, hqu, hsome⟩ := evalR_quiet ht (fun _ _ _ _ => rfl) hW.1.1 hz'
        exact ⟨⟨hW.1.fixed hq hfix hp hqu, hfix.trans hW.2⟩, fun ha => ⟨hmu, (hsome ha).2 _ _ _ rfl, (hsome ha).1⟩⟩
      · intro W hW z' hz'
        obtain rfl := eq_of_mem_support_runW_pure hz'
        exact ⟨hW, fun h => by cases h⟩)
    (fun l a l' => by
      split
      · intro W hW z' hz'
        obtain ⟨-, -, hp, hqu, -⟩ := evalR_quiet ht (fun _ _ _ _ => rfl) hW.1.1.1 hz'
        exact fun ha => ⟨(hW.2 ha).1, hp (hW.2 ha).2.1, hqu _ _ (hW.2 ha).2.2⟩
      · intro W hW z' hz'
        obtain rfl := eq_of_mem_support_runW_pure hz'
        exact hW.2)
    _ ⟨k₆, rfl⟩ _ hy₇
  refine ⟨k₇.1, k₇.2.1, k₇.2.2.1, k₇.2.2.2.1, fun hs => ⟨?_, k₇.2.2.2.2⟩⟩
  obtain ⟨_, ⟨⟩, l, hl⟩ := hs
  obtain ⟨hmu, hpt, hq⟩ := hP l hl
  have hfx := hfix₇
  simp only [fixedPart, Prod.mk.injEq] at hfx hfix₂
  have htree : w₅.r.trees = w₁.r.trees := by
    rcases hr₅ with hr₅ | ⟨-, hr₅⟩ <;> rw [hr₅, hr₄, hw₃] <;> exact hfix₂.2.2.1
  refine ⟨l, codeword[l], (randomizer, codeword), (tree, s), ?_, rfl, hmu, ?_, k₇.2.2.1.bound _ _ hb, hpt, hq⟩
  · rw [hfx.2.1]
    exact hfound _ rfl
  · rw [hfx.2.2.1, htree]
    exact ht₁

end ThresholdLeanXmss.Reduction.ExposureControls

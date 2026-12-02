module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ExposureMain

/-!
# The walks of the two-leaf control

Small facts on the steps of `R` for the control `TwoLeafControl` in `ExposureControls.lean`.

- `simulateQ_support` keeps an invariant and gives a result of the program itself.
- `Kept` says that a step of the simulator keeps its list `points`.
- `readF_state`, `evalR_state` and `runSim_state` give what a read, a share and a step of the
  simulator change in the state of `R`.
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

/-! ## A handler keeps an invariant, and its result is a result of the program -/

theorem simulateQ_support {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (RM C))
    (inv : StagedRun.World C → Prop) (h : ∀ t, Triple inv (impl t) fun _ => inv) {α : Type} (oa : OracleComp spec α) :
    Triple inv (simulateQ impl oa) fun a w => inv w ∧ a ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro w hw z hz
      rw [simulateQ_pure, mem_support_runW_pure] at hz
      subst hz
      exact ⟨hw, by simp⟩
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact Triple.bind (h t) fun a => (ih a).mono (fun _ h => h) fun b w hb =>
        ⟨hb.1, by simp only [support_bind, Set.mem_iUnion]; exact ⟨a, by simp, hb.2⟩⟩

/-! ## The list `points` of the simulator -/

/-- A step of the simulator that keeps its list `points`, on each answer of its oracles. -/
def Kept {α : Type} (m : SimulatorM C α) : Prop :=
  ∀ s, ∀ z ∈ support (m.run s), z.2.points = s.points

theorem Kept.pure {α : Type} (a : α) : Kept (Pure.pure a : SimulatorM C α) := by
  intro s z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

theorem Kept.bind {α β : Type} {m : SimulatorM C α} {f : α → SimulatorM C β} (hm : Kept m)
    (hf : ∀ a, Kept (f a)) : Kept (m >>= f) := by
  intro s z hz
  simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [hf y.1 y.2 z hz, hm s y hy]

theorem Kept.map {α β : Type} {m : SimulatorM C α} (g : α → β) (hm : Kept m) : Kept (g <$> m) := by
  rw [map_eq_bind_pure_comp]
  exact hm.bind fun _ => Kept.pure _

theorem Kept.mapM {α β : Type} {f : α → SimulatorM C β} (hf : ∀ a, Kept (f a)) :
    ∀ l : List α, Kept (l.mapM f)
  | [] => by simpa using Kept.pure ([] : List β)
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b => (Kept.mapM hf l).bind fun bs => Kept.pure _

theorem Kept.lift {α : Type} (oa : OracleComp SimulatorSpec α) : Kept (liftM oa : SimulatorM C α) := by
  intro s z hz
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, support_bind, Set.mem_iUnion,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz
  rfl

theorem Kept.get {α : Type} {f : SimulatorState C → SimulatorM C α} (hf : ∀ st, Kept (f st)) :
    Kept ((MonadState.get : SimulatorM C _) >>= f) :=
  fun s z hz => by
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    exact hf s s z hz

theorem Kept.modify (g : SimulatorState C → SimulatorState C) (hg : ∀ s, (g s).points = s.points) :
    Kept (modify g : SimulatorM C Unit) := by
  intro s z hz
  simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hz
  rw [hz, hg]

theorem kept_readHash (input : HashSig.HashInput) : Kept (readHash (C := C) input) := by
  unfold readHash
  refine Kept.get fun st => ?_
  split
  · exact Kept.pure _
  · exact (Kept.lift _).bind fun out =>
      (Kept.modify (fun st => { st with table := Function.update st.table input (some out) }) fun _ => rfl).bind
        fun _ => Kept.pure _

theorem kept_evalShare (keys : OperatorKeys C) (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    Kept (evalShare simulatorHash keys i J x ec) := by
  simp only [evalShare, Tsig.eval, simulatorHash, Tsig.Hash.ofBytes]
  exact (Kept.mapM (fun _ => ((kept_readHash _).map _).map _) _).bind fun _ =>
    (Kept.mapM (fun _ => ((kept_readHash _).map _).map _) _).bind fun _ => Kept.pure _

theorem kept_complete (x : Point) (value : Digest) : Kept (complete (C := C) x value) := by
  unfold complete
  refine Kept.get fun st => ?_
  by_cases h : x ∈ st.completed
  · simp only [h, ↓reduceIte]
    exact Kept.pure _
  simp only [h, ↓reduceIte]
  split
  · exact Kept.modify (fun st => { st with completed := x :: st.completed }) fun _ => rfl
  · rename_i slack _
    have hprf : ∀ T, Kept ((simulatorHash (C := C)).prf (st.master.seeds T) x) := fun T => by
      simp only [simulatorHash, Tsig.Hash.ofBytes]
      exact ((kept_readHash _).map _).map _
    exact (Kept.mapM (fun T => hprf T) _).bind fun others => (Kept.lift _).bind fun rest =>
      (Kept.modify (fun s => { s with table := (Function.update s.table
        (EthLib.Base.listEquivByteArray.symm (Tsig.prfInput (st.master.seeds slack) x))
        (some (programmed (List.foldl Tsig.xor value others) rest))) }) fun _ => rfl).bind fun _ =>
          Kept.modify (fun st => { st with completed := x :: st.completed }) fun _ => rfl

/-- A share of the simulator keeps its list `points`, or it puts the point of the share in front. -/
theorem eval_points (p : C.Party) (J : C.Quorum) (x : Point) (ec : Message) (s : SimulatorState C)
    (z : Digest × SimulatorState C) (hz : z ∈ support (StateT.run (σ := SimulatorState C) ((simulator C).eval p J x ec) s)) :
    z.2.points = s.points ∨ z.2.points = x :: s.points := by
  simp only [simulator, readValue, StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind] at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨v, -, hz⟩ := hz
  have hrest : Kept (C := C) ((MonadState.get : SimulatorM C _) >>= fun st =>
      evalShare simulatorHash (st.master.keys p) p J x ec) := Kept.get fun _ => kept_evalShare _ _ _ _ _
  cases v with
  | some value => exact .inl (((kept_complete x value).bind fun _ => hrest) s z hz)
  | none =>
      simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
      exact .inr (hrest _ z hz)

/-! ## The staged requests of a read -/

/-- The leaf indices of the `sign` requests in a log of the staged game, in order. -/
def signedLeaves (log : StagedLog) : List LeafIndex := (log.map (·.1)).filterMap signedLeaf

theorem signedLeaves_append (log log' : StagedLog) :
    signedLeaves (log ++ log') = signedLeaves log ++ signedLeaves log' := by
  simp [signedLeaves]

/-- A run of `R` only adds requests to the log of the staged game. -/
theorem signedLeaves_mono {α : Type} {m : RM C α} {w : StagedRun.World C} {z : α × StagedRun.World C}
    (hz : z ∈ support (runW m w)) {e : LeafIndex} (he : e ∈ signedLeaves w.log) : e ∈ signedLeaves z.2.log := by
  obtain ⟨-, added, h⟩ := runW_mono m w z hz
  rw [h, signedLeaves_append]
  exact List.mem_append_left _ he

theorem askOpening_state (e : LeafIndex) {w : StagedRun.World C} {z : Option Digest × StagedRun.World C}
    (hz : z ∈ support (runW (askOpening e : RM C _) w)) : ∃ openings, z.2.r = { w.r with openings } := by
  unfold askOpening at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨_, rfl⟩
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨_, rfl⟩
  · obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, -, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hz
    subst hw₁
    obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy'
    subst hy'
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨_, rfl⟩

theorem askSign_state (e : LeafIndex) {w : StagedRun.World C} {z : Option Signature × StagedRun.World C}
    (hz : z ∈ support (runW (askSign e : RM C _) w)) :
    ∃ signs, z.2.r = { w.r with signs } ∧
      (∀ e', signs e' ≠ w.r.signs e' → e' = e ∧ w.r.signs e = none ∧ e ∈ signedLeaves z.2.log) ∧
      ((w.r.bound e).isSome → (signs e).isSome) := by
  unfold askSign at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · rename_i kept hsigns
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨w.r.signs, rfl, fun _ h => absurd rfl h, fun _ => by rw [hsigns]; rfl⟩
  · rename_i hsigns hbound
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨w.r.signs, rfl, fun _ h => absurd rfl h, fun h => by rw [hbound] at h; cases h⟩
  · rename_i m hsigns hbound
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, -, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hz
    subst hw₁
    obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy'
    subst hy'
    obtain rfl := eq_of_mem_support_runW_pure hz
    refine ⟨_, rfl, fun e' h => ?_, fun _ => by simp⟩
    by_cases he : e' = e
    · subst he
      exact ⟨rfl, hsigns, by simp [signedLeaves, signedLeaf]⟩
    · exact absurd (Function.update_of_ne he _ _) h

/-- What a read of `f` changes in the state of `R`, namely the openings and the signatures. A
signature changes only at a chain point, by a new `sign` request. A selected chain point gets
one. -/
theorem readF_state (x : Point) {w : StagedRun.World C} {z : Digest × StagedRun.World C}
    (hz : z ∈ support (runW (readF x : RM C Digest) w)) :
    ∃ openings signs, z.2.r = { w.r with openings, signs } ∧
      (∀ e, signs e ≠ w.r.signs e → (∃ l mu, x = .chain .bottom e l mu) ∧ w.r.signs e = none ∧
        e ∈ signedLeaves z.2.log) ∧
      (∀ e l mu found tree, x = .chain .bottom e l mu → w.r.finds e = some (some found) → found.2[l] = mu →
        mu.val < CHAIN_LENGTH - 1 → w.r.trees (Tsig.treeOf e) = some (some tree) → (w.r.bound e).isSome →
        (signs e).isSome) := by
  unfold readF at hz
  split at hz
  · rename_i e
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨openings, hr⟩ := askOpening_state e hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨openings, w.r.signs, by rw [hr], fun _ h => absurd rfl h, fun _ _ _ _ _ h => by cases h⟩
  · rename_i e l mu
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_get] at hy
    subst hy
    dsimp only at hz
    split at hz
    · rename_i r cw tree s hf ht
      split at hz
      · rename_i hsel
        obtain ⟨⟨σ?, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
        obtain ⟨signs, hr, hch, hpos⟩ := askSign_state e hy
        have hz2 : z.2 = w₁ := by
          split at hz <;> exact (Prod.ext_iff.1 (eq_of_mem_support_runW_pure hz)).2
        rw [hz2]
        refine ⟨w.r.openings, signs, hr, fun e' h => ?_, fun e' l' mu' found tree' hx _ _ _ _ hb => ?_⟩
        · obtain ⟨rfl, h₁, h₂⟩ := hch e' h
          exact ⟨⟨l, mu, rfl⟩, h₁, h₂⟩
        · cases hx
          exact hpos hb
      · rename_i hsel
        obtain rfl := eq_of_mem_support_runW_pure hz
        refine ⟨_, _, rfl, fun _ h => absurd rfl h, fun e' l' mu' found tree' hx hf' hcw hmu _ _ => ?_⟩
        cases hx
        rw [hf] at hf'
        cases hf'
        exact absurd ⟨hcw, hmu⟩ hsel
    · rename_i hmiss
      obtain rfl := eq_of_mem_support_runW_pure hz
      refine ⟨_, _, rfl, fun _ h => absurd rfl h, fun e' l' mu' found tree' hx hf' _ _ ht' _ => ?_⟩
      cases hx
      exact absurd (hmiss _ _ _ _ hf' ht') id
  · rename_i _ hother
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨_, _, rfl, fun _ h => absurd rfl h, fun e' l' mu' _ _ hx => absurd hx (hother _ _ _)⟩

/-- What a query of the simulator changes in the state of `R`. A signature changes only at an
exposed chain point, by a new `sign` request. An exposed selected chain point gets one. -/
theorem simulatorOracle_state (log : Log C) (q : SimulatorSpec.Domain) {w : StagedRun.World C}
    {z : SimulatorSpec.Range q × StagedRun.World C} (hz : z ∈ support (runW (simulatorOracle log q) w)) :
    ∃ openings signs, z.2.r = { w.r with openings, signs } ∧
      (∀ e, signs e ≠ w.r.signs e → (∃ l mu, q = .inr (.chain .bottom e l mu) ∧ log.Exposed (.chain .bottom e l mu)) ∧
        w.r.signs e = none ∧ e ∈ signedLeaves z.2.log) ∧
      (∀ e l mu found tree, q = .inr (.chain .bottom e l mu) → log.Exposed (.chain .bottom e l mu) →
        w.r.finds e = some (some found) → found.2[l] = mu → mu.val < CHAIN_LENGTH - 1 →
        w.r.trees (Tsig.treeOf e) = some (some tree) → (w.r.bound e).isSome → (signs e).isSome) := by
  rcases q with n | x
  · rw [ExposureProof.coin_world n log hz]
    exact ⟨_, _, rfl, fun _ h => absurd rfl h, fun _ _ _ _ _ h => by cases h⟩
  · simp only [simulatorOracle] at hz
    split at hz
    · rename_i hx
      obtain ⟨y, hy, rfl⟩ := (mem_support_runW_map _ _ _ _).1 hz
      obtain ⟨openings, signs, hr, hch, hpos⟩ := readF_state x hy
      refine ⟨openings, signs, hr, fun e h => ?_, fun e l mu found tree hq _ => ?_⟩
      · obtain ⟨⟨l, mu, rfl⟩, h₁, h₂⟩ := hch e h
        exact ⟨⟨l, mu, rfl, hx⟩, h₁, h₂⟩
      · cases hq
        exact hpos e l mu found tree rfl
    · rename_i hx
      obtain rfl := eq_of_mem_support_runW_pure hz
      refine ⟨_, _, rfl, fun _ h => absurd rfl h, fun e l mu found tree hq hexp => ?_⟩
      cases hq
      exact absurd hexp hx

/-- A step of the simulator under a log, with an invariant that each query of the simulator keeps.
The result and the new state of the simulator come from `prog`, a program with the same run. -/
theorem runSim_state {α : Type} (log : Log C) (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α)
    (inv : StagedRun.World C → Prop) (hinv : ∀ q, Triple inv (simulatorOracle log q) fun _ => inv)
    {w : StagedRun.World C} (hw : inv w) (prog : OracleComp SimulatorSpec (α × SimulatorState C))
    (hprog : simulateQ (simulatorOracle log) (step.run w.r.sim) = simulateQ (simulatorOracle log) prog)
    {z : α × StagedRun.World C} (hz : z ∈ support (runW (runSim log step) w)) :
    ∃ w' sim, inv w' ∧ (z.1, sim) ∈ support prog ∧ z.2 = { w' with r := { w'.r with sim, log } } := by
  unfold runSim at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  obtain ⟨⟨⟨a, sim⟩, w'⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [hprog] at hy
  obtain ⟨hw', hsup⟩ := simulateQ_support _ inv hinv _ w hw _ hy
  obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_modify] at hy'
  subst hy'
  obtain rfl := eq_of_mem_support_runW_pure hz
  exact ⟨w', sim, hw', hsup, rfl⟩

/-- A share at a point that is not exposed reads nothing, and the simulator keeps the point. -/
theorem eval_unexposed {next : Log C} {p : C.Party} {J : C.Quorum} {x : Point} {ec : Message}
    (hx : ¬next.Exposed x) (s : SimulatorState C) :
    simulateQ (simulatorOracle next) (StateT.run (σ := SimulatorState C) ((simulator C).eval p J x ec) s) =
      simulateQ (simulatorOracle next)
        (StateT.run (evalShare simulatorHash (s.master.keys p) p J x ec) { s with points := x :: s.points }) := by
  simp only [simulator, readValue, StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind]
  rw [simulateQ_bind]
  erw [simulateQ_spec_query]
  simp [simulatorOracle, hx, StateT.run_bind, StateT.run_modify, StateT.run_get]

/-- A vector computed in order, with a fact on each entry that the later entries keep. -/
theorem ofFnInOrder_walk {inv : StagedRun.World C → Prop} {α : Type} {n : ℕ} (f : Fin n → RM C α)
    (P : Fin n → α → StagedRun.World C → Prop) (h : ∀ l, Triple inv (f l) fun a w => inv w ∧ P l a w)
    (hkeep : ∀ l a l', Triple (fun w => inv w ∧ P l a w) (f l') fun _ w => P l a w) :
    Triple inv (HashSig.ofFnInOrder n f) fun v w => inv w ∧ ∀ l, P l v[l] w := by
  unfold HashSig.ofFnInOrder
  suffices ∀ k acc hk, Triple (fun w => inv w ∧ ∀ (l : Fin n) (hl : l.val < acc.size), P l acc[l] w)
      (HashSig.ofFnInOrder.go n f k acc hk) fun v w => inv w ∧ ∀ l, P l v[l] w from
    (this _ _ _).mono (fun w hw => ⟨hw, fun l hl => by simp at hl⟩) fun _ _ h => h
  intro k
  induction k with
  | zero =>
      intro acc hk
      refine (Triple.pure (post := fun v w => inv w ∧ ∀ l, P l v[l] w) _).mono (fun w hw => ?_) fun _ _ h => h
      exact ⟨hw.1, fun l => hw.2 l (by omega)⟩
  | succ k ih =>
      intro acc hk
      rw [HashSig.ofFnInOrder.go]
      refine Triple.bind (mid := fun x w => inv w ∧ P ⟨acc.size, by omega⟩ x w ∧
          ∀ (l : Fin n) (hl : l.val < acc.size), P l acc[l] w)
        (fun w hw z hz => ⟨(h _ w hw.1 z hz).1, (h _ w hw.1 z hz).2,
          fun l hl => hkeep l _ _ w ⟨hw.1, hw.2 l hl⟩ z hz⟩)
        fun x => (ih _ _).mono (fun w hw => ⟨hw.1, ?_⟩) fun _ _ h => h
      intro l hl
      show P l (acc.push x)[l.val] w
      rw [Array.getElem_push]
      split
      · exact hw.2.2 l ‹_›
      · rename_i hlt
        simp only [Array.size_push] at hl
        have hle : l = ⟨acc.size, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hle]
        exact hw.2.1

end ThresholdLeanXmss.Reduction.ExposureControls

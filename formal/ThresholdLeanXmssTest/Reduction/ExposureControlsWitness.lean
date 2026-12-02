module

public import ThresholdLeanXmssTest.Reduction.ExposureControlsWitnessRun
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRound1Run
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRound2Tail
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTreeFrame
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.ChargeCollision

/-!
# The two-release witness: one release under the fixed answers

On the committee `C₂` with `t = 2` and the quorum `{i₀, j₀}`, a release of `i₀` at a ready leaf
index is share-bearing under the fixed answers `good` (`release_one`).
The release keeps the other leaf indices of its bottom tree ready (`ready_after`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ExposureControlsWitness

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Base (listEquivByteArray)
open LeanXmssStaged (PublicKeyA schemeA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedCoupling ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point)

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The instance -/

/-- The committee of the witness, with `t = 2` and three operators. -/
def C₂ : Committee := ⟨2, by decide⟩

def i₀ : C₂.Party := ⟨0, by decide⟩

def j₀ : C₂.Party := ⟨1, by decide⟩

def J₀ : C₂.Quorum := ⟨{i₀, j₀}, by decide⟩

/-- The term that `i₀` does not give in `J₀`. -/
def T₀ : C₂.Term := ⟨{i₀}, by decide⟩

def m₀ : Message := ⟨0, 0, 0, 0⟩

theorem T₀_not_mem : T₀ ∉ Tsig.L J₀ i₀ := by decide

theorem J₀_mem : ∀ q ∈ J₀.1, q = i₀ ∨ q = j₀ := by decide

abbrev rnd (e : LeafIndex) : Point := .randomizer .bottom e

/-- The world before the release at `e`. -/
structure Ready (pk : PublicKeyA) (e : LeafIndex) (w : StagedRun.World C₂) : Prop where
  agrees : w.cache.AgreesWithFn good
  alt : w.r.alternative = none
  log : LogOk i₀ j₀ m₀ w.r.log w.r.openings
  fresh : ∀ ec, w.r.log.queried (rnd e) ec = ∅
  bound : w.r.bound e = none
  opening : w.r.openings e = none
  find : w.r.finds e = none
  signer : w.signer.bound e = none
  seeds : Function.Injective w.r.sim.master.seeds
  table : w.r.sim.table (pIn (w.r.sim.master.seeds T₀) (rnd e)) = none
  completed : rnd e ∉ w.r.sim.completed
  comm : ∀ e' : LeafIndex, pk.commitments[e'.toNat]? = some (halfOf 0 L₀)
  tree : (w.r.trees (Tsig.treeOf e) = none ∧ w.signer.secretKey.cache = []) ∨
    ∃ tree ts, w.r.trees (Tsig.treeOf e) = some (some (tree, ts)) ∧ ∀ k : Fin (2 ^ LAYER_HEIGHT), tree.commitments[k] = halfOf 0 L₀

/-! ## One release -/

/-- A round 1 of `p` at `e`. -/
def round1R (pk : PublicKeyA) (p : C₂.Party) (e : LeafIndex) : RM C₂ (Option Digest) :=
  operatorR pk (.round1 p J₀ e m₀)

/-- The round 2 of `i₀` at `e` with the part of `j₀`. -/
def round2R (pk : PublicKeyA) (e : LeafIndex) (part : Option Digest) : RM C₂ (Option (Vector (Option Digest) V)) :=
  operatorR pk (.round2 i₀ J₀ e m₀ fun _ => part.getD ⟨0, 0⟩)

theorem simulateQ_releaseAt (pk : PublicKeyA) (e : LeafIndex) :
    simulateQ (ownR (C := C₂) + operatorR (C := C₂) pk) (releaseAt i₀ j₀ J₀ e m₀) =
      round1R pk i₀ e >>= fun _ => round1R pk j₀ e >>= round2R pk e := by
  simp only [releaseAt, simulateQ_bind, ExposureControls.simulateQ_askOperator]
  exact bind_congr fun _ => bind_congr fun x => ExposureControls.simulateQ_askOperator _ _

theorem rightRun_round1R (pk : PublicKeyA) (p : C₂.Party) (e : LeafIndex) (w : StagedRun.World C₂)
    (h : w.r.alternative = none) (hlog : LogOk i₀ j₀ m₀ w.r.log w.r.openings) (hp : p ∈ J₀.1)
    (hb : w.r.bound e = none ∨ w.r.bound e = some m₀) :
    rightRun good (round1R pk p e) w = rightRun good (do
        modify fun st => { st with bound := Function.update st.bound e (some m₀) }
        let _ ← askOpening e
        evalR p J₀ (rnd e) m₀) { w with r := w.r } >>= fun z =>
      pure (z.1, { z.2 with r := { z.2.r with operatorLog := z.2.r.operatorLog ++ [⟨.round1 p J₀ e m₀, z.1⟩] } }) := by
  have hg : ¬(p ∈ w.r.log.corrupt ∨ p ∉ J₀.1 ∨ (w.r.bound e).any (· ≠ m₀) = true) := by
    rcases hb with hb | hb <;> simp [hlog.corrupt, hp, hb]
  have := rightRun_operatorR pk (.round1 p J₀ e m₀) w h
  rw [Round1Proof.answerR_round1, rightRun_bind, rightRun_get, pure_bind] at this
  have h2 : rightRun good (round1R pk p e) w = rightRun good (if p ∈ w.r.log.corrupt ∨ p ∉ J₀.1 ∨
      (w.r.bound e).any (· ≠ m₀) then (pure none : RM C₂ (Option Digest)) else do
        modify fun st => { st with bound := Function.update st.bound e (some m₀) }
        let _ ← askOpening e
        evalR p J₀ (rnd e) m₀) w >>= fun z =>
      pure (z.1, { z.2 with r := { z.2.r with operatorLog := z.2.r.operatorLog ++ [⟨.round1 p J₀ e m₀, z.1⟩] } }) :=
    this
  rw [ite_eq_right hg] at h2
  exact h2

/-- A share of `p` at `x` in `R` under `good`, with the facts of the log. -/
theorem evalR_good (p : C₂.Party) (x : Point) (w : StagedRun.World C₂) (hlog : LogOk i₀ j₀ m₀ w.r.log w.r.openings)
    (hp : p ∈ J₀.1) (hjx : p = j₀ → ∃ e sd, x = rnd e ∧ w.r.openings e = some sd)
    (y : Option Digest × StagedRun.World C₂) (hy : y ∈ support (rightRun good (evalR p J₀ x m₀) w)) :
    ∃ next s, w.r.log.step true (.eval p J₀ x m₀) = some next ∧ LogOk i₀ j₀ m₀ next w.r.openings ∧
      s ∈ support (simRun (readsOf next w.r.openings) ((simulator C₂).eval p J₀ x m₀) w.r.sim) ∧
      y = (some s.1, { w with r := { w.r with sim := s.2, log := next } }) := by
  obtain ⟨next, hstep⟩ := step_eval w.r.log (by simp [hlog.corrupt]) hp (hlog.context x)
  have hlog' := hlog.step hstep (J₀_mem p hp) hjx
  rw [ShareCommon.rightRun_evalR good w hstep] at hy
  erw [rightRun_runSim next _ w (hread_of next w fun x hx => hlog'.exposed rfl hx)] at hy
  simp only [support_map, Set.mem_image] at hy
  obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hy
  exact ⟨next, s, hstep, hlog', hs, rfl⟩
/-- The opening seed of the staged signer at `e`. -/
abbrev seedAt (w : StagedRun.World C₂) (e : LeafIndex) : Option (Option Digest) := some (some (w.signer.key.seed .bottom e))

/-- The first round 1 of `i₀` at `e` makes the `opening` request and then a share of the
simulator. -/
theorem round1_new (pk : PublicKeyA) (e : LeafIndex) (w : StagedRun.World C₂) (hag : w.cache.AgreesWithFn good)
    (halt : w.r.alternative = none) (hlog : LogOk i₀ j₀ m₀ w.r.log w.r.openings) (hb : w.r.bound e = none)
    (ho : w.r.openings e = none) (hs : w.signer.bound e = none) (y : Option Digest × StagedRun.World C₂)
    (hy : y ∈ support (rightRun good (round1R pk i₀ e) w)) :
    ∃ c next s, c.AgreesWithFn good ∧ w.r.log.step true (.eval i₀ J₀ (rnd e) m₀) = some next ∧
      LogOk i₀ j₀ m₀ next (Function.update w.r.openings e (seedAt w e)) ∧
      s ∈ support (simRun (readsOf next (Function.update w.r.openings e (seedAt w e)))
        ((simulator C₂).eval i₀ J₀ (rnd e) m₀) w.r.sim) ∧
      y = (some s.1, ⟨{ w.r with
            sim := s.2, log := next, bound := Function.update w.r.bound e (some m₀),
            openings := Function.update w.r.openings e (seedAt w e),
            operatorLog := w.r.operatorLog ++ [⟨.round1 i₀ J₀ e m₀, some s.1⟩] },
          w.signer.bind e m₀, w.log ++ [⟨.opening e m₀, some (.opening e (w.signer.key.seed .bottom e))⟩], c⟩) := by
  rw [rightRun_round1R pk i₀ e w halt hlog (by decide) (.inl hb), rightRun_bind, rightRun_modify, pure_bind,
    rightRun_bind] at hy
  obtain ⟨c, hrun, hc⟩ := Round1Proof.rightRun_askOpening_fresh good (Round1Proof.bindRight e m₀ w) hag ho
    (Function.update_self ..) hs
  dsimp only at hy
  rw [hrun, pure_bind, mem_support_bind_iff] at hy
  obtain ⟨a, ha, hy⟩ := hy
  rw [mem_support_pure_iff] at hy
  subst hy
  have hl : LogOk i₀ j₀ m₀ w.r.log (Function.update w.r.openings e (seedAt w e)) :=
    hlog.withOpenings fun e' sd h => by
      by_cases he : e' = e
      · subst he; rw [ho] at h; cases h
      · simp only [Function.update_of_ne he]; exact h
  obtain ⟨next, s, hstep, hlog', hs', rfl⟩ := evalR_good i₀ (rnd e) _ hl (by decide)
    (fun h => absurd h (by decide)) a ha
  exact ⟨c, next, s, hc, hstep, hlog', hs', rfl⟩

/-- The round 1 of `j₀` after the opening at `e` makes a share of the simulator. -/
theorem round1_kept (pk : PublicKeyA) (e : LeafIndex) (w : StagedRun.World C₂) (halt : w.r.alternative = none)
    (hlog : LogOk i₀ j₀ m₀ w.r.log w.r.openings) (hb : w.r.bound e = some m₀) {sd : Option Digest}
    (ho : w.r.openings e = some sd) (y : Option Digest × StagedRun.World C₂)
    (hy : y ∈ support (rightRun good (round1R pk j₀ e) w)) :
    ∃ next s, w.r.log.step true (.eval j₀ J₀ (rnd e) m₀) = some next ∧ LogOk i₀ j₀ m₀ next w.r.openings ∧
      s ∈ support (simRun (readsOf next w.r.openings) ((simulator C₂).eval j₀ J₀ (rnd e) m₀) w.r.sim) ∧
      y = (some s.1, ⟨{ w.r with
            sim := s.2, log := next, bound := Function.update w.r.bound e (some m₀),
            operatorLog := w.r.operatorLog ++ [⟨.round1 j₀ J₀ e m₀, some s.1⟩] }, w.signer, w.log, w.cache⟩) := by
  rw [rightRun_round1R pk j₀ e w halt hlog (by decide) (.inr hb), rightRun_bind, rightRun_modify, pure_bind,
    rightRun_bind] at hy
  dsimp only at hy
  rw [rightRun_askOpening_kept good (Round1Proof.bindRight e m₀ w) ho, pure_bind, mem_support_bind_iff] at hy
  obtain ⟨a, ha, hy⟩ := hy
  rw [mem_support_pure_iff] at hy
  subst hy
  obtain ⟨next, s, hstep, hlog', hs', rfl⟩ := evalR_good j₀ (rnd e) (Round1Proof.bindRight e m₀ w) hlog (by decide)
    (fun _ => ⟨e, sd, rfl, ho⟩) a ha
  exact ⟨next, s, hstep, hlog', hs', rfl⟩

/-- A vector computed in order under `good`, with a fact on each entry. -/
theorem ofFnInOrder_good {inv : StagedRun.World C₂ → Prop} {α : Type} {n : ℕ} (f : Fin n → RM C₂ α)
    (P : Fin n → α → Prop) (h : ∀ l w, inv w → ∀ y ∈ support (rightRun good (f l) w), inv y.2 ∧ P l y.1)
    (w : StagedRun.World C₂) (hw : inv w) :
    ∀ z ∈ support (rightRun good (HashSig.ofFnInOrder n f) w), inv z.2 ∧ ∀ l, P l z.1[l] := by
  unfold HashSig.ofFnInOrder
  suffices ∀ k acc hk w, inv w → (∀ (l : Fin n) (hl : l.val < acc.size), P l acc[l]) →
      ∀ z ∈ support (rightRun good (HashSig.ofFnInOrder.go n f k acc hk) w), inv z.2 ∧ ∀ l, P l z.1[l] from
    this _ _ _ w hw fun l hl => by simp at hl
  intro k
  induction k with
  | zero =>
    intro acc hk w hw hacc z hz
    rw [HashSig.ofFnInOrder.go, rightRun_pure, mem_support_pure_iff] at hz
    subst hz
    exact ⟨hw, fun l => hacc l (by omega)⟩
  | succ k ih =>
    intro acc hk w hw hacc z hz
    rw [HashSig.ofFnInOrder.go, rightRun_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hy1, hy2⟩ := h _ w hw y hy
    refine ih _ _ y.2 hy1 (fun l hl => ?_) z hz
    show P l (acc.push y.1)[l.val]
    rw [Array.getElem_push]
    split
    · exact hacc l ‹_›
    · simp only [Array.size_push] at hl
      have hle : l = ⟨acc.size, by omega⟩ := Fin.ext (by simp only; omega)
      rw [hle]
      exact hy2

/-! ## The frame of one release -/

/-- A share of the simulator at `x` changes the table only at inputs of `x`. It keeps the master
key and adds at most `x` to `completed`. -/
theorem eval_frame (v : Point → Option Digest) (p : C₂.Party) (J : C₂.Quorum) (x : Point) (ec : Message)
    (s : SimulatorState C₂) (hinj : Function.Injective s.master.seeds) (z : Digest × SimulatorState C₂)
    (hz : z ∈ support (simRun v ((simulator C₂).eval p J x ec) s)) :
    z.2.master = s.master ∧ (∀ k, z.2.table k ≠ s.table k → AtPoint (C := C₂) x k) ∧
      ∀ y ∈ z.2.completed, y = x ∨ y ∈ s.completed := by
  cases hv : v x with
  | none =>
    obtain ⟨m, c, -, d, -⟩ := eval_none v p J x ec hv s z hz
    exact ⟨m, fun k hk => (d k hk).atPoint, fun y hy => .inr (c ▸ hy)⟩
  | some val =>
    obtain ⟨m, -, d, c, -⟩ := eval_some v p J x ec hv s hinj z hz
    exact ⟨m, d, fun y hy => (c y).1 hy⟩

/-- What a release at `e` keeps of the world `w` for the other leaf indices. -/
structure Keep (e : LeafIndex) (w w' : StagedRun.World C₂) : Prop where
  alt : w'.r.alternative = w.r.alternative
  master : w'.r.sim.master = w.r.sim.master
  table : ∀ k, w'.r.sim.table k ≠ w.r.sim.table k → ∃ x, AtPoint (C := C₂) x k ∧ ∀ e', e' ≠ e → x ≠ rnd e'
  completed : ∀ x ∈ w'.r.sim.completed, x ∈ w.r.sim.completed ∨ ∀ e', e' ≠ e → x ≠ rnd e'
  other : ∀ e', e' ≠ e → w'.r.bound e' = w.r.bound e' ∧ w'.r.openings e' = w.r.openings e' ∧
    w'.r.finds e' = w.r.finds e' ∧ w'.signer.bound e' = w.signer.bound e' ∧
    ∀ ec, w'.r.log.queried (rnd e') ec = w.r.log.queried (rnd e') ec
  trees : ∀ b t, w.r.trees b = some t → w'.r.trees b = some t

theorem Keep.trans {e : LeafIndex} {w w' w'' : StagedRun.World C₂} (h : Keep e w w') (h' : Keep e w' w'') :
    Keep e w w'' := by
  refine ⟨h'.alt.trans h.alt, h'.master.trans h.master, fun k hk => ?_, fun x hx => ?_, fun e' he => ?_,
    fun b t hb => h'.trees b t (h.trees b t hb)⟩
  · by_cases h1 : w'.r.sim.table k = w.r.sim.table k
    · exact h'.table k (h1 ▸ hk)
    · exact h.table k h1
  · rcases h'.completed x hx with h1 | h1
    · exact h.completed x h1
    · exact .inr h1
  · obtain ⟨a, b, c, d, f⟩ := h.other e' he
    obtain ⟨a', b', c', d', f'⟩ := h'.other e' he
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, fun ec => (f' ec).trans (f ec)⟩

/-- A step that keeps the simulator and the log of the threshold-PRF experiment, and changes the
other fields only at `e`. -/
theorem keep_fields {e : LeafIndex} {w w' : StagedRun.World C₂} (hsim : w'.r.sim = w.r.sim)
    (hlog : w'.r.log = w.r.log) (halt : w'.r.alternative = w.r.alternative)
    (hother : ∀ e', e' ≠ e → w'.r.bound e' = w.r.bound e' ∧ w'.r.openings e' = w.r.openings e' ∧
      w'.r.finds e' = w.r.finds e' ∧ w'.signer.bound e' = w.signer.bound e')
    (htrees : ∀ b t, w.r.trees b = some t → w'.r.trees b = some t) : Keep e w w' := by
  refine ⟨halt, by rw [hsim], fun k hk => absurd (by rw [hsim]) hk, fun x hx => .inl (hsim ▸ hx), fun e' he => ?_,
    htrees⟩
  obtain ⟨a, b, c, d⟩ := hother e' he
  exact ⟨a, b, c, d, fun ec => by rw [hlog]⟩

/-- A share of the simulator in `R` at a point that is no randomizer point of another leaf index. -/
theorem keep_sim {e : LeafIndex} {w w' : StagedRun.World C₂} {v : Point → Option Digest} {p : C₂.Party}
    {x : Point} {next : Log C₂} {s : Digest × SimulatorState C₂} (hinj : Function.Injective w.r.sim.master.seeds)
    (hx : ∀ e', e' ≠ e → x ≠ rnd e') (hst : w.r.log.step true (.eval p J₀ x m₀) = some next)
    (hs : s ∈ support (simRun v ((simulator C₂).eval p J₀ x m₀) w.r.sim)) (hsim : w'.r.sim = s.2)
    (hlog : w'.r.log = next) (halt : w'.r.alternative = w.r.alternative) (hb : w'.r.bound = w.r.bound)
    (ho : w'.r.openings = w.r.openings) (hf : w'.r.finds = w.r.finds) (hsb : w'.signer.bound = w.signer.bound)
    (ht : w'.r.trees = w.r.trees) : Keep e w w' := by
  obtain ⟨hm, htab, hc⟩ := eval_frame v p J₀ x m₀ _ hinj s hs
  obtain ⟨-, -, hq, -, -⟩ := step_eval_some hst
  refine ⟨halt, by rw [hsim, hm], fun k hk => ⟨x, htab k (by rwa [hsim] at hk), hx⟩, fun y hy => ?_,
    fun e' he => ⟨by rw [hb], by rw [ho], by rw [hf], by rw [hsb], fun ec => ?_⟩, fun b t h => by rw [ht]; exact h⟩
  · rcases hc y (by rwa [hsim] at hy) with rfl | h
    · exact .inr hx
    · exact .inl h
  · rw [hlog, hq, ite_eq_right (fun h => hx e' he h.1.symm)]

/-- In the loop of the shares at the selected positions under `good`, the share at chain 0 exists.
The loop keeps the log facts and the frame of the release at `e`. -/
theorem loop_good (e : LeafIndex) (w : StagedRun.World C₂) (hlog : LogOk i₀ j₀ m₀ w.r.log w.r.openings)
    (hinj : Function.Injective w.r.sim.master.seeds) (y : Vector (Option Digest) V × StagedRun.World C₂)
    (hy : y ∈ support (rightRun good (HashSig.ofFnInOrder V fun l =>
      if x₀[l].val < CHAIN_LENGTH - 1 then evalR i₀ J₀ (.chain .bottom e l x₀[l]) m₀ else pure none) w)) :
    y.1[0].isSome ∧ LogOk i₀ j₀ m₀ y.2.r.log y.2.r.openings ∧ Keep e w y.2 ∧ y.2.r.trees = w.r.trees := by
  have h := ofFnInOrder_good
    (inv := fun w' => LogOk i₀ j₀ m₀ w'.r.log w'.r.openings ∧ Keep e w w' ∧ w'.r.trees = w.r.trees)
    (fun l => if x₀[l].val < CHAIN_LENGTH - 1 then evalR i₀ J₀ (.chain .bottom e l x₀[l]) m₀ else pure none)
    (fun l a => x₀[l].val < CHAIN_LENGTH - 1 → a.isSome) (fun l w' hw' y' hy' => by
      split_ifs at hy' with hl
      · obtain ⟨next, s, hst, hlog', hs, rfl⟩ :=
          evalR_good i₀ _ w' hw'.1 (by decide) (fun h => absurd h (by decide)) y' hy'
        exact ⟨⟨hlog', hw'.2.1.trans (keep_sim (hw'.2.1.master ▸ hinj) (fun _ _ h => by cases h) hst hs rfl rfl
          rfl rfl rfl rfl rfl rfl), hw'.2.2⟩, fun _ => rfl⟩
      · rw [rightRun_pure, mem_support_pure_iff] at hy'
        subst hy'
        exact ⟨hw', fun h => absurd h hl⟩) w
    ⟨hlog, keep_fields rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ h => h, rfl⟩ y hy
  exact ⟨h.2 ⟨0, by decide⟩ x₀_zero, h.1⟩

/-- In the tail of a round 2 under `good`, the commitment check passes, and the combined seed is
the seed of `opening`. The search succeeds at its first trial, and the share at chain 0 exists. -/
theorem tail_good (pk : PublicKeyA) (tree : Tsig.BottomTree) (e : LeafIndex) (parts : C₂.Party → Digest)
    (own : Digest) (w : StagedRun.World C₂) (hag : w.cache.AgreesWithFn good)
    (hlog : LogOk i₀ j₀ m₀ w.r.log w.r.openings) (hb : w.r.bound e = some m₀) (hsb : w.signer.bound e = some m₀)
    (hf : w.r.finds e = none) {sd : Digest} (ho : w.r.openings e = some (some sd))
    (htree : tree.commitments[Tsig.keyOf e] = halfOf 0 L₀) (hc : Tsig.combine J₀ (Function.update parts i₀ own) = sd)
    (hinj : Function.Injective w.r.sim.master.seeds) (z : Option (Vector (Option Digest) V) × StagedRun.World C₂)
    (hz : z ∈ support (rightRun good (Round2Proof.rightTail pk tree i₀ J₀ e m₀ parts own) w)) :
    (∃ values : Vector (Option Digest) V, z.1 = some values ∧ values[0].isSome) ∧ Keep e w z.2 ∧
      LogOk i₀ j₀ m₀ z.2.r.log z.2.r.openings ∧ z.2.r.trees = w.r.trees := by
  obtain ⟨c₁, hcm, hc₁⟩ := Round2Proof.rightRun_commitmentR good pk.publicKey.publicParam e
    (Tsig.combine J₀ (Function.update parts i₀ own)) w hag
  simp only [Round2Proof.rightTail, rightRun_bind, hcm, pure_bind, commitment_good, htree, ne_eq, not_true_eq_false,
    ite_false] at hz
  rw [rightRun_askOpening_kept good { w with cache := c₁ } ho, pure_bind] at hz
  dsimp only at hz
  rw [hc, ite_eq_right (not_not.2 rfl), rightRun_bind] at hz
  obtain ⟨r, hr⟩ := search_good w.signer e m₀
  obtain ⟨c₂, hfd, -⟩ := Round2Proof.rightRun_askFind_new good { w with cache := c₁ } hc₁ hf hb hsb
  rw [hfd, pure_bind, hr] at hz
  dsimp only at hz
  rw [rightRun_bind, rightRun_modify, pure_bind, rightRun_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [rightRun_pure, mem_support_pure_iff] at hz
  subst hz
  dsimp only at hy
  obtain ⟨h0, hlog', hkeep, htr⟩ := loop_good e _ (by simpa using hlog) (by simpa using hinj) y hy
  refine ⟨⟨y.1, rfl, h0⟩, Keep.trans ?_ hkeep, hlog', htr⟩
  exact keep_fields rfl rfl rfl (fun e' he => by simp [Function.update_of_ne he]) fun _ _ h => h

/-- The slot of the bottom tree of `e` holds a tree with the commitments of `good`. -/
def TreeOk (e : LeafIndex) (w : StagedRun.World C₂) : Prop :=
  ∃ tree ts, w.r.trees (Tsig.treeOf e) = some (some (tree, ts)) ∧
    ∀ k : Fin (2 ^ LAYER_HEIGHT), tree.commitments[k] = halfOf 0 L₀

/-- A first tree request keeps the bound messages of the staged signer. -/
theorem tree_bound (w : StagedRun.World C₂) (b : Fin (2 ^ LAYER_HEIGHT)) :
    (StagedTreeProof.requestValue good w (.tree b)).2.bound = w.signer.bound := by
  simp only [StagedTreeProof.requestValue, LeanXmssStaged.answerA, evalWithAnswerFn_bind]
  split <;> simp

/-- After the round 2 of `i₀` under `good`, the operator log ends with a share-bearing round 2.
The premises are a tree with the commitment of `good` at `e` and a share that combines to the seed
of `opening`. -/
theorem round2_good (pk : PublicKeyA) (e : LeafIndex) (part : Option Digest) (w : StagedRun.World C₂)
    (hag : w.cache.AgreesWithFn good) (halt : w.r.alternative = none) (hlog : LogOk i₀ j₀ m₀ w.r.log w.r.openings)
    (hb : w.r.bound e = some m₀) (hsb : w.signer.bound e = some m₀) (hf : w.r.finds e = none) {sd : Digest}
    (ho : w.r.openings e = some (some sd)) (hcomm : ∀ e' : LeafIndex, pk.commitments[e'.toNat]? = some (halfOf 0 L₀))
    (htree : (w.r.trees (Tsig.treeOf e) = none ∧ w.signer.secretKey.cache = []) ∨
      TreeOk e w) (hinj : Function.Injective w.r.sim.master.seeds)
    (hown : ∀ next s, w.r.log.step true (.eval i₀ J₀ (rnd e) m₀) = some next →
      s ∈ support (simRun (readsOf next w.r.openings) ((simulator C₂).eval i₀ J₀ (rnd e) m₀) w.r.sim) →
      Tsig.combine J₀ (Function.update (fun _ => part.getD ⟨0, 0⟩) i₀ s.1) = sd)
    (z : Option (Vector (Option Digest) V) × StagedRun.World C₂)
    (hz : z ∈ support (rightRun good (round2R pk e part) w)) :
    ReleasedIn z.2.r.operatorLog i₀ e m₀ ∧ Keep e w z.2 ∧ LogOk i₀ j₀ m₀ z.2.r.log z.2.r.openings ∧ TreeOk e z.2 := by
  have := rightRun_operatorR pk (.round2 i₀ J₀ e m₀ fun _ => part.getD ⟨0, 0⟩) w halt
  rw [Round2Proof.answerR_round2, rightRun_bind, rightRun_get, pure_bind] at this
  dsimp only at this
  have h2 : rightRun good (round2R pk e part) w = rightRun good (if i₀ ∈ w.r.log.corrupt ∨ i₀ ∉ J₀.1 ∨
      w.r.bound e ≠ some m₀ then (pure none : RM C₂ (Option (Vector (Option Digest) V))) else do
        let some (tree, _) ← treeR pk (Tsig.treeOf e) | pure none
        let some own ← evalR i₀ J₀ (rnd e) m₀ | pure none
        Round2Proof.rightTail pk tree i₀ J₀ e m₀ (fun _ => part.getD ⟨0, 0⟩) own) w >>= fun z =>
      pure (z.1, { z.2 with r := { z.2.r with operatorLog :=
        z.2.r.operatorLog ++ [⟨.round2 i₀ J₀ e m₀ fun _ => part.getD ⟨0, 0⟩, z.1⟩] } }) := this
  rw [ite_eq_right (by simp [hlog.corrupt, hb]; decide)] at h2
  rw [h2, mem_support_bind_iff] at hz
  obtain ⟨a, ha, hz⟩ := hz
  rw [mem_support_pure_iff] at hz
  subst hz
  suffices (∃ values : Vector (Option Digest) V, a.1 = some values ∧ values[0].isSome) ∧ Keep e w a.2 ∧
      LogOk i₀ j₀ m₀ a.2.r.log a.2.r.openings ∧ TreeOk e a.2 by
    obtain ⟨⟨values, hv, h0⟩, hk, hl, tree, ts, ht, hk'⟩ := this
    refine ⟨⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_, values, hv, ⟨0, by decide⟩, h0⟩,
      ⟨hk.alt, hk.master, hk.table, hk.completed, hk.other, hk.trees⟩, hl, tree, ts, ht, hk'⟩
    simp [Tsig.signerOf, hv]
  rw [rightRun_bind, mem_support_bind_iff] at ha
  obtain ⟨t, ht, ha⟩ := ha
  -- The tree: kept, or a first request with its top signature.
  obtain ⟨tree, ts, w₁, rfl, hc₁, hag₁, hsim, hlg, hop, hbd, hfd, hsb₁, htw, hk₁⟩ : ∃ tree ts w₁,
      t = (some (tree, ts), w₁) ∧ (∀ k : Fin (2 ^ LAYER_HEIGHT), tree.commitments[k] = halfOf 0 L₀) ∧
      w₁.cache.AgreesWithFn good ∧ w₁.r.sim = w.r.sim ∧
      w₁.r.log = w.r.log ∧ w₁.r.openings = w.r.openings ∧ w₁.r.bound = w.r.bound ∧ w₁.r.finds = w.r.finds ∧
      w₁.signer.bound = w.signer.bound ∧ w₁.r.trees (Tsig.treeOf e) = some (some (tree, ts)) ∧ Keep e w w₁ := by
    rcases htree with ⟨hnone, hcache⟩ | ⟨tree, ts, hkept, hcm⟩
    · obtain ⟨c', hc', hrun⟩ := StagedTreeProof.rightRun_treeR_fresh good pk _ w hag hnone
      obtain ⟨data, hdata⟩ := tree_good w.signer hcache (Tsig.treeOf e)
      rw [hrun, show (StagedTreeProof.requestValue good w (.tree (Tsig.treeOf e))).1 = some (.tree data) from hdata] at ht
      simp only [StagedTreeProof.treeDraw, bind_map_left, support_bind, Set.mem_iUnion, support_pure,
        Set.mem_singleton_iff] at ht
      obtain ⟨pads, -, rfl⟩ := ht
      refine ⟨_, _, _, rfl, fun k => ?_, hc', rfl, rfl, rfl, rfl, rfl, tree_bound w _,
        by simp only [Function.update_self]; rfl,
        keep_fields rfl rfl rfl (fun e' _ => ⟨rfl, rfl, rfl, congrFun (tree_bound w _) e'⟩) fun b t' h => ?_⟩
      · simp [hcomm]
      · have hb' : b ≠ Tsig.treeOf e := by rintro rfl; rw [hnone] at h; cases h
        simpa [Function.update_of_ne hb'] using h
    · rw [StagedTreeProof.rightRun_treeR_saved good pk _ w _ hkept, mem_support_pure_iff] at ht
      exact ⟨tree, ts, w, ht, hcm, hag, rfl, rfl, rfl, rfl, rfl, rfl, hkept,
        keep_fields rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ h => h⟩
  dsimp only at ha
  rw [rightRun_bind, mem_support_bind_iff] at ha
  obtain ⟨u, hu, ha⟩ := ha
  have hlog₁ : LogOk i₀ j₀ m₀ w₁.r.log w₁.r.openings := by rw [hlg, hop]; exact hlog
  obtain ⟨next, s, hstep, hlog', hs, rfl⟩ := evalR_good i₀ (rnd e) w₁ hlog₁ (by decide)
    (fun h => absurd h (by decide)) u hu
  dsimp only at ha
  have hk₂ : Keep e w₁ { w₁ with r := { w₁.r with sim := s.2, log := next } } :=
    keep_sim (by rw [hsim]; exact hinj) (fun e' he h => he (Point.randomizer.inj h).2.symm) hstep hs
      rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hlg] at hstep
  rw [hsim, hop] at hs
  obtain ⟨hres, hk₃, hl₃, ht₃⟩ := tail_good pk tree e _ s.1 { w₁ with r := { w₁.r with sim := s.2, log := next } }
    hag₁ hlog' ((congrFun hbd e).trans hb) ((congrFun hsb₁ e).trans hsb) ((congrFun hfd e).trans hf)
    ((congrFun hop e).trans ho) (hc₁ _) (hown next s hstep hs)
    (by rw [show s.2.master = w.r.sim.master from (hk₂.master.trans (hsim ▸ rfl))]; exact hinj) _ ha
  exact ⟨hres, hk₁.trans (hk₂.trans hk₃), hl₃, tree, ts, by rw [ht₃]; exact htw, hc₁⟩

/-- The share facts of the log at the randomizer point of `e` after the shares of `i₀`, then
`j₀`. -/
theorem queried_step {log next : Log C₂} {p : C₂.Party} {e : LeafIndex}
    (h : log.step true (.eval p J₀ (rnd e) m₀) = some next) (ec : Message) :
    next.queried (rnd e) ec = if ec = m₀ then insert p (log.queried (rnd e) m₀) else log.queried (rnd e) ec := by
  rw [(step_eval_some h).2.2.1]
  simp

/-- The combination at one release, with the three logs and the reads of `R` stated. -/
theorem release_combine {w : StagedRun.World C₂} {pk : PublicKeyA} {e : LeafIndex} (hw : Ready pk e w)
    {next₁ next₂ next₃ : Log C₂} {o₁ o₂ o₃ : LeafIndex → Option (Option Digest)} {sd : Digest}
    {s₁ s₂ s₃ : Digest × SimulatorState C₂}
    (hst₁ : w.r.log.step true (.eval i₀ J₀ (rnd e) m₀) = some next₁) (hlog₁ : LogOk i₀ j₀ m₀ next₁ o₁)
    (hst₂ : next₁.step true (.eval j₀ J₀ (rnd e) m₀) = some next₂)
    (hst₃ : next₂.step true (.eval i₀ J₀ (rnd e) m₀) = some next₃) (ho₂ : o₂ e = some (some sd))
    (hs₁ : s₁ ∈ support (simRun (readsOf next₁ o₁) ((simulator C₂).eval i₀ J₀ (rnd e) m₀) w.r.sim))
    (hs₂ : s₂ ∈ support (simRun (readsOf next₂ o₂) ((simulator C₂).eval j₀ J₀ (rnd e) m₀) s₁.2))
    (hs₃ : s₃ ∈ support (simRun (readsOf next₃ o₃) ((simulator C₂).eval i₀ J₀ (rnd e) m₀) s₂.2)) :
    Tsig.combine J₀ (Function.update (fun _ => s₂.1) i₀ s₃.1) = sd := by
  have hq₁ : ∀ ec, next₁.queried (rnd e) ec ⊆ {i₀} := fun ec => by
    rw [queried_step hst₁]; split <;> simp [hw.fresh]
  have hi₂ : i₀ ∈ next₂.queried (rnd e) m₀ := by
    rw [queried_step hst₂, ite_eq_left rfl, queried_step hst₁, ite_eq_left rfl]; simp
  have hj₂ : j₀ ∈ next₂.queried (rnd e) m₀ := by rw [queried_step hst₂, ite_eq_left rfl]; simp
  have hex : ∀ {next : Log C₂}, i₀ ∈ next.queried (rnd e) m₀ → j₀ ∈ next.queried (rnd e) m₀ → next.Exposed (rnd e) :=
    fun hi hj => exposed_of_mem rfl (by decide) hi hj
  have h₁ : readsOf next₁ o₁ (rnd e) = none :=
    ite_eq_right (hlog₁.not_exposed rfl fun ec hj => absurd (Finset.mem_singleton.mp (hq₁ ec hj)) (by decide))
  have h₂ : readsOf next₂ o₂ (rnd e) = some sd := by simp [readsOf, hex hi₂ hj₂, ho₂]
  have h₃ : readsOf next₃ o₃ (rnd e) = some (((o₃ e).getD none).getD ⟨0, 0⟩) := by
    rw [readsOf, ite_eq_left (hex (by rw [queried_step hst₃, ite_eq_left rfl]; simp [hi₂])
      (by rw [queried_step hst₃, ite_eq_left rfl]; simp [hj₂]))]
  exact combine_release J₀_mem (by decide) T₀_not_mem h₁ h₂ h₃ w.r.sim hw.seeds hw.table hw.completed hs₁ hs₂ hs₃

/-- One release from a ready world is share-bearing. -/
theorem release_one (pk : PublicKeyA) (e : LeafIndex) (w : StagedRun.World C₂) (hw : Ready pk e w)
    (z : Option (Vector (Option Digest) V) × StagedRun.World C₂)
    (hz : z ∈ support (rightRun good (simulateQ (ownR (C := C₂) + operatorR (C := C₂) pk)
      (releaseAt i₀ j₀ J₀ e m₀)) w)) :
    ReleasedIn z.2.r.operatorLog i₀ e m₀ ∧ Keep e w z.2 ∧ LogOk i₀ j₀ m₀ z.2.r.log z.2.r.openings ∧ TreeOk e z.2 := by
  rw [simulateQ_releaseAt, rightRun_bind, mem_support_bind_iff] at hz
  obtain ⟨y₁, hy₁, hz⟩ := hz
  rw [rightRun_bind, mem_support_bind_iff] at hz
  obtain ⟨y₂, hy₂, hz⟩ := hz
  obtain ⟨c, next₁, s₁, hc, hst₁, hlog₁, hs₁, rfl⟩ :=
    round1_new pk e w hw.agrees hw.alt hw.log hw.bound hw.opening hw.signer y₁ hy₁
  obtain ⟨next₂, s₂, hst₂, hlog₂, hs₂, rfl⟩ := round1_kept pk e _ (by exact hw.alt) (by exact hlog₁)
    (by exact Function.update_self ..) (sd := some (w.signer.key.seed .bottom e)) (by exact Function.update_self ..)
    y₂ hy₂
  have h1 := (eval_frame _ _ _ _ _ _ hw.seeds s₁ hs₁).1
  have hinj₁ : Function.Injective s₁.2.master.seeds := by rw [h1]; exact hw.seeds
  have h2 := (eval_frame _ _ _ _ _ s₁.2 hinj₁ s₂ hs₂).1
  have hx : ∀ e', e' ≠ e → rnd e ≠ rnd e' := fun e' he h => he (Point.randomizer.inj h).2.symm
  have hr := round2_good pk e (some s₂.1) _ (by exact hc) (by exact hw.alt) (by exact hlog₂)
    (by exact Function.update_self ..) (by simp [LeanXmssStaged.StateA.bind]) (by exact hw.find)
    (sd := w.signer.key.seed .bottom e) (by exact Function.update_self ..) hw.comm (by exact hw.tree)
    (by show Function.Injective s₂.2.master.seeds; rw [h2]; exact hinj₁)
    (fun next₃ s₃ hst₃ hs₃ => release_combine hw hst₁ hlog₁ hst₂ hst₃ (Function.update_self ..) hs₁ hs₂ hs₃) z hz
  refine ⟨hr.1, Keep.trans (w' := ⟨{ w.r with
          sim := s₁.2, log := next₁, bound := Function.update w.r.bound e (some m₀),
          openings := Function.update w.r.openings e (seedAt w e),
          operatorLog := w.r.operatorLog ++ [⟨.round1 i₀ J₀ e m₀, some s₁.1⟩] }, w.signer.bind e m₀,
        w.log ++ [⟨.opening e m₀, some (.opening e (w.signer.key.seed .bottom e))⟩], c⟩)
      (Keep.trans (keep_fields (w' := ⟨{ w.r with
          bound := Function.update w.r.bound e (some m₀),
          openings := Function.update w.r.openings e (seedAt w e) }, w.signer.bind e m₀, w.log, w.cache⟩) rfl rfl rfl
    (fun e' he => ⟨Function.update_of_ne he _ _, Function.update_of_ne he _ _, rfl, Function.update_of_ne he _ _⟩)
    fun _ _ h => h) (keep_sim hw.seeds hx hst₁ hs₁ rfl rfl rfl rfl rfl rfl rfl rfl))
    (by
      refine Keep.trans ?_ hr.2.1
      exact keep_sim hinj₁ hx hst₂ hs₂ rfl rfl rfl (Function.update_eq_self_iff.mpr (by simp)) rfl rfl rfl rfl),
    hr.2.2⟩

/-- After the release at `e`, the world is ready at each other leaf index `e'` of the same bottom
tree that was ready before. -/
theorem ready_after (pk : PublicKeyA) {e e' : LeafIndex} (he : e' ≠ e) (ht : Tsig.treeOf e' = Tsig.treeOf e)
    (w : StagedRun.World C₂) (hw : Ready pk e w) (hw' : Ready pk e' w)
    (z : Option (Vector (Option Digest) V) × StagedRun.World C₂)
    (hz : z ∈ support (rightRun good (simulateQ (ownR (C := C₂) + operatorR (C := C₂) pk)
      (releaseAt i₀ j₀ J₀ e m₀)) w)) : Ready pk e' z.2 := by
  obtain ⟨-, hk, hl, tree, ts, htr, hcm⟩ := release_one pk e w hw z hz
  obtain ⟨hb, ho, hf, hs, hq⟩ := hk.other e' he
  refine ⟨(rightRun_support _ w hw.agrees z hz).2, hk.alt.trans hw'.alt, hl, fun ec => (hq ec).trans (hw'.fresh ec),
    hb.trans hw'.bound, ho.trans hw'.opening, hf.trans hw'.find, hs.trans hw'.signer,
    by rw [hk.master]; exact hw'.seeds, ?_, fun hc => ?_, hw'.comm, .inr ⟨tree, ts, ht ▸ htr, hcm⟩⟩
  · rw [hk.master]
    by_contra hne
    obtain ⟨x, hat, hx⟩ := hk.table _ (by rw [hw'.table]; exact hne)
    rcases hat with ⟨seed, h⟩ | ⟨key, ec, J, h⟩
    · exact hx e' he (layout.prf_injective (listEquivByteArray.symm.injective h)).2.symm
    · exact Layout.prf_ne_mask _ _ _ _ _ _ h
  · rcases hk.completed _ hc with h | h
    · exact hw'.completed h
    · exact h e' he rfl

end ThresholdLeanXmss.Reduction.ExposureControlsWitness

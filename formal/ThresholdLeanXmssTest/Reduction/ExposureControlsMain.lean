module

public import ThresholdLeanXmssTest.Reduction.ExposureControls

/-!
# The two-leaf control and its three prefix checks

The adversary of `TwoLeafControl` gets one release of operator `i` at each of two leaves.
Then it corrupts operator `k ≠ i` two times, with `t = 2`.
Each prefix check has the two releases with a share as its premise.
`twoLeafControl` proves `TwoLeafControl` from the three prefix checks.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ExposureControls

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA signedLeaf)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open Tsig (Point OperatorSpec)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The releases and the carrier -/

/-- The releases at one leaf, from the world `W₀`. -/
theorem release_block (ht : C.t = 2) (pk : PublicKeyA) {i j : C.Party} {J : C.Quorum} {e : LeafIndex} {m : Message}
    {D : LeafIndex → Prop} (hD : D e) (W₀ : StagedRun.World C) :
    Triple (fun w => w = W₀ ∧ Quiet i w.r ∧ FindsIn D w.r)
      (simulateQ (ownR (C := C) + operatorR (C := C) pk) (releaseAt i j J e m))
      fun _ w => Quiet i w.r ∧ FindsIn D w.r ∧ Grow W₀.r w.r ∧
        (∀ e' m', e' ≠ e → (ReleasedIn w.r.operatorLog i e' m' ↔ ReleasedIn W₀.r.operatorLog i e' m')) ∧
        (ReleasedIn w.r.operatorLog i e m →
          ReleasedIn W₀.r.operatorLog i e m ∨ (Released i e m w.r ∧ w.r.alternative = none)) := by
  simp only [releaseAt, simulateQ_bind, simulateQ_askOperator]
  rintro w ⟨rfl, hq, hf⟩ z hz
  obtain ⟨y₁, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨hq₁, hg₁, hf₁, hr₁⟩ := op_round1 ht pk hq hy₁
  erw [simulateQ_bind, simulateQ_askOperator] at hz
  obtain ⟨y₂, hy₂, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨hq₂, hg₂, hf₂, hr₂⟩ := op_round1 ht pk hq₁ hy₂
  erw [simulateQ_askOperator] at hz
  have hfi : FindsIn D y₂.2.r := by
    intro e' h
    rw [hf₂, hf₁] at h
    exact hf e' h
  obtain ⟨hq₃, hf₃, hg₃, hr₃, hrel⟩ := op_round2 ht pk hD hq₂ hfi hz
  refine ⟨hq₃, hf₃, hg₁.trans (hg₂.trans hg₃), fun e' m' hne => (hr₃ e' m' hne).trans
    ((hr₂ i e' m').trans (hr₁ i e' m')), fun h => ?_⟩
  rcases hrel h with h | h
  · exact .inl ((hr₁ i e m).1 ((hr₂ i e m).1 h))
  · exact .inr h

/-- The carrier for one adversary: a triple over its whole run gives a fact on each reachable
trace. -/
theorem reachable_of_triple (A : Tsig.Adversary HashSpec C) (post : PublicKeyA → StagedRun.World C → Prop)
    (h : ∀ pk, Triple (fun w => (∃ sim, w.r = RState.init sim) ∧ w.log = [])
      (simulateQ (ownR (C := C) + operatorR (C := C) pk) (A.main (publicOutput pk))) fun _ => post pk)
    (trace : StagedTrace C) (hr : Reachable A trace) :
    ∃ w, post trace.publicKey w ∧ trace.state = w.r ∧ trace.stagedLog = w.log := by
  unfold Reachable at hr
  rw [SufCma.runIn_randomOracleModel] at hr
  unfold stagedShadow at hr
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    support_map, support_bind, Set.mem_image, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
    exists_prop] at hr
  obtain ⟨_, ⟨⟨keys, c₁⟩, -, ⟨x, c₂⟩, hx, ⟨verified, c₃⟩, -, canon, -, rfl⟩, rfl⟩ := hr
  rw [runR_eq A keys.1 x.1.1.2] at hx
  let w₀ : StagedRun.World C := ⟨x.1.1.2, keys.2, [], c₁⟩
  have hmem : (x.1.1.1, (⟨x.1.1.2, x.1.2, [] ++ x.2, c₂⟩ : StagedRun.World C)) ∈
      support (runW (runRM A keys.1) w₀) := by
    simp only [runW, support_map, Set.mem_image]
    exact ⟨(x, c₂), hx, rfl⟩
  have htriple : Triple (fun w => w.log = []) (runRM A keys.1) fun _ => post keys.1 :=
    Triple.bind ((Triple.probComp (post := fun _ w => w.log = []) _).mono (fun _ hw _ => hw) fun _ _ h => h)
      fun sim => Triple.bind ((Triple.modify (post := fun _ w => (∃ s, w.r = RState.init s) ∧ w.log = [])
        fun _ => RState.init sim).mono (fun _ hw => ⟨⟨sim, rfl⟩, hw⟩) fun _ _ h => h) fun _ => h keys.1
  exact ⟨_, htriple w₀ rfl _ hmem, rfl, (List.nil_append _).symm⟩

/-! ## The phases of the adversary -/

section Phases

variable (i j k : C.Party) (J : C.Quorum) (e₁ e₂ : LeafIndex) (m₁ m₂ : Message)

/-- The two leaves of the control. -/
abbrev twoLeaves (e : LeafIndex) : Prop := e = e₁ ∨ e = e₂

/-- The state after the two releases. With both releases with a share, both leaves have `Released`
and the operators are not stopped. -/
def AfterReleases (w : StagedRun.World C) : Prop :=
  Quiet i w.r ∧ FindsIn (twoLeaves e₁ e₂) w.r ∧
    (ReleasedIn w.r.operatorLog i e₁ m₁ → ReleasedIn w.r.operatorLog i e₂ m₂ →
      Released i e₁ m₁ w.r ∧ Released i e₂ m₂ w.r ∧ w.r.alternative = none)

/-- The state after an accepted corruption of `k` from the state `st₀`, with kept signatures at the
leaves of `E`. -/
def AfterCorrupt (st₀ : RState C) (E : LeafIndex → Prop) (w : StagedRun.World C) : Prop :=
  w.r.log.corrupt = {k} ∧ w.r.alternative = st₀.alternative ∧ w.r.finds = st₀.finds ∧ w.r.bound = st₀.bound ∧
    (∀ e, (w.r.signs e).isSome → e ∈ signedLeaves w.log) ∧ ∀ e, E e → (w.r.signs e).isSome

variable {i j k J e₁ e₂ m₁ m₂}

theorem releases_post (ht : C.t = 2) (he : e₁ ≠ e₂) (pk : PublicKeyA) {w : StagedRun.World C}
    (hq : Quiet i w.r) (hfi : FindsIn (twoLeaves e₁ e₂) w.r) (hn₁ : ¬ReleasedIn w.r.operatorLog i e₁ m₁)
    (hn₂ : ¬ReleasedIn w.r.operatorLog i e₂ m₂) {y₁ y₂ : Option (Vector (Option Digest) V) × StagedRun.World C}
    (hy₁ : y₁ ∈ support (runW (simulateQ (ownR (C := C) + operatorR (C := C) pk) (releaseAt i j J e₁ m₁)) w))
    (hy₂ : y₂ ∈ support (runW (simulateQ (ownR (C := C) + operatorR (C := C) pk) (releaseAt i j J e₂ m₂)) y₁.2)) :
    AfterReleases i e₁ e₂ m₁ m₂ y₂.2 := by
  obtain ⟨q₁, f₁, -, o₁, r₁⟩ := release_block ht pk (D := twoLeaves e₁ e₂) (.inl rfl) w w ⟨rfl, hq, hfi⟩ y₁ hy₁
  obtain ⟨q₂, f₂, g₂, o₂, r₂⟩ :=
    release_block ht pk (D := twoLeaves e₁ e₂) (.inr rfl) y₁.2 y₁.2 ⟨rfl, q₁, f₁⟩ y₂ hy₂
  refine ⟨q₂, f₂, fun h₁ h₂ => ?_⟩
  obtain ⟨hrel₁, -⟩ := (r₁ ((o₂ e₁ m₁ he).1 h₁)).resolve_left hn₁
  obtain ⟨hrel₂, halt⟩ := (r₂ h₂).resolve_left fun h => hn₂ ((o₁ e₂ m₂ (Ne.symm he)).1 h)
  exact ⟨hrel₁.grow g₂, hrel₂, halt⟩

/-- A leaf with `Released` has a `Good` point after the corruption of another operator. -/
theorem good_of_released (ht : C.t = 2) (hk : k ≠ i) {e : LeafIndex} {m : Message} {st : RState C}
    (h : Released i e m st) : ∃ x ∈ st.sim.points, Good st { st.log with corrupt := {k} } e x := by
  obtain ⟨l, mu, found, tree, hf, hl, hmu, htr, hb, hp, hq⟩ := h
  refine ⟨_, hp, l, mu, found, tree, rfl, ⟨m, ?_⟩, hf, hl, hmu, htr, by rw [hb]; rfl⟩
  have : ({k, i} : Finset C.Party) ⊆ {k} ∪ st.log.queried (.chain .bottom e l mu) m := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hq]
  have h2 := Finset.card_le_card this
  rw [Finset.card_pair hk] at h2
  show C.t ≤ ({k} ∪ st.log.queried (.chain .bottom e l mu) m).card
  omega

/-- A corruption of `k` to the operators, before the stop and after at most `k` corrupt
operators. -/
theorem op_corrupt (ht : C.t = 2) (pk : PublicKeyA) {w : StagedRun.World C} (hc : w.r.log.corrupt ⊆ {k})
    (halt : w.r.alternative = none) {E : LeafIndex → Prop} (hw : Sweep w.r E w)
    {z : Option (Tsig.Keys C) × StagedRun.World C} (hz : z ∈ support (runW (operatorR pk (.corrupt k)) w)) :
    (∃ keys, z.2.r.operatorLog = w.r.operatorLog ++ [⟨.corrupt k, some keys⟩]) ∧
      AfterCorrupt k w.r (fun e => E e ∨ ∃ x ∈ w.r.sim.points, Good w.r { w.r.log with corrupt := {k} } e x) z.2 := by
  obtain ⟨y, hy, rfl⟩ := operatorR_cases pk _ hz
  rcases hy with ⟨h, -⟩ | ⟨-, hy⟩
  · rw [halt] at h
    cases h
  obtain ⟨hsome, hcor, hfix, hlog, hE⟩ := corrupt_walk ht pk hc hw hy
  simp only [fixedPart, Prod.mk.injEq] at hfix
  obtain ⟨keys, hkeys⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨⟨keys, ?_⟩, hcor, hfix.2.2.2.2.1, hfix.2.1, hfix.1, hlog, hE⟩
  simp only
  rw [hfix.2.2.2.2.2]
  exact congrArg (fun a => w.r.operatorLog ++ [⟨Tsig.Request.corrupt k, a⟩]) hkeys

/-- The state after the sweep. Each kept signature has its `sign` request, and both leaves have a
kept signature, a kept find and their bound message. -/
def Done (e₁ e₂ : LeafIndex) (m₁ m₂ : Message) (w : StagedRun.World C) : Prop :=
  FindsIn (twoLeaves e₁ e₂) w.r ∧ (∀ e, (w.r.signs e).isSome → e ∈ signedLeaves w.log) ∧
    ∀ e m, (e = e₁ ∧ m = m₁ ∨ e = e₂ ∧ m = m₂) →
      (w.r.signs e).isSome ∧ (∃ f, w.r.finds e = some (some f)) ∧ w.r.bound e = some m

/-- The first corruption of `k ≠ i` after the two releases with a share returns keys and signs both
leaves. -/
theorem first_corrupt (ht : C.t = 2) (hk : k ≠ i) (pk : PublicKeyA) {w : StagedRun.World C}
    (hw : AfterReleases i e₁ e₂ m₁ m₂ w) {z : Option (Tsig.Keys C) × StagedRun.World C}
    (hz : z ∈ support (runW (operatorR pk (.corrupt k)) w)) :
    ReleasedIn z.2.r.operatorLog i e₁ m₁ → ReleasedIn z.2.r.operatorLog i e₂ m₂ →
      (∃ keys, z.2.r.operatorLog = w.r.operatorLog ++ [⟨.corrupt k, some keys⟩]) ∧
        Done e₁ e₂ m₁ m₂ z.2 ∧ z.2.r.log.corrupt = {k} ∧ z.2.r.alternative = none := by
  intro h₁ h₂
  obtain ⟨hq, hfi, hrel⟩ := hw
  by_cases halt : w.r.alternative = none
  · obtain ⟨⟨keys, hop⟩, hc, ha, hf, hb, hlog, hE⟩ := op_corrupt ht pk (by rw [hq.corrupt]; exact Finset.empty_subset _)
      halt (E := fun _ => False) ⟨rfl, fun e h => (by rw [hq.signs e] at h; cases h), fun _ h => h.elim⟩ hz
    rw [hop, releasedIn_corrupt] at h₁ h₂
    obtain ⟨r₁, r₂, -⟩ := hrel h₁ h₂
    refine ⟨⟨keys, hop⟩, ⟨fun e h => hfi e (by rw [← hf]; exact h), hlog, fun e m hem => ?_⟩, hc, ha.trans halt⟩
    rcases hem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hg := good_of_released ht hk r₁
      obtain ⟨l, mu, found, tree, hf₁, -, -, -, hb₁, -⟩ := r₁
      exact ⟨hE _ (.inr hg), ⟨found, by rw [hf, hf₁]⟩, by rw [hb, hb₁]⟩
    · have hg := good_of_released ht hk r₂
      obtain ⟨l, mu, found, tree, hf₂, -, -, -, hb₂, -⟩ := r₂
      exact ⟨hE _ (.inr hg), ⟨found, by rw [hf, hf₂]⟩, by rw [hb, hb₂]⟩
  · obtain ⟨y, hy, rfl⟩ := operatorR_cases pk _ hz
    rcases hy with ⟨-, rfl⟩ | ⟨h, -⟩
    · simp only [releasedIn_append, HasShare, and_false, or_false] at h₁ h₂
      exact absurd (hrel h₁ h₂).2.2 halt
    · exact absurd h halt

/-- The repeated corruption of `k` returns keys and keeps `Done`. -/
theorem second_corrupt (ht : C.t = 2) (pk : PublicKeyA) {w : StagedRun.World C} (hw : Done e₁ e₂ m₁ m₂ w)
    (hc : w.r.log.corrupt = {k}) (halt : w.r.alternative = none) {z : Option (Tsig.Keys C) × StagedRun.World C}
    (hz : z ∈ support (runW (operatorR pk (.corrupt k)) w)) :
    (∃ keys, z.2.r.operatorLog = w.r.operatorLog ++ [⟨.corrupt k, some keys⟩]) ∧ Done e₁ e₂ m₁ m₂ z.2 := by
  obtain ⟨hfi, hlog, hpair⟩ := hw
  obtain ⟨hop, -, -, hf, hb, hlog', hE⟩ := op_corrupt ht pk hc.le halt (E := twoLeaves e₁ e₂)
    ⟨rfl, hlog, fun e he => by
      rcases he with rfl | rfl
      · exact (hpair _ _ (.inl ⟨rfl, rfl⟩)).1
      · exact (hpair _ _ (.inr ⟨rfl, rfl⟩)).1⟩ hz
  refine ⟨hop, fun e h => hfi e (by rw [← hf]; exact h), hlog', fun e m hem => ?_⟩
  obtain ⟨-, hfe, hbe⟩ := hpair e m hem
  have he : twoLeaves e₁ e₂ e := by
    rcases hem with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl rfl
    · exact .inr rfl
  exact ⟨hE e (.inl he), by rw [hf]; exact hfe, by rw [hb]; exact hbe⟩

end Phases

/-! ## The three prefix checks -/

/-- The adversary of the control, cut after the two releases. -/
def twoLeafZero (i j : C.Party) (J : C.Quorum) (e₁ e₂ : LeafIndex) (m₁ m₂ : Message) (forgery : Tsig.Forgery) :
    Tsig.Adversary HashSpec C :=
  ⟨fun _ => do
    let _ ← releaseAt i j J e₁ m₁
    let _ ← releaseAt i j J e₂ m₂
    pure forgery⟩

/-- The start of the run of `R`. -/
theorem start_quiet {i : C.Party} {D : LeafIndex → Prop} {w : StagedRun.World C}
    (h : ∃ sim, w.r = RState.init sim) :
    Quiet i w.r ∧ FindsIn D w.r ∧ ∀ e m, ¬ReleasedIn w.r.operatorLog i e m := by
  obtain ⟨sim, hr⟩ := h
  rw [hr]
  refine ⟨⟨rfl, fun _ _ _ _ => ?_, fun _ => rfl⟩, fun _ h => ?_, fun _ _ h => ?_⟩
  · simp [RState.init, Log.empty]
  · cases h
  · simp [ReleasedIn, RState.init] at h

/-- After the two releases, the staged log has no `sign` (prefix check 0). -/
theorem twoLeafZero_signs (ht : C.t = 2) (i j : C.Party) (J : C.Quorum) (e₁ e₂ : LeafIndex) (m₁ m₂ : Message)
    (forgery : Tsig.Forgery) (he : e₁ ≠ e₂) (trace : StagedTrace C)
    (h : Reachable (twoLeafZero i j J e₁ e₂ m₁ m₂ forgery) trace) :
    ReleasedIn trace.state.operatorLog i e₁ m₁ → ReleasedIn trace.state.operatorLog i e₂ m₂ →
      (trace.stagedLog.map (·.1)).filterMap signedLeaf = [] := by
  intro _ _
  obtain ⟨w, hw, hstate, hlog⟩ := reachable_of_triple _ (fun _ w => AfterReleases i e₁ e₂ m₁ m₂ w) (fun pk => by
    rintro w₀ ⟨hstart, -⟩ z hz
    obtain ⟨hq, hfi, hn⟩ := start_quiet (D := twoLeaves e₁ e₂) hstart
    simp only [twoLeafZero, simulateQ_bind, simulateQ_pure] at hz
    obtain ⟨y₁, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨y₂, hy₂, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [eq_of_mem_support_runW_pure hz]
    exact releases_post ht he pk hq hfi (hn _ _) (hn _ _) hy₁ hy₂) trace h
  refine List.eq_nil_iff_forall_not_mem.2 fun e hm => ?_
  obtain ⟨entry, hentry, m, hs⟩ := mem_signedLeaves hm
  have := (signLogged _ trace h entry hentry e m hs).2
  rw [hstate, hw.1.signs e] at this
  cases this

/-- The adversary of the control, cut after the first corruption. -/
def twoLeafOne (i j k : C.Party) (J : C.Quorum) (e₁ e₂ : LeafIndex) (m₁ m₂ : Message) (forgery : Tsig.Forgery) :
    Tsig.Adversary HashSpec C :=
  ⟨fun _ => do
    let _ ← releaseAt i j J e₁ m₁
    let _ ← releaseAt i j J e₂ m₂
    let _ ← askOperator (.corrupt k)
    pure forgery⟩

/-- The first corruption of another operator returns keys and signs both leaves (prefix check 1). -/
theorem twoLeafOne_signs (ht : C.t = 2) (i j k : C.Party) (J : C.Quorum) (e₁ e₂ : LeafIndex) (m₁ m₂ : Message)
    (forgery : Tsig.Forgery) (hk : k ≠ i) (he : e₁ ≠ e₂) (trace : StagedTrace C)
    (h : Reachable (twoLeafOne i j k J e₁ e₂ m₁ m₂ forgery) trace) :
    ReleasedIn trace.state.operatorLog i e₁ m₁ → ReleasedIn trace.state.operatorLog i e₂ m₂ →
      (∃ log keys, trace.state.operatorLog = log ++ [⟨.corrupt k, some keys⟩]) ∧
        ((trace.stagedLog.map (·.1)).filterMap signedLeaf).Perm [e₁, e₂] := by
  obtain ⟨w, hw, hstate, hlog⟩ := reachable_of_triple _ (fun _ w =>
    ReleasedIn w.r.operatorLog i e₁ m₁ → ReleasedIn w.r.operatorLog i e₂ m₂ →
      (∃ log keys, w.r.operatorLog = log ++ [⟨.corrupt k, some keys⟩]) ∧ Done e₁ e₂ m₁ m₂ w) (fun pk => by
    rintro w₀ ⟨hstart, -⟩ z hz
    obtain ⟨hq, hfi, hn⟩ := start_quiet (D := twoLeaves e₁ e₂) hstart
    simp only [twoLeafOne, simulateQ_bind, simulateQ_pure, simulateQ_askOperator] at hz
    obtain ⟨y₁, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨y₂, hy₂, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨y₃, hy₃, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [eq_of_mem_support_runW_pure hz]
    intro h₁ h₂
    obtain ⟨⟨keys, hop⟩, hd, -⟩ := first_corrupt ht hk pk (releases_post ht he pk hq hfi (hn _ _) (hn _ _) hy₁ hy₂)
      hy₃ h₁ h₂
    exact ⟨⟨_, keys, hop⟩, hd⟩) trace h
  intro h₁ h₂
  rw [hstate] at h₁ h₂ ⊢
  obtain ⟨hop, hfi, hsl, hpair⟩ := hw h₁ h₂
  refine ⟨hop, signedLeaves_perm h he (by rw [hstate]; exact hfi) ?_ ?_⟩ <;> rw [hlog]
  · exact hsl _ (hpair _ _ (.inl ⟨rfl, rfl⟩)).1
  · exact hsl _ (hpair _ _ (.inr ⟨rfl, rfl⟩)).1

/-- The facts at the end of the run of the adversary of the control. -/
theorem twoLeaf_facts (ht : C.t = 2) {i j k : C.Party} {J : C.Quorum} {e₁ e₂ : LeafIndex} {m₁ m₂ : Message}
    {forgery : Tsig.Forgery} (hk : k ≠ i) (he : e₁ ≠ e₂) {trace : StagedTrace C}
    (h : Reachable (twoLeafAdversary i j k J e₁ e₂ m₁ m₂ forgery) trace)
    (h₁ : ReleasedIn trace.state.operatorLog i e₁ m₁) (h₂ : ReleasedIn trace.state.operatorLog i e₂ m₂) :
    (∃ log keys₁ keys₂, trace.state.operatorLog = log ++ [⟨.corrupt k, some keys₁⟩, ⟨.corrupt k, some keys₂⟩]) ∧
      ∃ w, Done e₁ e₂ m₁ m₂ w ∧ trace.state = w.r ∧ trace.stagedLog = w.log := by
  obtain ⟨w, hw, hstate, hlog⟩ := reachable_of_triple _ (fun _ w =>
    ReleasedIn w.r.operatorLog i e₁ m₁ → ReleasedIn w.r.operatorLog i e₂ m₂ →
      (∃ log keys₁ keys₂, w.r.operatorLog = log ++ [⟨.corrupt k, some keys₁⟩, ⟨.corrupt k, some keys₂⟩]) ∧
        Done e₁ e₂ m₁ m₂ w) (fun pk => by
    rintro w₀ ⟨hstart, -⟩ z hz
    obtain ⟨hq, hfi, hn⟩ := start_quiet (D := twoLeaves e₁ e₂) hstart
    simp only [twoLeafAdversary, simulateQ_bind, simulateQ_pure, simulateQ_askOperator] at hz
    obtain ⟨y₁, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨y₂, hy₂, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨y₃, hy₃, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨y₄, hy₄, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [eq_of_mem_support_runW_pure hz]
    intro h₁ h₂
    have hfirst := first_corrupt ht hk pk (releases_post ht he pk hq hfi (hn _ _) (hn _ _) hy₁ hy₂) hy₃
    by_cases hr : ReleasedIn y₃.2.r.operatorLog i e₁ m₁ ∧ ReleasedIn y₃.2.r.operatorLog i e₂ m₂
    · obtain ⟨⟨keys₁, hop₁⟩, hd, hc, halt⟩ := hfirst hr.1 hr.2
      obtain ⟨⟨keys₂, hop₂⟩, hd'⟩ := second_corrupt ht pk hd hc halt hy₄
      exact ⟨⟨_, keys₁, keys₂, by rw [hop₂, hop₁, List.append_assoc]; rfl⟩, hd'⟩
    · obtain ⟨y, hy, hy4⟩ := operatorR_cases pk _ hy₄
      have hol : y.2.r.operatorLog = y₃.2.r.operatorLog := by
        rcases hy with ⟨-, rfl⟩ | ⟨-, hy⟩
        · rfl
        · exact answerR_corrupt_log pk k hy
      rw [hy4] at h₁ h₂
      simp only [hol, releasedIn_append, HasShare, and_false, or_false] at h₁ h₂
      exact absurd ⟨h₁, h₂⟩ hr) trace h
  rw [hstate] at h₁ h₂
  obtain ⟨hop, hd⟩ := hw h₁ h₂
  exact ⟨by rw [hstate]; exact hop, w, hd, hstate, hlog⟩

/-- The repeated corruption returns keys and adds no `sign` (prefix check 2). The list stays a
permutation of the two leaves. -/
theorem twoLeafTwo_signs (ht : C.t = 2) (i j k : C.Party) (J : C.Quorum) (e₁ e₂ : LeafIndex) (m₁ m₂ : Message)
    (forgery : Tsig.Forgery) (hk : k ≠ i) (he : e₁ ≠ e₂) (trace : StagedTrace C)
    (h : Reachable (twoLeafAdversary i j k J e₁ e₂ m₁ m₂ forgery) trace) :
    ReleasedIn trace.state.operatorLog i e₁ m₁ → ReleasedIn trace.state.operatorLog i e₂ m₂ →
      (∃ log keys₁ keys₂, trace.state.operatorLog = log ++ [⟨.corrupt k, some keys₁⟩, ⟨.corrupt k, some keys₂⟩]) ∧
        ((trace.stagedLog.map (·.1)).filterMap signedLeaf).Perm [e₁, e₂] := by
  intro h₁ h₂
  obtain ⟨hop, w, ⟨hfi, hsl, hpair⟩, hstate, hlog⟩ := twoLeaf_facts ht hk he h h₁ h₂
  refine ⟨hop, signedLeaves_perm h he (by rw [hstate]; exact hfi) ?_ ?_⟩ <;> rw [hlog]
  · exact hsl _ (hpair _ _ (.inl ⟨rfl, rfl⟩)).1
  · exact hsl _ (hpair _ _ (.inr ⟨rfl, rfl⟩)).1

/-! ## The two-leaf control -/

/-- The two-leaf control `TwoLeafControl` holds. -/
theorem twoLeafControl : TwoLeafControl C := by
  intro ht i j k J e₁ e₂ m₁ m₂ forgery hk he trace h h₁ h₂ _
  obtain ⟨-, hperm⟩ := twoLeafTwo_signs ht i j k J e₁ e₂ m₁ m₂ forgery hk he trace h h₁ h₂
  obtain ⟨-, w, ⟨-, -, hpair⟩, hstate, -⟩ := twoLeaf_facts ht hk he h h₁ h₂
  have hleaf : ∀ e m, (e = e₁ ∧ m = m₁ ∨ e = e₂ ∧ m = m₂) →
      (∃ σ, trace.state.signs e = some (some σ)) ∧ C.t ≤ (Tsig.signersAt trace.state.operatorLog e m).card := by
    intro e m hem
    obtain ⟨hs, ⟨f, hf⟩, hb⟩ := hpair e m hem
    rw [← hstate] at hs hf hb
    obtain ⟨kept, hkept⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨σ, rfl, -⟩ := ReplayFacts.findThenSign _ trace h e f kept hf hkept
    obtain ⟨m', hb', hcard⟩ := ExposureProof.exposureInvariant _ trace h e hs
    rw [hb, Option.some.injEq] at hb'
    exact ⟨⟨σ, hkept⟩, hb' ▸ hcard⟩
  obtain ⟨s₁, c₁⟩ := hleaf e₁ m₁ (.inl ⟨rfl, rfl⟩)
  obtain ⟨s₂, c₂⟩ := hleaf e₂ m₂ (.inr ⟨rfl, rfl⟩)
  exact ⟨s₁, s₂, hperm, c₁, c₂⟩

end ThresholdLeanXmss.Reduction.ExposureControls

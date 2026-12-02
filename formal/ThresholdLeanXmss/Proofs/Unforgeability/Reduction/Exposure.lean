module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MarkedLift
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplaySteps

/-!
# The invariant of the pending-query induction and the reads of `f`

`Inv pk pending next J` is the invariant of the pending-query induction. This file gives its step
at a read of `f`, over a run of the simulator under the log in force, and over a share.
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
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The invariant -/

/-- The operators in the log of the game at a leaf index for a message, and those that the query in
work adds. -/
abbrev signers (extra : LeafIndex → Message → Finset C.Party) (st : RState C) (e : LeafIndex) (m : Message) :
    Finset C.Party :=
  Tsig.signersAt st.operatorLog e m ∪ extra e m

/-- The part of `ReadInvariant` on the state of `R`, with the operators `extra` of the query in
work. -/
structure Core (extra : LeafIndex → Message → Finset C.Party) (next : Log C) (st : RState C) : Prop where
  cap : next.corrupt.card ≤ C.t - 1
  corrupt : ∀ i ∈ next.corrupt, ∀ e m, i ∈ signers extra st e m
  shares : ∀ x ec, (next.queried x ec).Nonempty → ∃ e, st.bound e = some ec ∧
    (x = .randomizer .bottom e ∨ ∃ l mu, x = .chain .bottom e l mu ∧ Selected st e l mu)
  chainSigners : ∀ e l mu ec, ∀ i ∈ next.queried (.chain .bottom e l mu) ec, i ∈ signers extra st e ec
  exposure : ∀ e, (st.signs e).isSome → ∃ m, st.bound e = some m ∧ C.t ≤ (signers extra st e m).card
  opening : ∀ e m, st.bound e = some m → ∃ seed, st.openings e = some (some seed)
  unopened : ∀ e, st.bound e = none → st.openings e = none
  /-- An operator with a share at a chain point is in `released` there. -/
  chainReleased : ∀ e l mu ec, ∀ i ∈ next.queried (.chain .bottom e l mu) ec, i ∈ st.released e
  /-- A kept `sign` has an operator in `released`. -/
  signReleased : ∀ e, (st.signs e).isSome → (st.released e).Nonempty

/-- The invariant of the pending-query induction. It is the replay invariant on the world
`dropBit J`, and `Core` on the state of `R` with the log in force `next` and the query in work
`pending`. -/
def Inv (pk : PublicKeyA) (pending : Pending C) (next : Log C) (J : Joint C) : Prop :=
  ReplayInv pk (dropBit J) ∧ Core pending.signers next J.state

/-- Two states of `R` with the same parts that `Core` and a share read, but the kept signatures. -/
def SignsOnly (st st' : RState C) : Prop :=
  st'.bound = st.bound ∧ st'.trees = st.trees ∧ st'.openings = st.openings ∧ st'.finds = st.finds ∧
    st'.operatorLog = st.operatorLog ∧ st'.released = st.released

theorem SignsOnly.refl (st : RState C) : SignsOnly st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SignsOnly.trans {st st' st'' : RState C} (h : SignsOnly st st') (h' : SignsOnly st' st'') :
    SignsOnly st st'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

/-- `Core` holds after a change with more operators, the same binding and openings, kept successful
searches and trees, and a new signature only with its count. -/
theorem Core.weaken {extra extra' : LeafIndex → Message → Finset C.Party} {next : Log C} {st st' : RState C}
    (h : Core extra next st) (hsub : ∀ e m, signers extra st e m ⊆ signers extra' st' e m)
    (hbound : st'.bound = st.bound) (hopen : st'.openings = st.openings)
    (hfind : ∀ e f, st.finds e = some (some f) → st'.finds e = some (some f))
    (htree : ∀ b x, st.trees b = some (some x) → st'.trees b = some (some x))
    (hrel : ∀ e, st.released e ⊆ st'.released e)
    (hsign : ∀ e, (st'.signs e).isSome → (st.signs e).isSome ∨ ((st'.released e).Nonempty ∧
      ∃ m, st.bound e = some m ∧ C.t ≤ (signers extra' st' e m).card)) :
    Core extra' next st' where
  cap := h.cap
  corrupt i hi e m := hsub e m (h.corrupt i hi e m)
  shares x ec hne := by
    obtain ⟨e, hb, hx⟩ := h.shares x ec hne
    refine ⟨e, by rw [hbound]; exact hb, ?_⟩
    rcases hx with hx | ⟨l, mu, hx, found, tree, hf, hmu, hlt, ht⟩
    · exact .inl hx
    · exact .inr ⟨l, mu, hx, found, tree, hfind e found hf, hmu, hlt, htree _ tree ht⟩
  chainSigners e l mu ec i hi := hsub e ec (h.chainSigners e l mu ec i hi)
  exposure e hs := by
    rcases hsign e hs with hs | ⟨-, m, hb, hcard⟩
    · obtain ⟨m, hb, hcard⟩ := h.exposure e hs
      exact ⟨m, by rw [hbound]; exact hb, hcard.trans (Finset.card_le_card (hsub e m))⟩
    · exact ⟨m, by rw [hbound]; exact hb, hcard⟩
  opening e m hb := by
    rw [hopen]
    exact h.opening e m (by rw [← hbound]; exact hb)
  unopened e hb := by
    rw [hopen]
    exact h.unopened e (by rw [← hbound]; exact hb)
  chainReleased e l mu ec i hi := hrel e (h.chainReleased e l mu ec i hi)
  signReleased e hs := by
    rcases hsign e hs with hs | ⟨hne, -⟩
    · exact (h.signReleased e hs).mono (hrel e)
    · exact hne

/-- `Core` holds on a state with the same parts that it reads. -/
theorem Core.congr {extra : LeafIndex → Message → Finset C.Party} {next : Log C} {st st' : RState C}
    (h : Core extra next st) (hs : SignsOnly st st') (hsigns : st'.signs = st.signs) : Core extra next st' :=
  h.weaken (fun e m => by rw [signers, signers, hs.2.2.2.2.1]) hs.1 hs.2.2.1
    (fun e f hf => by rw [hs.2.2.2.1]; exact hf) (fun b x hx => by rw [hs.2.1]; exact hx)
    (fun e => by rw [hs.2.2.2.2.2]) fun e he => .inl (by rw [← hsigns]; exact he)

/-! ## A signature of the staged signer after a successful search -/

/-- `sign` succeeds on a world with the replay facts, at a leaf index with a successful `find`
and a successful tree. -/
theorem sign_succeeds {w : StagedRun.World C} (hw : Replay w) {e : LeafIndex} {found : Randomizer × Vector (Fin CHAIN_LENGTH) V}
    {x : Tsig.BottomTree × Digest} (hf : w.r.finds e = some (some found)) (ht : w.r.trees (Tsig.treeOf e) = some (some x)) :
    ∃ m, w.r.bound e = some m ∧ ∀ y ∈ support (romRun (schemeA.sign w.signer (.sign e m)) w.cache),
      ∃ σ, y.1.1 = some (.signature σ) := by
  obtain ⟨m, hb, hsb, hsearch⟩ := hw.finds e found hf
  refine ⟨m, hb, fun y hy => ?_⟩
  obtain ⟨t₀, hbuild, hreply⟩ := hw.trees _ _ ht
  obtain ⟨top, htop⟩ := (treeReply_answer hreply).2 ⟨_, rfl⟩
  obtain ⟨⟨answer, signer⟩, cache⟩ := y
  obtain ⟨hle, hres, -⟩ := signer_run hw.keyCache hy
  have hr : w.signer.refuses e m = false := by simp [StateA.refuses, hsb]
  simp only [answerA, hr, Bool.false_eq_true, ite_false] at hres
  obtain ⟨⟨result, sk'⟩, hsigned, hres⟩ := hres.of_bind
  obtain ⟨rfl, -⟩ := Prod.mk.inj hres.pure_inv.symm
  obtain ⟨σ, hok, -, -⟩ :=
    sign_of_find hw.param (keptResolve_mono hw.keyCache hle) (hsearch.mono hle) (hbuild.mono hle) htop hsigned
  exact ⟨σ, by rw [show result = .ok σ from hok]; rfl⟩

/-- The invariant gives `ReadInvariant`. The fields `signerBound` and `signReady` come from the
replay invariant, so they stay true after a later request, also with an eviction. -/
theorem Inv.content {pk : PublicKeyA} {pending : Pending C} {next : Log C} {J : Joint C}
    (h : Inv pk pending next J) : ReadInvariant pending next J where
  cap := h.2.cap
  corrupt := h.2.corrupt
  shares := h.2.shares
  chainSigners := h.2.chainSigners
  exposure := h.2.exposure
  opening := h.2.opening
  unopened := h.2.unopened
  signerBound e m hb := by
    rcases h.1.1.signer e with h' | h'
    · exact absurd (h'.symm.trans hb) (by simp)
    · exact h'.symm.trans hb
  signReady e found tree hf ht := by
    rcases hs : J.state.signs e with _ | kept
    · exact .inr ⟨rfl, sign_succeeds h.1.2 hf ht⟩
    · obtain ⟨σ, rfl, -⟩ := h.1.2.signs e found.1 found.2 kept hf hs
      exact .inl ⟨σ, rfl⟩

/-! ## The read of `f` -/

/-- `askOpening` at a kept seed is the seed, with no change. -/
theorem askOpening_cached {w : StagedRun.World C} {e : LeafIndex} {s : Option Digest} (hopen : w.r.openings e = some s)
    {z : Option Digest × StagedRun.World C} (hz : z ∈ support (runW (askOpening e : RM C _) w)) : z = (s, w) := by
  unfold askOpening at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  simp only [hopen] at hz
  exact eq_of_mem_support_runW_pure hz

/-- `askSign` gives a signature, from the kept one or from a `sign` that succeeds. -/
theorem askSign_result {w : StagedRun.World C} {e : LeafIndex}
    (hready : (∃ σ, w.r.signs e = some (some σ)) ∨ (w.r.signs e = none ∧ ∃ m, w.r.bound e = some m ∧
      ∀ y ∈ support (romRun (schemeA.sign w.signer (.sign e m)) w.cache), ∃ σ, y.1.1 = some (.signature σ)))
    {z : Option Signature × StagedRun.World C} (hz : z ∈ support (runW (askSign e : RM C _) w)) :
    ∃ σ, z.1 = some σ ∧ z.2.r = { w.r with signs := Function.update w.r.signs e (some (some σ)) } := by
  unfold askSign at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  rcases hready with ⟨σ, hs⟩ | ⟨hs, m, hb, hsucc⟩
  · simp only [hs] at hz
    obtain rfl := eq_of_mem_support_runW_pure hz
    refine ⟨σ, rfl, ?_⟩
    rw [← hs, Function.update_eq_self]
  · simp only [hs, hb] at hz
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    obtain ⟨σ, hσ⟩ := hsucc _ hrun
    dsimp only at hσ hw₁ hz
    subst hσ hw₁
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨σ, rfl, rfl⟩

/-- A read under `ReadInvariant` takes no arm with no value. It changes only the kept signatures,
and a new one is at the chain point that it reads. -/
theorem readF_safe {pending : Pending C} {next : Log C} {J : Joint C} (h : ReadInvariant pending next J)
    (hbit : J.usedReadDefault = false) {x : Point} (hx : next.Exposed x) {z : Digest × Joint C}
    (hz : z ∈ support (runFrom (readFMarked x) J)) :
    z.2.usedReadDefault = false ∧ z.2.state = { J.state with signs := z.2.state.signs } ∧
      ∀ e, (z.2.state.signs e).isSome → (J.state.signs e).isSome ∨ ∃ l mu, x = .chain .bottom e l mu := by
  obtain ⟨ec, hec⟩ := hx
  obtain ⟨e, hb, hshape⟩ := h.shares x ec (h.queried_nonempty hec)
  rcases hshape with rfl | ⟨l, mu, rfl, ⟨r, d⟩, tree, hf, hmu, hlt, ht⟩
  · obtain ⟨seed, hopen⟩ := h.opening e ec hb
    simp only [readFMarked] at hz
    obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
    obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
    obtain rfl := askOpening_cached (w := dropBit J) hopen hy'
    obtain rfl := mem_support_runFrom_pure hz
    exact ⟨hbit, rfl, fun e he => .inl he⟩
  · simp only [readFMarked] at hz
    obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
    obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
    rw [mem_support_runW_get] at hy'
    subst hy'
    have hmu' : d[l] = mu := hmu
    simp only [dropBit, hf, ht, hmu', hlt, and_self, ite_true] at hz
    obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
    obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
    obtain ⟨σ, hσ, hst⟩ := askSign_result (w := dropBit J) (h.signReady e (r, d) tree hf ht) hy'
    rw [hσ] at hz
    obtain rfl := mem_support_runFrom_pure hz
    refine ⟨hbit, by simp only [withBit, hst, dropBit], fun e' he' => ?_⟩
    simp only [withBit, hst, dropBit] at he'
    by_cases he : e' = e
    · exact .inr ⟨l, mu, by rw [he]⟩
    · rw [Function.update_of_ne he] at he'
      exact .inl he'

/-- The step of the invariant at a read of `f`. -/
theorem read_inv {pk : PublicKeyA} {pending : Pending C} {next : Log C} {J : Joint C} (hJ : Inv pk pending next J)
    (hbit : J.usedReadDefault = false) {x : Point} (hx : next.Exposed x) {z : Digest × Joint C}
    (hz : z ∈ support (runFrom (readFMarked x) J)) :
    z.2.usedReadDefault = false ∧ Inv pk pending next z.2 ∧ SignsOnly J.state z.2.state ∧ z.2.state.log = J.state.log := by
  obtain ⟨hb, hst, hsigns⟩ := readF_safe hJ.content hbit hx hz
  have hso : SignsOnly J.state z.2.state := by
    rw [hst]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hop : z.2.state.operatorLog = J.state.operatorLog := hso.2.2.2.2.1
  refine ⟨hb, ⟨Triple.marked (erases_readF x) (keeps_readF (replayObligations pk) x) J hJ.1 z hz, ?_⟩, hso,
    by rw [hst]⟩
  refine hJ.2.weaken (fun e m => by rw [signers, signers, hop]) hso.1 hso.2.2.1
    (fun e f hf => by rw [hso.2.2.2.1]; exact hf) (fun b x hx => by rw [hso.2.1]; exact hx)
    (fun e => by rw [hso.2.2.2.2.2]) fun e he => ?_
  rcases hsigns e he with he | ⟨l, mu, rfl⟩
  · exact .inl he
  · obtain ⟨m, hbm, hcard⟩ := hJ.content.exposed_chain hx
    obtain ⟨ec, hec⟩ := hx
    obtain ⟨i, hi⟩ := hJ.content.queried_nonempty hec
    exact .inr ⟨⟨i, by rw [hso.2.2.2.2.2]; exact hJ.2.chainReleased e l mu ec i hi⟩, m, hbm,
      by rw [signers, hop]; exact hcard⟩

/-! ## The run of the simulator under the log in force -/

/-- A coin of the simulator changes no part of the world. -/
theorem coin_world (n : ℕ) (log : Log C) {w : StagedRun.World C} {z : _ × StagedRun.World C}
    (hz : z ∈ support (runW (simulatorOracle log (.inl n)) w)) : z.2 = w := by
  obtain ⟨c, hc, hz2⟩ := (mem_support_runW_query (.inl n) w z).1 hz
  have hc' := unifFwdImpl.snd_eq_of_mem_support_run n w.cache hc
  simp only at hc'
  rw [hz2, hc']

/-- The step of the invariant over a run of the simulator under `next`. -/
theorem runSim_inv {pk : PublicKeyA} {pending : Pending C} {next : Log C} {α : Type}
    (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) {J : Joint C} (hJ : Inv pk pending next J)
    (hbit : J.usedReadDefault = false) {z : α × Joint C} (hz : z ∈ support (runFrom (runSimMarked next step) J)) :
    z.2.usedReadDefault = false ∧ Inv pk pending next z.2 ∧ SignsOnly J.state z.2.state ∧ z.2.state.log = next := by
  unfold runSimMarked at hz
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
  rw [mem_support_runW_get] at hy'
  subst hy'
  obtain ⟨⟨⟨a, sim⟩, J₁⟩, hp, hz⟩ := mem_support_runFrom_bind hz
  have h₁ := runFrom_simulateQ_inv (simulatorOracleMarked next)
    (fun J' => J'.usedReadDefault = false ∧ Inv pk pending next J' ∧ SignsOnly J.state J'.state) (fun t J' hJ' z hz => ?_)
    _ _ ⟨hbit, hJ, SignsOnly.refl _⟩ _ hp
  · dsimp only at hz h₁
    obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
    obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
    rw [mem_support_runW_modify] at hy'
    subst hy'
    obtain rfl := mem_support_runFrom_pure hz
    exact ⟨h₁.1, ⟨(replayObligations pk).frame _ _ h₁.2.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      h₁.2.1.2.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl⟩,
      h₁.2.2, rfl⟩
  · rcases t with n | x
    · obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hz
      rw [coin_world n next hy']
      exact hJ'
    · simp only [simulatorOracleMarked] at hz
      split_ifs at hz with hx
      · obtain ⟨y, hy, rfl⟩ := mem_support_runFrom_map hz
        obtain ⟨h₁, h₂, h₃, -⟩ := read_inv hJ'.2.1 hJ'.1 hx hy
        exact ⟨h₁, h₂, hJ'.2.2.trans h₃⟩
      · obtain rfl := mem_support_runFrom_pure hz
        exact hJ'

/-- A share that the query in work can give. It is the randomizer point of a bound leaf index, or a
selected chain point of a bound leaf index whose issuer the query in work adds. -/
def ShareOk (pending : Pending C) (st : RState C) (i : C.Party) (x : Point) (ec : Message) : Prop :=
  ∃ e, st.bound e = some ec ∧ (x = .randomizer .bottom e ∨
    ∃ l mu, x = .chain .bottom e l mu ∧ Selected st e l mu ∧ i ∈ pending.signers e ec ∧ i ∈ st.released e)

/-- The entry at the cut inside `runSim next` of a share. -/
theorem entry_eval {extra : LeafIndex → Message → Finset C.Party} {log next : Log C} {st : RState C}
    (h : Core extra log st) {i : C.Party} {Q : C.Quorum} {x : Point} {ec : Message}
    (hshare : ∃ e, st.bound e = some ec ∧ (x = .randomizer .bottom e ∨
      ∃ l mu, x = .chain .bottom e l mu ∧ Selected st e l mu ∧ i ∈ extra e ec ∧ i ∈ st.released e))
    (hstep : log.step true (.eval i Q x ec) = some next) : Core extra next st := by
  simp only [Log.step] at hstep
  split_ifs at hstep
  have hq : ∀ x' ec', next.queried x' ec' =
      if x' = x ∧ ec' = ec then insert i (log.queried x ec) else log.queried x' ec' := by
    obtain rfl := Option.some.inj hstep.symm
    intro x' ec'
    by_cases hx : x' = x
    · subst hx
      by_cases hec : ec' = ec
      · subst hec
        simp
      · simp [hec]
    · simp [hx]
  have hc : next.corrupt = log.corrupt := by
    obtain rfl := Option.some.inj hstep.symm
    rfl
  refine ⟨hc ▸ h.cap, fun j hj => h.corrupt j (hc ▸ hj), fun x' ec' hne => ?_, fun e l mu ec' j hj => ?_,
    h.exposure, h.opening, h.unopened, fun e l mu ec' j hj => ?_, h.signReleased⟩
  · rw [hq] at hne
    split_ifs at hne with hxe
    · obtain ⟨rfl, rfl⟩ := hxe
      obtain ⟨e, hb, hx | ⟨l, mu, hx, hsel, -, -⟩⟩ := hshare
      · exact ⟨e, hb, .inl hx⟩
      · exact ⟨e, hb, .inr ⟨l, mu, hx, hsel⟩⟩
    · exact h.shares x' ec' hne
  · rw [hq] at hj
    split_ifs at hj with hxe
    · obtain ⟨hxe, rfl⟩ := hxe
      rcases Finset.mem_insert.1 hj with rfl | hj
      · obtain ⟨e', hb, hx | ⟨l', mu', hx, -, hi, -⟩⟩ := hshare
        · rw [← hxe] at hx
          cases hx
        · rw [← hxe] at hx
          cases hx
          exact Finset.mem_union_right _ hi
      · exact h.chainSigners e l mu ec' j (by rw [hxe]; exact hj)
    · exact h.chainSigners e l mu ec' j hj
  · rw [hq] at hj
    split_ifs at hj with hxe
    · obtain ⟨hxe, rfl⟩ := hxe
      rcases Finset.mem_insert.1 hj with rfl | hj
      · obtain ⟨e', hb, hx | ⟨l', mu', hx, -, -, hi⟩⟩ := hshare
        · rw [← hxe] at hx
          cases hx
        · rw [← hxe] at hx
          cases hx
          exact hi
      · exact h.chainReleased e l mu ec' j (by rw [hxe]; exact hj)
    · exact h.chainReleased e l mu ec' j hj

/-- The step of the invariant over a share of the simulator. -/
theorem evalR_inv {pk : PublicKeyA} {pending : Pending C} {J : Joint C} (hJ : Inv pk pending J.state.log J)
    (hbit : J.usedReadDefault = false) {i : C.Party} {Q : C.Quorum} {x : Point} {ec : Message}
    (hshare : ShareOk pending J.state i x ec) {z : Option Digest × Joint C}
    (hz : z ∈ support (runFrom (evalRMarked i Q x ec) J)) :
    z.2.usedReadDefault = false ∧ Inv pk pending z.2.state.log z.2 ∧ SignsOnly J.state z.2.state := by
  unfold evalRMarked at hz
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
  rw [mem_support_runW_get] at hy'
  subst hy'
  dsimp only [dropBit, withBit] at hz
  generalize hstep : J.state.log.step true (.eval i Q x ec) = s at hz
  rcases s with _ | next
  · obtain rfl := mem_support_runFrom_pure hz
    exact ⟨hbit, hJ, SignsOnly.refl _⟩
  · obtain ⟨y, hy, rfl⟩ := mem_support_runFrom_map hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := runSim_inv _ ⟨hJ.1, entry_eval hJ.2 hshare hstep⟩ hbit hy
    exact ⟨h₁, by rw [h₄]; exact h₂, h₃⟩

end ThresholdLeanXmss.Reduction.ExposureProof

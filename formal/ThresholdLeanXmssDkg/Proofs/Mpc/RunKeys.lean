module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ProgramGame

/-!
# The keys of the seed generation in a run

Keys with no difference at the honest operators agree with the run on the parameter, the seeds and
the pair keys of the game.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} {P : Type}

/-- The key of each pair at its first operator when it is honest and has keys, else at its second
operator. -/
def gamePairs (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) (p : C.Pair) : Seed :=
  if p.1.1 ∉ D.1 ∧ (keys p.1.1).isSome then ((keys p.1.1).map (·.pairKey p.1.2)).getD zeroSeed
  else ((keys p.1.2).map (·.pairKey p.1.1)).getD zeroSeed

/-- The keys of each honest operator have the zero seed at each term that it does not hold and at
itself, as `deriveKeys` gives them. -/
def KeysShaped (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∀ i k, i ∉ D.1 → keys i = some k →
    (∀ T, i ∉ C.holders T → k.seed T = zeroSeed) ∧ k.pairKey i = zeroSeed

/-- Keys with no difference at the honest operators are the keys on the parameter, the seeds and
the pair keys of the game. -/
theorem keysOn_game (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C))
    (differ : seedsDiffer D keys = false) (shaped : KeysShaped D keys) {i : C.Party}
    {k : Tsig.Keys C} (hi : i ∉ D.1) (hk : keys i = some k) :
    k = keysOn (gameParam D keys) (gameSeeds D keys) (gamePairs D keys) i := by
  have none := decide_eq_false_iff_not.1 differ
  have same : ∀ j kj, j ∉ D.1 → keys j = some kj → k.publicParam = kj.publicParam ∧
      (∀ T, i ∈ C.holders T → j ∈ C.holders T → k.seed T = kj.seed T) ∧
      (i ≠ j → k.pairKey j = kj.pairKey i) := by
    intro j kj hj hkj
    refine ⟨?_, fun T hiT hjT => ?_, fun hij => ?_⟩ <;> by_contra h
    · exact none ⟨i, j, k, kj, hi, hj, hk, hkj, Or.inl h⟩
    · exact none ⟨i, j, k, kj, hi, hj, hk, hkj, Or.inr (Or.inl ⟨T, hiT, hjT, h⟩)⟩
    · exact none ⟨i, j, k, kj, hi, hj, hk, hkj, Or.inr (Or.inr ⟨hij, h⟩)⟩
  obtain ⟨zeroTerm, zeroSelf⟩ := shaped i k hi hk
  have param : gameParam D keys = k.publicParam := by
    unfold gameParam
    split
    · rename_i j hj
      obtain ⟨hjD, hjk⟩ : j ∉ D.1 ∧ (keys j).isSome := by simpa using List.find?_some hj
      obtain ⟨kj, hkj⟩ := Option.isSome_iff_exists.1 hjk
      simp [hkj, (same j kj hjD hkj).1]
    · rename_i hn
      exact absurd (List.find?_eq_none.1 hn i (List.mem_finRange i)) (by simp [hi, hk])
  have seed : ∀ T, i ∈ C.holders T → gameSeeds D keys T = k.seed T := by
    intro T hT
    unfold gameSeeds
    split
    · rename_i j hj
      obtain ⟨hjT, hjD, hjk⟩ : j ∈ C.holders T ∧ j ∉ D.1 ∧ (keys j).isSome := by
        simpa using List.find?_some hj
      obtain ⟨kj, hkj⟩ := Option.isSome_iff_exists.1 hjk
      simp [hkj, (same j kj hjD hkj).2.1 T hT hjT]
    · rename_i hn
      exact absurd (List.find?_eq_none.1 hn i (List.mem_finRange i)) (by simp [hT, hi, hk])
  have pair : ∀ j (h : j ≠ i), gamePairs D keys (C.pairOf i j (Ne.symm h)) = k.pairKey j := by
    intro j h
    by_cases hij : i < j
    · simp [gamePairs, Committee.pairOf, hij, hi, hk]
    · by_cases hj : j ∉ D.1 ∧ (keys j).isSome
      · obtain ⟨kj, hkj⟩ := Option.isSome_iff_exists.1 hj.2
        simp [gamePairs, Committee.pairOf, hij, hj.1, hkj, (same j kj hj.1 hkj).2.2 (Ne.symm h)]
      · simp [gamePairs, Committee.pairOf, hij, hk, hj]
  calc k = ⟨k.publicParam, k.seed, k.pairKey⟩ := rfl
    _ = keysOn (gameParam D keys) (gameSeeds D keys) (gamePairs D keys) i := by
      unfold keysOn
      congr 1
      · exact param.symm
      · funext T
        split_ifs with hT
        · exact (seed T hT).symm
        · exact zeroTerm T hT
      · funext j
        split_ifs with h
        · subst h
          exact zeroSelf
        · exact (pair j h).symm

/-- Keys with no difference at the honest operators agree with a run on the parameter, the seeds
and the pair keys of the game. -/
theorem Run.keysAgree_game (R : Run C P) {keys : C.Party → Option (Tsig.Keys C)}
    (differ : seedsDiffer R.D keys = false) (shaped : KeysShaped R.D keys)
    (param : R.param = gameParam R.D keys) (seeds : R.dealing.seed = gameSeeds R.D keys)
    (pair : R.dealing.pair = gamePairs R.D keys) : R.KeysAgree R.dealing.seed keys :=
  fun _ _ hi hk => by
    rw [param, seeds, pair]
    exact keysOn_game R.D keys differ shaped hi hk

/-! ## The window of a session -/

variable {ι : Type} {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)] {E : Type}

/-- The world `w'` has the cached stream inputs of the world `w` at each round label outside
`win`. -/
def SameOutside (win : ℕ → Prop) (w w' : World hs C) : Prop :=
  ∀ x : StreamInput C, ¬ win x.2.1 → w'.2 x = w.2 x

omit [∀ t, SampleableType (hs.Range t)] in
private theorem SameOutside.trans {win : ℕ → Prop} {w₁ w₂ w₃ : World hs C} (h₁ : SameOutside win w₁ w₂)
    (h₂ : SameOutside win w₂ w₃) : SameOutside win w₁ w₃ :=
  fun x hx => (h₂ x hx).trans (h₁ x hx)

/-- One oracle call keeps each cached stream input outside `win`, on each path. -/
def QueryKeeps (win : ℕ → Prop) (t : (unifSpec + StreamWorld hs C).Domain) : Prop :=
  ∀ (w : World hs C) p, p ∈ support ((worldImpl t).run w) → SameOutside win w p.2

/-- A computation of the proof world keeps each cached stream input outside `win`, on each path. -/
def KeepsOutside (win : ℕ → Prop) {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α) :
    Prop :=
  ∀ (w : World hs C) (z : α × World hs C), z ∈ support ((simulateQ worldImpl oa).run w) →
    SameOutside win w z.2

/-- A pure result preserves every stream cell outside the window. -/
theorem keepsOutside_pure (win : ℕ → Prop) {α : Type} (a : α) :
    KeepsOutside (hs := hs) (C := C) win (pure a) := by
  intro w z h x _
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  rw [h]

/-- Sequencing computations that preserve cells outside the window preserves those cells. -/
theorem keepsOutside_bind (win : ℕ → Prop) {α β : Type}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) β} (ha : KeepsOutside win oa)
    (hf : ∀ a, KeepsOutside win (f a)) : KeepsOutside win (oa >>= f) := by
  intro w z h
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at h
  obtain ⟨p, hp, hz⟩ := h
  exact (ha w p hp).trans (hf p.1 p.2 z hz)

/-- A call of the stream oracle at a label of the window, or a call of another oracle, keeps each
cached stream input outside the window. -/
theorem queryKeeps_of (win : ℕ → Prop) (t : (unifSpec + StreamWorld hs C).Domain)
    (h : ∀ x, t = .inr (.inr x) → win x.2.1) : QueryKeeps win t := by
  intro w z hz x hx
  rcases t with n | y | y
  · have e : (worldImpl (hs := hs) (C := C) (.inl n)).run w =
        (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun r => pure (r, w) :=
      rfl
    rw [e] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨r, _, rfl⟩ := hz
    rfl
  · have e : (worldImpl (C := C) (.inr (.inl y))).run w =
        (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle y).run w.1 := rfl
    rw [e] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨r, _, rfl⟩ := hz
    rfl
  · have e : (worldImpl (hs := hs) (.inr (.inr y))).run w =
        (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle y).run w.2 := rfl
    rw [e] at hz
    have hy := h y rfl
    have ne : x ≠ y := fun e => hx (e ▸ hy)
    cases hc : w.2 y with
    | none =>
      rw [QueryImpl.withCaching_run_none _ hc] at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := hz
      simp [QueryCache.cacheQuery, ne]
    | some v =>
      rw [QueryImpl.withCaching_run_some _ hc] at hz
      simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]

/-- A computation with no stream call keeps each cached stream input. -/
theorem keepsOutside_liftStreams (win : ℕ → Prop) {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    KeepsOutside win (Dkg.liftStreams (C := C) oa) := by
  intro w z hz x _
  rw [simulateQ_liftStreams] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨r, _, rfl⟩ := hz
  rfl

/-! ## The phase keeps the stream inputs outside the window -/

/-- The program of an operator keeps each cached stream input outside `win` at each local call,
after each answer of each round. -/
def PartyKeeps (win : ℕ → Prop) {β : Type} :
    OracleComp (PartySpec (StreamWorld hs C) C E RealSpec) β → Prop
  | .pure _ => True
  | .liftBind (Sum.inl (Sum.inl q)) k => QueryKeeps (hs := hs) (C := C) win q ∧ ∀ u, PartyKeeps win (k u)
  | .liftBind (Sum.inl (Sum.inr _)) k => ∀ u, PartyKeeps win (k u)
  | .liftBind (Sum.inr _) k => ∀ u, PartyKeeps win (k u)

/-- The rest of a stopped program keeps each cached stream input outside `win`. -/
def StepKeeps (win : ℕ → Prop) {β : Type} : Step (StreamWorld hs C) C E RealSpec β → Prop
  | .done _ => True
  | .wait _ resume => ∀ inbox, PartyKeeps win (resume inbox)
  | .call _ resume => ∀ u, PartyKeeps win (resume u)

/-- A computation of the proof world on the state `World` keeps each cached stream input outside
`win`, and each result has the property `Q`, on each path. -/
def StateKeeps (win : ℕ → Prop) {α : Type} (m : StateT (World hs C) ProbComp α) (Q : α → Prop) :
    Prop :=
  ∀ (w : World hs C) z, z ∈ support (m.run w) → SameOutside win w z.2 ∧ Q z.1

omit [∀ t, SampleableType (hs.Range t)] in
/-- A continuation can use the first result's invariant to preserve cells outside the window. -/
theorem stateKeeps_bind {win : ℕ → Prop} {α β : Type} {m : StateT (World hs C) ProbComp α}
    {f : α → StateT (World hs C) ProbComp β} {Q : α → Prop} {Q' : β → Prop}
    (hm : StateKeeps win m Q) (hf : ∀ a, Q a → StateKeeps win (f a) Q') :
    StateKeeps win (m >>= f) Q' := by
  intro w z h
  simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at h
  obtain ⟨p, hp, hz⟩ := h
  obtain ⟨o, q⟩ := hm w p hp
  obtain ⟨o', q'⟩ := hf p.1 q p.2 z hz
  exact ⟨o.trans o', q'⟩

omit [∀ t, SampleableType (hs.Range t)] in
/-- A pure result that satisfies the invariant preserves all stream cells. -/
theorem stateKeeps_pure {win : ℕ → Prop} {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    StateKeeps (hs := hs) (C := C) win (pure a) Q := by
  intro w z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨fun _ _ => rfl, h⟩

/-- A lifted base computation preserves every stream cell. -/
theorem stateKeeps_liftStreams (win : ℕ → Prop) {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    StateKeeps win (simulateQ worldImpl (Dkg.liftStreams (C := C) oa)) fun _ => True :=
  fun w z hz => ⟨keepsOutside_liftStreams win oa w z hz, trivial⟩

/-- The local steps of a program up to its next stop keep each cached stream input outside `win`,
and the rest of the program keeps them too. -/
theorem advance_keeps (win : ℕ → Prop) {β : Type} :
    ∀ (op : OracleComp (PartySpec (StreamWorld hs C) C E RealSpec) (Option β)), PartyKeeps win op →
      StateKeeps win (simulateQ worldImpl (advance op)) (StepKeeps win)
  | .pure out, _ => by
      simp only [advance, simulateQ_pure]
      exact stateKeeps_pure trivial
  | .liftBind (Sum.inl (Sum.inl q)) k, h => by
      obtain ⟨hq, hk⟩ := h
      simp only [advance, simulateQ_bind]
      refine stateKeeps_bind (Q := fun _ => True) (fun w p hp => ⟨hq w p ?_, trivial⟩)
        fun r _ => advance_keeps win (k r) (hk r)
      simpa using hp
  | .liftBind (Sum.inl (Sum.inr outbox)) k, h => by
      simp only [advance, simulateQ_pure]
      exact stateKeeps_pure fun u => h u
  | .liftBind (Sum.inr input) k, h => by
      simp only [advance, simulateQ_pure]
      exact stateKeeps_pure fun u => h u

omit [∀ t, SampleableType (hs.Range t)] in
/-- The parallel composition keeps each cached stream input outside `win`. -/
theorem sequenceFin_keeps (win : ℕ → Prop) {α : Type} :
    ∀ {n : ℕ} (Q : Fin n → α → Prop) (X : Fin n → StateT (World hs C) ProbComp α),
      (∀ i, StateKeeps win (X i) (Q i)) →
        StateKeeps win (OverPermutation.sequenceFin X) fun z => ∀ i, Q i (z i)
  | 0, Q, X, _, w, z, h => by
      simp only [OverPermutation.sequenceFin, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at h
      subst h
      exact ⟨fun _ _ => rfl, fun i => i.elim0⟩
  | n + 1, Q, X, step, w, z, h => by
      simp only [OverPermutation.sequenceFin, StateT.run_bind, support_bind, Set.mem_iUnion,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      obtain ⟨o, hQ⟩ := step 0 w p hp
      obtain ⟨o', hall⟩ := sequenceFin_keeps win (fun i : Fin n => Q i.succ) (fun i => X i.succ)
        (fun i => step i.succ) p.2 q hq
      refine ⟨o.trans o', fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact hQ
      | succ i => exact hall i

/-- One round keeps each cached stream input outside `win`, and the rest of each program keeps
them too. -/
theorem stepRound_keeps (win : ℕ → Prop) {β : Type} (D : Coalition C)
    (net₀ : NetAdversary hs C E) (state : net₀.State)
    (steps : C.Party → Step (StreamWorld hs C) C E RealSpec β)
    (h : ∀ j, StepKeeps win (steps j)) :
    StateKeeps win (stepRound worldRoles D (liftNet net₀) state steps)
      fun z => ∀ j, StepKeeps win (z.2.1 j) := by
  unfold stepRound
  refine stateKeeps_bind (stateKeeps_liftStreams win _) fun out _ => ?_
  refine stateKeeps_bind (sequenceFin_keeps win (fun _ => StepKeeps win) _ fun j => ?_)
    fun steps' h' => stateKeeps_pure h'
  rcases hj : steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · exact stateKeeps_pure trivial
  · by_cases hD : j ∈ D.1
    · simp only [hD, ite_true]
      exact stateKeeps_pure trivial
    · simp only [hD, ite_false]
      have hr := h j
      rw [hj] at hr
      exact advance_keeps win _ (hr _)
  · exact stateKeeps_pure trivial

/-- The network rounds preserve cells outside the window if the remaining operator steps do. -/
theorem executeRounds_keeps (win : ℕ → Prop) {β : Type} (D : Coalition C)
    (net₀ : NetAdversary hs C E) :
    ∀ (fuel : ℕ) (state : net₀.State) (steps : C.Party → Step (StreamWorld hs C) C E RealSpec β),
      (∀ j, StepKeeps win (steps j)) →
        StateKeeps win (executeRounds worldRoles D (liftNet net₀) fuel state steps) fun _ => True
  | 0, state, steps, _ => stateKeeps_pure trivial
  | fuel + 1, state, steps, h => by
      simp only [executeRounds]
      split_ifs
      · exact stateKeeps_pure trivial
      · exact stateKeeps_bind (stepRound_keeps win D net₀ state steps h) fun z hz =>
          executeRounds_keeps win D net₀ fuel z.1 z.2.1 hz

/-- A phase keeps each cached stream input outside `win` when the program of each honest operator
with a state keeps them. -/
private theorem phase_keeps (win : ℕ → Prop) (D : Coalition C) (net₀ : NetAdversary hs C E) (fuel : ℕ)
    (x : ExecM (StreamWorld hs C) C E P Unit) (c : Cut C P (World hs C) net₀.State)
    (h : ∀ i a, i ∉ D.1 → c.1.2 i = some a → PartyKeeps win (x.runFrom a).run) :
    ∀ c' ∈ support (phase worldRoles D (liftNet net₀) fuel x c), SameOutside win c.2 c'.2 := by
  intro c' hc'
  unfold phase executePhase startSteps at hc'
  refine ((stateKeeps_bind (sequenceFin_keeps win (fun _ => StepKeeps win) _ fun i => ?_)
    fun steps hs => executeRounds_keeps win D net₀ fuel c.1.1 steps hs) c.2 c' hc').1
  by_cases hD : i ∈ D.1
  · simp only [hD, ite_true]
    exact stateKeeps_pure trivial
  · simp only [hD, ite_false]
    refine advance_keeps win _ ?_
    rcases ha : c.1.2 i with _ | a
    · simp only [OptionT.run_failure]
      trivial
    · exact h i a hD ha

section Window

variable [Field E] [Algebra Bit E]

/-- **Session window**. On every path of a real or emulated phase, the stream cache outside the
session's round labels stays fixed. -/
def Run.StaysInWindow (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (mode : ReshareMode) (R : Run C P) : Prop :=
  ∀ (net₀ : NetAdversary hs C E) (keys : C.Party → Option (Tsig.Keys C)) (state : net₀.State)
    (w : World hs C) (fuel : ℕ),
    (∀ c ∈ support (phase worldRoles R.D (liftNet net₀) fuel
        (R.program.run (hiddenHash real R.D) K mode) (R.startCutOf keys state w)),
      ∀ x : StreamInput C, ¬ R.window x.2.1 → c.2.2 x = w.2 x) ∧
    (∀ c ∈ support (phase worldRoles R.D (liftNet net₀) fuel
        (R.program.emulate (hiddenHash real R.D) K mode ⟨R.D, R.shifts⟩)
        (R.startCutOf keys state w)),
      ∀ x : StreamInput C, ¬ R.window x.2.1 → c.2.2 x = w.2 x)

/-- Each proper run writes stream cells only in the window of its session. -/
def RunsStayInWindow (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (mode : ReshareMode) (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → R.StaysInWindow real K mode

/-- The program of the run, real and emulated, keeps each cached stream input outside the window
of its session, at an operator that starts on any context. -/
def Run.ProgramKeeps (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (mode : ReshareMode) (R : Run C P) : Prop :=
  ∀ ctx : Context C,
    PartyKeeps R.window ((R.program.run (hiddenHash real R.D) K mode).runFrom
      (ExecState.start ctx R.pub R.session)).run ∧
    PartyKeeps R.window ((R.program.emulate (hiddenHash real R.D) K mode ⟨R.D, R.shifts⟩).runFrom
      (ExecState.start ctx R.pub R.session)).run

/-- The program of each proper run keeps each cached stream input outside the window of its
session. -/
def ProgramsKeepWindow (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (mode : ReshareMode) (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → R.ProgramKeeps real K mode

/-- A run stays in its window when its program keeps each cached stream input outside the
window. -/
private theorem Run.staysInWindow_of_programKeeps {real : Hash C (OracleComp (unifSpec + hs))}
    {K : Constants C E} {mode : ReshareMode} {R : Run C P} (h : R.ProgramKeeps real K mode) :
    R.StaysInWindow real K mode := by
  intro net₀ keys state w fuel
  have start : ∀ i a, (R.startCutOf keys state w).1.2 i = some a →
      ∃ ctx, a = ExecState.start ctx R.pub R.session := by
    intro i a ha
    by_cases hi : i ∈ R.D.1
    · simp [Run.startCutOf, hi] at ha
    · simp only [Run.startCutOf, hi, ite_false] at ha
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact ⟨_, rfl⟩
  refine ⟨fun c hc => phase_keeps R.window R.D net₀ fuel _ _ (fun i a _ ha => ?_) c hc,
    fun c hc => phase_keeps R.window R.D net₀ fuel _ _ (fun i a _ ha => ?_) c hc⟩
  · obtain ⟨ctx, rfl⟩ := start i a ha
    exact (h ctx).1
  · obtain ⟨ctx, rfl⟩ := start i a ha
    exact (h ctx).2

/-- The window property of the operator programs gives the window property of a run. -/
theorem runsStayInWindow_of_programs {real : Hash C (OracleComp (unifSpec + hs))}
    {K : Constants C E} {mode : ReshareMode} (h : ProgramsKeepWindow real K mode P) :
    RunsStayInWindow real K mode P :=
  fun R proper => Run.staysInWindow_of_programKeeps (h R proper)

end Window

end ThresholdLeanXmss.Mpc

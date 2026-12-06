module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Sequence

/-!
# Splitting a network phase

When the prefix finishes on schedule, running two programs in sequence has the same law as
splitting the phase at the prefix boundary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Dkg (Commutes Commutes.bind Commutes.symm commutes_simulateQ
  commutes_randomOracle_randomOracle mem_support_sequenceFin_oc sequenceFin_pure)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type}

/-! ## The oracles of the world commute -/

section Commute

variable {σ : Type}

/-- A coin step commutes with each step. -/
private theorem commutes_lift {α β : Type} (p : ProbComp α) (y : StateT σ ProbComp β) :
    Commutes (StateT.lift p : StateT σ ProbComp α) y := fun s => by
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A step on the cache of the hash oracles. -/
private def onHash {α : Type} (m : StateT hs.QueryCache ProbComp α) : StateT (World hs C) ProbComp α :=
  StateT.mk fun s => (fun r => (r.1, (r.2, s.2))) <$> m.run s.1

/-- A step on the cache of the streams. -/
private def onStream {α : Type} (m : StateT (StreamInput C →ₒ Bit).QueryCache ProbComp α) :
    StateT (World hs C) ProbComp α :=
  StateT.mk fun s => (fun r => (r.1, (s.1, r.2))) <$> m.run s.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem commutes_onHash {α β : Type} {x : StateT hs.QueryCache ProbComp α}
    {y : StateT hs.QueryCache ProbComp β} (h : Commutes x y) :
    Commutes (onHash (C := C) x) (onHash (C := C) y) := fun s => by
  have e : ∀ {α β γ : Type} (x : StateT hs.QueryCache ProbComp α)
      (y : StateT hs.QueryCache ProbComp β) (f : α → β → γ),
      (do let a ← onHash (C := C) x; let b ← onHash (C := C) y; pure (f a b)).run s =
        (fun r => (r.1, (r.2, s.2))) <$> (do let a ← x; let b ← y; pure (f a b)).run s.1 := by
    intros
    simp [onHash, StateT.run_bind, map_bind]
  rw [e x y Prod.mk, e y x (fun b a => (a, b))]
  exact (h s.1).map _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem commutes_onStream {α β : Type} {x : StateT (StreamInput C →ₒ Bit).QueryCache ProbComp α}
    {y : StateT (StreamInput C →ₒ Bit).QueryCache ProbComp β} (h : Commutes x y) :
    Commutes (onStream (hs := hs) x) (onStream (hs := hs) y) := fun s => by
  have e : ∀ {α β γ : Type} (x : StateT (StreamInput C →ₒ Bit).QueryCache ProbComp α)
      (y : StateT (StreamInput C →ₒ Bit).QueryCache ProbComp β) (f : α → β → γ),
      (do let a ← onStream (hs := hs) x; let b ← onStream (hs := hs) y; pure (f a b)).run s =
        (fun r => (r.1, (s.1, r.2))) <$> (do let a ← x; let b ← y; pure (f a b)).run s.2 := by
    intros
    simp [onStream, StateT.run_bind, map_bind]
  rw [e x y Prod.mk, e y x (fun b a => (a, b))]
  exact (h s.2).map _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A step on the cache of the hash oracles and a step on the cache of the streams commute. -/
private theorem commutes_onHash_onStream {α β : Type} (x : StateT hs.QueryCache ProbComp α)
    (y : StateT (StreamInput C →ₒ Bit).QueryCache ProbComp β) :
    Commutes (onHash (C := C) x) (onStream (hs := hs) y) := fun s => by
  simp only [onHash, onStream, StateT.run_bind, StateT.run_mk, StateT.run_pure, bind_map_left]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- The oracles of the world commute in pairs. -/
private theorem worldImpl_commute (t t' : (unifSpec + StreamWorld hs C).Domain) :
    Commutes (worldImpl t) (worldImpl t') := by
  rcases t with n | x | x
  · exact commutes_lift _ _
  · rcases t' with n' | y | y
    · exact (commutes_lift _ _).symm
    · exact commutes_onHash (commutes_randomOracle_randomOracle x y)
    · exact commutes_onHash_onStream _ _
  · rcases t' with n' | y | y
    · exact (commutes_lift _ _).symm
    · exact (commutes_onHash_onStream _ _).symm
    · exact commutes_onStream (commutes_randomOracle_randomOracle x y)

end Commute

/-! ## Runs with one law in the world -/

/-- **Equality of world runs**. From each initial world, the computations have the same joint
law of the result and final world. -/
def WorldRun {α : Type} (oa ob : OracleComp (unifSpec + StreamWorld hs C) α) : Prop :=
  ∀ w, (simulateQ worldImpl oa).run w =ᵈ (simulateQ worldImpl ob).run w

section WorldRun

variable {α β γ : Type}

private theorem WorldRun.refl (oa : OracleComp (unifSpec + StreamWorld hs C) α) : WorldRun oa oa :=
  fun _ => .rfl

private theorem WorldRun.of_eq {oa ob : OracleComp (unifSpec + StreamWorld hs C) α} (h : oa = ob) :
    WorldRun oa ob := h ▸ WorldRun.refl oa

private theorem WorldRun.trans {oa ob oc : OracleComp (unifSpec + StreamWorld hs C) α}
    (h : WorldRun oa ob) (h' : WorldRun ob oc) : WorldRun oa oc := fun w => (h w).trans (h' w)

private theorem WorldRun.bind_left {oa ob : OracleComp (unifSpec + StreamWorld hs C) α}
    (h : WorldRun oa ob) (f : α → OracleComp (unifSpec + StreamWorld hs C) β) :
    WorldRun (oa >>= f) (ob >>= f) := fun w => by
  simp only [simulateQ_bind, StateT.run_bind]
  exact (h w).bind_left _

private theorem WorldRun.bind_support (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    {f g : α → OracleComp (unifSpec + StreamWorld hs C) β}
    (h : ∀ a ∈ support oa, WorldRun (f a) (g a)) : WorldRun (oa >>= f) (oa >>= g) := fun w => by
  simp only [simulateQ_bind, StateT.run_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => h z.1 ?_ z.2
  have hsub := support_simulateQ_run'_subset worldImpl oa w
  apply hsub
  rw [StateT.run'_eq, support_map]
  exact ⟨z, hz, rfl⟩

private theorem WorldRun.bind_right (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    {f g : α → OracleComp (unifSpec + StreamWorld hs C) β} (h : ∀ a, WorldRun (f a) (g a)) :
    WorldRun (oa >>= f) (oa >>= g) := WorldRun.bind_support oa fun a _ => h a

/-- Two computations commute in the world. -/
private theorem worldRun_swap (x : OracleComp (unifSpec + StreamWorld hs C) α)
    (y : OracleComp (unifSpec + StreamWorld hs C) β)
    (k : α → β → OracleComp (unifSpec + StreamWorld hs C) γ) :
    WorldRun (do let a ← x; let b ← y; k a b) (do let b ← y; let a ← x; k a b) := fun w => by
  simp only [simulateQ_bind]
  exact (commutes_simulateQ worldImpl worldImpl_commute x y).bind _ w

/-- The steps of `n` operators reorder, each with its own continuation. -/
theorem worldRun_sequenceFin_dep {β₁ β₂ : Type} :
    ∀ {n : ℕ} (A : Fin n → OracleComp (unifSpec + StreamWorld hs C) β₁)
      (B : Fin n → β₁ → OracleComp (unifSpec + StreamWorld hs C) β₂) (m : Fin n → β₁ → β₂ → γ),
    WorldRun (OverPermutation.sequenceFin fun j => do
        let u ← A j
        let v ← B j u
        pure (m j u v))
      (do
        let x ← OverPermutation.sequenceFin A
        let y ← OverPermutation.sequenceFin fun j => B j (x j)
        pure fun j => m j (x j) (y j))
  | 0, A, B, m => by
      simp only [OverPermutation.sequenceFin, pure_bind]
      have : (fun j : Fin 0 => m j (Fin.elim0 j) (Fin.elim0 j)) = Fin.elim0 := funext fun j =>
          j.elim0
      rw [this]
      exact WorldRun.refl _
  | n + 1, A, B, m => by
      simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
      refine WorldRun.bind_right (A 0) fun u => ?_
      refine (WorldRun.bind_right (B 0 u) fun v =>
        (worldRun_sequenceFin_dep (fun i : Fin n => A i.succ) (fun i => B i.succ)
          (fun i => m i.succ)).bind_left fun t => _).trans ?_
      simp only [bind_assoc, pure_bind]
      refine (worldRun_swap (B 0 u) (OverPermutation.sequenceFin fun i : Fin n => A i.succ)
        _).trans ?_
      refine WorldRun.bind_right _ fun x => ?_
      simp only [Fin.cases_zero, Fin.cases_succ]
      refine WorldRun.bind_right _ fun v => WorldRun.bind_right _ fun y => ?_
      have : (Fin.cases (m 0 u v) fun j => m j.succ (x j) (y j) : Fin (n + 1) → γ) =
          fun j => m j (Fin.cases u x j) (Fin.cases v y j) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [this]
      exact WorldRun.refl _

/-- The steps of the operators and then their continuations, in the order of the operators or in
two passes. -/
private theorem worldRun_sequenceFin_bind {β₁ β₂ : Type} {n : ℕ}
    (X : Fin n → OracleComp (unifSpec + StreamWorld hs C) β₂)
    (U : Fin n → OracleComp (unifSpec + StreamWorld hs C) β₁)
    (V : Fin n → β₁ → OracleComp (unifSpec + StreamWorld hs C) β₂) (h : ∀ j, X j = U j >>= V j)
    (f : (Fin n → β₂) → OracleComp (unifSpec + StreamWorld hs C) γ) :
    WorldRun (OverPermutation.sequenceFin X >>= f)
      (OverPermutation.sequenceFin U >>= fun x =>
        OverPermutation.sequenceFin (fun j => V j (x j)) >>= f) := by
  have hX : X = fun j => U j >>= fun u => V j u >>= fun v => pure ((fun _ _ v => v) j u v) := by
    funext j
    simp only [h j, bind_pure]
  have key := worldRun_sequenceFin_dep U V (fun _ _ v => v)
  rw [← hX] at key
  have := key.bind_left f
  simpa only [bind_assoc, pure_bind] using this

end WorldRun

/-! ## The continuation of a step -/

section Steps

variable {ι' : Type} {hs' : OracleSpec ι'} {α β : Type}

/-- Continue a stopped program with `k`, up to its next round. -/
def continueStep (k : α → PartyM hs' C E RealSpec β) :
    Step hs' C E RealSpec α → OracleComp (unifSpec + hs') (Step hs' C E RealSpec β)
  | .done none => pure (.done none)
  | .done (some a) => advance (k a).run
  | .wait outbox resume => pure (.wait outbox fun inbox => (OptionT.mk (resume inbox) >>= k).run)
  | .call input resume => pure (.call input fun r => (OptionT.mk (resume r) >>= k).run)

/-- A stopped program with `k` after it, for a step with no output. -/
private def attachStep (k : α → PartyM hs' C E RealSpec β) :
    Step hs' C E RealSpec α → Step hs' C E RealSpec β
  | .done _ => .done none
  | .wait outbox resume => .wait outbox fun inbox => (OptionT.mk (resume inbox) >>= k).run
  | .call input resume => .call input fun r => (OptionT.mk (resume r) >>= k).run

/-- A program and then `k` stops where the program stops, and then continues with `k`. -/
theorem advance_bind (p : PartyM hs' C E RealSpec α) (k : α → PartyM hs' C E RealSpec β) :
    advance (p >>= k).run = advance p.run >>= continueStep k := by
  simp only [OptionT.run_bind, Option.elimM]
  change advance (p.run >>= fun a => a.elim (pure none) (fun a => (k a).run)) = _
  generalize p.run = oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind]
    change advance (a.elim (pure none) (fun a => (k a).run)) = pure (.done a) >>= continueStep k
    rw [pure_bind]
    cases a <;> rfl
  | query_bind q f ih =>
    rcases q with (q | mail) | input
    · simp only [bind_assoc]
      change (OracleComp.lift (OracleSpec.query q) >>= fun r =>
        advance (f r >>= fun a => a.elim (pure none) (fun a => (k a).run))) =
        (OracleComp.lift (OracleSpec.query q) >>= fun r => advance (f r)) >>= continueStep k
      simp only [bind_assoc]
      exact bind_congr ih
    · rw [bind_assoc]
      change pure (.wait mail (fun response => f response >>= fun a =>
        a.elim (pure none) (fun a => (k a).run))) = pure (.wait mail f) >>= continueStep k
      simp only [pure_bind, continueStep, OptionT.run_bind, OptionT.run_mk, Option.elimM]
    · exact input.elim

private theorem continueStep_attach (k : α → PartyM hs' C E RealSpec β) (s : Step hs' C E RealSpec α)
    (h : s.output = none) : continueStep k s = pure (attachStep k s) := by
  cases s with
  | done out =>
    cases out with
    | none => rfl
    | some a => exact absurd h (by simp [Step.output])
  | wait outbox resume => rfl
  | call input resume => rfl

private theorem attachStep_outbox (k : α → PartyM hs' C E RealSpec β) (s : Step hs' C E RealSpec α) :
    (attachStep k s).outbox = s.outbox := by
  cases s <;> rfl

private theorem attachStep_delivered (k : α → PartyM hs' C E RealSpec β) (s : Step hs' C E RealSpec α)
    (h : s.output = none) : (attachStep k s).delivered = s.delivered := by
  cases s with
  | done out =>
    cases out with
    | none => rfl
    | some a => exact absurd h (by simp [Step.output])
  | wait outbox resume => rfl
  | call input resume => rfl

private theorem attachStep_isDone (k : α → PartyM hs' C E RealSpec β) (s : Step hs' C E RealSpec α) :
    (attachStep k s).isDone ↔ s.isDone := by
  cases s <;> exact Iff.rfl

private theorem StepTimed.output_none {n : ℕ} {s : Step hs' C E RealSpec α} (h : StepTimed (n + 1) s) :
    s.output = none := by
  cases s with
  | done out =>
    cases out with
    | none => rfl
    | some a => exact h.elim
  | wait outbox resume => rfl
  | call input resume => rfl

private theorem StepTimed.isDone_zero {s : Step hs' C E RealSpec α} (h : StepTimed 0 s) : s.isDone := by
  cases s with
  | done out => trivial
  | wait outbox resume => exact h.elim
  | call input resume => exact h.elim

end Steps

/-! ## The timed steps of a phase -/

section Timed

variable {m : Type → Type} [Monad m] {α β : Type}

/-- Run the honest programs for at most `fuel` rounds, and keep the steps. -/
private def executeSteps (Ro : Roles (StreamWorld hs C) m) (D : Coalition C)
    (A : NetAdversary (StreamWorld hs C) C E) :
    ℕ → A.State → (C.Party → Step (StreamWorld hs C) C E RealSpec α) →
      m (A.State × (C.Party → Step (StreamWorld hs C) C E RealSpec α))
  | 0, state, steps => pure (state, steps)
  | fuel + 1, state, steps =>
    if ∀ i, i ∉ D.1 → (steps i).isDone then pure (state, steps)
    else stepRound Ro D A state steps >>= fun r => executeSteps Ro D A fuel r.1 r.2.1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem executeRounds_eq_executeSteps [LawfulMonad m] (Ro : Roles (StreamWorld hs C) m)
    (D : Coalition C) (A : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ) (state : A.State)
    (steps : C.Party → Step (StreamWorld hs C) C E RealSpec α) :
    executeRounds Ro D A fuel state steps =
      (fun p => (p.1, fun i => (p.2 i).output)) <$> executeSteps Ro D A fuel state steps := by
  induction fuel generalizing state steps with
  | zero => simp [executeRounds, executeSteps]
  | succ fuel ih =>
    simp only [executeRounds, executeSteps]
    split_ifs
    · simp
    · rw [map_bind]
      exact bind_congr fun p => ih p.1 p.2.1

variable (D : Coalition C) (A : NetAdversary (StreamWorld hs C) C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem startSteps_timed (a : ℕ) (p : C.Party → PartyM (StreamWorld hs C) C E RealSpec α)
    (hp : ∀ i, i ∉ D.1 → Timed a (p i)) :
    ∀ s0 ∈ support (startSteps publicRoles D p),
      (∀ i ∈ D.1, s0 i = .done none) ∧ ∀ i, i ∉ D.1 → StepTimed a (s0 i) := by
  intro s0 hs0
  have hmem := mem_support_sequenceFin_oc _ _ hs0
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h := hmem i
    simpa [hi] using h
  · have h := hmem i
    simp only [hi, ↓reduceIte] at h
    exact hp i hi _ h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem stepRound_timed (n : ℕ) (st : A.State)
    (steps : C.Party → Step (StreamWorld hs C) C E RealSpec α)
    (hD : ∀ i ∈ D.1, steps i = .done none) (ht : ∀ i, i ∉ D.1 → StepTimed (n + 1) (steps i)) :
    ∀ r ∈ support (stepRound publicRoles D A st steps),
      (∀ i ∈ D.1, r.2.1 i = .done none) ∧ ∀ i, i ∉ D.1 → StepTimed n (r.2.1 i) := by
  intro r hr
  unfold stepRound at hr
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨fo, -, steps', hs', rfl⟩ := hr
  have hmem := mem_support_sequenceFin_oc _ _ hs'
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h := hmem i
    rw [hD i hi] at h
    simpa using h
  · have h := hmem i
    have hti := ht i hi
    change StepTimed n (steps' i)
    cases hs : steps i with
    | done out =>
      rw [hs] at h hti
      simp only [support_pure, Set.mem_singleton_iff] at h
      rw [h]
      cases out with
      | none => cases n <;> trivial
      | some a => exact hti.elim
    | wait out resume =>
      rw [hs] at h hti
      simp only [hi, ↓reduceIte] at h
      exact hti _ _ h
    | call input resume => exact input.elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem executeSteps_timed : ∀ (n : ℕ) (st : A.State)
    (steps : C.Party → Step (StreamWorld hs C) C E RealSpec α),
    (∀ i ∈ D.1, steps i = .done none) → (∀ i, i ∉ D.1 → StepTimed n (steps i)) →
    ∀ r ∈ support (executeSteps publicRoles D A n st steps),
      (∀ i ∈ D.1, r.2 i = .done none) ∧ ∀ i, i ∉ D.1 → (r.2 i).isDone
  | 0, st, steps, hD, ht => by
    intro r hr
    simp only [executeSteps, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hD, fun i hi => (ht i hi).isDone_zero⟩
  | n + 1, st, steps, hD, ht => by
    intro r hr
    simp only [executeSteps] at hr
    split_ifs at hr with hd
    · rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨hD, hd⟩
    · simp only [support_bind, Set.mem_iUnion] at hr
      obtain ⟨q, hq, hr⟩ := hr
      obtain ⟨hD', ht'⟩ := stepRound_timed D A n st steps hD ht q hq
      exact executeSteps_timed n q.1 q.2.1 hD' ht' r hr

end Timed

/-! ## Two phases in sequence -/

section Compose

variable {α β : Type} (D : Coalition C) (A : NetAdversary (StreamWorld hs C) C E)

/-- One round with the continuations attached is the round and then the first local steps of the
continuations, in law. -/
private theorem stepRound_attach (st : A.State) (steps : C.Party → Step (StreamWorld hs C) C E RealSpec α)
    (k : C.Party → α → PartyM (StreamWorld hs C) C E RealSpec β)
    (hp : ∀ i, (steps i).output = none) :
    WorldRun (stepRound publicRoles D A st (fun i => attachStep (k i) (steps i)))
      (stepRound publicRoles D A st steps >>= fun r =>
        OverPermutation.sequenceFin (fun j => continueStep (k j) (r.2.1 j)) >>= fun next =>
          pure (r.1, next, r.2.2)) := by
  have hdel : ∀ t, (attachStep (k t) (steps t)).delivered = (steps t).delivered :=
    fun t => attachStep_delivered _ _ (hp t)
  unfold stepRound
  simp only [attachStep_outbox, hdel, bind_assoc, pure_bind]
  refine WorldRun.bind_right _ fun r => ?_
  refine worldRun_sequenceFin_bind _ _ (fun j s => continueStep (k j) s) (fun j => ?_)
    (fun steps' => pure (r.1, steps', r.2))
  cases hs : steps j with
  | done out =>
    have ho := hp j
    rw [hs] at ho
    cases ho
    simp only [attachStep, pure_bind, continueStep]
  | wait out resume =>
    by_cases hj : j ∈ D.1
    · simp only [attachStep, hj, ↓reduceIte, pure_bind, continueStep]
    · simp only [attachStep, hj, ↓reduceIte]
      exact advance_bind (OptionT.mk (resume _)) (k j)
  | call input resume => exact input.elim

private theorem executeRounds_attach_step (b : ℕ)
    (k : C.Party → α → PartyM (StreamWorld hs C) C E RealSpec β) (n : ℕ) (st : A.State)
    (steps : C.Party → Step (StreamWorld hs C) C E RealSpec α)
    (hD : ∀ i ∈ D.1, steps i = .done none) (ht : ∀ i, i ∉ D.1 → StepTimed (n + 1) (steps i))
    (hrest : ∀ q ∈ support (stepRound publicRoles D A st steps),
      WorldRun
        (OverPermutation.sequenceFin (fun j => continueStep (k j) (q.2.1 j)) >>= fun next =>
          executeRounds publicRoles D A (n + b) q.1 next)
        (executeSteps publicRoles D A n q.1 q.2.1 >>= fun r =>
          OverPermutation.sequenceFin (fun i => continueStep (k i) (r.2 i)) >>= fun next =>
            executeRounds publicRoles D A b r.1 next)) :
    WorldRun (executeRounds publicRoles D A (n + 1 + b) st fun i => attachStep (k i) (steps i))
      (executeSteps publicRoles D A (n + 1) st steps >>= fun r =>
        OverPermutation.sequenceFin (fun i => continueStep (k i) (r.2 i)) >>= fun next =>
          executeRounds publicRoles D A b r.1 next) := by
  have hp : ∀ i, (steps i).output = none := fun i => by
    by_cases hi : i ∈ D.1
    · rw [hD i hi]; rfl
    · exact (ht i hi).output_none
  have hattach : (fun i => continueStep (k i) (steps i)) = fun i => pure (attachStep (k i)
      (steps i)) := funext fun i => continueStep_attach _ _ (hp i)
  rw [Nat.add_right_comm, executeRounds, executeSteps]
  simp only [attachStep_isDone]
  split_ifs with hd
  · apply WorldRun.of_eq
    rw [pure_bind, hattach, sequenceFin_pure, pure_bind]
    refine (executeRounds_done publicRoles D A b st _ fun i => ?_).symm
    by_cases hi : i ∈ D.1
    · rw [hD i hi]; trivial
    · exact (attachStep_isDone _ _).2 (hd i hi)
  · refine ((stepRound_attach D A st steps k hp).bind_left _).trans ?_
    simp only [bind_assoc, pure_bind]
    exact WorldRun.bind_support _ hrest

private theorem executeRounds_attach (b : ℕ) (k : C.Party → α → PartyM (StreamWorld hs C) C E RealSpec β) :
    ∀ (n : ℕ) (st : A.State) (steps : C.Party → Step (StreamWorld hs C) C E RealSpec α),
    (∀ i ∈ D.1, steps i = .done none) → (∀ i, i ∉ D.1 → StepTimed (n + 1) (steps i)) →
    WorldRun (executeRounds publicRoles D A (n + 1 + b) st fun i => attachStep (k i) (steps i))
      (executeSteps publicRoles D A (n + 1) st steps >>= fun r =>
        OverPermutation.sequenceFin (fun i => continueStep (k i) (r.2 i)) >>= fun next =>
          executeRounds publicRoles D A b r.1 next) := by
  intro n
  induction n with
  | zero =>
    intro st steps hD ht
    refine executeRounds_attach_step D A b k 0 st steps hD ht fun q _ => ?_
    simp only [executeSteps, pure_bind, Nat.zero_add]
    exact WorldRun.refl _
  | succ m ih =>
    intro st steps hD ht
    refine executeRounds_attach_step D A b k (m + 1) st steps hD ht fun q hq => ?_
    obtain ⟨hD', ht'⟩ := stepRound_timed D A (m + 1) st steps hD ht q hq
    have hattach : (fun i => continueStep (k i) (q.2.1 i)) =
        fun i => pure (attachStep (k i) (q.2.1 i)) := funext fun i => continueStep_attach _ _ (by
      by_cases hi : i ∈ D.1
      · rw [hD' i hi]; rfl
      · exact (ht' i hi).output_none)
    rw [hattach, sequenceFin_pure, pure_bind]
    exact ih q.1 q.2.1 hD' ht'

/-- Two phases in sequence with the public roles, in law in the world. -/
private theorem executePhase_bind_public (a b : ℕ) (st : A.State)
    (p : C.Party → PartyM (StreamWorld hs C) C E RealSpec α)
    (k : C.Party → α → PartyM (StreamWorld hs C) C E RealSpec β)
    (hp : ∀ i, i ∉ D.1 → Timed a (p i)) :
    WorldRun (executePhase publicRoles D A (a + b) st fun i => p i >>= k i)
      (executePhase publicRoles D A a st p >>= fun r =>
        executePhase publicRoles D A b r.1 fun i => (r.2 i).elim failure (k i)) := by
  unfold executePhase
  have hstart : WorldRun
      (startSteps publicRoles D (fun i => p i >>= k i) >>= executeRounds publicRoles D A (a + b) st)
      (startSteps publicRoles D p >>= fun s0 =>
        OverPermutation.sequenceFin (fun j => continueStep (k j) (s0 j)) >>=
          executeRounds publicRoles D A (a + b) st) := by
    unfold startSteps
    refine worldRun_sequenceFin_bind _ _ (fun j s => continueStep (k j) s) (fun j => ?_) _
    by_cases hj : j ∈ D.1
    · simp only [hj, ↓reduceIte, pure_bind, continueStep]
    · simp only [hj, ↓reduceIte]
      exact advance_bind (p j) (k j)
  refine hstart.trans ?_
  simp only [bind_assoc]
  refine WorldRun.bind_support _ fun s0 hs0 => ?_
  obtain ⟨hD0, ht0⟩ := startSteps_timed D a p hp s0 hs0
  have hfin : WorldRun
      (executeSteps publicRoles D A a st s0 >>= fun q =>
        OverPermutation.sequenceFin (fun i => continueStep (k i) (q.2 i)) >>= fun next =>
          executeRounds publicRoles D A b q.1 next)
      (executeRounds publicRoles D A a st s0 >>= fun r =>
        startSteps publicRoles D (fun i => (r.2 i).elim failure (k i)) >>=
          executeRounds publicRoles D A b r.1) := by
    rw [executeRounds_eq_executeSteps, bind_map_left]
    refine WorldRun.bind_support _ fun q hq => ?_
    obtain ⟨hDq, hdq⟩ := executeSteps_timed D A a st s0 hD0 ht0 q hq
    refine WorldRun.of_eq ?_
    unfold startSteps
    congr 2
    funext i
    by_cases hi : i ∈ D.1
    · simp only [hDq i hi, hi, ↓reduceIte, continueStep]
    · simp only [hi, ↓reduceIte]
      have d := hdq i hi
      generalize q.2 i = s at d ⊢
      cases s with
      | done out =>
        cases out with
        | none => rfl
        | some x => rfl
      | wait outbox resume => exact d.elim
      | call input resume => exact d.elim
  refine WorldRun.trans ?_ hfin
  cases a with
  | zero =>
    simp only [executeSteps, pure_bind, Nat.zero_add]
    exact WorldRun.refl _
  | succ n =>
    have hattach : (fun i => continueStep (k i) (s0 i)) = fun i => pure (attachStep (k i)
        (s0 i)) := funext fun i => continueStep_attach _ _ (by
      by_cases hi : i ∈ D.1
      · rw [hD0 i hi]; rfl
      · exact (ht0 i hi).output_none)
    rw [hattach, sequenceFin_pure, pure_bind]
    exact executeRounds_attach D A b k n st s0 hD0 ht0

end Compose

/-- The split of a phase holds in the proof world. -/
theorem phaseSplit : PhaseSplit hs C E := by
  intro α β D net a b state first k w timed
  have h := executePhase_bind_public D net a b state first k timed w
  rw [simulateQ_bind] at h
  simp only [ThresholdLeanXmss.Dkg.simulateQ_executePhase, publicRoles_through] at h
  rw [StateT.run_bind] at h ⊢
  exact h

end ThresholdLeanXmss.Mpc

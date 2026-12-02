module

public import ThresholdLeanXmssTest.Reduction.ExposureControlsWalk

/-!
# The corruption and the queries to the operators for the two-leaf control

- `corrupt_walk` is an accepted corruption. Its sweep reads each exposed point of `points`.
  So each leaf with a `Good` point gets a kept signature, with its `sign` request in the log.
- `op_round1` and `op_round2` are the queries of the releases, with their entries in the log of the
  operators. Only a round 2 with a share counts for `ReleasedIn`.
- `signedLeaves_perm` gives the `sign` requests of a reachable trace from the kept finds.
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

/-! ## The sweep of an accepted corruption -/

/-- The state of `R` in a sweep from the state `st₀`. `fixedPart` stays, each kept signature has its
`sign` request in the log, and each leaf in `E` has a kept `sign` result, which can be `none`. -/
def Sweep (st₀ : RState C) (E : LeafIndex → Prop) (w : StagedRun.World C) : Prop :=
  fixedPart w.r = fixedPart st₀ ∧ (∀ e, (w.r.signs e).isSome → e ∈ signedLeaves w.log) ∧
    ∀ e, E e → (w.r.signs e).isSome

/-- A chain point under `log` that a read takes to a `sign` at leaf `e`. -/
def Good (st₀ : RState C) (log : Log C) (e : LeafIndex) (x : Point) : Prop :=
  ∃ l mu found tree, x = .chain .bottom e l mu ∧ log.Exposed x ∧ st₀.finds e = some (some found) ∧
    found.2[l] = mu ∧ mu.val < CHAIN_LENGTH - 1 ∧ st₀.trees (Tsig.treeOf e) = some (some tree) ∧
    (st₀.bound e).isSome

/-- A query of the simulator keeps `Sweep`, and a query at a `Good` point adds its leaf. -/
theorem sweep_oracle (st₀ : RState C) (log : Log C) (E : LeafIndex → Prop) (q : SimulatorSpec.Domain) :
    Triple (Sweep st₀ E) (simulatorOracle log q) fun _ => Sweep st₀ fun e =>
      E e ∨ ∃ x, q = .inr x ∧ Good st₀ log e x := by
  rintro w ⟨hX, hsl, hE⟩ z hz
  obtain ⟨openings, signs, hr, hch, hpos⟩ := simulatorOracle_state log q hz
  have hkeep : ∀ e, (w.r.signs e).isSome → signs e = w.r.signs e := fun e h => by
    by_contra hne
    rw [(hch e hne).2.1] at h
    cases h
  simp only [fixedPart, Prod.mk.injEq] at hX
  unfold Sweep
  rw [hr]
  dsimp only
  refine ⟨by simpa [fixedPart] using hX, fun e he => ?_, fun e he => ?_⟩
  · by_cases hs : signs e = w.r.signs e
    · rw [hs] at he
      exact signedLeaves_mono hz (hsl e he)
    · exact (hch e hs).2.2
  · rcases he with he | ⟨x, rfl, l, mu, found, tree, rfl, hexp, hf, hl, hmu, ht, hb⟩
    · rw [hkeep e (hE e he)]
      exact hE e he
    · rw [← hX.2.1] at hf
      rw [← hX.2.2.1] at ht
      rw [← hX.1] at hb
      exact hpos e l mu found tree rfl hexp hf hl hmu ht hb

/-- The step of the sweep of a corruption at one point. -/
def sweepStep (x : Point) : SimulatorM C Unit := do
  match ← readValue x with
  | some value => complete x value
  | none => pure ()

theorem corrupt_run (k : C.Party) (s : SimulatorState C) :
    StateT.run (σ := SimulatorState C) ((simulator C).corrupt k) s =
      (s.points.forM sweepStep).run s >>= fun p => pure (p.2.master.keys k, p.2) := by
  simp only [simulator, StateT.run_bind, StateT.run_get, pure_bind]
  rfl

theorem sweep_mono {st₀ : RState C} {E E' : LeafIndex → Prop} {w : StagedRun.World C} (h : Sweep st₀ E w)
    (hE : ∀ e, E' e → E e) : Sweep st₀ E' w :=
  ⟨h.1, h.2.1, fun e he => h.2.2 e (hE e he)⟩

/-- The sweep reads each point of the list, so each `Good` point of the list adds its leaf. -/
theorem sweep_forM (st₀ : RState C) (log : Log C) :
    ∀ (ps : List Point) (s : SimulatorState C) (E : LeafIndex → Prop),
      Triple (Sweep st₀ E) (simulateQ (simulatorOracle log) ((ps.forM sweepStep).run s))
        fun _ => Sweep st₀ fun e => E e ∨ ∃ x ∈ ps, Good st₀ log e x
  | [], s, E => by
      intro w hw z hz
      rw [show ([] : List Point).forM (sweepStep (C := C)) = pure () from rfl, StateT.run_pure, simulateQ_pure,
        mem_support_runW_pure] at hz
      subst hz
      exact sweep_mono hw fun e he => by simpa using he
  | x :: ps, s, E => by
      rw [show (x :: ps).forM (sweepStep (C := C)) = (sweepStep x >>= fun _ => ps.forM sweepStep) from rfl,
        StateT.run_bind, simulateQ_bind]
      refine Triple.bind (mid := fun _ => Sweep st₀ fun e => E e ∨ Good st₀ log e x) ?_ fun p =>
        (sweep_forM st₀ log ps p.2 _).mono (fun _ h => h) fun _ _ h => sweep_mono h fun e he => ?_
      · simp only [sweepStep, readValue, StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind]
        rw [simulateQ_bind]
        erw [simulateQ_spec_query]
        refine Triple.bind ((sweep_oracle st₀ log E (.inr x)).mono (fun _ h => h) fun _ _ h => ?_) fun v =>
          (Triple.simulateQ _ _ (fun q => (sweep_oracle st₀ log _ q).mono (fun _ h => h)
            fun _ _ h => sweep_mono h fun e he => .inl he) _)
        exact sweep_mono h fun e he => by
          rcases he with he | hg
          · exact .inl he
          · exact .inr ⟨x, rfl, hg⟩
      · rcases he with he | ⟨x', hx', hg⟩
        · exact .inl (.inl he)
        · rcases List.mem_cons.1 hx' with rfl | hx'
          · exact .inl (.inr hg)
          · exact .inr ⟨x', hx', hg⟩

/-- Take `t = 2` and a state with `Sweep`. If the corrupt set is empty or `{k}`, a corruption of `k`
returns its keys and leaves the corrupt set `{k}`. Each leaf with a `Good` point in `points` under
the new log has a kept `sign` result, which can be `none`. -/
theorem corrupt_walk (ht : C.t = 2) (pk : PublicKeyA) {k : C.Party} {w : StagedRun.World C}
    (hc : w.r.log.corrupt ⊆ {k}) {E : LeafIndex → Prop} (hw : Sweep w.r E w)
    {z : Option (Tsig.Keys C) × StagedRun.World C} (hz : z ∈ support (runW (answerR pk (.corrupt k)) w)) :
    z.1.isSome ∧ z.2.r.log.corrupt = {k} ∧
      Sweep w.r (fun e => E e ∨ ∃ x ∈ w.r.sim.points, Good w.r { w.r.log with corrupt := {k} } e x) z.2 := by
  have hins : insert k w.r.log.corrupt = {k} :=
    Finset.Subset.antisymm (Finset.insert_subset (Finset.mem_singleton_self k) hc)
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self k _))
  have hstep : w.r.log.step true (.corrupt k) = some { w.r.log with corrupt := {k} } := by
    simp only [Log.step, hins, Finset.card_singleton, ht]
    rfl
  simp only [answerR] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  rw [hstep] at hz
  dsimp only at hz
  obtain ⟨⟨keys, w₁⟩, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain rfl := eq_of_mem_support_runW_pure hz
  unfold runSim at hy₁
  obtain ⟨y, hy, hy₁⟩ := (mem_support_runW_bind _ _ _ _).1 hy₁
  rw [mem_support_runW_get] at hy
  subst hy
  obtain ⟨⟨⟨a, sim⟩, w'⟩, hy, hy₁⟩ := (mem_support_runW_bind _ _ _ _).1 hy₁
  rw [corrupt_run, simulateQ_bind] at hy
  obtain ⟨⟨p, w''⟩, hp, hy⟩ := (mem_support_runW_bind _ _ _ _).1 hy
  have hsw := sweep_forM w.r { w.r.log with corrupt := {k} } _ _ E w hw _ hp
  rw [simulateQ_pure, mem_support_runW_pure] at hy
  simp only [Prod.mk.injEq] at hy
  obtain ⟨-, rfl⟩ := hy
  obtain ⟨y', hy', hy₁⟩ := (mem_support_runW_bind _ _ _ _).1 hy₁
  rw [mem_support_runW_modify] at hy'
  subst hy'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_support_runW_pure hy₁)
  exact ⟨rfl, rfl, hsw⟩

/-! ## The queries to the operators -/

/-- A query to the operators is refused after the alternative opening, and answered by `answerR`
before it. The log of the operators gets the answer. -/
theorem operatorR_cases (pk : PublicKeyA) (request : Tsig.Request C) {w : StagedRun.World C}
    {z : OperatorSpec C request × StagedRun.World C} (hz : z ∈ support (runW (operatorR pk request) w)) :
    ∃ y : OperatorSpec C request × StagedRun.World C,
      ((w.r.alternative.isSome ∧ y = (refused request, w)) ∨
        (w.r.alternative = none ∧ y ∈ support (runW (answerR pk request) w))) ∧
      z = (y.1, { y.2 with r := { y.2.r with operatorLog := y.2.r.operatorLog ++ [⟨request, y.1⟩] } }) := by
  unfold operatorR at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  have tail : ∀ y : OperatorSpec C request × StagedRun.World C, z ∈ support (runW ((modify fun st =>
      { st with operatorLog := st.operatorLog ++ [⟨request, y.1⟩] }) >>= fun _ => (pure y.1 : RM C _)) y.2) →
      z = (y.1, { y.2 with r := { y.2.r with operatorLog := y.2.r.operatorLog ++ [⟨request, y.1⟩] } }) := by
    intro y hz
    obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy'
    subst hy'
    exact eq_of_mem_support_runW_pure hz
  split at hz
  · rename_i halt
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    exact ⟨y, .inl ⟨halt, eq_of_mem_support_runW_pure hy⟩, tail y hz⟩
  · rename_i halt
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    exact ⟨y, .inr ⟨by simpa using halt, hy⟩, tail y hz⟩

theorem releasedIn_append (log : QueryLog (OperatorSpec C)) (entry : (r : Tsig.Request C) × OperatorSpec C r)
    (i : C.Party) (e : LeafIndex) (m : Message) :
    ReleasedIn (log ++ [entry]) i e m ↔
      ReleasedIn log i e m ∨ (Tsig.signerOf e m entry.1 entry.2 = some i ∧ HasShare entry.1 entry.2) := by
  simp [ReleasedIn, or_and_right, exists_or]

/-- The answer of a corruption has no share. -/
theorem releasedIn_corrupt (log : QueryLog (OperatorSpec C)) (k : C.Party) (a : Option (Tsig.Keys C))
    (i : C.Party) (e : LeafIndex) (m : Message) :
    ReleasedIn (log ++ [⟨.corrupt k, a⟩]) i e m ↔ ReleasedIn log i e m := by
  simp [releasedIn_append, HasShare]

/-- A query of the adversary to the operators, as the handler of `R` runs it. -/
theorem simulateQ_askOperator (pk : PublicKeyA) (request : Tsig.Request C) :
    simulateQ (ownR (C := C) + operatorR (C := C) pk) (askOperator request) = operatorR pk request := by
  simp [askOperator]

theorem Quiet.withLog {i : C.Party} {st : RState C} (h : Quiet i st) (L : QueryLog (OperatorSpec C)) :
    Quiet i { st with operatorLog := L } :=
  ⟨h.1, h.2, h.3⟩

theorem Grow.withLog {st st' : RState C} (h : Grow st st') (L : QueryLog (OperatorSpec C)) :
    Grow st { st' with operatorLog := L } :=
  ⟨h.1, h.2, h.3, h.4, h.5⟩

/-- A round 1 to the operators, in the phase of the releases. Its entry in the log has no share. -/
theorem op_round1 (ht : C.t = 2) (pk : PublicKeyA) {i p : C.Party} {J : C.Quorum} {e : LeafIndex} {m : Message}
    {w : StagedRun.World C} (hw : Quiet i w.r) {z : Option Digest × StagedRun.World C}
    (hz : z ∈ support (runW (operatorR pk (.round1 p J e m)) w)) :
    Quiet i z.2.r ∧ Grow w.r z.2.r ∧ z.2.r.finds = w.r.finds ∧
      ∀ i' e' m', ReleasedIn z.2.r.operatorLog i' e' m' ↔ ReleasedIn w.r.operatorLog i' e' m' := by
  obtain ⟨y, hy, rfl⟩ := operatorR_cases pk _ hz
  have hrel : ∀ (a : Option Digest) i' e' m', ReleasedIn (w.r.operatorLog ++ [⟨.round1 p J e m, a⟩]) i' e' m' ↔
      ReleasedIn w.r.operatorLog i' e' m' := fun a i' e' m' => by simp [releasedIn_append, HasShare]
  rcases hy with ⟨-, rfl⟩ | ⟨-, hy⟩
  · exact ⟨hw.withLog _, (Grow.refl _).withLog _, rfl, hrel _⟩
  · obtain ⟨hq, hg, hf, -, hop⟩ := round1_walk ht pk hw hy
    refine ⟨hq.withLog _, hg.withLog _, hf, fun i' e' m' => ?_⟩
    simp only
    rw [hop]
    exact hrel _ i' e' m'

/-- A round 2 of `i` to the operators, in the phase of the releases. A share leaves `Released`. -/
theorem op_round2 (ht : C.t = 2) (pk : PublicKeyA) {i : C.Party} {J : C.Quorum} {e : LeafIndex} {m : Message}
    {parts : C.Party → Digest} {D : LeafIndex → Prop} (hD : D e) {w : StagedRun.World C} (hw : Quiet i w.r)
    (hf : FindsIn D w.r) {z : Option (Vector (Option Digest) V) × StagedRun.World C}
    (hz : z ∈ support (runW (operatorR pk (.round2 i J e m parts)) w)) :
    Quiet i z.2.r ∧ FindsIn D z.2.r ∧ Grow w.r z.2.r ∧
      (∀ e' m', e' ≠ e → (ReleasedIn z.2.r.operatorLog i e' m' ↔ ReleasedIn w.r.operatorLog i e' m')) ∧
      (ReleasedIn z.2.r.operatorLog i e m →
        ReleasedIn w.r.operatorLog i e m ∨ (Released i e m z.2.r ∧ z.2.r.alternative = none)) := by
  obtain ⟨y, hy, rfl⟩ := operatorR_cases pk _ hz
  have hother : ∀ a e' m', e' ≠ e → (ReleasedIn (w.r.operatorLog ++ [⟨.round2 i J e m parts, a⟩]) i e' m' ↔
      ReleasedIn w.r.operatorLog i e' m') := fun a e' m' hne => by
    simp [releasedIn_append, Tsig.signerOf, Ne.symm hne]
  rcases hy with ⟨-, rfl⟩ | ⟨halt, hy⟩
  · refine ⟨hw.withLog _, hf, (Grow.refl _).withLog _, hother _, fun h => .inl ?_⟩
    simpa [releasedIn_append, HasShare, refused] using h
  · obtain ⟨hq, hfi, hg, hop, hshare⟩ := round2_walk ht pk hD hw hf hy
    refine ⟨hq.withLog _, hfi, hg.withLog _, fun e' m' hne => ?_, fun h => ?_⟩
    · simp only
      rw [hop]
      exact hother _ e' m' hne
    · simp only at h ⊢
      rw [hop, releasedIn_append] at h
      rcases h with h | ⟨-, hs⟩
      · exact .inl h
      · obtain ⟨hrel, halt'⟩ := hshare hs
        obtain ⟨l, mu, found, tree, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hrel
        exact .inr ⟨⟨l, mu, found, tree, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, halt'.trans halt⟩

/-- A corruption never changes the log of the operators before its own entry. -/
theorem answerR_corrupt_log (pk : PublicKeyA) (k : C.Party) {w : StagedRun.World C}
    {z : Option (Tsig.Keys C) × StagedRun.World C} (hz : z ∈ support (runW (answerR pk (.corrupt k)) w)) :
    z.2.r.operatorLog = w.r.operatorLog := by
  simp only [answerR] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · rw [eq_of_mem_support_runW_pure hz]
  · obtain ⟨y₁, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [eq_of_mem_support_runW_pure hz]
    obtain ⟨w', sim, hw', -, hy₁'⟩ := runSim_state _ _ (fun w' => w'.r.operatorLog = w.r.operatorLog)
      (fun q w₁ h₁ z₁ hz₁ => by
        obtain ⟨o, sg, hr, -⟩ := simulatorOracle_state _ q hz₁
        rw [hr]
        exact h₁) rfl _ rfl hy₁
    rw [hy₁']
    exact hw'

/-! ## The staged log at the end -/

theorem mem_signedLeaves {log : StagedLog} {e : LeafIndex} (h : e ∈ signedLeaves log) :
    ∃ entry ∈ log, ∃ m, entry.1 = .sign e m := by
  simp only [signedLeaves, List.mem_filterMap, List.mem_map] at h
  obtain ⟨_, ⟨entry, hentry, rfl⟩, hs⟩ := h
  rcases hr : entry.1 with _ | _ | _ | ⟨e', m⟩ <;> rw [hr] at hs <;> simp [signedLeaf] at hs
  exact ⟨entry, hentry, m, hs ▸ hr⟩

/-- The leaves of the `sign` requests on a reachable trace are two given leaves, if each kept find
is at one of them and both have a `sign` request. -/
theorem signedLeaves_perm {A : Tsig.Adversary HashSpec C} {trace : StagedTrace C} (h : Reachable A trace)
    {e₁ e₂ : LeafIndex} (he : e₁ ≠ e₂) (hfi : FindsIn (fun e => e = e₁ ∨ e = e₂) trace.state)
    (h₁ : e₁ ∈ signedLeaves trace.stagedLog) (h₂ : e₂ ∈ signedLeaves trace.stagedLog) :
    ((trace.stagedLog.map (·.1)).filterMap signedLeaf).Perm [e₁, e₂] := by
  refine (List.perm_ext_iff_of_nodup (admissibleInvariant A trace h) (by simp [he])).2 fun e => ⟨fun hm => ?_, ?_⟩
  · obtain ⟨entry, hentry, m, hs⟩ := mem_signedLeaves hm
    have hsome : (trace.state.signs e).isSome := by
      rw [(signLogged A trace h entry hentry e m hs).2]
      rfl
    obtain ⟨-, found, hf⟩ := ExposureProof.signNeedsRelease A trace h e hsome
    rcases hfi e (by rw [hf]; rfl) with rfl | rfl <;> simp
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h₁
    · exact h₂

end ThresholdLeanXmss.Reduction.ExposureControls

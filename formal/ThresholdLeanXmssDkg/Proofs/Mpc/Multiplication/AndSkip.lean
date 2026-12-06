module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndRound
public import ThresholdLeanXmssDkg.Proofs.Mpc.TreeFacts

/-!
# Multiplication beyond the circuit depth

Once the schedule reaches the circuit depth, an AND instruction needs no exchange and preserves
the relation between cuts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E P : Type}

/-! ## The depth -/

private theorem foldl_max_mono {α : Type} (f g : α → ℕ) (hfg : ∀ x, f x ≤ g x) :
    ∀ (l : List α) (a a' : ℕ), a ≤ a' → (l.map f).foldl max a ≤ (l.map g).foldl max a'
  | [], _, _, h => h
  | x :: l, a, a', h => by
      simp only [List.map_cons, List.foldl_cons]
      exact foldl_max_mono f g hfg l _ _ (max_le_max h (hfg x))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The depth of the selected circuits of a symbolic state is at most the depth of its menus. -/
theorem depth_circuits_le (s : Sym) : depth s.circuits ≤ s.depth := by
  unfold depth Sym.circuits Sym.depth
  rw [List.map_map]
  refine foldl_max_mono _ _ (fun b => ?_) s.blocks 0 0 le_rfl
  show (b.circuit 0).layers.length ≤ (b.menu.map (·.layers.length)).foldl max 0
  unfold Block.circuit
  cases hm : b.menu with
  | nil => simp
  | cons c l =>
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.zero_le, min_eq_left,
      List.getElem?_cons_zero, Option.getD_some]
    exact mem_le_foldl_max (List.mem_map.2 ⟨c, List.mem_cons_self, rfl⟩)

/-! ## The layer count of the clear evaluation -/

/-- A cached computation that ends with a value of `F`. -/
private theorem Settled.of_bind_pure {α β : Type} {w : World hs C}
    {x : OracleComp (unifSpec + StreamWorld hs C) α} {F : α → β} {b : β}
    (h : Settled w (x >>= fun a => pure (F a)) b) : ∃ a, Settled w x a ∧ b = F a := by
  obtain ⟨a, ha, hb⟩ := h.bind_inv
  exact ⟨a, ha, Settled.unique hb (Settled.of_pure _ _)⟩

/-- One step of the clear evaluation keeps the layer count of the schedule. -/
private theorem clearStep_layer (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) {w : World hs C}
    {cs cs' : ClearState P} {i : Instr P} {s s' : Sym}
    (h : Settled w (Instr.clearStep hash seeds second cs i) cs') (next : i.next s = some s')
    (inv : cs.failed = false → cs.layer = s.layers) :
    cs'.failed = false → cs'.layer = s'.layers := by
  unfold Instr.clearStep at h
  by_cases hf : cs.failed = true
  · rw [ite_eq_left hf] at h
    obtain rfl := Settled.unique h (Settled.of_pure _ cs)
    intro h'
    rw [hf] at h'
    cases h'
  · rw [ite_eq_right hf] at h
    have hl := inv (by simpa using hf)
    obtain ⟨o, ho, h2⟩ := h.bind_inv
    cases o with
    | none =>
      obtain rfl := Settled.unique h2 (Settled.of_pure _ _)
      intro h'
      cases h'
    | some s₁ =>
      obtain rfl := Settled.unique h2 (Settled.of_pure _ _)
      intro _
      cases i with
      | input block select =>
        unfold Instr.clear at ho
        obtain ⟨_, _, h3⟩ := ho.bind_inv
        simp only [Instr.next] at next
        split_ifs at next
        obtain rfl := Option.some.inj next
        cases second with
        | some seeds' =>
          simp only at h3
          obtain ⟨_, _, h4⟩ := h3.bind_inv
          obtain rfl := Option.some.inj (Settled.unique h4 (Settled.of_pure _ _))
          exact hl
        | none =>
          simp only [pure_bind] at h3
          obtain rfl := Option.some.inj (Settled.unique h3 (Settled.of_pure _ _))
          exact hl
      | and =>
        have e := Settled.unique ho (Settled.of_pure _ _)
        obtain rfl := Option.some.inj e
        simp only [Instr.next] at next
        split_ifs at next
        obtain rfl := Option.some.inj next
        split_ifs <;> simp [hl]
      | out =>
        have e := Settled.unique ho (Settled.of_pure _ _)
        obtain rfl := Option.some.inj e
        simp only [Instr.next] at next
        split_ifs at next
        obtain rfl := Option.some.inj next
        exact hl
      | rerand =>
        have e := Settled.unique ho (Settled.of_pure _ _)
        obtain rfl := Option.some.inj e
        simp only [Instr.next] at next
        split_ifs at next
        obtain rfl := Option.some.inj next
        exact hl
      | check =>
        have e := Settled.unique ho (Settled.of_pure _ _)
        obtain rfl := Option.some.inj e
        simp only [Instr.next] at next
        split_ifs at next
        obtain rfl := Option.some.inj next
        exact hl
      | «open» store =>
        have e := Settled.unique ho (Settled.of_pure _ _)
        obtain rfl := Option.some.inj e
        simp only [Instr.next] at next
        split_ifs at next
        obtain rfl := Option.some.inj next
        rfl
      | «public» step =>
        unfold Instr.clear at ho
        obtain ⟨r, _, e⟩ := Settled.of_bind_pure ho
        cases r with
        | none => cases e
        | some pub =>
          obtain rfl := Option.some.inj e
          simp only [Instr.next] at next
          split_ifs at next
          obtain rfl := Option.some.inj next
          exact hl

/-- The clear evaluation of a program keeps the layer count of the schedule. -/
theorem clearFrom_layer (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) {w : World hs C} :
    ∀ (p : Program P) (cs cs' : ClearState P) (s s' : Sym),
      Settled w (Program.clearFrom hash seeds second p cs) cs' → Program.symFrom s p = some s' →
      (cs.failed = false → cs.layer = s.layers) → cs'.failed = false → cs'.layer = s'.layers
  | [], cs, cs', s, s', h, hs, inv => by
      obtain rfl : cs = cs' := Settled.unique (Settled.of_pure _ _) h
      obtain rfl : s = s' := by simpa [Program.symFrom] using hs
      exact inv
  | i :: p, cs, cs', s, s', h, hs, inv => by
      cases hn : i.next s with
      | none => simp [Program.symFrom, hn] at hs
      | some s₁ =>
        have hs' : Program.symFrom s₁ p = some s' := by simpa [Program.symFrom, hn] using hs
        have h' : Settled w (Instr.clearStep hash seeds second cs i >>= fun cs₁ =>
            Program.clearFrom hash seeds second p cs₁) cs' := by
          simpa [Program.clearFrom, List.foldlM_cons] using h
        obtain ⟨cs₁, h1, h2⟩ := h'.bind_inv
        exact clearFrom_layer hash seeds second p cs₁ cs' s₁ s' h2 hs'
          (clearStep_layer hash seeds second h1 hn inv)

/-- The clear evaluation of a prefix has the layer count of the schedule. -/
theorem Run.clear_layer (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P)
    {pre : Program P} {s : Sym} {w : World hs C} {cs : ClearState P}
    (h : Settled w (R.clear real pre) cs) (hsym : pre.symFrom Sym.start = some s)
    (ok : cs.failed = false) : cs.layer = s.layers :=
  clearFrom_layer _ _ _ pre _ cs _ s h hsym (fun _ => rfl) ok

/-! ## The local step -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The next round label after `and`. -/
theorem Run.label_and (R : Run C P) {pre : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) :
    R.label (pre ++ [.and]) = R.label pre + if s.layers < depth s.circuits then 1 else 0 := by
  simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels, add_assoc]

/-- A phase with a step that only changes the state of each operator of the cut. -/
theorem phase_local_on (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (x : ExecM (StreamWorld hs C) C E P Unit) (g : ExecState C P → ExecState C P)
    (c : Cut C P (World hs C) net.State)
    (hx : ∀ i s, c.1.2 i = some s → x.runFrom s = pure (g s)) :
    phase worldRoles D net fuel x c = pure (mapCut D g c) := by
  unfold phase executePhase
  rw [startSteps_done D _ (fun i => (c.1.2 i).map g), pure_bind, executeRounds_done]
  · have out : (fun i => (if i ∈ D.1 then Step.done none else Step.done ((c.1.2 i).map g) :
          Step (StreamWorld hs C) C E RealSpec (ExecState C P)).output) =
        fun i => if i ∈ D.1 then none else (c.1.2 i).map g := by
      funext i
      by_cases hi : i ∈ D.1 <;> simp [hi, Step.output]
    simp only [mapCut, StateT.run_pure, out]
  · intro i
    by_cases hi : i ∈ D.1 <;> simp [hi, Step.isDone]
  · intro i _
    cases h : c.1.2 i with
    | none => simp
    | some s => simp [hx i s h]

/-- The step of `and` after the depth. -/
def skipStep (a : ExecState C P) : ExecState C P := { a with layer := a.layer + 1 }

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Beyond the circuit depth, skipping the AND layer preserves the expected symbolic schedule.
-/
theorem Scheduled.skip {s : Sym} {label : ℕ} {ctx : Context C} {a : ExecState C P}
    (h : Scheduled s label ctx a) (hst : s.stage = .inputs ∨ s.stage = .layers)
    (hd : ¬ s.layers < depth s.circuits) :
    Scheduled { s with stage := .layers, layers := s.layers + 1 } label ctx (skipStep a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h9, h10, h11⟩ := h
  have w0 : s.pendingWidth = 0 := by rcases hst with e | e <;> simp [Sym.pendingWidth, e]
  refine ⟨h1, h2, h3, by simp [skipStep, h4], ?_, ?_, ?_, h9, h10, h11⟩
  · show a.tuples.map (·.count) = _
    rw [h5]
    have m1 : min (s.layers + 1) (depth s.circuits) = min s.layers (depth s.circuits) := by omega
    rcases hst with e | e <;> simp [Sym.tupleCounts, Sym.circuits, e] <;>
      simp [Sym.circuits] at m1 <;> rw [m1]
  · show a.pending.2 = _
    rw [h6, w0]
    simp [Sym.pendingWidth]
  · intro _
    exact h7 w0

private theorem tupleCounts_skip {s : Sym} (hst : s.stage = .inputs ∨ s.stage = .layers)
    (hd : ¬ s.layers < depth s.circuits) :
    ({ s with stage := .layers, layers := s.layers + 1 } : Sym).tupleCounts = s.tupleCounts := by
  symm
  have m1 : min (s.layers + 1) (depth s.circuits) = min s.layers (depth s.circuits) := by omega
  rcases hst with e | e <;> simp [Sym.tupleCounts, Sym.circuits, e] <;>
    simp [Sym.circuits] at m1 <;> rw [m1]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- After the skip of `and`. -/
private theorem RecordedCopies.skip {W σ : Type} (D : Coalition C) {c : Cut C P W σ}
    (h : RecordedCopies c.1.2) : RecordedCopies (mapCut D skipStep c).1.2 :=
  h.map D _ (fun _ => rfl) fun _ _ _ _ _ _ _ _ _ same => same

variable (real : Hash C (OracleComp (unifSpec + hs)))

/-- The relation after `and` after the depth. -/
private theorem Related.skip (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (hsym : pre.symFrom Sym.start = some s)
    (hst : s.stage = .inputs ∨ s.stage = .layers) (hd : ¬ s.layers < depth s.circuits)
    (rel : Related real R pre s cL cR) :
    Related real R (pre ++ [.and]) { s with stage := .layers, layers := s.layers + 1 }
      (mapCut R.D skipStep cL) (mapCut R.D skipStep cR) := by
  have label : R.label (pre ++ [Instr.and]) = R.label pre := by
    rw [R.label_and hsym, ite_eq_right hd, add_zero]
  have corruptL : ∀ i ∈ R.D.1, cL.1.2 i = none := fun i hi => (rel.corrupt i hi).1
  have corruptR : ∀ i ∈ R.D.1, cR.1.2 i = none := fun i hi => (rel.corrupt i hi).2
  have nosplit : ∀ {c : Cut C P (World hs C) σ}, (∀ i ∈ R.D.1, c.1.2 i = none) →
      NoSplit (mapCut R.D skipStep c).1.2 → NoSplit c.1.2 := by
    intro c corrupt h i j a b ha hb T hi hj
    have hiD : i ∉ R.D.1 := fun m => by simp [corrupt i m] at ha
    have hjD : j ∉ R.D.1 := fun m => by simp [corrupt j m] at hb
    exact h i j (skipStep a) (skipStep b) (by simp [mapCut, hiD, ha])
      (by simp [mapCut, hjD, hb]) T hi hj
  have dev : ∀ (c : Cut C P (World hs C) σ) k g,
      deviation R.D (mapCut R.D skipStep c).1.2 k g = deviation R.D c.1.2 k g := by
    intro c k g
    simp only [deviation, total_mapCut]
    rfl
  have live : ∀ c : Cut C P (World hs C) σ,
      AllLive R.D (mapCut R.D skipStep c).1.2 → AllLive R.D c.1.2 := by
    intro c h i hi
    have := h i hi
    simpa [mapCut, hi] using this
  have supplied : ∀ c : Cut C P (World hs C) σ,
      Supplied R.D (mapCut R.D skipStep c).1.2 → Supplied R.D c.1.2 := by
    intro c h T
    have := h T
    rw [supplied_mapCut, Option.isSome_map] at this
    exact this
  have correct : ∀ {c : Cut C P (World hs C) σ} {wires : List (List Bit)} {pending : List Bit},
      (∀ i ∈ R.D.1, c.1.2 i = none) → Correct R.D c.1.2 s wires pending →
      Correct R.D (mapCut R.D skipStep c).1.2 { s with stage := .layers, layers := s.layers + 1 }
        wires pending := by
    intro c wires pending corrupt h cl'
    have cl : Clean R.D c.1.2 := ⟨live _ cl'.1, supplied _ cl'.2.1, nosplit corrupt cl'.2.2.1,
      fun k g => by rw [← dev _ k g]; exact cl'.2.2.2 k g⟩
    obtain ⟨hw, _, hlen, hcopy⟩ := h cl
    refine ⟨fun k w => by rw [total_mapCut]; exact hw k w, fun h' => by simp at h', hlen,
      fun k T a hk ha => ?_⟩
    rw [supplied_mapCut] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact hcopy k T a₀ hk ha₀
  obtain ⟨cs, hset, hcs⟩ := rel.correct
  have correctAfter : ∃ cs', Settled cL.2 (R.clear real (pre ++ [Instr.and])) cs' ∧
      (cs'.failed = false → cs'.circuits = s.circuits ∧
        Correct R.D (mapCut R.D skipStep cL).1.2
          { s with stage := .layers, layers := s.layers + 1 } cs'.wires cs'.pending.1 ∧
        Correct R.D (mapCut R.D skipStep cR).1.2
          { s with stage := .layers, layers := s.layers + 1 } cs'.shadow cs'.pending.2) := by
    by_cases hfail : cs.failed = false
    · obtain ⟨hcirc, hL, hR⟩ := hcs hfail
      have hl := R.clear_layer real hset hsym hfail
      have step : Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds)
          cs (.and : Instr P) = pure { cs with layer := cs.layer + 1 } := by
        have : ¬ cs.layer < depth cs.circuits := by rw [hl, hcirc]; exact hd
        simp [Instr.clearStep, hfail, Instr.clear, this]
      refine ⟨{ cs with layer := cs.layer + 1 }, ?_, fun _ => ⟨hcirc,
        correct corruptL hL, correct corruptR hR⟩⟩
      rw [Run.clear_append]
      exact hset.bind (step ▸ Settled.of_pure _ _)
    · have step : Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed
          (some R.emuSeeds) cs (.and : Instr P) = pure cs := by
        simp [Instr.clearStep, hfail]
      refine ⟨cs, ?_, fun h => absurd h hfail⟩
      rw [Run.clear_append]
      exact hset.bind (step ▸ Settled.of_pure _ _)
  exact
    { adversary := rel.adversary
      corrupt := fun i hi => ⟨by simp [mapCut, hi], by simp [mapCut, hi]⟩
      live := fun i => by by_cases hi : i ∈ R.D.1 <;> simp [mapCut, hi, rel.live i]
      scheduleL := fun i a' h => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
        rw [label]
        exact (rel.scheduleL i a ha).skip hst hd
      scheduleR := fun i a' h => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
        rw [label]
        exact (rel.scheduleR i a ha).skip hst hd
      registers := fun i a' b' hl hr => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some hl
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hr
        exact rel.registers i a b ha hb
      hash := rel.hash
      freshL := by rw [label]; exact rel.freshL
      freshR := by rw [label]; exact rel.freshR
      clear := rel.clear
      known := fun i a' b' hl hr T hT => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some hl
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hr
        exact rel.known i a b ha hb T hT
      lackedL := fun i j a' b' hi hj T hT hiT hjT => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some hi
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hj
        exact rel.lackedL i j a b ha hb T hT hiT hjT
      lackedR := fun i j a' b' hi hj T hT hiT hjT => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some hi
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hj
        exact rel.lackedR i j a b ha hb T hT hiT hjT
      deviations := fun hl hs k g => by
        rw [dev, dev]
        exact rel.deviations (live cL hl) (nosplit corruptL hs) k g
      correct := correctAfter
      rerandomized := fun h => by simp at h
      checked := fun h => by simp at h
      cleanChecked := fun h => by simp at h
      views := rel.views.map (fun _ => rfl) (by
        have tc := tupleCounts_skip hst hd
        rcases hst with e | e <;> simp [Sym.historyBound, e, tc])
      recordedL := rel.recordedL.skip R.D
      recordedR := rel.recordedR.skip R.D
      tailsR := rel.tailsR.of_tuples fun i a' h => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some h; exact ⟨a, ha, rfl⟩ }

/-- The phase of `and` after the depth transports the relation, in each mode and with each
fuel. -/
theorem and_skip [Field E] [Algebra Bit E] (K : Constants C E) (mode : ReshareMode)
    (R : Run C P) {pre : Program P} {s : Sym} (hsym : pre.symFrom Sym.start = some s)
    (hst : s.stage = .inputs ∨ s.stage = .layers) (hd : ¬ s.layers < depth s.circuits)
    (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (cL cR : Cut C P (World hs C) net.State) (rel : Related real R pre s cL cR) :
    Transports 0 (R.Rel real net.State (pre ++ [.and]))
      (phase worldRoles R.D net fuel (Program.exec (hiddenHash real R.D) K mode none [.and]) cL)
      (phase worldRoles R.D net fuel
        (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) [.and]) cR) := by
  have skipOf : ∀ (c : Cut C P (World hs C) net.State) (ctx : C.Party → Context C),
      (∀ i a, c.1.2 i = some a → Scheduled s (R.label pre) (ctx i) a) →
      ∀ em : Option (Emulation C), ∀ i a, c.1.2 i = some a →
        (Program.exec (hiddenHash real R.D) K mode em ([.and] : Program P)).runFrom a =
          pure (skipStep a) := by
    intro c ctx sched em i a ha
    have h := sched i a ha
    refine exec_and_skip _ K mode em a ?_
    rw [h.circuits, h.2.2.2.1]
    exact hd
  rw [phase_local_on R.D net fuel _ skipStep cL (skipOf cL _ rel.scheduleL none),
    phase_local_on R.D net fuel _ skipStep cR (skipOf cR _ rel.scheduleR _)]
  have next : (Instr.and : Instr P).next s =
      some { s with stage := .layers, layers := s.layers + 1 } := by
    simp [Instr.next, hst]
  exact transports_pure _ _ _ ⟨_, symFrom_append_single hsym next, rel.skip real R hsym hst hd⟩

end ThresholdLeanXmss.Mpc

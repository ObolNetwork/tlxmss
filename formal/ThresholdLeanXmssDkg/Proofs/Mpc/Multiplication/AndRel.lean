module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndMsgs
public import ThresholdLeanXmssDkg.Proofs.Mpc.DrawsAgree

/-!
# Collector multiplication from its state relation

The collector contract follows from the relation on states after the second exchange. If all
honest operators abort, the absent states already satisfy the relation.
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

/-- The step of `and` in the clear evaluation. -/
def andClear (cs : ClearState P) : ClearState P :=
  if cs.failed then cs
  else if cs.layer < depth cs.circuits then
    { cs with
      wires := layerEval (layerGates cs.circuits cs.layer) cs.wires
      shadow := layerEval (layerGates cs.circuits cs.layer) cs.shadow
      layer := cs.layer + 1 }
  else { cs with layer := cs.layer + 1 }

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Clear multiplication updates the clear state without an oracle call. -/
theorem clearStep_and (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) (cs : ClearState P) :
    Instr.clearStep hash seeds second cs (.and : Instr P) = pure (andClear cs) := by
  unfold Instr.clearStep andClear
  by_cases hf : cs.failed = true
  · simp [hf]
  · simp only [hf]
    split_ifs <;> simp [Instr.clear, *]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Clear multiplication preserves the list of circuits. -/
theorem andClear_circuits (cs : ClearState P) : (andClear cs).circuits = cs.circuits := by
  unfold andClear
  split_ifs <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Clear multiplication preserves the abort flag. -/
theorem andClear_failed (cs : ClearState P) : (andClear cs).failed = cs.failed := by
  unfold andClear
  split_ifs <;> rfl

variable (real : Hash C (OracleComp (unifSpec + hs)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The next round label after `and` before the depth. -/
theorem Run.label_and_lt (R : Run C P) {pre : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) (hd : s.layers < depth s.circuits) :
    R.label (pre ++ [.and]) = R.label pre + 1 := by
  rw [R.label_and hsym, ite_eq_left hd]

/-- When every honest operator aborts, the absent states satisfy the relation after
multiplication. -/
theorem Related.andDead (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (hsym : pre.symFrom Sym.start = some s)
    (hd : s.layers < depth s.circuits) (rel : Related real R pre s cL cR) (state : σ)
    (wL wR : World hs C) (hash : wL.1 = wR.1) (leL : cL.2 ≤ wL) (leR : cR.2 ≤ wR)
    (newL : ∀ x, (wL.2 x).isSome → (cL.2.2 x).isSome ∨ x.2.1 = R.label pre)
    (newR : ∀ x, (wR.2 x).isSome → (cR.2.2 x).isSome ∨ x.2.1 = R.label pre) :
    Related real R (pre ++ [.and]) { s with stage := .layers, layers := s.layers + 1 }
      ((state, fun _ => none), wL) ((state, fun _ => none), wR) := by
  have label := R.label_and_lt hsym hd
  have fresh : ∀ {c w : World hs C}, FreshFrom R (R.label pre) c →
      (∀ x, (w.2 x).isSome → (c.2 x).isSome ∨ x.2.1 = R.label pre) →
      FreshFrom R (R.label (pre ++ [.and])) w := by
    intro c w hc hw x hx win
    rw [label]
    rcases hw x hx with h | h
    · have := hc x h win
      omega
    · omega
  have dead : ∀ {wires : List (List Bit)} {pending : List Bit},
      Correct R.D (fun _ => none : C.Party → Option (ExecState C P))
        { s with stage := .layers, layers := s.layers + 1 } wires pending := by
    intro wires pending cl
    obtain ⟨i, hi⟩ := exists_honest R.D
    exact absurd (cl.1 i hi) (by simp)
  obtain ⟨full, h1, h2, h3⟩ := rel.clear
  obtain ⟨cs, hset, hcs⟩ := rel.correct
  exact
    { adversary := rfl
      corrupt := fun _ _ => ⟨rfl, rfl⟩
      live := fun _ => rfl
      scheduleL := fun _ _ h => by cases h
      scheduleR := fun _ _ h => by cases h
      registers := fun _ _ _ h => by cases h
      hash := hash
      freshL := fresh rel.freshL newL
      freshR := fresh rel.freshR newR
      clear := ⟨full, h1.mono leL, h2.mono leR, h3⟩
      known := fun _ _ _ h => by cases h
      lackedL := fun _ _ _ _ h => by cases h
      lackedR := fun _ _ _ _ h => by cases h
      deviations := fun _ _ _ _ => rfl
      correct := ⟨andClear cs, by
          rw [Run.clear_append]
          exact (hset.mono leL).bind (by simp only [clearStep_and]; exact Settled.of_pure _ _),
        fun hf => ⟨by
          rw [andClear_failed] at hf
          rw [andClear_circuits]
          exact (hcs hf).1, dead, dead⟩⟩
      rerandomized := fun h => by simp at h
      checked := fun h => by simp at h
      cleanChecked := fun h => by simp at h
      views := views_empty _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      recordedL := recordedCopies_none
      recordedR := recordedCopies_none
      tailsR := fun _ _ h => by cases h }

section Contract

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- **Relation after the AND draws**. The draws differ by the AND pads and match the hidden
stream values in their respective caches. -/
def AndMid (R : Run C P) (pre : Program P) (s : Sym) {σ : Type}
    (cL cR : Cut C P (World hs C) σ)
    (a b : (C.Party → Option (PrssOutput C Bit)) × World hs C) : Prop :=
  DrawsMid R (andPad K R.D cL.1.2 cR.1.2) (R.label pre) (layerGates s.circuits s.layers).length
      cL cR a b ∧
    (∀ i rz, a.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden R.D (.term T) →
      ∀ g < (layerGates s.circuits s.layers).length,
        a.2.2 (cell (.term T) (R.dealing.seed T) (R.label pre) g) = some (rz.1 T g)) ∧
    (∀ i rz, b.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden R.D (.term T) →
      ∀ g < (layerGates s.circuits s.layers).length,
        b.2.2 (cell (.term T) (R.emuSeeds T) (R.label pre) g) = some (rz.1 T g))

/-- **Relation after collector multiplication**. For related initial cuts and coupled draws, the
resulting cuts must be related for each adversary response and each common hash cache extension.
-/
def AndCollectorAfter (P : Type) : Prop :=
  ∀ (R : Run C P) {σ : Type} {pre : Program P} {s : Sym} {cL cR : Cut C P (World hs C) σ},
    pre.symFrom Sym.start = some s → (s.stage = .inputs ∨ s.stage = .layers) →
    s.layers < depth s.circuits → Related real R pre s cL cR →
    ∀ a b, AndMid K R pre s cL cR a b → HoldersAgree (layerGates s.circuits s.layers).length a.1 →
      HoldersAgree (layerGates s.circuits s.layers).length b.1 →
      ∀ (state' : σ) sent1 sent2 (h' : hs.QueryCache),
      a.2.1 ≤ h' →
      Related real R (pre ++ [.and]) { s with stage := .layers, layers := s.layers + 1 }
        ((state', andNew real K R.D cL.1.2 a.1 sent1 sent2), (h', a.2.2))
        ((state', andNew real K R.D cR.1.2 b.1 sent1 sent2), (h', b.2.2))

/-- The contract of `and` in the collector mode, from the relation after the two rounds. -/
theorem andContract_collector_of [Fintype E] (streams : StreamsSettle hs C real)
    (after : AndCollectorAfter real K P) :
    AndContract real K .collector P := by
  intro R proper s s' pre next path hsym net admits
  obtain ⟨net₀, rfl⟩ := admits
  intro (cL : Cut C P (World hs C) net₀.State) (cR : Cut C P (World hs C) net₀.State) h fuel
    hfuel
  obtain ⟨s₀, hs₀, rel⟩ := h
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : (s₀.stage = .inputs ∨ s₀.stage = .layers) ∧
      ({ s₀ with stage := Stage.layers, layers := s₀.layers + 1 } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  show Transports 0 (R.Rel real net₀.State (pre ++ [.and]))
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K .collector none [.and]) cL)
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K .collector (some ⟨R.D, R.shifts⟩) [.and]) cR)
  by_cases hd : s₀.layers < depth s₀.circuits
  · have two : 2 ≤ fuel := by
      have h := hfuel
      have lt : s₀.layers < s₀.depth := lt_of_lt_of_le hd (depth_circuits_le s₀)
      simp only [Program.rounds, Program.sumFrom, Instr.rounds, next, lt, ite_true] at h
      simpa [ReshareMode.rounds] using h
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
    have window := R.window_of_path proper hs₀ path
    have layOf : ∀ (c : Cut C P (World hs C) net₀.State) (ctx : C.Party → Context C),
        (∀ i a, c.1.2 i = some a → Scheduled s₀ (R.label pre) (ctx i) a) →
        ∀ i a, c.1.2 i = some a → a.layer < depth a.circuits := by
      intro c ctx sched i a ha
      rw [(sched i a ha).circuits, (sched i a ha).2.2.2.1]
      exact hd
    have schedL : ∀ i x, cL.1.2 i = some x →
        x.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧
          x.run.label = R.label pre ∧
          andCount x = (layerGates s₀.circuits s₀.layers).length := fun i x hx =>
      ⟨(rel.scheduleL i x hx).1, (rel.scheduleL i x hx).2.2.2.2.2.2.2.1,
        (rel.scheduleL i x hx).andCount⟩
    have schedR : ∀ i x, cR.1.2 i = some x →
        x.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧
          x.run.label = R.label pre ∧
          andCount x = (layerGates s₀.circuits s₀.layers).length := fun i x hx =>
      ⟨(rel.scheduleR i x hx).1, (rel.scheduleR i x hx).2.2.2.2.2.2.2.1,
        (rel.scheduleR i x hx).andCount⟩
    have someOf : ∀ (a : (C.Party → Option (PrssOutput C Bit)) × World hs C)
        (c : Cut C P (World hs C) net₀.State),
        (∀ i, a.1 i = none ↔ (i ∈ R.D.1 ∨ c.1.2 i = none)) →
        ∀ k r, a.1 k = some r → (c.1.2 k).isSome := by
      intro a c h k r hr
      by_contra no
      have := (h k).2 (Or.inr (Option.not_isSome_iff_eq_none.1 no))
      rw [this] at hr
      cases hr
    refine and_collector_of_steps real K R net₀ k cL cR (layOf cL _ rel.scheduleL)
      (layOf cR _ rel.scheduleR) (fun a b => AndMid K R pre s₀ cL cR a b ∧
        HoldersAgree (layerGates s₀.circuits s₀.layers).length a.1 ∧
        HoldersAgree (layerGates s₀.circuits s₀.layers).length b.1) rel.adversary ?_
      (fun a b hab => ⟨fun h i hi => (hab.1.1.1 i).2.1.2 (h i hi),
        fun h i hi => (hab.1.1.1 i).2.1.1 (h i hi)⟩)
      (fun a b hab => and_messages1 real K R rel a b hab.1.1)
      (fun a b hab => hab.1.1.2.hash)
      (fun a b hab sent => by
        have same := fun i => firstMids_isSome K R.D (andLoc (E := E) real R.D) cL.1.2 cR.1.2
          a.1 b.1 (fun k => ⟨fun e => (hab.1.1.1 k).2.1.2 e, fun e => (hab.1.1.1 k).2.1.1 e⟩)
          (someOf a cL (fun k => (hab.1.1.1 k).1))
          (fun k r hr => by
            have ha : a.1 k ≠ none := fun e => by rw [(hab.1.1.1 k).2.1.2 e] at hr; cases hr
            obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 ha
            have hl := rel.live k
            rw [← hl]
            exact someOf a cL (fun k => (hab.1.1.1 k).1) k r' hr') sent i
        refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
        · have := same i
          rw [h i hi, Option.isSome_none] at this
          exact Option.not_isSome_iff_eq_none.1 (by rw [← this]; exact Bool.false_ne_true)
        · have := same i
          rw [h i hi, Option.isSome_none] at this
          exact Option.not_isSome_iff_eq_none.1 (by rw [this]; exact Bool.false_ne_true))
      (fun a b hab sent => and_messages2 real K R rel a b hab.1.1 sent)
      (fun a b hab _ => ⟨_, symFrom_append_single hs₀ next,
        rel.andDead real R hs₀ hd cL.1.1 a.2 b.2 hab.1.1.2.hash hab.1.1.2.leL hab.1.1.2.leR
          hab.1.1.2.newL hab.1.1.2.newR⟩)
      (fun a b hab state1 sent1 h1 hle _ => ⟨_, symFrom_append_single hs₀ next,
        rel.andDead real R hs₀ hd state1 (h1, a.2.2) (h1, b.2.2) rfl
          ⟨hab.1.1.2.leL.1.trans hle, hab.1.1.2.leL.2⟩
          ⟨hab.1.1.2.leR.1.trans (hab.1.1.2.hash ▸ hle), hab.1.1.2.leR.2⟩
          hab.1.1.2.newL hab.1.1.2.newR⟩)
      (fun a b hab sent1 h1 state2 sent2 h2 hle1 hle2 => ⟨_, symFrom_append_single hs₀ next,
        after R hs₀ hst hd rel a b hab.1 hab.2.1 hab.2.2 state2 sent1 sent2 h2 (hle1.trans hle2)⟩)
    exact transports_support (transports_support (andLocals_transports real K R rel window _) _ _
      (fun z hz => (andLocals_record real K R.D R.dealing.seed R.dealing.pair (R.label pre)
        _ cL.1.2 schedL cL.2 z hz).1)
      (fun z hz => (andLocals_record real K R.D R.emuSeeds R.emuPairs (R.label pre)
        _ cR.1.2 schedR cR.2 z hz).1)) _ _
      (fun z hz => andLocals_agree real streams K R.D R.dealing.seed R.dealing.pair (R.label pre)
        _ cL.1.2 schedL cL.2 z hz)
      (fun z hz => andLocals_agree real streams K R.D R.emuSeeds R.emuPairs (R.label pre)
        _ cR.1.2 schedR cR.2 z hz)
  · exact and_skip real K .collector R hs₀ hst hd (liftNet net₀) fuel cL cR rel

end Contract

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Local

/-!
# The output contract

Each operator computes an output sharing from affine combinations of its wires without an
exchange.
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
  {C : Committee} {E : Type} {P : Type}

/-! ## The lists and the sums of a prefix -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The symbolic state after a prefix and one more instruction. -/
theorem symFrom_append_single {i : Instr P} {s s' : Sym} :
    ∀ {pre : Program P} {s₀ : Sym}, Program.symFrom s₀ pre = some s → i.next s = some s' →
      Program.symFrom s₀ (pre ++ [i]) = some s'
  | [], s₀, h, next => by
      obtain rfl : s₀ = s := by simpa [Program.symFrom] using h
      simp [Program.symFrom, next]
  | j :: pre, s₀, h, next => by
      cases hj : j.next s₀ with
      | none => simp [Program.symFrom, hj] at h
      | some s₁ =>
        have h' : Program.symFrom s₁ pre = some s := by simpa [Program.symFrom, hj] using h
        simpa [Program.symFrom, hj] using symFrom_append_single h' next

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The sum of a measure over a prefix and one more instruction. -/
theorem sumFrom_append_single {M : Type} [AddMonoid M] (f : Sym → Instr P → M) {i : Instr P}
    {s : Sym} : ∀ {pre : Program P} {s₀ : Sym}, Program.symFrom s₀ pre = some s →
      Program.sumFrom f s₀ (pre ++ [i]) = Program.sumFrom f s₀ pre + f s i
  | [], s₀, h => by
      obtain rfl : s₀ = s := by simpa [Program.symFrom] using h
      cases hi : i.next s₀ <;> simp [Program.sumFrom, hi]
  | j :: pre, s₀, h => by
      cases hj : j.next s₀ with
      | none => simp [Program.symFrom, hj] at h
      | some s₁ =>
        have h' : Program.symFrom s₁ pre = some s := by simpa [Program.symFrom, hj] using h
        simp [Program.sumFrom, hj, sumFrom_append_single f h', add_assoc]

/-! ## Cached computations -/

/-- A value needs no read. -/
theorem Settled.of_pure {α : Type} (w : World hs C) (a : α) : Settled w (pure a) a := by
  simp [Settled]

/-- Two computations that read only cached values, one after the other. -/
theorem Settled.bind {α β : Type} {w : World hs C}
    {x : OracleComp (unifSpec + StreamWorld hs C) α}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) β} {a : α} {b : β} (hx : Settled w x a)
    (hf : Settled w (f a) b) : Settled w (x >>= f) b := by
  unfold Settled at *
  rw [simulateQ_bind, StateT.run_bind, hx, pure_bind]
  exact hf

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The clear evaluation of a prefix and one more instruction. -/
theorem Run.clear_append (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P)
    (pre : Program P) (i : Instr P) :
    R.clear real (pre ++ [i]) = R.clear real pre >>= fun cs =>
      Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds) cs i := by
  simp [Run.clear, Program.clearFrom, List.foldlM_append]

/-! ## The value of a sharing -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The states of a changed cut. -/
theorem mapCut_some {W σ : Type} {D : Coalition C} {g : ExecState C P → ExecState C P}
    {c : Cut C P W σ} {i : C.Party} {a' : ExecState C P} (h : (mapCut D g c).1.2 i = some a') :
    i ∉ D.1 ∧ ∃ a, c.1.2 i = some a ∧ g a = a' := by
  by_cases hi : i ∈ D.1
  · simp [mapCut, hi] at h
  · refine ⟨hi, ?_⟩
    simpa [mapCut, hi] using h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The supplier of a term is honest. -/
theorem supplier_honest {D : Coalition C} {T : C.Term} {i : C.Party}
    (h : supplier D T = some i) : i ∉ D.1 := by
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact this.1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The copy of the supplier of a term in a changed cut. -/
theorem supplied_mapCut {W σ : Type} (D : Coalition C) (g : ExecState C P → ExecState C P)
    (c : Cut C P W σ) (T : C.Term) :
    (supplier D T).bind (mapCut D g c).1.2 = ((supplier D T).bind c.1.2).map g := by
  cases h : supplier D T with
  | none => rfl
  | some i => simp [mapCut, supplier_honest h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The value of a sharing in a changed cut. -/
theorem total_mapCut {W σ : Type} (D : Coalition C) (g : ExecState C P → ExecState C P)
    (c : Cut C P W σ) (f : ExecState C P → C.Term → Bit) :
    total D (mapCut D g c).1.2 f = total D c.1.2 fun a => f (g a) := by
  unfold total
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [supplied_mapCut]
  cases (supplier D T).bind c.1.2 <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The value of a sharing reads only the states. -/
theorem total_congr (D : Coalition C) (st : C.Party → Option (ExecState C P))
    {f f' : ExecState C P → C.Term → Bit} (h : ∀ i a, st i = some a → ∀ T, f a T = f' a T) :
    total D st f = total D st f' := by
  unfold total
  refine Finset.sum_congr rfl fun T _ => ?_
  cases hs : supplier D T with
  | none => rfl
  | some i =>
    cases ha : st i with
    | none => simp [ha]
    | some a => simp [ha, h i a ha T]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A sum over the terms of a sum over a list. -/
private theorem sum_list_sum {α : Type} (l : List α) (F : C.Term → α → Bit) :
    ∑ T, (l.map (F T)).sum = (l.map fun j => ∑ T, F T j).sum := by
  induction l with
  | nil => simp
  | cons j l ih => simp [Finset.sum_add_distrib, ih]

section Out

variable [Field E] [Algebra Bit E] (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An affine sum of sharings of the clear wires is a sharing of the affine sum of the wires. -/
theorem total_operand {D : Coalition C} {st : C.Party → Option (ExecState C P)}
    (supplied : Supplied D st) {wires : List (List Bit)}
    (hw : ∀ k w, total D st (fun a T => ((a.blocks[k]?).map fun b => (b T).getD w 0).getD 0) =
      (wires.getD k []).getD w 0) (ops : List (ℕ × Affine)) (g : ℕ) :
    total D st (fun a T => operandShares K a.blocks ops T g) =
      (ops.map fun (k, a) => a.eval (wires.getD k [])).getD g 0 := by
  have sup : ∀ T, ∃ a, (supplier D T).bind st = some a := fun T =>
    Option.isSome_iff_exists.1 (supplied T)
  choose sup hsup using sup
  have tot : ∀ f : ExecState C P → C.Term → Bit, total D st f = ∑ T, f (sup T) T := by
    intro f
    unfold total
    exact Finset.sum_congr rfl fun T _ => by rw [hsup T]; rfl
  rw [tot, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : ops[g]? with
  | none => simp [operandShares, h]
  | some ka =>
    obtain ⟨k, af⟩ := ka
    have cell : ∀ (a : ExecState C P) (T : C.Term) (j : ℕ),
        ((a.blocks.getD k fun _ => []) T).getD j 0 =
          ((a.blocks[k]?).map fun b => (b T).getD j 0).getD 0 := by
      intro a T j
      cases h' : a.blocks[k]? <;> simp [List.getD_eq_getElem?_getD, h']
    have wire : ∀ j, ∑ T, (((sup T).blocks.getD k fun _ => []) T).getD j 0 =
        (wires.getD k []).getD j 0 := by
      intro j
      rw [← hw k j, tot]
      exact Finset.sum_congr rfl fun T _ => cell _ _ _
    simp only [operandShares, h, Affine.share, Option.map_some, Option.getD_some, Affine.eval]
    rw [Finset.sum_add_distrib, sum_list_sum, Finset.sum_ite_eq' Finset.univ K.publicTerm]
    simp only [wire, Finset.mem_univ, ite_true]

/-- The step of `out` on the state of an operator. -/
def outStep (a : ExecState C P) : ExecState C P :=
  { a with pending := (operandShares K a.blocks (circuitOutputs a.circuits),
      (circuitOutputs a.circuits).length) }

/-- The step of `out` on the state of the clear evaluation. -/
def outClear (cs : ClearState P) : ClearState P :=
  { cs with pending :=
      ((circuitOutputs cs.circuits).map fun (k, a) => a.eval (cs.wires.getD k []),
        (circuitOutputs cs.circuits).map fun (k, a) => a.eval (cs.shadow.getD k [])) }

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `out` only changes the state. -/
theorem exec_out (hash : Hash C (OracleComp (unifSpec + hs))) (mode : ReshareMode)
    (em : Option (Emulation C)) (a : ExecState C P) :
    (Program.exec hash K mode em ([.out] : Program P)).runFrom a = pure (outStep K a) := by
  simp [Program.exec, Instr.exec, ExecM.runFrom, outStep]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The circuits of a state with the schedule of a symbolic state. -/
theorem Scheduled.circuits {s : Sym} {label : ℕ} {ctx : Context C} {a : ExecState C P}
    (h : Scheduled s label ctx a) : a.circuits = s.circuits := by
  simp [ExecState.circuits, Sym.circuits, h.2.1]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The schedule after `out`. -/
theorem Scheduled.out {s : Sym} {label : ℕ} {ctx : Context C} {a : ExecState C P}
    (h : Scheduled s label ctx a) (hst : s.stage = .inputs ∨ s.stage = .layers) :
    Scheduled { s with stage := .selected } label ctx (outStep K a) := by
  have hc := h.circuits
  obtain ⟨h1, h2, h3, h4, h5, _, _, h9, h10, _⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, h9, h10, ?_⟩
  · rw [show (outStep K a).tuples = a.tuples from rfl, h5]
    rcases hst with e | e <;> simp [Sym.tupleCounts, Sym.circuits, e]
  · simp [outStep, Sym.pendingWidth, hc, Sym.circuits]
  · intro h0
    have nil : circuitOutputs a.circuits = [] := by
      apply List.eq_nil_of_length_eq_zero
      simpa [Sym.pendingWidth, hc, Sym.circuits] using h0
    funext T g
    simp [outStep, operandShares, nil]
  · intro T g hg
    have none : (circuitOutputs a.circuits)[g]? = none := List.getElem?_eq_none hg
    simp [outStep, operandShares, none]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The same copies of a term give the same copy of the output sharing. -/
theorem SameAt.out {T : C.Term} {a b : ExecState C P} (h : SameAt T a b)
    (hc : a.circuits = b.circuits) : SameAt T (outStep K a) (outStep K b) := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  show operandShares K a.blocks (circuitOutputs a.circuits) T =
    operandShares K b.blocks (circuitOutputs b.circuits) T
  rw [hc]
  funext g
  have cell : ∀ k, (a.blocks.getD k fun _ => []) T = (b.blocks.getD k fun _ => []) T := by
    intro k
    have e := congrArg (fun l : List (List Bit) => l[k]?) h.1
    simp only [List.getElem?_map] at e
    cases ha : a.blocks[k]? <;> cases hb : b.blocks[k]? <;>
      simp_all [List.getD_eq_getElem?_getD]
  unfold operandShares
  cases (circuitOutputs b.circuits)[g]? with
  | none => rfl
  | some ka => simp only [Affine.share, cell]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The copies before `out` are the same when the copies after it are the same. -/
private theorem SameAt.of_out {T : C.Term} {a b : ExecState C P}
    (h : SameAt T (outStep K a) (outStep K b)) (hp : a.pending.1 T = b.pending.1 T) :
    SameAt T a b := ⟨h.1, h.2.1, hp, h.2.2.2⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A step of each state that keeps the run state and gives equal copies from equal copies. -/
theorem RecordedCopies.map {W σ : Type} (D : Coalition C) (g : ExecState C P → ExecState C P)
    {c : Cut C P W σ} (h : RecordedCopies c.1.2) (run : ∀ a, (g a).run = a.run)
    (same : ∀ i j a b, c.1.2 i = some a → c.1.2 j = some b → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → SameAt T a b → SameAt T (g a) (g b)) :
    RecordedCopies (mapCut D g c).1.2 := fun i j a' b' ha' hb' T hi hj hh => by
  obtain ⟨_, a, ha, rfl⟩ := mapCut_some ha'
  obtain ⟨_, b, hb, rfl⟩ := mapCut_some hb'
  rw [run, run] at hh
  exact same i j a b ha hb T hi hj (h i j a b ha hb T hi hj hh)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- After `out`. -/
private theorem RecordedCopies.out {W σ : Type}
    (D : Coalition C) {c : Cut C P W σ} (h : RecordedCopies c.1.2) (circuits : List Circuit)
    (hc : ∀ i a, c.1.2 i = some a → a.circuits = circuits) :
    RecordedCopies (mapCut D (outStep K) c).1.2 :=
  h.map D _ (fun _ => rfl) fun i j a b ha hb _ _ _ same =>
    same.out K ((hc i a ha).trans (hc j b hb).symm)

variable (real : Hash C (OracleComp (unifSpec + hs)))

/-- The relation after `out`. -/
private theorem Related.out (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (hsym : pre.symFrom Sym.start = some s)
    (hst : s.stage = .inputs ∨ s.stage = .layers) (rel : Related real R pre s cL cR) :
    Related real R (pre ++ [.out]) { s with stage := .selected } (mapCut R.D (outStep K) cL)
      (mapCut R.D (outStep K) cR) := by
  have label : R.label (pre ++ [Instr.out]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels]
  have width : s.pendingWidth = 0 := by
    rcases hst with e | e <;> simp [Sym.pendingWidth, e]
  have zeroL : ∀ i a, cL.1.2 i = some a → a.pending.1 = fun _ _ => 0 := fun i a ha =>
    (rel.scheduleL i a ha).2.2.2.2.2.2.1 width
  have zeroR : ∀ i a, cR.1.2 i = some a → a.pending.1 = fun _ _ => 0 := fun i a ha =>
    (rel.scheduleR i a ha).2.2.2.2.2.2.1 width
  have circL : ∀ i a, cL.1.2 i = some a → a.circuits = s.circuits := fun i a ha =>
    (rel.scheduleL i a ha).circuits
  have circR : ∀ i a, cR.1.2 i = some a → a.circuits = s.circuits := fun i a ha =>
    (rel.scheduleR i a ha).circuits
  have corruptL : ∀ i ∈ R.D.1, cL.1.2 i = none := fun i hi => (rel.corrupt i hi).1
  have corruptR : ∀ i ∈ R.D.1, cR.1.2 i = none := fun i hi => (rel.corrupt i hi).2
  have nosplit : ∀ {c : Cut C P (World hs C) σ},
      (∀ i a, c.1.2 i = some a → a.pending.1 = fun _ _ => 0) → (∀ i ∈ R.D.1, c.1.2 i = none) →
      NoSplit (mapCut R.D (outStep K) c).1.2 → NoSplit c.1.2 := by
    intro c zero corrupt h i j a b ha hb T hi hj
    have hiD : i ∉ R.D.1 := fun m => by simp [corrupt i m] at ha
    have hjD : j ∉ R.D.1 := fun m => by simp [corrupt j m] at hb
    have same := h i j (outStep K a) (outStep K b) (by simp [mapCut, hiD, ha])
      (by simp [mapCut, hjD, hb]) T hi hj
    exact same.of_out K (by rw [zero i a ha, zero j b hb])
  have dev : ∀ (c : Cut C P (World hs C) σ) k g,
      deviation R.D (mapCut R.D (outStep K) c).1.2 k g = deviation R.D c.1.2 k g := by
    intro c k g
    simp only [deviation, total_mapCut]
    rfl
  have live : ∀ c : Cut C P (World hs C) σ,
      AllLive R.D (mapCut R.D (outStep K) c).1.2 → AllLive R.D c.1.2 := by
    intro c h i hi
    have := h i hi
    simpa [mapCut, hi] using this
  have supplied : ∀ c : Cut C P (World hs C) σ,
      Supplied R.D (mapCut R.D (outStep K) c).1.2 → Supplied R.D c.1.2 := by
    intro c h T
    have := h T
    rw [supplied_mapCut, Option.isSome_map] at this
    exact this
  have clean : ∀ {c : Cut C P (World hs C) σ},
      (∀ i a, c.1.2 i = some a → a.pending.1 = fun _ _ => 0) → (∀ i ∈ R.D.1, c.1.2 i = none) →
      Clean R.D (mapCut R.D (outStep K) c).1.2 → Clean R.D c.1.2 := fun zero corrupt h =>
    ⟨live _ h.1, supplied _ h.2.1, nosplit zero corrupt h.2.2.1, fun k g => by
      rw [← dev _ k g]; exact h.2.2.2 k g⟩
  have correct : ∀ {c : Cut C P (World hs C) σ} {wires : List (List Bit)} {pending : List Bit}
      (circuits : List Circuit),
      (∀ i a, c.1.2 i = some a → a.pending.1 = fun _ _ => 0) → (∀ i ∈ R.D.1, c.1.2 i = none) →
      (∀ i a, c.1.2 i = some a → a.circuits = circuits) → Correct R.D c.1.2 s wires pending →
      Correct R.D (mapCut R.D (outStep K) c).1.2 { s with stage := .selected } wires
        ((circuitOutputs circuits).map fun (k, a) => a.eval (wires.getD k [])) := by
    intro c wires pending circuits zero corrupt circ h cl'
    have cl := clean zero corrupt cl'
    obtain ⟨hw, _, hlen, hcopy⟩ := h cl
    refine ⟨fun k w => by rw [total_mapCut]; exact hw k w, fun _ g => ?_, hlen,
      fun k T a hk ha => ?_⟩
    swap
    · rw [supplied_mapCut] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact hcopy k T a₀ hk ha₀
    rw [total_mapCut]
    show total R.D c.1.2 (fun a T =>
      operandShares K a.blocks (circuitOutputs a.circuits) T g) = _
    rw [total_congr R.D c.1.2
      (f' := fun a T => operandShares K a.blocks (circuitOutputs circuits) T g)
      (fun i a ha T => by rw [circ i a ha])]
    exact total_operand K cl.2.1 hw _ g
  obtain ⟨cs, hset, hcs⟩ := rel.correct
  have correctAfter : ∃ cs', Settled cL.2 (R.clear real (pre ++ [Instr.out])) cs' ∧
      (cs'.failed = false → cs'.circuits = s.circuits ∧
        Correct R.D (mapCut R.D (outStep K) cL).1.2 { s with stage := .selected } cs'.wires
          cs'.pending.1 ∧
        Correct R.D (mapCut R.D (outStep K) cR).1.2 { s with stage := .selected } cs'.shadow
          cs'.pending.2) := by
    by_cases hfail : cs.failed = false
    · obtain ⟨hcirc, hL, hR⟩ := hcs hfail
      have step : Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds)
          cs (.out : Instr P) = pure (outClear cs) := by
        simp [Instr.clearStep, hfail, Instr.clear, outClear]
      refine ⟨outClear cs, ?_, fun _ => ⟨hcirc,
        correct cs.circuits zeroL corruptL (fun i a ha => (circL i a ha).trans hcirc.symm) hL,
        correct cs.circuits zeroR corruptR (fun i a ha => (circR i a ha).trans hcirc.symm) hR⟩⟩
      rw [Run.clear_append]
      exact hset.bind (step ▸ Settled.of_pure _ _)
    · have step : Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed
          (some R.emuSeeds) cs (.out : Instr P) = pure cs := by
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
        exact (rel.scheduleL i a ha).out K hst
      scheduleR := fun i a' h => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
        rw [label]
        exact (rel.scheduleR i a ha).out K hst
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
        exact (rel.known i a b ha hb T hT).out K ((circL i a ha).trans (circR i b hb).symm)
      lackedL := fun i j a' b' hi hj T hT hiT hjT => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some hi
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hj
        exact (rel.lackedL i j a b ha hb T hT hiT hjT).out K
          ((circL i a ha).trans (circL j b hb).symm)
      lackedR := fun i j a' b' hi hj T hT hiT hjT => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some hi
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hj
        exact (rel.lackedR i j a b ha hb T hT hiT hjT).out K
          ((circR i a ha).trans (circR j b hb).symm)
      deviations := fun hl hs k g => by
        rw [dev, dev]
        exact rel.deviations (live cL hl) (nosplit zeroL corruptL hs) k g
      correct := correctAfter
      rerandomized := fun h => by simp at h
      checked := fun h => by simp at h
      cleanChecked := fun h => by simp at h
      views := rel.views.map (fun _ => rfl) (by
        rcases hst with e | e <;> simp [Sym.historyBound, Sym.tupleCounts, Sym.circuits, e])
      recordedL := rel.recordedL.out K R.D s.circuits circL
      recordedR := rel.recordedR.out K R.D s.circuits circR
      tailsR := rel.tailsR.of_tuples fun i a' h => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some h; exact ⟨a, ha, rfl⟩ }

/-- The contract of `out`, in each reshare mode. -/
theorem outContract [Fintype E] (mode : ReshareMode) : OutContract real K mode P := by
  intro R _ s s' pre next _ hsym net _ (cL : Cut C P (World hs C) net.State)
    (cR : Cut C P (World hs C) net.State) h fuel _
  obtain ⟨s₀, hs₀, rel⟩ := h
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : (s₀.stage = .inputs ∨ s₀.stage = .layers) ∧
      ({ s₀ with stage := Stage.selected } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  show Transports 0 (R.Rel real net.State (pre ++ [.out]))
    (phase worldRoles R.D net fuel (Program.exec (hiddenHash real R.D) K mode none [.out]) cL)
    (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) [.out]) cR)
  rw [phase_local R.D net fuel _ (outStep K) (exec_out K _ _ _) cL,
    phase_local R.D net fuel _ (outStep K) (exec_out K _ _ _) cR]
  exact transports_pure _ _ _ ⟨_, symFrom_append_single hs₀ next, rel.out K real R hs₀ hst⟩

end Out

end ThresholdLeanXmss.Mpc

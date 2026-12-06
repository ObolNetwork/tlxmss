module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Public

/-!
# The opening contract

After a passing check, the honest operators send the same messages and return the same copies or
abort in the real and emulated runs.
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

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-- A program that ends with local steps and a test. -/
private theorem optionT_tail {α β : Type} (X : OracleComp (unifSpec + hs) β) (ok : β → Prop) (x : α) :
    (localStep X >>= fun b => (fun _ => x) <$> (if ok b then pure () else failure) :
        PartyM hs C E RealSpec α) =
      OptionT.mk ((fun b => if ok b then some x else none) <$>
        liftComp X (PartySpec hs C E RealSpec)) := by
  apply OptionT.ext
  simp [localStep, map_eq_bind_pure_comp]
  refine bind_congr fun b => ?_
  split_ifs with h <;> simp [h]

section Pieces

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E)

/-- The hashes of the copies that operator `i` holds and does not own. -/
def openDigests (i : C.Party) (v : Shares C Bit) (count : ℕ) :
    OracleComp (unifSpec + hs) (List Seed) :=
  C.terms.mapM fun T =>
    if i ∈ C.holders T ∧ K.owner T ≠ i then hash.copy (vector count (v T)) else pure zeroSeed

/-- For a term the receiver lacks, its owner sends the copy and other holders send its hash. -/
def openOut (i : C.Party) (v : Shares C Bit) (count : ℕ) (digests : List Seed) : Mail C E :=
  fun j => if j = i then none else some (.bundle [
    .bits ((C.terms.filter fun T => j ∉ C.holders T ∧ K.owner T = i).flatMap fun T =>
      vector count (v T)),
    .hashes ((C.terms.zip digests).filterMap fun (T, d) =>
      if j ∉ C.holders T ∧ i ∈ C.holders T ∧ K.owner T ≠ i then some d else none)])

/-- An operator keeps its own copy of a held term and reads the owner's copy of each missing
term. -/
def openCopy (i : C.Party) (v : Shares C Bit) (count : ℕ) (inbox : Mail C E) : Shares C Bit :=
  fun T g =>
    if i ∈ C.holders T then v T g else
      let owned := C.terms.filter fun T' => i ∉ C.holders T' ∧ K.owner T' = K.owner T
      Msg.bitAt (Msg.part (inbox (K.owner T)) 0) (count * owned.idxOf T + g)

/-- The hashes of the received copies. -/
def openCheck (i : C.Party) (copy : Shares C Bit) (count : ℕ) :
    OracleComp (unifSpec + hs) (List Seed) :=
  C.terms.mapM fun T =>
    if i ∈ C.holders T then pure zeroSeed else hash.copy (vector count (copy T))

/-- Each other holder of a term that operator `i` lacks sent the hash of the received copy. -/
def openOk (i : C.Party) (inbox : Mail C E) (copyDigests : List Seed) : Prop :=
  ∀ T : C.Term, i ∉ C.holders T → ∀ h ∈ C.holders T, h ≠ K.owner T →
    let sent := C.terms.filter fun T' => i ∉ C.holders T' ∧ h ∈ C.holders T' ∧ K.owner T' ≠ h
    (Msg.hashesOf (Msg.part (inbox h) 1))[sent.idxOf T]? = (C.terms.zip copyDigests).lookup T

/-- The state of an operator after `open`, with the opened values in the registers. -/
def openState (s : ExecState C P) (store : List (List Bit) → P → P) (copy : Shares C Bit) :
    ExecState C P :=
  ⟨s.ctx, [], [], 0, [], (fun _ _ => 0, 0), ⟨fun _ => [], s.run.label, s.run.tag + 1⟩,
    store (parts (s.circuits.map (·.outputs.length)) fun g => ∑ T, copy T g) s.pub⟩

/-- `open` at one operator is a program of one round. -/
theorem exec_open (mode : ReshareMode) (em : Option (Emulation C))
    (store : List (List Bit) → P → P) (s : ExecState C P) :
    (Program.exec hash K mode em ([.open store] : Program P)).runFrom s =
      oneRound (openDigests hash K s.ctx.self (openedShares em s) s.pending.2)
        (openOut K s.ctx.self (openedShares em s) s.pending.2)
        (fun _ inbox => (fun copyDigests =>
            if openOk K s.ctx.self inbox copyDigests then
              some (openState s store
                (openCopy K s.ctx.self (openedShares em s) s.pending.2 inbox))
            else none) <$>
          openCheck hash s.ctx.self
            (openCopy K s.ctx.self (openedShares em s) s.pending.2 inbox) s.pending.2) := by
  have pieces : ∀ (ctx : Context C) (v : Shares C Bit) (count : ℕ),
      openRepHeld (hs := hs) hash K ctx v count =
        (localStep (openDigests hash K ctx.self v count) >>= fun digests =>
          exchange (openOut K ctx.self v count digests) >>= fun inbox =>
          localStep (openCheck hash ctx.self (openCopy K ctx.self v count inbox) count) >>=
            fun copyDigests =>
          require (openOk K ctx.self inbox copyDigests) >>= fun _ =>
          pure fun g => ∑ T, openCopy K ctx.self v count inbox T g) := fun _ _ _ => rfl
  unfold oneRound
  simp only [Program.exec, Instr.exec, ExecM.runFrom, party, pieces]
  simp [require]
  refine bind_congr fun r => bind_congr fun inbox => ?_
  exact optionT_tail _ _ _

/-- Two functions that are equal on a list give the same concatenation. -/
private theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- The hashes, the outbox and the copies of `open` at operator `i` read only the copies of the
terms that operator `i` holds. -/
private theorem openPieces_congr (i : C.Party) {v v' : Shares C Bit} (count : ℕ)
    (h : ∀ T, i ∈ C.holders T → v T = v' T) :
    openDigests hash K i v count = openDigests hash K i v' count ∧
      openOut (E := E) K i v count = openOut K i v' count ∧
      openCopy (E := E) K i v count = openCopy K i v' count := by
  refine ⟨?_, ?_, ?_⟩
  · unfold openDigests
    congr 1
    funext T
    by_cases c : i ∈ C.holders T ∧ K.owner T ≠ i
    · simp only [c, h T c.1]
    · simp only [c, ite_false]
  · funext digests j
    unfold openOut
    by_cases hj : j = i
    · simp [hj]
    · simp only [hj, ite_false]
      rw [flatMap_congr_mem (g := fun T => vector count (v' T))]
      intro T hT
      have own : K.owner T = i := by
        have := (List.mem_filter.1 hT).2
        simp only [decide_eq_true_eq] at this
        exact this.2
      rw [h T (own ▸ K.owner_held T)]
  · funext inbox T g
    unfold openCopy
    by_cases hT : i ∈ C.holders T
    · simp only [hT, ite_true, h T hT]
    · simp only [hT, ite_false]

end Pieces

/-- The computation of a list with no stream call. -/
theorem liftStreams_mapM {α β : Type} (f : α → OracleComp (unifSpec + hs) β) :
    ∀ l : List α, Dkg.liftStreams (C := C) (l.mapM f) = l.mapM fun a => Dkg.liftStreams (C := C) (f a)
  | [] => by simp [Dkg.liftStreams]
  | a :: l => by
    have ih := liftStreams_mapM f l
    simp only [List.mapM_cons]
    unfold Dkg.liftStreams at ih ⊢
    simp only [simulateQ_bind, simulateQ_pure, ih]

section Hidden

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (D : Coalition C)

/-- The hashes of the copies make no stream call. -/
theorem openDigests_hiddenHash (i : C.Party) (v : Shares C Bit) (count : ℕ) :
    openDigests (hiddenHash real D) K i v count =
      Dkg.liftStreams (C := C) (openDigests real K i v count) := by
  unfold openDigests
  rw [liftStreams_mapM]
  congr 1
  funext T
  split_ifs
  · rfl
  · simp [Dkg.liftStreams]

/-- The hashes of the received copies make no stream call. -/
theorem openCheck_hiddenHash (i : C.Party) (copy : Shares C Bit) (count : ℕ) :
    openCheck (hiddenHash real D) i copy count =
      Dkg.liftStreams (C := C) (openCheck real i copy count) := by
  unfold openCheck
  rw [liftStreams_mapM]
  congr 1
  funext T
  split_ifs
  · simp [Dkg.liftStreams]
  · rfl

end Hidden

/-! ## The relation after `open` -/

section Relation

variable [indexDecEq : DecidableEq ι] [sampleRange : ∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The first term that a coalition lacks is a term that it lacks. -/
theorem lackedTerm_not_known {D : Finset C.Party} {T : C.Term} (h : lackedTerm D = some T) :
    ¬ KnownTo D T := by
  have := List.find?_some h
  simpa using this

/-- After a passed check the two runs open the same copy of each term that an operator holds. -/
private theorem Related.opened (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    (hst : s.stage = .checked) {i : C.Party} {a b : ExecState C P} (ha : cL.1.2 i = some a)
    (hb : cR.1.2 i = some b) (T : C.Term) (hiT : i ∈ C.holders T) :
    openedShares none a T = openedShares (some ⟨R.D, R.shifts⟩) b T := by
  funext g
  simp only [openedShares]
  by_cases hT : KnownTo R.D.1 T
  · have no : lackedTerm R.D.1 ≠ some T := fun h => lackedTerm_not_known h hT
    simp only [no, ite_false]
    exact congrFun (rel.known i a b ha hb T hT).2.2.1 g
  · have tag : b.run.tag = s.batches := (rel.scheduleR i b hb).2.2.2.2.2.2.2.2.1
    rw [rel.checked hst i a b ha hb T hT hiT g, tag]
    split_ifs <;> simp

/-- The clear evaluation of `open` from a state with no abort has no wire and no circuit. -/
private theorem clearStep_open {w : World hs C} {R : Run C P} {cs cs' : ClearState P}
    {store : List (List Bit) → P → P}
    (h : Settled w (Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds) cs
      (.open store)) cs') (ok : cs'.failed = false) :
    cs'.circuits = [] ∧ cs'.wires = [] ∧ cs'.shadow = [] := by
  unfold Instr.clearStep at h
  by_cases hf : cs.failed = true
  · rw [ite_eq_left hf] at h
    obtain rfl := Settled.unique h (Settled.of_pure _ cs)
    rw [hf] at ok
    cases ok
  · rw [ite_eq_right hf] at h
    simp only [Instr.clear, pure_bind] at h
    obtain rfl := Settled.unique h (Settled.of_pure _ _)
    exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The state after `open` has the schedule of the start of the next batch. -/
theorem Scheduled.open {s : Sym} {label : ℕ} {ctx : Context C} {a : ExecState C P}
    (h : Scheduled s label ctx a) (store : List (List Bit) → P → P) (copy : Shares C Bit) :
    Scheduled { s with stage := .idle, blocks := [], layers := 0, batches := s.batches + 1 } label
      ctx (openState a store copy) := by
  obtain ⟨h1, _, _, _, _, _, _, h8, h9, _⟩ := h
  refine ⟨h1, rfl, rfl, rfl, ?_, ?_, fun _ => rfl, h8, ?_, fun _ _ _ => rfl⟩
  · simp [openState, Sym.tupleCounts]
  · simp [openState, Sym.pendingWidth]
  · show a.run.tag + 1 = s.batches + 1
    rw [h9]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Opening resets the copies and views. -/
private theorem RecordedCopies.open {st os : C.Party → Option (ExecState C P)}
    (store : List (List Bit) → P → P)
    (hos : ∀ i a', os i = some a' → ∃ a copy, st i = some a ∧ a' = openState a store copy) :
    RecordedCopies os := fun i j a' b' ha hb T _ _ _ => by
  obtain ⟨a, ca, _, rfl⟩ := hos i a' ha
  obtain ⟨b, cb, _, rfl⟩ := hos j b' hb
  simp [SameAt, openState]

/-- The relation after `open`. Each operator has the state of the start of the next batch with the
opened values in its registers, or it aborted. The opened copies and the aborts are the same in
the two runs, the caches of the hash oracles are equal and not smaller, and the caches of the
streams are the caches before. -/
private theorem Related.open (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    (store : List (List Bit) → P → P) {cL cR : Cut C P (World hs C) σ}
    (hsym : pre.symFrom Sym.start = some s) (_hst : s.stage = .checked)
    (path : pre ++ [.open store] <+: R.program) (rel : Related real R pre s cL cR) (state : σ)
    (osL osR : C.Party → Option (ExecState C P))
    (hos : ∀ i, ∃ o : Option (Shares C Bit),
      osL i = (cL.1.2 i).bind (fun a => o.map (openState a store)) ∧
      osR i = (cR.1.2 i).bind (fun a => o.map (openState a store)))
    (wL wR : World hs C) (hh : wL.1 = wR.1) (hsL : wL.2 = cL.2.2) (hsR : wR.2 = cR.2.2)
    (hle : cL.2.1 ≤ wL.1) :
    Related real R (pre ++ [.open store])
      { s with stage := .idle, blocks := [], layers := 0, batches := s.batches + 1 }
      ((state, osL), wL) ((state, osR), wR) := by
  have label : R.label (pre ++ [Instr.open store]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels]
  have leL : cL.2 ≤ wL := ⟨hle, le_of_eq hsL.symm⟩
  have leR : cR.2 ≤ wR := ⟨by rw [← hh, ← rel.hash]; exact hle, le_of_eq hsR.symm⟩
  have inL : ∀ i a', osL i = some a' → ∃ a copy, cL.1.2 i = some a ∧ a' = openState a store copy := by
    intro i a' hl
    obtain ⟨o, hL, _⟩ := hos i
    rw [hL] at hl
    cases ha : cL.1.2 i with
    | none => simp [ha] at hl
    | some a =>
      cases o with
      | none => simp [ha] at hl
      | some copy => exact ⟨a, copy, rfl, by simpa [ha] using hl.symm⟩
  have inR : ∀ i b', osR i = some b' → ∃ b copy, cR.1.2 i = some b ∧ b' = openState b store copy := by
    intro i b' hr
    obtain ⟨o, _, hR⟩ := hos i
    rw [hR] at hr
    cases hb : cR.1.2 i with
    | none => simp [hb] at hr
    | some b =>
      cases o with
      | none => simp [hb] at hr
      | some copy => exact ⟨b, copy, rfl, by simpa [hb] using hr.symm⟩
  have both : ∀ i a' b', osL i = some a' → osR i = some b' →
      ∃ a b copy, cL.1.2 i = some a ∧ cR.1.2 i = some b ∧ a' = openState a store copy ∧
        b' = openState b store copy := by
    intro i a' b' hl hr
    obtain ⟨o, hL, hR⟩ := hos i
    rw [hL] at hl
    rw [hR] at hr
    cases ha : cL.1.2 i with
    | none => simp [ha] at hl
    | some a =>
      cases hb : cR.1.2 i with
      | none => simp [hb] at hr
      | some b =>
        cases o with
        | none => simp [ha] at hl
        | some copy =>
          refine ⟨a, b, copy, rfl, rfl, ?_, ?_⟩
          · simpa [ha] using hl.symm
          · simpa [hb] using hr.symm
  have same : ∀ (T : C.Term) (a b : ExecState C P) (c c' : Shares C Bit),
      SameAt T (openState a store c) (openState b store c') := by
    intro T a b c c'
    simp [SameAt, openState]
  have zero : ∀ (os st : C.Party → Option (ExecState C P)),
      (∀ i a', os i = some a' → ∃ a copy, st i = some a ∧ a' = openState a store copy) →
      ∀ f : ExecState C P → C.Term → Bit, (∀ a copy T, f (openState a store copy) T = 0) →
      total R.D os f = 0 := by
    intro os st h f hf
    refine total_eq_zero _ _ fun i a' ha' T => ?_
    obtain ⟨a, copy, _, rfl⟩ := h i a' ha'
    exact hf a copy T
  have dev : ∀ (os st : C.Party → Option (ExecState C P)),
      (∀ i a', os i = some a' → ∃ a copy, st i = some a ∧ a' = openState a store copy) →
      ∀ k g, deviation R.D os k g = 0 := by
    intro os st h k g
    unfold deviation
    rw [zero os st h _ fun a copy T => by simp [openState],
      zero os st h _ fun a copy T => by simp [openState],
      zero os st h _ fun a copy T => by simp [openState]]
    simp
  have correct : ∀ (os st : C.Party → Option (ExecState C P)),
      (∀ i a', os i = some a' → ∃ a copy, st i = some a ∧ a' = openState a store copy) →
      ∀ pending : List Bit,
      Correct R.D os { s with stage := .idle, blocks := [], layers := 0, batches := s.batches + 1 }
        [] pending := by
    intro os st h pending _
    refine ⟨fun k v => ?_, fun h' => by simp at h', rfl, fun k T a hk => by simp at hk⟩
    rw [zero os st h _ fun a copy T => by simp [openState]]
    simp
  obtain ⟨full, hfL, hfR, hshift⟩ := rel.clear
  obtain ⟨rest, hrest⟩ := path
  have settled : ∃ cs', Settled cL.2 (R.clear real (pre ++ [Instr.open store])) cs' := by
    have e : R.clear real R.program = R.clear real (pre ++ [Instr.open store]) >>= fun cs =>
        Program.clearFrom (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds) rest
          cs := by
      rw [← hrest]
      simp [Run.clear, Program.clearFrom, List.foldlM_append]
    rw [e] at hfL
    obtain ⟨cs', h1, _⟩ := hfL.bind_inv
    exact ⟨cs', h1⟩
  obtain ⟨cs', hcs'⟩ := settled
  obtain ⟨cs, hcs, _⟩ := rel.correct
  have hstep : Settled cL.2 (Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed
      (some R.emuSeeds) cs (.open store)) cs' := by
    have h := hcs'
    rw [Run.clear_append] at h
    obtain ⟨cs₀, h0, h1⟩ := h.bind_inv
    obtain rfl : cs₀ = cs := Settled.unique h0 hcs
    exact h1
  exact
    { adversary := rfl
      corrupt := fun i hi => by
        obtain ⟨o, hL, hR⟩ := hos i
        refine ⟨?_, ?_⟩
        · show osL i = none
          rw [hL, (rel.corrupt i hi).1]
          rfl
        · show osR i = none
          rw [hR, (rel.corrupt i hi).2]
          rfl
      live := fun i => by
        obtain ⟨o, hL, hR⟩ := hos i
        have hlive := rel.live i
        show (osL i).isSome = (osR i).isSome
        rw [hL, hR]
        cases ha : cL.1.2 i with
        | none =>
          rw [ha] at hlive
          cases hb : cR.1.2 i with
          | none => rfl
          | some b => rw [hb] at hlive; cases hlive
        | some a =>
          rw [ha] at hlive
          cases hb : cR.1.2 i with
          | none => rw [hb] at hlive; cases hlive
          | some b => cases o <;> rfl
      scheduleL := fun i a' h => by
        obtain ⟨a, copy, ha, rfl⟩ := inL i a' h
        rw [label]
        exact (rel.scheduleL i a ha).open store copy
      scheduleR := fun i b' h => by
        obtain ⟨b, copy, hb, rfl⟩ := inR i b' h
        rw [label]
        exact (rel.scheduleR i b hb).open store copy
      registers := fun i a' b' hl hr => by
        obtain ⟨a, b, copy, ha, hb, rfl, rfl⟩ := both i a' b' hl hr
        show store _ a.pub = store _ b.pub
        rw [(rel.scheduleL i a ha).circuits, (rel.scheduleR i b hb).circuits,
          rel.registers i a b ha hb]
      hash := hh
      freshL := by
        rw [label]
        intro x hx
        exact rel.freshL x (by rw [← hsL]; exact hx)
      freshR := by
        rw [label]
        intro x hx
        exact rel.freshR x (by rw [← hsR]; exact hx)
      clear := ⟨full, hfL.mono leL, hfR.mono leR, hshift⟩
      known := fun i a' b' hl hr T _ => by
        obtain ⟨a, b, copy, _, _, rfl, rfl⟩ := both i a' b' hl hr
        exact same T a b copy copy
      lackedL := fun i j a' b' hi hj T _ _ _ => by
        obtain ⟨a, ca, _, rfl⟩ := inL i a' hi
        obtain ⟨b, cb, _, rfl⟩ := inL j b' hj
        exact same T a b ca cb
      lackedR := fun i j a' b' hi hj T _ _ _ => by
        obtain ⟨a, ca, _, rfl⟩ := inR i a' hi
        obtain ⟨b, cb, _, rfl⟩ := inR j b' hj
        exact same T a b ca cb
      deviations := fun _ _ k g => by
        show deviation R.D osL k g = deviation R.D osR k g
        rw [dev osL cL.1.2 inL, dev osR cR.1.2 inR]
      correct := ⟨cs', hcs'.mono leL, fun ok => by
        obtain ⟨hc, hw, hsw⟩ := clearStep_open real hstep ok
        refine ⟨by rw [hc]; rfl, ?_, ?_⟩
        · rw [hw]
          exact correct osL cL.1.2 inL _
        · rw [hsw]
          exact correct osR cR.1.2 inR _⟩
      rerandomized := fun h => by simp at h
      checked := fun h => by simp at h
      cleanChecked := fun h => by simp at h
      views := views_empty _
        (fun i a' h => by obtain ⟨a, copy, _, rfl⟩ := inL i a' h; rfl)
        (fun i a' h => by obtain ⟨a, copy, _, rfl⟩ := inR i a' h; rfl)
      recordedL := RecordedCopies.open store inL
      recordedR := RecordedCopies.open store inR
      tailsR := TuplesTail.of_nil fun i a' h => by obtain ⟨a, copy, _, rfl⟩ := inR i a' h; rfl }

end Relation

/-! ## The round of `open` in the two runs -/

section Round

variable [indexDecEq : DecidableEq ι] [sampleRange : ∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E]
  (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)

/-- The local steps of `open` before the round at a state. -/
def openLoc (hash : Hash C (OracleComp (unifSpec + hs))) (em : Option (Emulation C))
    (a : ExecState C P) : OracleComp (unifSpec + hs) (List Seed) :=
  openDigests hash K a.ctx.self (openedShares em a) a.pending.2

/-- The outbox of `open` at a state. -/
def openOutOf (em : Option (Emulation C)) (a : ExecState C P) : List Seed → Mail C E :=
  openOut K a.ctx.self (openedShares em a) a.pending.2

/-- The last steps of `open` at a state. -/
def openPost (hash : Hash C (OracleComp (unifSpec + hs))) (em : Option (Emulation C))
    (store : List (List Bit) → P → P) (a : ExecState C P) (_ : List Seed) (inbox : Mail C E) :
    OracleComp (unifSpec + hs) (Option (ExecState C P)) :=
  (fun copyDigests =>
      if openOk K a.ctx.self inbox copyDigests then
        some (openState a store (openCopy K a.ctx.self (openedShares em a) a.pending.2 inbox))
      else none) <$>
    openCheck hash a.ctx.self (openCopy K a.ctx.self (openedShares em a) a.pending.2 inbox)
      a.pending.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `open` at one operator is a program of one round, with the named steps. -/
theorem exec_open' (hash : Hash C (OracleComp (unifSpec + hs))) (mode : ReshareMode)
    (em : Option (Emulation C)) (store : List (List Bit) → P → P) (a : ExecState C P) :
    (Program.exec hash K mode em ([.open store] : Program P)).runFrom a =
      oneRound (openLoc K hash em a) (openOutOf K em a) (openPost K hash em store a) :=
  exec_open hash K mode em store a

/-- After a passing check, the two runs agree on the operator, length, hashes, outbox and
received copies. -/
private theorem Related.open_same (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    (hst : s.stage = .checked) {i : C.Party} {a b : ExecState C P} (ha : cL.1.2 i = some a)
    (hb : cR.1.2 i = some b) :
    a.ctx.self = i ∧ b.ctx.self = i ∧ a.pending.2 = b.pending.2 ∧
      openLoc K (hiddenHash real R.D) none a =
        Dkg.liftStreams (C := C) (openDigests real K i
          (openedShares (some ⟨R.D, R.shifts⟩) b) b.pending.2) ∧
      openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) b =
        Dkg.liftStreams (C := C) (openDigests real K i
          (openedShares (some ⟨R.D, R.shifts⟩) b) b.pending.2) ∧
      openOutOf (E := E) K none a = openOutOf K (some ⟨R.D, R.shifts⟩) b ∧
      openCopy (E := E) K i (openedShares none a) a.pending.2 =
        openCopy K i (openedShares (some ⟨R.D, R.shifts⟩) b) b.pending.2 := by
  have sa : a.ctx.self = i := by rw [(rel.scheduleL i a ha).1]; rfl
  have sb : b.ctx.self = i := by rw [(rel.scheduleR i b hb).1]; rfl
  have width : a.pending.2 = b.pending.2 := by
    rw [(rel.scheduleL i a ha).2.2.2.2.2.1, (rel.scheduleR i b hb).2.2.2.2.2.1]
  obtain ⟨d, o, c⟩ := openPieces_congr (hiddenHash real R.D) K i (E := E) b.pending.2
    (rel.opened real R hst ha hb)
  refine ⟨sa, sb, width, ?_, ?_, ?_, ?_⟩
  · unfold openLoc
    rw [sa, width, d, openDigests_hiddenHash]
  · unfold openLoc
    rw [sb, openDigests_hiddenHash]
  · unfold openOutOf
    rw [sa, sb, width, o]
  · rw [width, c]

/-- Both runs extend the same hash cache and preserve their respective stream caches during
opening. -/
private def SameCalls {σ : Type} (cL cR : Cut C P (World hs C) σ) (wL wR : World hs C) : Prop :=
  wL.1 = wR.1 ∧ wL.2 = cL.2.2 ∧ wR.2 = cR.2.2 ∧ cL.2.1 ≤ wL.1

/-- Live honest operators compute equal hashes in both runs. Other operators have no local
result. -/
private theorem openLocal_transports (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    (store : List (List Bit) → P → P) {cL cR : Cut C P (World hs C) σ}
    (rel : Related real R pre s cL cR) (hst : s.stage = .checked) (i : C.Party)
    (wL wR : World hs C) (hJ : SameCalls cL cR wL wR) :
    Transports 0
      (fun a b : Option (List Seed) × World hs C =>
        (a.1 = b.1 ∧ (a.1 = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none))) ∧ SameCalls cL cR a.2 b.2)
      ((roundLocal worldRoles R.D (cutRound (openLoc K (hiddenHash real R.D) none)
        (openOutOf (E := E) K none) (openPost K (hiddenHash real R.D) none store) cL.1.2).1 i).run wL)
      ((roundLocal worldRoles R.D (cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
        (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
        (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).1 i).run wR) := by
  obtain ⟨h1, h2, h3, h4⟩ := hJ
  unfold roundLocal cutRound
  by_cases hi : i ∈ R.D.1
  · simp only [hi, ite_true, StateT.run_pure]
    exact transports_pure _ _ _ ⟨⟨rfl, by simp ⟩, h1, h2, h3, h4⟩
  · simp only [hi, ite_false]
    have hlive := rel.live i
    cases ha : cL.1.2 i with
    | none =>
      rw [ha] at hlive
      cases hb : cR.1.2 i with
      | none =>
        simp only [Option.map_none, StateT.run_pure]
        exact transports_pure _ _ _ ⟨⟨rfl, by simp⟩, h1, h2, h3, h4⟩
      | some b => rw [hb] at hlive; cases hlive
    | some a =>
      rw [ha] at hlive
      cases hb : cR.1.2 i with
      | none => rw [hb] at hlive; cases hlive
      | some b =>
        obtain ⟨_, _, _, eL, eR, _, _⟩ := rel.open_same real K R hst ha hb
        simp only [Option.map_some, eL, eR, worldRoles, StateT.run_map]
        refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
          (transports_map_map (transports_liftStreams _ wL wR h1) _ _)
        rintro x y ⟨x₀, y₀, ⟨e1, e2, e3, e4, e5⟩, rfl, rfl⟩
        exact ⟨⟨by simp [e1], by simp ⟩, e2, e3.trans h2, e4.trans h3, h4.trans e5⟩

omit [Field E] [Algebra Bit E] in
/-- The outbox of an operator with a state, in the steps of a cut. -/
theorem cutRound_out
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] {ρ : Type} (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ExecState C P → ρ → Mail C E)
    (post : ExecState C P → ρ → Mail C E →
      OracleComp (unifSpec + StreamWorld hs C) (Option (ExecState C P)))
    {st : C.Party → Option (ExecState C P)} {k : C.Party} {a : ExecState C P}
    (h : st k = some a) (r : ρ) : (cutRound loc out post st).2.1 k r = out a r := by
  simp [cutRound, h]

omit [Field E] [Algebra Bit E] in
/-- The last steps of an operator with a state, in the steps of a cut. -/
theorem cutRound_post
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] {ρ : Type} (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ExecState C P → ρ → Mail C E)
    (post : ExecState C P → ρ → Mail C E →
      OracleComp (unifSpec + StreamWorld hs C) (Option (ExecState C P)))
    {st : C.Party → Option (ExecState C P)} {k : C.Party} {a : ExecState C P}
    (h : st k = some a) (r : ρ) (inbox : Mail C E) :
    (cutRound loc out post st).2.2 k r inbox = post a r inbox := by
  simp [cutRound, h]

/-- The outbox of each operator with a result of its local steps is the same in the two runs. -/
private theorem openOut_same (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    (store : List (List Bit) → P → P) {cL cR : Cut C P (World hs C) σ}
    (rel : Related real R pre s cL cR) (hst : s.stage = .checked)
    (rs : C.Party → Option (List Seed))
    (hrs : ∀ i, rs i = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none)) (k : C.Party) (r : List Seed)
    (hr : rs k = some r) :
    (cutRound (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real R.D) none store) cL.1.2).2.1 k r =
      (cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
        (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
        (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).2.1 k r := by
  have alive : ¬ (k ∈ R.D.1 ∨ cL.1.2 k = none) := fun h => by
    rw [(hrs k).2 h] at hr
    cases hr
  have hlive := rel.live k
  cases ha : cL.1.2 k with
  | none => exact absurd (Or.inr ha) alive
  | some a =>
    rw [ha] at hlive
    cases hb : cR.1.2 k with
    | none => rw [hb] at hlive; cases hlive
    | some b =>
      obtain ⟨_, _, _, _, _, o, _⟩ := rel.open_same real K R hst ha hb
      rw [cutRound_out _ _ _ ha, cutRound_out _ _ _ hb, o]

/-- An operator opens the same copies or aborts in both runs. -/
private theorem openFinish_transports (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    (store : List (List Bit) → P → P) {cL cR : Cut C P (World hs C) σ}
    (rel : Related real R pre s cL cR) (hst : s.stage = .checked)
    (rs : C.Party → Option (List Seed))
    (hrs : ∀ i, rs i = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none))
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) (wL wR : World hs C)
    (hJ : SameCalls cL cR wL wR) :
    Transports 0
      (fun x y : Option (ExecState C P) × World hs C =>
        (∃ o : Option (Shares C Bit),
          x.1 = (cL.1.2 j).bind (fun a => o.map (openState a store)) ∧
          y.1 = (cR.1.2 j).bind (fun a => o.map (openState a store))) ∧
        SameCalls cL cR x.2 y.2)
      ((roundFinish worldRoles R.D (cutRound (openLoc K (hiddenHash real R.D) none)
          (openOutOf (E := E) K none) (openPost K (hiddenHash real R.D) none store) cL.1.2).2.2 j
        (roundInbox R.D sent (fun k => roundStep
          ((cutRound (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
            (openPost K (hiddenHash real R.D) none store) cL.1.2).2.1 k)
          ((cutRound (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
            (openPost K (hiddenHash real R.D) none store) cL.1.2).2.2 k) (rs k)) j) (rs j)).run wL)
      ((roundFinish worldRoles R.D (cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
          (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
          (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).2.2 j
        (roundInbox R.D sent (fun k => roundStep
          ((cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
            (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
            (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).2.1 k)
          ((cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
            (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
            (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).2.2 k) (rs k)) j)
        (rs j)).run wR) := by
  obtain ⟨h1, h2, h3, h4⟩ := hJ
  have none' : ∀ x : Option (ExecState C P),
      (none : Option (ExecState C P)) =
        x.bind (fun a => (none : Option (Shares C Bit)).map (openState a store)) := by
    intro x
    cases x <;> rfl
  have inbox : roundInbox R.D sent (fun k => roundStep
        ((cutRound (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
          (openPost K (hiddenHash real R.D) none store) cL.1.2).2.1 k)
        ((cutRound (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
          (openPost K (hiddenHash real R.D) none store) cL.1.2).2.2 k) (rs k)) j =
      roundInbox R.D sent (fun k => roundStep
        ((cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
          (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
          (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).2.1 k)
        ((cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
          (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
          (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).2.2 k) (rs k)) j := by
    funext k
    unfold roundInbox
    by_cases hk : k ∈ R.D.1
    · simp only [hk, ite_true]
    · simp only [hk, ite_false]
      cases hr : rs k with
      | none => rfl
      | some r =>
        show (cutRound _ _ _ cL.1.2).2.1 k r j = (cutRound _ _ _ cR.1.2).2.1 k r j
        rw [openOut_same real K R store rel hst rs hrs k r hr]
  rw [inbox]
  generalize roundInbox R.D sent _ j = mail
  unfold roundFinish
  cases hr : rs j with
  | none =>
    simp only [StateT.run_pure]
    exact transports_pure _ _ _ ⟨⟨none, none' _, none' _⟩, h1, h2, h3, h4⟩
  | some r =>
    by_cases hj : j ∈ R.D.1
    · simp only [hj, ite_true, StateT.run_pure]
      exact transports_pure _ _ _ ⟨⟨none, none' _, none' _⟩, h1, h2, h3, h4⟩
    · simp only [hj, ite_false]
      by_cases abort : (C.parties.any fun k => Msg.isAbort (mail k)) = true
      · simp only [abort, ite_true, StateT.run_pure]
        exact transports_pure _ _ _ ⟨⟨none, none' _, none' _⟩, h1, h2, h3, h4⟩
      · simp only [abort, Bool.false_eq_true, ite_false]
        have alive : ¬ (j ∈ R.D.1 ∨ cL.1.2 j = none) := fun h => by
          rw [(hrs j).2 h] at hr
          cases hr
        have hlive := rel.live j
        cases ha : cL.1.2 j with
        | none => exact absurd (Or.inr ha) alive
        | some a =>
          rw [ha] at hlive
          cases hb : cR.1.2 j with
          | none => rw [hb] at hlive; cases hlive
          | some b =>
            obtain ⟨sa, sb, width, _, _, _, copy⟩ := rel.open_same real K R hst ha hb
            have postL : (cutRound (openLoc K (hiddenHash real R.D) none)
                (openOutOf (E := E) K none) (openPost K (hiddenHash real R.D) none store)
                cL.1.2).2.2 j r mail =
                (fun cd => if openOk K j mail cd then
                    some (openState a store (openCopy K j
                      (openedShares (some ⟨R.D, R.shifts⟩) b) b.pending.2 mail))
                  else none) <$>
                  Dkg.liftStreams (C := C) (openCheck real j (openCopy K j
                    (openedShares (some ⟨R.D, R.shifts⟩) b) b.pending.2 mail) b.pending.2) := by
              rw [cutRound_post _ _ _ ha, openPost, sa, copy, width, openCheck_hiddenHash]
            have postR : (cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
                (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
                (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store)
                cR.1.2).2.2 j r mail =
                (fun cd => if openOk K j mail cd then
                    some (openState b store (openCopy K j
                      (openedShares (some ⟨R.D, R.shifts⟩) b) b.pending.2 mail))
                  else none) <$>
                  Dkg.liftStreams (C := C) (openCheck real j (openCopy K j
                    (openedShares (some ⟨R.D, R.shifts⟩) b) b.pending.2 mail) b.pending.2) := by
              rw [cutRound_post _ _ _ hb, openPost, sb, openCheck_hiddenHash]
            rw [postL, postR]
            simp only [worldRoles, simulateQ_map, StateT.run_map]
            refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
              (transports_map_map (transports_liftStreams _ wL wR h1) _ _)
            rintro x y ⟨x₀, y₀, ⟨e1, e2, e3, e4, e5⟩, rfl, rfl⟩
            refine ⟨⟨if openOk K j mail x₀.1 then some (openCopy K j
              (openedShares (some ⟨R.D, R.shifts⟩) b) b.pending.2 mail) else none, ?_, ?_⟩,
              e2, e3.trans h2, e4.trans h3, h4.trans e5⟩
            · show _ = (some a).bind _
              split_ifs <;> rfl
            · show _ = (some b).bind _
              rw [← e1]
              split_ifs <;> rfl

/-- Equal local results give equal messages to the adversary before operators finish the round.
-/
private theorem openRest_transports (R : Run C P) {pre : Program P} {s : Sym}
    (store : List (List Bit) → P → P) (net₀ : NetAdversary hs C E)
    {cL cR : Cut C P (World hs C) net₀.State} (hsym : pre.symFrom Sym.start = some s)
    (hst : s.stage = .checked) (path : pre ++ [.open store] <+: R.program)
    (rel : Related real R pre s cL cR) (rs : C.Party → Option (List Seed))
    (hrs : ∀ i, rs i = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none)) (wL wR : World hs C)
    (hJ : SameCalls cL cR wL wR) :
    Transports 0 (R.Rel real net₀.State (pre ++ [.open store]))
      ((roundRest R.D (liftNet net₀) (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real R.D) none store) cL.1.1 cL.1.2 rs).run wL)
      ((roundRest R.D (liftNet net₀) (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
        (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
        (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.1 cR.1.2 rs).run wR) := by
  have next : Instr.next s (.open store : Instr P) =
      some { s with stage := .idle, blocks := [], layers := 0, batches := s.batches + 1 } := by
    simp [Instr.next, hst]
  have done : ∀ (state : net₀.State) (osL osR : C.Party → Option (ExecState C P))
      (wL' wR' : World hs C),
      (∀ j, ∃ o : Option (Shares C Bit),
        osL j = (cL.1.2 j).bind (fun a => o.map (openState a store)) ∧
        osR j = (cR.1.2 j).bind (fun a => o.map (openState a store))) →
      SameCalls cL cR wL' wR' →
      R.Rel real net₀.State (pre ++ [.open store]) ((state, osL), wL') ((state, osR), wR') :=
    fun state osL osR wL' wR' hos hJ' => ⟨_, symFrom_append_single hsym next,
      rel.open real R store hsym hst path state osL osR hos wL' wR' hJ'.1 hJ'.2.1 hJ'.2.2.1
        hJ'.2.2.2⟩
  unfold roundRest
  by_cases dead : ∀ i, i ∉ R.D.1 → rs i = none
  · rw [ite_eq_left dead, ite_eq_left dead, ← rel.adversary]
    simp only [StateT.run_pure]
    exact transports_pure _ _ _ (done _ _ _ wL wR (fun j =>
      ⟨none, by cases cL.1.2 j <;> rfl, by cases cR.1.2 j <;> rfl⟩) hJ)
  · rw [ite_eq_right dead, ite_eq_right dead]
    have msgs : roundMessages R.D (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real R.D) none store) cL.1.2 rs =
        roundMessages R.D (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
        (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
        (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2 rs := by
      funext c' i
      unfold roundMessages
      by_cases h : c' ∈ R.D.1 ∧ i ∉ R.D.1
      · simp only [h, ]
        cases hr : rs i with
        | none => rfl
        | some r =>
          show (cutRound _ _ _ cL.1.2).2.1 i r c' = (cutRound _ _ _ cR.1.2).2.1 i r c'
          rw [openOut_same real K R store rel hst rs hrs i r hr]
      · simp only [h, ite_false]
    have step := transports_bind_run (ε' := 0)
      (S := fun (a b : (net₀.State × (C.Party → Option (ExecState C P))) × World hs C) =>
        R.Rel real net₀.State (pre ++ [.open store]) a b)
      (transports_liftStreams (net₀.round cL.1.1
        (roundMessages R.D (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real R.D) none store) cL.1.2 rs)) wL wR hJ.1)
      (f := fun y => OverPermutation.sequenceFin (fun j =>
        roundFinish worldRoles R.D (cutRound (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real R.D) none store) cL.1.2).2.2 j
          (roundInbox R.D y.2 (fun k => roundStep
            ((cutRound (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real R.D) none store) cL.1.2).2.1 k)
            ((cutRound (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real R.D) none store) cL.1.2).2.2 k) (rs k)) j) (rs j)) >>=
          fun os => pure (y.1, os))
      (g := fun y => OverPermutation.sequenceFin (fun j =>
        roundFinish worldRoles R.D (cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
        (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
        (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).2.2 j
          (roundInbox R.D y.2 (fun k => roundStep
            ((cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
        (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
        (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).2.1 k)
            ((cutRound (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
        (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
        (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2).2.2 k) (rs k)) j) (rs j)) >>=
          fun os => pure (y.1, os))
      (fun a b hab => by
        obtain ⟨e1, e2, e3, e4, e5⟩ := hab
        rw [← e1]
        have hJ' : SameCalls cL cR a.2 b.2 :=
          ⟨e2, e3.trans hJ.2.1, e4.trans hJ.2.2.1, hJ.2.2.2.trans e5⟩
        have fin := transports_bind_run (ε' := 0)
          (S := fun (x y : (net₀.State × (C.Party → Option (ExecState C P))) × World hs C) =>
            R.Rel real net₀.State (pre ++ [.open store]) x y)
          (f := fun os => pure (a.1.1, os)) (g := fun os => pure (a.1.1, os))
          (transports_sequenceFin (SameCalls cL cR) _ _
            (fun j x y => ∃ o : Option (Shares C Bit),
              x = (cL.1.2 j).bind (fun a => o.map (openState a store)) ∧
              y = (cR.1.2 j).bind (fun a => o.map (openState a store)))
            (fun j wL' wR' hJ'' =>
              openFinish_transports real K R store rel hst rs hrs a.1.2 j wL' wR' hJ'')
            a.2 b.2 hJ')
          fun x y hxy => by
            simp only [StateT.run_pure]
            exact transports_pure _ _ _ (done a.1.1 x.1 y.1 x.2 y.2 hxy.1 hxy.2)
        rw [zero_add] at fin
        exact fin)
    rw [zero_add] at step
    show Transports 0 _
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) (net₀.round cL.1.1
        (roundMessages R.D (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real R.D) none store) cL.1.2 rs))) >>= _).run wL)
      ((simulateQ worldImpl (Dkg.liftStreams (C := C) (net₀.round cR.1.1
        (roundMessages R.D (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
        (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
        (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.2 rs))) >>= _).run wR)
    rw [← msgs, ← rel.adversary]
    exact step

/-- The contract of `open`, in each reshare mode. -/
theorem openContract [Fintype E] (mode : ReshareMode) : OpenContract real K mode P := by
  intro store R _ s s' pre next path hsym net admits
  obtain ⟨net₀, rfl⟩ := admits
  intro (cL : Cut C P (World hs C) net₀.State) (cR : Cut C P (World hs C) net₀.State) h fuel
    hfuel
  obtain ⟨s₀, hs₀, rel⟩ := h
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : s₀.stage = .checked ∧
      ({ s₀ with stage := Stage.idle, blocks := [], layers := 0, batches := s₀.batches + 1 } :
        Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  have one : 1 ≤ fuel := by
    have h := hfuel
    simp only [Program.rounds, Program.sumFrom, Instr.rounds, next] at h
    simpa using h
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  show Transports 0 (R.Rel real net₀.State (pre ++ [.open store]))
    (phase worldRoles R.D (liftNet net₀) (k + 1)
      (Program.exec (hiddenHash real R.D) K mode none [.open store]) cL)
    (phase worldRoles R.D (liftNet net₀) (k + 1)
      (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) [.open store]) cR)
  rw [phase_oneRound R.D (liftNet net₀) k _ _ _ _
      (exec_open' K (hiddenHash real R.D) mode none store) cL,
    phase_oneRound R.D (liftNet net₀) k _ _ _ _
      (exec_open' K (hiddenHash real R.D) mode (some ⟨R.D, R.shifts⟩) store) cR]
  unfold roundForm
  have seq := transports_sequenceFin (SameCalls cL cR) _ _
    (fun i (a b : Option (List Seed)) => a = b ∧ (a = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none)))
    (fun i wL wR hJ => openLocal_transports real K R store rel hst i wL wR hJ)
    cL.2 cR.2 ⟨rel.hash, rfl, rfl, le_rfl⟩
  have all := transports_bind_run (ε' := 0)
    (S := fun (a b : (net₀.State × (C.Party → Option (ExecState C P))) × World hs C) =>
      R.Rel real net₀.State (pre ++ [.open store]) a b)
    seq
    (f := roundRest R.D (liftNet net₀) (openLoc K (hiddenHash real R.D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real R.D) none store) cL.1.1 cL.1.2)
    (g := roundRest R.D (liftNet net₀) (openLoc K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩))
        (openOutOf (E := E) K (some ⟨R.D, R.shifts⟩))
        (openPost K (hiddenHash real R.D) (some ⟨R.D, R.shifts⟩) store) cR.1.1 cR.1.2)
    (fun a b hab => by
      have e : b.1 = a.1 := (funext fun i => (hab.1 i).1).symm
      rw [e]
      exact openRest_transports real K R store net₀ hs₀ hst path rel a.1
        (fun i => (hab.1 i).2) a.2 b.2 hab.2)
  rw [zero_add] at all
  exact all

end Round

end ThresholdLeanXmss.Mpc

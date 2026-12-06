module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckBack
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckClear
public import ThresholdLeanXmssDkg.Proofs.Mpc.TreeFacts

/-!
# The relation after the check

The shift of the batch at a check is the sum of the two clear output sharings of the prefix.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

section Shift

variable (real : Hash C (OracleComp (unifSpec + hs)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `check` keeps the clear evaluation. -/
theorem clearStep_check (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) (cs : ClearState P) :
    Instr.clearStep hash seeds second cs (.check : Instr P) = pure cs := by
  unfold Instr.clearStep
  split <;> simp [Instr.clear]

/-- After a check, the next instruction of a well-formed program is `open`. -/
private theorem open_after_check (R : Run C P) (proper : R.Proper) {pre rest : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) (hst : s.stage = .rerandomized)
    (hrest : pre ++ [.check] ++ rest = R.program) :
    ∃ store rest', rest = .open store :: rest' := by
  have wf := proper.2.1
  unfold Program.wellFormed Program.wellFormedFrom at wf
  rw [← hrest, Program.symFrom_append, Program.symFrom_append, hsym] at wf
  simp only [Option.bind_some, Program.symFrom, Instr.next, hst, ite_true] at wf
  cases rest with
  | nil => simp [Program.symFrom] at wf
  | cons i rest' =>
    cases i with
    | «open» store => exact ⟨store, rest', rfl⟩
    | _ => simp [Program.symFrom, Instr.next] at wf

/-- At a check, the clear evaluation of the prefix has no abort, two output sharings of one
length, and the shift of the batch is their sum. -/
private theorem shift_at_check (R : Run C P) (proper : R.Proper) {pre : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) (hst : s.stage = .rerandomized)
    (path : pre ++ [.check] <+: R.program) {σ : Type} {cL cR : Cut C P (World hs C) σ}
    (rel : Related real R pre s cL cR) {cs : ClearState P}
    (hcs : Settled cL.2 (R.clear real pre) cs) :
    cs.failed = false ∧ cs.pending.1.length = cs.pending.2.length ∧
      R.shifts.getD s.batches [] = List.zipWith (· + ·) cs.pending.1 cs.pending.2 := by
  obtain ⟨full, hfL, -, h3⟩ := rel.clear
  obtain ⟨rest, hrest⟩ := path
  obtain ⟨store, rest', rfl⟩ := open_after_check R proper hsym hst hrest
  have last : (pre ++ Instr.check :: (Instr.open store :: rest')).publicLast = true := by
    have := proper.2.2.1
    rw [← hrest, List.append_assoc, List.singleton_append] at this
    exact this
  have ok := (clear_shape real R pre Sym.start s (ClearState.start R.pub) cs hcs hsym rfl).1
    (noPublic_of_path pre _ _ (fun step h => by cases h) last)
  obtain ⟨-, len, count⟩ := clearFrom_openings_length (hiddenHash real R.D).toHash R.dealing.seed
    R.emuSeeds pre Sym.start s (ClearState.start R.pub) cs hcs hsym ok rfl
  simp only [ClearState.start, List.length_nil, Sym.start, add_zero, zero_add] at count
  have e : R.clear real R.program = R.clear real (pre ++ [Instr.check]) >>= fun cs =>
      Program.clearFrom (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds)
        (Instr.open store :: rest') cs := by
    rw [← hrest]
    simp [Run.clear, Program.clearFrom, List.foldlM_append]
  rw [e] at hfL
  obtain ⟨cs₂, h1, h2⟩ := hfL.bind_inv
  rw [Run.clear_append] at h1
  obtain ⟨cs₃, h0, hstep⟩ := h1.bind_inv
  obtain rfl := Settled.unique h0 hcs
  rw [clearStep_check] at hstep
  obtain rfl := Settled.unique hstep (Settled.of_pure _ _)
  simp only [Program.clearFrom, List.foldlM_cons] at h2
  obtain ⟨cs₄, h4, h5⟩ := h2.bind_inv
  unfold Instr.clearStep at h4
  simp only [ok, Bool.false_eq_true, ↓reduceIte, Instr.clear, pure_bind] at h4
  obtain rfl := Settled.unique h4 (Settled.of_pure _ _)
  have pre' := clearFrom_openings_prefix (hiddenHash real R.D).toHash R.dealing.seed R.emuSeeds
    rest' _ full h5
  obtain ⟨tail, htail⟩ := pre'
  refine ⟨ok, len, ?_⟩
  rw [h3, ← htail]
  simp [count]

end Shift

section Clean

variable [Field E] [Algebra Bit E] (K : Constants C E) (R : Run C P) (N : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two prefixes of one list with one length are equal. -/
theorem prefix_eq_of_length {α : Type} {l₁ l₂ l : List α} (h₁ : l₁ <+: l) (h₂ : l₂ <+: l)
    (len : l₁.length = l₂.length) : l₁ = l₂ := by
  rw [List.prefix_iff_eq_take.1 h₁, List.prefix_iff_eq_take.1 h₂, len]

/-- `SplitFree` of the real run gives `SplitFree` of the emulated run. -/
private theorem splitFree_right (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P} {s : Sym} {σ ρ : Type} {st : ρ → ExecState C P}
    {run : ρ → RunState C} {label bound : ℕ} {cL₀ cR₀ : Cut C P (World hs C) σ}
    {xL xR : (σ × (C.Party → Option ρ)) × World hs C}
    (frame : CheckFrame real R pre s st run label bound cL₀ cR₀ xL xR) (h : SplitFree R st xL) :
    SplitFree R st xR := fun allR => by
  have allL : ∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome := fun i hi => by
    rw [frame.live i]
    exact allR i hi
  have nL : NoSplit cL₀.1.2 := by
    rw [states_eq_of_live R st cL₀ xL (fun i hi => (frame.before.corrupt i hi).1) frame.stateL allL]
    exact h allL
  have nR := noSplit_right R real frame.before nL
  rwa [states_eq_of_live R st cR₀ xR (fun i hi => (frame.before.corrupt i hi).2) frame.stateR allR]
    at nR

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- If an operator survives the back of the tail, every honest operator was live after the front.
This rules out a split before the check. The product test rules out a nonzero additive error. -/
private theorem back_clean (net₀ : NetAdversary hs C E) (c₀ : Cut C P (World hs C) net₀.State)
    (f : FrontCut C P E (World hs C) net₀.State)
    (sent : Option (C.Party → C.Party → Option (Msg E)))
    (corrupt₀ : ∀ i ∈ R.D.1, c₀.1.2 i = none)
    (state : ∀ i e, f.1.2 i = some e → c₀.1.2 i = some e.1.1)
    (self : ∀ i e, f.1.2 i = some e → e.1.1.ctx.self = i)
    (coins : FrontCoins R f) (split : SplitFree R (fun e : FrontEntry C P E => e.1.1) f)
    (sound : FrontSound K R c₀ f) {j : C.Party} {a : ExecState C P}
    (live : backState K R.D (testCut R.D (liftNet net₀) f).1.2 sent j = some a) :
    Clean R.D c₀.1.2 := by
  cases sent with
  | none => simp [backState] at live
  | some sent => ?_
  obtain ⟨hj, all2, ej, htj, hopen⟩ := pureState_some R.D live
  have entry : ∀ k, k ∉ R.D.1 → ∃ ek, f.1.2 k = some ek ∧
      (testCut R.D (liftNet net₀) f).1.2 k = some ek := by
    intro k hk
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (all2 k hk)
    exact ⟨x, (testCut_some R.D (liftNet net₀) hx).2.1, hx⟩
  have allF : ∀ k, k ∉ R.D.1 → (f.1.2 k).isSome := fun k hk => by
    obtain ⟨ek, hek, -⟩ := entry k hk
    rw [hek]
    rfl
  have allLive : AllLive R.D c₀.1.2 := fun i hi => by
    obtain ⟨ei, hei, -⟩ := entry i hi
    rw [state i ei hei]
    rfl
  have noSplit : NoSplit c₀.1.2 := by
    rw [states_eq_of_live R (fun e : FrontEntry C P E => e.1.1) c₀ f corrupt₀ state allF]
    exact split allF
  have hej : f.1.2 j = some ej := (testCut_some R.D (liftNet net₀) htj).2.1
  obtain ⟨last, hlast⟩ := coins allF
  refine ⟨allLive, supplied_of_live allLive, noSplit, ?_⟩
  by_contra bad
  push Not at bad
  obtain ⟨-, -, c0, c1⟩ := testCut_some R.D (liftNet net₀) htj
  have r0 : last.getD 0 0 ≠ 0 := by rw [← hlast j ej hej]; exact c0
  have r1 : last.getD 0 0 ≠ 1 := by rw [← hlast j ej hej]; exact c1
  obtain ⟨k, g, hkg⟩ := bad
  have ne := sound allF allLive noSplit ⟨k, g, hkg⟩ last hlast r0 r1
  unfold openNext at hopen
  split_ifs at hopen with test
  obtain ⟨hok, prod⟩ := test
  let v : C.Party → ℕ → E := fun k g => ((f.1.2 k).map fun z => tailOpened z g).getD 0
  have vj : v ej.1.1.ctx.self = tailOpened ej := by
    funext g
    simp [v, self j ej hej, hej]
  have hin : ∀ k, k ∉ R.D.1 → k ≠ ej.1.1.ctx.self →
      pureInbox R.D openOutAt (testCut R.D (liftNet net₀) f).1.2 sent j k =
        some (.elements (vector 3 (v k))) := by
    intro k hk hne
    obtain ⟨ek, hek, hxk⟩ := entry k hk
    have hjk : j ≠ k := by rw [← self j ej hej]; exact Ne.symm hne
    simp only [pureInbox, hk, ite_false, hxk, openOutAt, openShOut, self k ek hek, hjk]
    simp [v, hek]
  have value : ∀ g < 3, openShValue K ej.1.1.ctx (tailOpened ej)
      (pureInbox R.D openOutAt (testCut R.D (liftNet net₀) f).1.2 sent j) g =
      honestValue K R (fun i => (f.1.2 i).map fun z => tailOpened z g) := by
    intro g hg
    have := openShValue_eq_interpolate K R ej.1.1.ctx v 3 _ hin (vj ▸ hok) g hg
    rw [vj] at this
    exact this
  rw [value 0 (by norm_num), value 1 (by norm_num), value 2 (by norm_num)] at prod
  exact ne prod

end Clean

section Back

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The check keeps the counts of the tuples. -/
private theorem Sym.tupleCounts_check {s : Sym} (hst : s.stage = .rerandomized) :
    ({ s with stage := .checked } : Sym).tupleCounts = s.tupleCounts := by
  simp [Sym.tupleCounts, Sym.circuits, hst]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The check preserves the schedule because it changes only the run state. -/
theorem Scheduled.check {s : Sym} {label label' : ℕ} {ctx : Context C} {a : ExecState C P}
    (h : Scheduled s label ctx a) (hst : s.stage = .rerandomized) (run : RunState C)
    (hl : run.label = label') (ht : run.tag = a.run.tag) :
    Scheduled { s with stage := .checked } label' ctx { a with run := run } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10⟩ := h
  have width : ({ s with stage := .checked } : Sym).pendingWidth = s.pendingWidth := by
    simp [Sym.pendingWidth, Sym.circuits, hst]
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, hl, ht.trans h9, h10⟩
  · rw [Sym.tupleCounts_check hst]
    exact h5
  · rw [width]
    exact h6
  · rw [width]
    exact h7

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Equal copies stay equal with new run states that have equal views. -/
theorem SameAt.withRun {T : C.Term} {a b : ExecState C P} (h : SameAt T a b) {r r' : RunState C}
    (hh : r.history T = r'.history T) : SameAt T { a with run := r } { b with run := r' } :=
  ⟨h.1, h.2.1, h.2.2.1, hh⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The additive errors do not read the run state. -/
theorem deviation_withRun (D : Coalition C) {st st₀ : C.Party → Option (ExecState C P)}
    (live : AllLive D st)
    (hz : ∀ i a, st i = some a → ∃ a₀ r, st₀ i = some a₀ ∧ a = { a₀ with run := r }) (k g : ℕ) :
    deviation D st k g = deviation D st₀ k g := by
  unfold deviation
  rw [total_withRun D live hz _ fun _ _ => rfl, total_withRun D live hz _ fun _ _ => rfl,
    total_withRun D live hz _ fun _ _ => rfl]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The clause `Correct` does not read the run state. -/
theorem Correct.withRun (D : Coalition C) {st st₀ : C.Party → Option (ExecState C P)}
    (hz : ∀ i a, st i = some a → ∃ a₀ r, st₀ i = some a₀ ∧ a = { a₀ with run := r })
    (clean : Clean D st → Clean D st₀) {s s' : Sym} (hb : s'.blocks = s.blocks)
    (hstage : s'.stage = .selected ∨ s'.stage = .rerandomized ∨ s'.stage = .checked →
      s.stage = .selected ∨ s.stage = .rerandomized ∨ s.stage = .checked)
    {wires : List (List Bit)} {pending : List Bit} (h : Correct D st₀ s wires pending) :
    Correct D st s' wires pending := by
  intro cl
  obtain ⟨hw, hp, hl, hk⟩ := h (clean cl)
  refine ⟨fun k w => (total_withRun D cl.1 hz _ fun _ _ => rfl).trans (hw k w),
    fun hs g => (total_withRun D cl.1 hz _ fun _ _ => rfl).trans (hp (hstage hs) g),
    by rw [hb]; exact hl, fun k T a hk' ha => ?_⟩
  obtain ⟨i, hi⟩ := supplier_some D T
  rw [hi, Option.bind_some] at ha
  obtain ⟨a₀, r, ha₀, rfl⟩ := hz i a ha
  exact hk k T a₀ (by rw [← hb]; exact hk') (by rw [hi, Option.bind_some]; exact ha₀)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The sum of two lists of one length, at one position. -/
private theorem zipWith_add_getD : ∀ (l₁ l₂ : List Bit), l₁.length = l₂.length → ∀ g : ℕ,
    (List.zipWith (· + ·) l₁ l₂).getD g 0 = l₁.getD g 0 + l₂.getD g 0
  | [], [], _, g => by simp
  | x :: l₁, y :: l₂, len, g => by
    cases g with
    | zero => simp
    | succ g => simpa using zipWith_add_getD l₁ l₂ (by simpa using len) g

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two inboxes of one round are equal when the same honest operators are live and send the same
messages. -/
private theorem pureInbox_congr {ρ₀ ρ₁ : Type} (D : Coalition C) (outL : ρ₀ → Mail C E)
    (outR : ρ₁ → Mail C E) (stL : C.Party → Option ρ₀) (stR : C.Party → Option ρ₁)
    (sent : C.Party → C.Party → Option (Msg E))
    (live : ∀ k, k ∉ D.1 → (stL k).isSome = (stR k).isSome)
    (out : ∀ k a b, k ∉ D.1 → stL k = some a → stR k = some b → outL a = outR b) :
    pureInbox D outL stL sent = pureInbox D outR stR sent := by
  funext j k
  unfold pureInbox
  by_cases hk : k ∈ D.1
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hl := live k hk
    cases ha : stL k <;> cases hb : stR k
    · rfl
    · simp [ha, hb] at hl
    · simp [ha, hb] at hl
    · exact congrFun (out k _ _ hk ha hb) j

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
  (R : Run C P)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The test of the last `OpenSh` reads only the operator and the opened values. -/
private theorem openNext_isSome_congr {z z' : FrontEntry C P E} (inbox : Mail C E)
    (self : z.1.1.ctx.self = z'.1.1.ctx.self) (opened : tailOpened z = tailOpened z') :
    (openNext K z inbox).isSome = (openNext K z' inbox).isSome := by
  unfold openNext openShOk openShValue openShShare
  simp only [self, opened]
  split_ifs <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A live operator after the back has its entry after the front, with the run state of the front. -/
private theorem backState_some (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)
    {f : FrontCut C P E (World hs C) net.State}
    {sent : Option (C.Party → C.Party → Option (Msg E))} {j : C.Party} {a : ExecState C P}
    (h : backState K D (testCut D net f).1.2 sent j = some a) :
    j ∉ D.1 ∧ ∃ e, f.1.2 j = some e ∧ a = { e.1.1 with run := e.2.2 } := by
  cases sent with
  | none => simp [backState] at h
  | some sent =>
    obtain ⟨hj, -, e1, he1, hn⟩ := pureState_some D h
    refine ⟨hj, e1, (testCut_some D net he1).2.1, ?_⟩
    unfold openNext at hn
    split_ifs at hn
    exact (Option.some.inj hn).symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- If a step appends equally many bits to each view of a term, equal views after the step have
equal prefixes. -/
private theorem RecordedCopies.extend {st₀ st : C.Party → Option (ExecState C P)}
    (h : RecordedCopies st₀)
    (hz : ∀ i a, st i = some a → ∃ a₀, st₀ i = some a₀ ∧ ∃ r, a = { a₀ with run := r } ∧
      ∀ T, a₀.run.history T <+: r.history T)
    (lengths : ∀ i j a b, st₀ i = some a → st₀ j = some b → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → (a.run.history T).length = (b.run.history T).length) :
    RecordedCopies st := fun i j a b ha hb T hi hj hh => by
  obtain ⟨a₀, ha₀, r, rfl, pa⟩ := hz i a ha
  obtain ⟨b₀, hb₀, r', rfl, pb⟩ := hz j b hb
  have old : a₀.run.history T = b₀.run.history T := by
    refine prefix_eq_of_length (pa T) ?_ (lengths i j a₀ b₀ ha₀ hb₀ T hi hj)
    rw [show r.history T = r'.history T from hh]
    exact pb T
  exact (h i j a₀ b₀ ha₀ hb₀ T hi hj old).withRun hh

/-- After the back of the check, in each run. -/
private theorem recordedCopies_check {pre : Program P} {s : Sym} (net₀ : NetAdversary hs C E)
    {fL fR : FrontCut C P E (World hs C) net₀.State}
    (hfr : FrontRel real K R pre s s.tupleBits fL fR) {zL zR : Cut C P (World hs C) net₀.State}
    (out : BackOut K R net₀ fL fR zL zR) :
    RecordedCopies zL.1.2 ∧ RecordedCopies zR.1.2 := by
  obtain ⟨cL₀, cR₀, fr, -, -, -, -, -, -⟩ := hfr
  obtain ⟨sent, -, -, -, -, -, stL, stR⟩ := out
  obtain ⟨len, -, lenL, lenR⟩ := fr.before.views
  refine ⟨fr.before.recordedL.extend (fun i a ha => ?_) fun i j a b ha hb T hi hj => by
      rw [lenL i a ha T hi, lenL j b hb T hj],
    fr.before.recordedR.extend (fun i a ha => ?_) fun i j a b ha hb T hi hj => by
      rw [lenR i a ha T hi, lenR j b hb T hj]⟩
  · obtain ⟨-, e, he, rfl⟩ := backState_some K R.D (liftNet net₀)
      ((congrFun stL i).symm.trans ha)
    exact ⟨e.1.1, fr.stateL i e he, e.2.2, rfl, (fr.runL i e he).2.2⟩
  · obtain ⟨-, e, he, rfl⟩ := backState_some K R.D (liftNet net₀)
      ((congrFun stR i).symm.trans ha)
    exact ⟨e.1.1, fr.stateR i e he, e.2.2, rfl, (fr.runR i e he).2.2⟩

/-- The relation after the check, from the result of the back of the tail on two cuts with
`FrontRel`. -/
private theorem Related.check (proper : R.Proper) {pre : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) (hst : s.stage = .rerandomized)
    (path : pre ++ [.check] <+: R.program) (net₀ : NetAdversary hs C E)
    {fL fR : FrontCut C P E (World hs C) net₀.State}
    (hfr : FrontRel real K R pre s s.tupleBits fL fR)
    (split : SplitFree R (fun e : FrontEntry C P E => e.1.1) fL)
    {zL zR : Cut C P (World hs C) net₀.State} (out : BackOut K R net₀ fL fR zL zR) :
    Related real R (pre ++ [.check]) { s with stage := .checked } zL zR := by
  have recorded := recordedCopies_check real K R net₀ hfr out
  obtain ⟨tLive, openEq⟩ := back_facts real K R pre s s.tupleBits net₀ fL fR hfr
  obtain ⟨cL₀, cR₀, fr, -, coinsL, coinsR, opened, soundL, soundR⟩ := hfr
  have splitR := splitFree_right R real fr split
  obtain ⟨sent3, h, adv, hle, wL, wR, stL, stR⟩ := out
  have rel := fr.before
  have label : R.label (pre ++ [.check]) = R.label pre + (2 * halvings s.tupleBits + 4) := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels, add_assoc]
  have selfL : ∀ i e, fL.1.2 i = some e → e.1.1.ctx.self = i := fun i e he => by
    rw [(rel.scheduleL i _ (fr.stateL i e he)).1]
    rfl
  have selfR : ∀ i e, fR.1.2 i = some e → e.1.1.ctx.self = i := fun i e he => by
    rw [(rel.scheduleR i _ (fr.stateR i e he)).1]
    rfl
  have entryL : ∀ i a, zL.1.2 i = some a →
      i ∉ R.D.1 ∧ ∃ e, fL.1.2 i = some e ∧ a = { e.1.1 with run := e.2.2 } := fun i a ha =>
    backState_some K R.D (liftNet net₀) ((congrFun stL i).symm.trans ha)
  have entryR : ∀ i a, zR.1.2 i = some a →
      i ∉ R.D.1 ∧ ∃ e, fR.1.2 i = some e ∧ a = { e.1.1 with run := e.2.2 } := fun i a ha =>
    backState_some K R.D (liftNet net₀) ((congrFun stR i).symm.trans ha)
  have hzL : ∀ i a, zL.1.2 i = some a → ∃ a₀ r, cL₀.1.2 i = some a₀ ∧ a = { a₀ with run := r } :=
    fun i a ha => by
      obtain ⟨-, e, he, rfl⟩ := entryL i a ha
      exact ⟨e.1.1, e.2.2, fr.stateL i e he, rfl⟩
  have hzR : ∀ i a, zR.1.2 i = some a → ∃ a₀ r, cR₀.1.2 i = some a₀ ∧ a = { a₀ with run := r } :=
    fun i a ha => by
      obtain ⟨-, e, he, rfl⟩ := entryR i a ha
      exact ⟨e.1.1, e.2.2, fr.stateR i e he, rfl⟩
  have cleanL : ∀ j a, zL.1.2 j = some a → Clean R.D cL₀.1.2 := fun j a ha =>
    back_clean K R net₀ cL₀ fL sent3 (fun i hi => (rel.corrupt i hi).1) fr.stateL selfL coinsL
      split soundL ((congrFun stL j).symm.trans ha)
  have cleanR : ∀ j a, zR.1.2 j = some a → Clean R.D cR₀.1.2 := fun j a ha =>
    back_clean K R net₀ cR₀ fR sent3 (fun i hi => (rel.corrupt i hi).2) fr.stateR selfR coinsR
      splitR soundR ((congrFun stR j).symm.trans ha)
  have live : ∀ i, (zL.1.2 i).isSome = (zR.1.2 i).isSome := by
    rw [stL, stR]
    cases sent3 with
    | none => exact fun _ => rfl
    | some sent3 =>
      refine pureState_isSome_eq R.D openOutAt openOutAt (openNext K) (openNext K) _ _ sent3
        tLive openOutAt_isAbort openOutAt_isAbort ?_
      intro _ j eL eR _ heL heR
      rw [pureInbox_congr R.D openOutAt openOutAt _ _ sent3 (fun k _ => tLive k)
        (fun k a b _ ha hb => openEq k a b ha hb)]
      obtain ⟨-, fa, c0, c1⟩ := testCut_some R.D (liftNet net₀) heL
      obtain ⟨-, fb, -⟩ := testCut_some R.D (liftNet net₀) heR
      exact openNext_isSome_congr K _ (by rw [selfL j _ fa, selfR j _ fb])
        (opened j eL eR fa fb c0 c1)
  have cleanOfL : Clean R.D zL.1.2 → Clean R.D cL₀.1.2 := fun cl => by
    obtain ⟨i, hi⟩ := exists_honest R.D
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (cl.1 i hi)
    exact cleanL i a ha
  have cleanOfR : Clean R.D zR.1.2 → Clean R.D cR₀.1.2 := fun cl => by
    obtain ⟨i, hi⟩ := exists_honest R.D
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (cl.1 i hi)
    exact cleanR i a ha
  have leL : cL₀.2 ≤ zL.2 := by
    rw [wL]
    exact ⟨le_trans fr.growsL.1 hle, fr.growsL.2⟩
  have leR : cR₀.2 ≤ zR.2 := by
    rw [wR]
    exact ⟨le_trans fr.growsR.1 (by rw [← fr.hash]; exact hle), fr.growsR.2⟩
  obtain ⟨full, h1, h2, h3⟩ := rel.clear
  obtain ⟨cs, hset, hcs⟩ := rel.correct
  exact
    { adversary := adv
      corrupt := fun i hi => ⟨Option.eq_none_iff_forall_ne_some.2 fun a ha => (entryL i a ha).1 hi,
        Option.eq_none_iff_forall_ne_some.2 fun a ha => (entryR i a ha).1 hi⟩
      live := live
      scheduleL := fun i a ha => by
        obtain ⟨-, e, he, rfl⟩ := entryL i a ha
        obtain ⟨hl, ht, -⟩ := fr.runL i e he
        exact (rel.scheduleL i _ (fr.stateL i e he)).check hst _ (by rw [label]; exact hl) ht
      scheduleR := fun i a ha => by
        obtain ⟨-, e, he, rfl⟩ := entryR i a ha
        obtain ⟨hl, ht, -⟩ := fr.runR i e he
        exact (rel.scheduleR i _ (fr.stateR i e he)).check hst _ (by rw [label]; exact hl) ht
      registers := fun i a b ha hb => by
        obtain ⟨-, eL, heL, rfl⟩ := entryL i a ha
        obtain ⟨-, eR, heR, rfl⟩ := entryR i b hb
        exact rel.registers i eL.1.1 eR.1.1 (fr.stateL i eL heL) (fr.stateR i eR heR)
      hash := by rw [wL, wR]
      freshL := by
        rw [wL, label]
        exact fr.freshL
      freshR := by
        rw [wR, label]
        exact fr.freshR
      clear := ⟨full, h1.mono leL, h2.mono leR, h3⟩
      known := fun i a b ha hb T hT => by
        obtain ⟨-, eL, heL, rfl⟩ := entryL i a ha
        obtain ⟨-, eR, heR, rfl⟩ := entryR i b hb
        exact (rel.known i _ _ (fr.stateL i eL heL) (fr.stateR i eR heR) T hT).withRun
          (fr.knownViews i eL eR heL heR T hT)
      lackedL := fun i j a b ha hb T hT hi hj => by
        obtain ⟨-, ei, hei, rfl⟩ := entryL i a ha
        obtain ⟨-, ej, hej, rfl⟩ := entryL j b hb
        exact (rel.lackedL i j _ _ (fr.stateL i ei hei) (fr.stateL j ej hej) T hT hi hj).withRun
          (fr.lackedViewsL i j ei ej hei hej T hT hi hj)
      lackedR := fun i j a b ha hb T hT hi hj => by
        obtain ⟨-, ei, hei, rfl⟩ := entryR i a ha
        obtain ⟨-, ej, hej, rfl⟩ := entryR j b hb
        exact (rel.lackedR i j _ _ (fr.stateR i ei hei) (fr.stateR j ej hej) T hT hi hj).withRun
          (fr.lackedViewsR i j ei ej hei hej T hT hi hj)
      deviations := fun allL _ k g => by
        have allR : AllLive R.D zR.1.2 := fun i hi => by rw [← live i]; exact allL i hi
        obtain ⟨i, hi⟩ := exists_honest R.D
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allR i hi)
        rw [deviation_withRun R.D allL hzL, deviation_withRun R.D allR hzR,
          (cleanL i a ha).2.2.2 k g, (cleanR i b hb).2.2.2 k g]
      correct := ⟨cs, by
          rw [Run.clear_append]
          exact (hset.mono leL).bind (by rw [clearStep_check]; exact Settled.of_pure _ _),
        fun hf => ⟨(hcs hf).1,
          Correct.withRun R.D hzL cleanOfL (s := s) (s' := { s with stage := .checked }) rfl
            (fun _ => Or.inr (Or.inl hst)) (hcs hf).2.1,
          Correct.withRun R.D hzR cleanOfR (s := s) (s' := { s with stage := .checked }) rfl
            (fun _ => Or.inr (Or.inl hst)) (hcs hf).2.2⟩⟩
      rerandomized := fun h => by simp at h
      checked := fun _ i a b ha hb T hT hi g => by
        have cL := cleanL i a ha
        have cR := cleanR i b hb
        obtain ⟨-, eL, heL, rfl⟩ := entryL i a ha
        obtain ⟨-, eR, heR, rfl⟩ := entryR i b hb
        obtain ⟨off, -, hoff⟩ := rel.rerandomized hst
        show eL.1.1.pending.1 T g = eR.1.1.pending.1 T g + _
        rw [hoff i _ _ (fr.stateL i eL heL) (fr.stateR i eR heR) T hT hi g]
        congr 1
        split_ifs with hlack
        · obtain ⟨ok, len, shift⟩ := shift_at_check real R proper hsym hst path rel hset
          have pL := ((hcs ok).2.1 cL).2.1 (Or.inr (Or.inl hst)) g
          have pR := ((hcs ok).2.2 cR).2.1 (Or.inr (Or.inl hst)) g
          have sum := total_add R.D cL₀.1.2 cR₀.1.2 (fun a T => a.pending.1 T g)
            (fun a T => a.pending.1 T g) (fun T' => if lackedTerm R.D.1 = some T' then
              ∑ T'' ∈ Finset.univ.filter fun T'' : C.Term => ¬ KnownTo R.D.1 T'', off T'' g else 0)
            cL.1 cR.1 fun i' _ T' hT' a' b' ha' hb' => by
              by_cases hk : KnownTo R.D.1 T'
              · have ne : lackedTerm R.D.1 ≠ some T' := fun h => lackedTerm_not_known h hk
                rw [(rel.known i' a' b' ha' hb' T' hk).2.2.1]
                simp [ne]
              · exact hoff i' a' b' ha' hb' T' hk hT' g
          rw [pL, pR] at sum
          simp only [hlack, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at sum
          show _ = (R.shifts.getD s.batches []).getD g 0
          rw [shift, zipWith_add_getD _ _ len, sum, add_comm (cs.pending.2.getD g 0), add_assoc,
            CharTwo.add_self_eq_zero, add_zero]
        · rfl
      cleanChecked := fun _ allL => by
        obtain ⟨i, hi⟩ := exists_honest R.D
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi)
        refine ⟨cL₀.1.2, cleanL i a ha, hzL, fun cs' hcs' hf' => ?_⟩
        have h := hcs'
        rw [Run.clear_append] at h
        obtain ⟨cs₀, h0, h1⟩ := h.bind_inv
        obtain rfl := Settled.unique h0 (hset.mono leL)
        rw [clearStep_check] at h1
        obtain rfl := Settled.unique h1 (Settled.of_pure _ _)
        exact Correct.withRun R.D (fun i a ha => ⟨a, a.run, ha, rfl⟩) id (s := s)
          (s' := { s with stage := .checked }) rfl (fun _ => Or.inr (Or.inl hst)) (hcs hf').2.1
      views := by
        obtain ⟨len, bound, hL, hR⟩ := fr.views
        refine ⟨len, fun T => ?_, fun i a ha T hi => ?_, fun i a ha T hi => ?_⟩
        · simp only [Sym.historyBound, ↓reduceIte, Sym.tupleCounts_check hst]
          exact bound T
        · obtain ⟨-, e, he, rfl⟩ := entryL i a ha
          exact hL i e he T hi
        · obtain ⟨-, e, he, rfl⟩ := entryR i a ha
          exact hR i e he T hi
      recordedL := recorded.1
      recordedR := recorded.2
      tailsR := rel.tailsR.of_tuples fun i a ha => by
        obtain ⟨a₀, r, ha₀, rfl⟩ := hzR i a ha; exact ⟨a₀, ha₀, rfl⟩ }

/-- From cuts that satisfy `FrontRel` and `SplitFree`, the back of the tail preserves the relation
between runs with no error. -/
theorem backPhase_rel (proper : R.Proper) {pre : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) (hst : s.stage = .rerandomized)
    (path : pre ++ [.check] <+: R.program) (net₀ : NetAdversary hs C E) (b : ℕ)
    (fL fR : FrontCut C P E (World hs C) net₀.State)
    (hfr : FrontRel real K R pre s s.tupleBits fL fR)
    (split : SplitFree R (fun e : FrontEntry C P E => e.1.1) fL) :
    Transports 0 (R.Rel real net₀.State (pre ++ [.check]))
      (backPhase K R.D (liftNet net₀) s.tupleBits b fL)
      (backPhase K R.D (liftNet net₀) s.tupleBits b fR) :=
  ThresholdLeanXmss.Mpc.transports_mono le_rfl
    (fun _ _ out => ⟨{ s with stage := .checked },
      symFrom_append_single hsym (by simp [Instr.next, hst]),
      Related.check real K R proper hsym hst path net₀ hfr split out⟩)
    (backPhase_transports real K R pre s s.tupleBits net₀ b fL fR hfr)

end Back

end ThresholdLeanXmss.Mpc

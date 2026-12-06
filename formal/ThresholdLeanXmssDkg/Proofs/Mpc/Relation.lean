module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Statements

/-!
# The relation between real and emulated runs

The relation connects the operators' shares, views and oracle caches after each program prefix.
Its clean-cut condition captures the simulator step of Goyal and Song.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

/-! ## The proof world -/

/-- **Oracle world**. It stores hash answers and stream bits under hidden keys. -/
abbrev World (hs : OracleSpec ι) (C : Committee) :=
  hs.QueryCache × (StreamInput C →ₒ Bit).QueryCache

/-- The world answers coin calls and lazily samples hash answers and hidden stream bits. -/
def worldImpl : QueryImpl (unifSpec + StreamWorld hs C) (StateT (World hs C) ProbComp) := fun t =>
  match t with
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl x) => StateT.mk fun s =>
      (fun r => (r.1, (r.2, s.2))) <$> (hs.randomOracle x).run s.1
  | .inr (.inr x) => StateT.mk fun s =>
      (fun r => (r.1, (s.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run s.2

/-- The proof uses the same oracle implementation as `streamAccepts`. -/
theorem streamAccepts_eq_world (cache : hs.QueryCache)
    (game : OracleComp (unifSpec + StreamWorld hs C) Bool) :
    streamAccepts cache game =
      (Pr{let b ← (simulateQ worldImpl game).run' (cache, ∅)}[b = true]).toReal := rfl

/-- Both roles on the one copy of the oracles of the world. The world has no ghost state and no
count. -/
def worldRoles : Roles (StreamWorld hs C) (StateT (World hs C) ProbComp) :=
  ⟨fun oa => simulateQ worldImpl oa, fun oa => simulateQ worldImpl oa⟩

/-- **Settled computation**. From world `w`, the computation returns `a` and preserves the
world. -/
def Settled {α : Type} (w : World hs C) (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (a : α) : Prop :=
  (simulateQ worldImpl oa).run w = pure (a, w)

/-- A network adversary in the world with the stream oracle. It never calls that oracle. -/
def liftNet (net : NetAdversary hs C E) : NetAdversary (StreamWorld hs C) C E :=
  ⟨net.State, Dkg.liftStreams net.start, fun state sent => Dkg.liftStreams (net.round state sent)⟩

/-! ## The data of one run -/

/-- **Run**. A run fixes the coalition, keys, public parameter, program, start registers and
session. It also fixes the shifts and honest pair keys for emulation. -/
structure Run (C : Committee) (P : Type) where
  D : Coalition C
  dealing : Dealing C
  param : PublicParam
  program : Program P
  pub : P
  session : ℕ
  shifts : List (List Bit)
  emuPair : C.Pair → Seed

/-- The seeds of the emulated run. -/
def Run.emuSeeds (R : Run C P) : C.Term → Seed := R.dealing.emuSeeds R.D

/-- Two honest peers use their emulated pair key. Every other pair keeps its dealt key. -/
def Run.emuPairs (R : Run C P) (p : C.Pair) : Seed :=
  if Hidden R.D (.pair p) then R.emuPair p else R.dealing.pair p

/-- The next round label after the prefix `pre` of a static program. -/
def Run.label (R : Run C P) (pre : Program P) : ℕ :=
  R.session * labelSpace + pre.labels Sym.start

/-- The round labels of the session of the run. -/
def Run.window (R : Run C P) (ρ : ℕ) : Prop :=
  R.session * labelSpace ≤ ρ ∧ ρ < (R.session + 1) * labelSpace

/-- Each instruction after the first public step of a program is a public step. So no batch
opens after an abort of a public step in the clear evaluation. -/
def Program.publicLast (p : Program P) : Bool :=
  (p.dropWhile fun | .public _ => false | _ => true).all fun | .public _ => true | _ => false

/-- **Proper run**. The program is static and well formed. Its public steps form a suffix and
its round labels stay inside the session window. -/
def Run.Proper (R : Run C P) : Prop :=
  R.program.static = true ∧ R.program.wellFormed = true ∧ R.program.publicLast = true ∧
    R.program.labels Sym.start < labelSpace

/-- The clear evaluation of a part `p` of the program, on the seeds of the dealer and, as the
shadow, on the seeds of the emulation. -/
def Run.clear (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P) (p : Program P) :
    OracleComp (unifSpec + StreamWorld hs C) (ClearState P) :=
  p.clearFrom (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds) (ClearState.start R.pub)

/-! ## The schedule of a static program -/

/-- The batch has a tuple for each executed AND layer and a tuple for rerandomization. -/
def Sym.tupleCounts (s : Sym) : List ℕ :=
  ((List.range (min s.layers (Dkg.depth s.circuits))).map fun l => (layerGates s.circuits l).length) ++
    if s.stage = .rerandomized ∨ s.stage = .checked then [(circuitOutputs s.circuits).length]
    else []

/-- The length of the output sharing of the open batch. -/
def Sym.pendingWidth (s : Sym) : ℕ :=
  if s.stage = .selected ∨ s.stage = .rerandomized ∨ s.stage = .checked then
    (circuitOutputs s.circuits).length
  else 0

/-- Each tuple bit contributes a view bit. The check also contributes the elements of its
reshares. -/
def Sym.historyBound (s : Sym) : ℕ :=
  if s.stage = .checked then viewBitsOf s.tupleCounts.sum else s.tupleCounts.sum

/-- The state `a` of an operator with the context `ctx` has the schedule of the symbolic state `s`
with the next round label `label`. Each part is a function of the executed prefix. -/
def Scheduled (s : Sym) (label : ℕ) (ctx : Context C) (a : ExecState C P) : Prop :=
  a.ctx = ctx ∧ a.births = s.blocks.map (fun b => (b.points, b.circuit 0)) ∧
    a.blocks.length = s.blocks.length ∧ a.layer = s.layers ∧
    a.tuples.map (·.count) = s.tupleCounts ∧
    a.pending.2 = s.pendingWidth ∧ (s.pendingWidth = 0 → a.pending.1 = fun _ _ => 0) ∧
    a.run.label = label ∧ a.run.tag = s.batches ∧
    ∀ T g, a.pending.2 ≤ g → a.pending.1 T g = 0

/-! ## The copies of a term -/

/-- States agree on a term if its wires, tuples, output sharing and view agree. -/
def SameAt (T : C.Term) (a b : ExecState C P) : Prop :=
  a.blocks.map (· T) = b.blocks.map (· T) ∧
    List.Forall₂ (fun τ τ' : Tuple C => τ.x T = τ'.x T ∧ τ.y T = τ'.y T ∧ τ.z T = τ'.z T)
      a.tuples b.tuples ∧
    a.pending.1 T = b.pending.1 T ∧ a.run.history T = b.run.history T

/-- Each honest operator has a state. -/
def AllLive (D : Coalition C) (st : C.Party → Option (ExecState C P)) : Prop :=
  ∀ i, i ∉ D.1 → (st i).isSome

/-- **Agreement of copies**. All live holders of each term have the same copies. -/
def NoSplit (st : C.Party → Option (ExecState C P)) : Prop :=
  ∀ i j a b, st i = some a → st j = some b → ∀ T, i ∈ C.holders T → j ∈ C.holders T → SameAt T a b

/-- Live holders with equal views of a term have equal copies of that term. -/
def RecordedCopies (st : C.Party → Option (ExecState C P)) : Prop :=
  ∀ i j a b, st i = some a → st j = some b → ∀ T, i ∈ C.holders T → j ∈ C.holders T →
    a.run.history T = b.run.history T → SameAt T a b

/-- Each tuple has zero left operand and product shares beyond its gate count. -/
def TuplesTail (st : C.Party → Option (ExecState C P)) : Prop :=
  ∀ i a, st i = some a → ∀ (k : ℕ) (t : Tuple C), a.tuples[k]? = some t → ∀ T g, t.count ≤ g →
    t.x T g = 0 ∧ t.z T g = 0

/-- A step that keeps the tuples keeps the zero tail. -/
theorem TuplesTail.of_tuples {st os : C.Party → Option (ExecState C P)} (h : TuplesTail st)
    (hos : ∀ i a', os i = some a' → ∃ a, st i = some a ∧ a'.tuples = a.tuples) :
    TuplesTail os := fun i a' ha' k t ht => by
  obtain ⟨a, ha, e⟩ := hos i a' ha'
  exact h i a ha k t (e ▸ ht)

/-- A step that resets the tuples has the zero tail. -/
theorem TuplesTail.of_nil {os : C.Party → Option (ExecState C P)}
    (hos : ∀ i a, os i = some a → a.tuples = []) : TuplesTail os := fun i a ha k t ht => by
  simp [hos i a ha] at ht

/-- A step that appends one tuple with a zero tail keeps the zero tail. -/
theorem TuplesTail.append {st os : C.Party → Option (ExecState C P)} (h : TuplesTail st)
    (hos : ∀ i a', os i = some a' → ∃ a t, st i = some a ∧ a'.tuples = a.tuples ++ [t] ∧
      ∀ T g, t.count ≤ g → t.x T g = 0 ∧ t.z T g = 0) :
    TuplesTail os := fun i a' ha' k t' ht' => by
  obtain ⟨a, t, ha, e, ht⟩ := hos i a' ha'
  rw [e, List.getElem?_append] at ht'
  split at ht'
  · exact h i a ha k t' ht'
  · rcases hk : k - a.tuples.length with _ | n
    · rw [hk] at ht'
      cases ht'
      exact ht
    · simp [hk] at ht'

/-- The first honest holder of a term. -/
def supplier (D : Coalition C) (T : C.Term) : Option C.Party :=
  C.parties.find? fun i => i ∉ D.1 ∧ i ∈ C.holders T

/-- **Value of a sharing**. Sum one copy per term from its first honest holder. A missing
supplier or state contributes zero. -/
def total (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (f : ExecState C P → C.Term → Bit) : Bit :=
  ∑ T, (((supplier D T).bind st).map (f · T)).getD 0

/-- **Additive error**. Subtract the product of the operand values from the product wire's
value, as in KRSW18 and the multiplication step of Goyal and Song. -/
def deviation (D : Coalition C) (st : C.Party → Option (ExecState C P)) (k g : ℕ) : Bit :=
  total D st (fun a T => ((a.tuples[k]?).map (·.z T g)).getD 0) +
    total D st (fun a T => ((a.tuples[k]?).map (·.x T g)).getD 0) *
      total D st (fun a T => ((a.tuples[k]?).map (·.y T g)).getD 0)

/-- Each term has an honest holder with a state. -/
def Supplied (D : Coalition C) (st : C.Party → Option (ExecState C P)) : Prop :=
  ∀ T, ((supplier D T).bind st).isSome

/-- **Clean cut**. All honest operators are live, each term has a copy, all copies agree and
every tuple has zero additive error. -/
def Clean (D : Coalition C) (st : C.Party → Option (ExecState C P)) : Prop :=
  AllLive D st ∧ Supplied D st ∧ NoSplit st ∧ ∀ k g, deviation D st k g = 0

/-- **Correct sharing**. At a clean cut, the wires reconstruct the clear wires with matching
block lengths. From the output step onward, the output sharing also reconstructs the clear
output. -/
def Correct (D : Coalition C) (st : C.Party → Option (ExecState C P)) (s : Sym)
    (wires : List (List Bit)) (pending : List Bit) : Prop :=
  Clean D st →
    (∀ k w, total D st (fun a T => ((a.blocks[k]?).map fun b => (b T).getD w 0).getD 0) =
      (wires.getD k []).getD w 0) ∧
    (s.stage = .selected ∨ s.stage = .rerandomized ∨ s.stage = .checked →
      ∀ g, total D st (fun a T => a.pending.1 T g) = pending.getD g 0) ∧
    wires.length = s.blocks.length ∧
    ∀ k T a, k < s.blocks.length → (supplier D T).bind st = some a →
      ((a.blocks.getD k fun _ => []) T).length = (wires.getD k []).length

/-- The views `h_T` of the honest holders of each term have one length in the two runs, at most
the bound of the symbolic state `s`. The length depends on the fillers of the reshares, so it is
not a function of `s` alone. -/
def Views (s : Sym) (stL stR : C.Party → Option (ExecState C P)) : Prop :=
  ∃ len : C.Term → ℕ, (∀ T, len T ≤ s.historyBound) ∧
    (∀ i a, stL i = some a → ∀ T, i ∈ C.holders T → (a.run.history T).length = len T) ∧
    ∀ i a, stR i = some a → ∀ T, i ∈ C.holders T → (a.run.history T).length = len T

/-- No cached stream input of the session has a round label from `label` on. -/
def FreshFrom (R : Run C P) (label : ℕ) (w : World hs C) : Prop :=
  ∀ x : StreamInput C, (w.2 x).isSome → R.window x.2.1 → x.2.1 < label

/-! ## The relation -/

/-- **Relation between cuts**. The real and emulated cuts agree on the coalition's observations
and satisfy the sharing and cache conditions for the prefix `pre` at state `s`. -/
structure Related (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P) {σ : Type}
    (pre : Program P) (s : Sym) (cL cR : Cut C P (World hs C) σ) : Prop where
  /-- The states of the adversary are equal. -/
  adversary : cL.1.1 = cR.1.1
  /-- A corrupt operator has no state. -/
  corrupt : ∀ i ∈ R.D.1, cL.1.2 i = none ∧ cR.1.2 i = none
  /-- The same honest operators have a state. -/
  live : ∀ i, (cL.1.2 i).isSome = (cR.1.2 i).isSome
  /-- The schedule of the real run, on the seeds of the dealer. -/
  scheduleL : ∀ i a, cL.1.2 i = some a →
    Scheduled s (R.label pre) (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)) a
  /-- The schedule of the emulated run, on the seeds of the emulation. -/
  scheduleR : ∀ i a, cR.1.2 i = some a →
    Scheduled s (R.label pre) (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)) a
  /-- The registers are equal. -/
  registers : ∀ i a b, cL.1.2 i = some a → cR.1.2 i = some b → a.pub = b.pub
  /-- The caches of the hash oracles are equal. -/
  hash : cL.2.1 = cR.2.1
  /-- The stream inputs of the next draws are new. -/
  freshL : FreshFrom R (R.label pre) cL.2
  freshR : FreshFrom R (R.label pre) cR.2
  /-- The clear evaluation of the program reads only cached values, and it gives the shifts. -/
  clear : ∃ full, Settled cL.2 (R.clear real R.program) full ∧
    Settled cR.2 (R.clear real R.program) full ∧
    R.shifts = full.openings.map fun o => List.zipWith (· + ·) o.1 o.2
  /-- The copies of a term that the coalition holds are equal in the two runs, at each holder. -/
  known : ∀ i a b, cL.1.2 i = some a → cR.1.2 i = some b → ∀ T, KnownTo R.D.1 T → SameAt T a b
  /-- A term that the coalition lacks has one copy in the real run. -/
  lackedL : ∀ i j a b, cL.1.2 i = some a → cL.1.2 j = some b → ∀ T, ¬ KnownTo R.D.1 T →
    i ∈ C.holders T → j ∈ C.holders T → SameAt T a b
  /-- A term that the coalition lacks has one copy in the emulated run. -/
  lackedR : ∀ i j a b, cR.1.2 i = some a → cR.1.2 j = some b → ∀ T, ¬ KnownTo R.D.1 T →
    i ∈ C.holders T → j ∈ C.holders T → SameAt T a b
  /-- With no abort and no split, each tuple has the same additive error in the two runs. -/
  deviations : AllLive R.D cL.1.2 → NoSplit cL.1.2 →
    ∀ k g, deviation R.D cL.1.2 k g = deviation R.D cR.1.2 k g
  /-- The clear evaluation of the prefix reads only cached values. Before an abort of a public
  step it has the circuits of the schedule, and in a clean cut the real run has the clear values
  of the dealer and the emulated run has the clear values of the emulation. -/
  correct : ∃ cs, Settled cL.2 (R.clear real pre) cs ∧ (cs.failed = false →
    cs.circuits = s.circuits ∧
    Correct R.D cL.1.2 s cs.wires cs.pending.1 ∧ Correct R.D cR.1.2 s cs.shadow cs.pending.2)
  /-- After `Rerand`, the output sharings differ only at the first term that the coalition lacks,
  by the sum of the offsets of the sharing before `Rerand`. -/
  rerandomized : s.stage = .rerandomized → ∃ off : C.Term → ℕ → Bit,
    (∀ i a b, cL.1.2 i = some a → cR.1.2 i = some b → ∀ T, ¬ KnownTo R.D.1 T → i ∈ C.holders T →
      ∀ τ ∈ a.tuples.getLast?, ∀ τ' ∈ b.tuples.getLast?, ∀ g, τ.x T g = τ'.x T g + off T g) ∧
    ∀ i a b, cL.1.2 i = some a → cR.1.2 i = some b → ∀ T, ¬ KnownTo R.D.1 T → i ∈ C.holders T →
      ∀ g, a.pending.1 T g = b.pending.1 T g +
        if lackedTerm R.D.1 = some T then
          ∑ T' ∈ Finset.univ.filter fun T' : C.Term => ¬ KnownTo R.D.1 T', off T' g
        else 0
  /-- After a passed check, the output sharings differ only at the first term that the coalition
  lacks, by the shift of the batch. -/
  checked : s.stage = .checked →
    ∀ i a b, cL.1.2 i = some a → cR.1.2 i = some b → ∀ T, ¬ KnownTo R.D.1 T → i ∈ C.holders T →
      ∀ g, a.pending.1 T g = b.pending.1 T g +
        if lackedTerm R.D.1 = some T then (R.shifts.getD s.batches []).getD g 0 else 0
  /-- After a passing check with every honest operator live, the states differ only in run state
  from a clean cut that shares the clear values, as in the simulator of Goyal and Song. -/
  cleanChecked : s.stage = .checked → AllLive R.D cL.1.2 →
    ∃ st₀ : C.Party → Option (ExecState C P), Clean R.D st₀ ∧
      (∀ i a, cL.1.2 i = some a → ∃ a₀ r, st₀ i = some a₀ ∧ a = { a₀ with run := r }) ∧
      ∀ cs, Settled cL.2 (R.clear real pre) cs → cs.failed = false →
        Correct R.D st₀ s cs.wires cs.pending.1
  /-- The views of the honest holders of a term have one length. -/
  views : Views s cL.1.2 cR.1.2
  /-- Equal views give equal copies, in each run. -/
  recordedL : RecordedCopies cL.1.2
  recordedR : RecordedCopies cR.1.2
  /-- Each tuple of the emulated run has a zero tail past its count. -/
  tailsR : TuplesTail cR.1.2

/-- The relation of the two runs after the executed prefix `pre`. -/
def Run.Rel (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P) (σ : Type)
    (pre : Program P) (cL cR : Cut C P (World hs C) σ) : Prop :=
  ∃ s, pre.symFrom Sym.start = some s ∧ Related real R pre s cL cR

/-- The frame of a run in the proof world. It admits each adversary that never calls the stream
oracle, with no bound on its hash calls. A public step can call `H` at each lane input. -/
def Run.frame (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P) :
    Frame (StreamWorld hs C) C E P where
  W := World hs C
  roles := worldRoles
  D := R.D
  program := R.program
  em := ⟨R.D, R.shifts⟩
  start := Sym.start
  Admits net := ∃ net₀ : NetAdversary hs C E, net = liftNet net₀
  ok := fun _ => True
  Rel σ pre cL cR := R.Rel real σ pre cL cR

end ThresholdLeanXmss.Mpc

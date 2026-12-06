module

public import ThresholdLeanXmssDkg.Proofs.Mpc.RerandRel

/-!
# The contract of `input`

`input` is a local step with hash calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E P : Type}

/-! ## The bits of a sum of digests -/

section Bits

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem input_getD_bitsOfDigest (d : Digest) (b : ℕ) (hb : b < 128) :
    (bitsOfDigest d).getD b 0 = if (if b < 64 then d.lo.toBitVec.getLsbD b else
      d.hi.toBitVec.getLsbD (b - 64)) then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, bitsOfDigest, List.getElem?_ofFn]
  simp only [hb, Option.getD]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem input_bit_xor (a b : Bool) : ((if (a ^^ b) then 1 else 0 : Bit)) = (if a then 1 else 0) +
    (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem input_getD_bitsOfDigest_xor (d e : Digest) (b : ℕ) (hb : b < 128) :
    (bitsOfDigest (Tsig.xor d e)).getD b 0 =
      (bitsOfDigest d).getD b 0 + (bitsOfDigest e).getD b 0 := by
  rw [input_getD_bitsOfDigest _ _ hb, input_getD_bitsOfDigest _ _ hb,
    input_getD_bitsOfDigest _ _ hb]
  by_cases h64 : b < 64 <;>
    simp only [h64, ite_true, ite_false, Tsig.xor, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
      input_bit_xor]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem input_getD_bitsOfDigest_foldl (ds : List Digest) (acc : Digest) (b : ℕ) (hb : b < 128) :
    (bitsOfDigest (ds.foldl Tsig.xor acc)).getD b 0 =
      (bitsOfDigest acc).getD b 0 + (ds.map fun d => (bitsOfDigest d).getD b 0).sum := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih, input_getD_bitsOfDigest_xor _ _ _ hb, List.map_cons, List.sum_cons,
        add_assoc]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem input_bitsOfDigest_zero_getD (b : ℕ) :
    (bitsOfDigest (⟨0, 0⟩ : Digest)).getD b 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, bitsOfDigest, List.getElem?_ofFn]
  by_cases hb : b < 128
  · simp [hb]
  · simp [hb]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The length of the bit list is the bit width of a digest. -/
theorem input_length_bitsOfDigest (d : Digest) : (bitsOfDigest d).length = 128 := by
  simp only [bitsOfDigest, List.length_ofFn]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem input_length_flatMap_bits (f : Tsig.Point → Digest) (points : List Tsig.Point) :
    (points.flatMap fun x => bitsOfDigest (f x)).length = points.length * 128 := by
  induction points with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, input_length_bitsOfDigest, ih, Nat.succ_mul, Nat.add_comm]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Concatenating digest bits gives the number of digests times the bit width of a digest. -/
theorem input_length_flatMap_digests (ds : List Digest) :
    (ds.flatMap bitsOfDigest).length = ds.length * 128 := by
  induction ds with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, input_length_bitsOfDigest, ih, Nat.succ_mul, Nat.add_comm]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The sum over the terms of the bits of the PRF values of some points is the bits of the sums
of the PRF values. -/
theorem sum_flatMap_bits (pv : C.Term → Tsig.Point → Digest) :
    ∀ (points : List Tsig.Point) (w : ℕ),
      ∑ T, (points.flatMap fun x => bitsOfDigest (pv T x)).getD w 0 =
        ((points.map fun x => (C.terms.map fun T => pv T x).foldl Tsig.xor ⟨0, 0⟩).flatMap
          bitsOfDigest).getD w 0
  | [], w => by simp
  | x :: points, w => by
    simp only [List.flatMap_cons, List.map_cons]
    by_cases hw : w < 128
    · have hl : ∀ d : Digest, w < (bitsOfDigest d).length := fun d => by
        rw [input_length_bitsOfDigest]; exact hw
      simp only [List.getD_append _ _ _ _ (hl _)]
      rw [input_getD_bitsOfDigest_foldl _ _ _ hw, input_bitsOfDigest_zero_getD, zero_add,
        List.map_map]
      exact (Finset.sum_map_toList _ _).symm
    · have hl : ∀ d : Digest, (bitsOfDigest d).length ≤ w := fun d => by
        rw [input_length_bitsOfDigest]; omega
      simp only [List.getD_append_right _ _ _ _ (hl _), input_length_bitsOfDigest]
      exact sum_flatMap_bits pv points (w - 128)

end Bits

/-! ## Cached computations of lists -/

section Cached

open Classical in
/-- The value of a computation that reads only cached values, or `d`. -/
def settledValue {α : Type} (w : World hs C) (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (d : α) : α :=
  if h : ∃ a, Settled w oa a then Classical.choose h else d

/-- A settled computation returns its cached value for any default. -/
theorem settledValue_eq {α : Type} {w : World hs C}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {a : α} (d : α) (h : Settled w oa a) :
    settledValue w oa d = a := by
  have e : ∃ a, Settled w oa a := ⟨a, h⟩
  unfold settledValue
  split
  · exact Settled.unique (Classical.choose_spec ‹∃ a, Settled w oa a›) h
  · exact absurd e ‹_›

/-- Mapping a function over a settled computation maps its cached value. -/
theorem Settled.map' {α β : Type} {w : World hs C}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {a : α} (f : α → β) (h : Settled w oa a) :
    Settled w (f <$> oa) (f a) := by
  rw [map_eq_bind_pure_comp]
  exact h.bind (Settled.of_pure _ _)

/-- A traversal of settled computations returns the list of their cached values. -/
theorem Settled.mapM' {α β : Type} {w : World hs C}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) β} {v : α → β} :
    ∀ (l : List α), (∀ x ∈ l, Settled w (f x) (v x)) → Settled w (l.mapM f) (l.map v)
  | [], _ => by simpa using Settled.of_pure w ([] : List β)
  | x :: l, h => by
    rw [List.mapM_cons, List.map_cons]
    refine (h x (by simp)).bind ?_
    refine (Settled.mapM' l fun y hy => h y (by simp [hy])).bind ?_
    exact Settled.of_pure _ _

private theorem Settled.flatMapM' {α β : Type} {w : World hs C}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) (List β)} {v : α → List β} :
    ∀ (l : List α), (∀ x ∈ l, Settled w (f x) (v x)) → Settled w (l.flatMapM f) (l.flatMap v)
  | [], _ => by simpa using Settled.of_pure w ([] : List β)
  | x :: l, h => by
    rw [List.flatMapM_cons, List.flatMap_cons]
    refine (h x (by simp)).bind ?_
    refine (Settled.flatMapM' l fun y hy => h y (by simp [hy])).bind ?_
    exact Settled.of_pure _ _

/-- If a traversal is settled, each computation is settled and the result lists its values in
order. -/
theorem Settled.mapM_inv {α β : Type} {w : World hs C}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) β} (d : β) :
    ∀ (l : List α) {r : List β}, Settled w (l.mapM f) r →
      (∀ x ∈ l, Settled w (f x) (settledValue w (f x) d)) ∧
        r = l.map fun x => settledValue w (f x) d
  | [], r, h => ⟨by simp, by simpa using Settled.unique h (Settled.of_pure w [])⟩
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h1⟩ := h.bind_inv
    obtain ⟨bs, hbs, h2⟩ := h1.bind_inv
    obtain ⟨ih1, ih2⟩ := Settled.mapM_inv d l hbs
    have e : r = b :: bs := Settled.unique h2 (Settled.of_pure _ _)
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [settledValue_eq d hb]; exact hb
      · exact ih1 y hy
    · rw [e, ih2, List.map_cons, settledValue_eq d hb]

/-- If every summand is settled, the sum of the PRF values is settled at the sum of their cached
values. -/
private theorem Settled.F_inv (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (seeds : C.Term → Seed) (x : Tsig.Point) {w : World hs C} {r : Digest}
    (h : Settled w (Tsig.F hash seeds x) r) :
    (∀ T, Settled w (hash.prf (seeds T) x) (settledValue w (hash.prf (seeds T) x) ⟨0, 0⟩)) ∧
      r = (C.terms.map fun T => settledValue w (hash.prf (seeds T) x) ⟨0, 0⟩).foldl
        Tsig.xor ⟨0, 0⟩ := by
  unfold Tsig.F at h
  obtain ⟨terms, ht, h2⟩ := h.bind_inv
  obtain ⟨h1, e⟩ := Settled.mapM_inv (⟨0, 0⟩ : Digest) C.terms ht
  refine ⟨fun T => h1 T (Finset.mem_toList.2 (Finset.mem_univ T)), ?_⟩
  rw [Settled.unique h2 (Settled.of_pure _ _), e]

/-- A computation with no stream call reads only cached values in each world with the same cache
of the hash oracles. -/
private theorem Settled.liftStreams_transfer {α : Type} {oa : OracleComp (unifSpec + hs) α}
    {w w' : World hs C} {a : α} (h : Settled w (Dkg.liftStreams (C := C) oa) a)
    (hw : w.1 = w'.1) : Settled w' (Dkg.liftStreams (C := C) oa) a := by
  unfold Settled at *
  rw [simulateQ_liftStreams] at *
  rw [map_eq_bind_pure_comp] at h ⊢
  obtain ⟨r, hr, hp⟩ := (bind_eq_pure_iff _ _ _).1 h
  have e : (r.1, (r.2, w.2)) = (a, w) := (pure_inj _ _).1 hp
  have e1 : r.1 = a := congrArg Prod.fst e
  have e2 : r.2 = w.1 := congrArg (fun z => z.2.1) e
  rw [← hw, hr]
  simp only [Function.comp, pure_bind, e1, e2]
  exact congrArg _ (Prod.ext rfl (Prod.ext hw rfl))

end Cached

/-! ## The shape of a prefix -/

section Shape

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Before the first AND layer of a batch the symbolic state has no layer. -/
theorem layers_of_symFrom : ∀ (p : Program P) (s₀ s : Sym), p.symFrom s₀ = some s →
    ((s₀.stage = .idle ∨ s₀.stage = .inputs) → s₀.layers = 0) →
    ((s.stage = .idle ∨ s.stage = .inputs) → s.layers = 0)
  | [], s₀, s, h, h₀ => by
      obtain rfl : s₀ = s := by simpa [Program.symFrom] using h
      exact h₀
  | i :: p, s₀, s, h, h₀ => by
      cases hn : i.next s₀ with
      | none => simp [Program.symFrom, hn] at h
      | some s₁ =>
        have h' : Program.symFrom s₁ p = some s := by simpa [Program.symFrom, hn] using h
        refine layers_of_symFrom p s₁ s h' ?_
        intro hst
        cases i <;> simp only [Instr.next] at hn <;> split_ifs at hn with hc <;> cases hn <;>
          simp_all

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A block with one circuit selects that circuit at each index. -/
theorem circuit_of_static {b : Block} (h : b.static = true) (k : ℕ) :
    b.circuit k = b.circuit 0 := by
  have hl : b.menu.length = 1 := by simpa [Block.static] using h
  simp [Block.circuit, hl]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each block of a static program is static. -/
theorem static_of_mem {p : Program P} (hp : p.static = true) {block : Block}
    {select : P → ℕ} (hm : Instr.input block select ∈ p) : block.static = true := by
  have := List.all_eq_true.1 hp _ hm
  simpa using this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When the public steps are the last instructions, no public step comes before an instruction
that is not a public step. -/
theorem noPublic_of_path : ∀ (pre t : Program P) (i : Instr P), (∀ step, i ≠ .public step) →
    (pre ++ i :: t).publicLast = true → ∀ j ∈ pre, ∀ step, j ≠ .public step
  | [], _, _, _, _ => by simp
  | j :: pre, t, i, hi, hp => by
    unfold Program.publicLast at hp
    rw [List.cons_append, List.dropWhile_cons] at hp
    split_ifs at hp with hc
    · have ih := noPublic_of_path pre t i hi (by unfold Program.publicLast; exact hp)
      intro j' hj' step
      rcases List.mem_cons.1 hj' with rfl | hj'
      · intro e
        rw [e] at hc
        simp at hc
      · exact ih j' hj' step
    · exfalso
      have := List.all_eq_true.1 hp i (by simp)
      cases i <;> simp_all

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- After an abort the clear evaluation keeps its state. -/
theorem clearFrom_failed (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) :
    ∀ (p : Program P) (cs : ClearState P), cs.failed = true →
      p.clearFrom hash seeds second cs = pure cs
  | [], _, _ => rfl
  | i :: p, cs, h => by
    simp only [Program.clearFrom, List.foldlM_cons, Instr.clearStep, h, ite_true, pure_bind]
    exact clearFrom_failed hash seeds second p cs h

/-- From a state without an abort, clear input evaluation reads the PRF values from the two seed
lists. -/
private theorem clearStep_input (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (seeds second : C.Term → Seed) {w : World hs C} {cs cs' : ClearState P} {block : Block}
    {select : P → ℕ}
    (h : Settled w (Instr.clearStep hash seeds (some second) cs (.input block select)) cs')
    (ok : cs.failed = false) :
    ∃ values others, Settled w (block.points.mapM (Tsig.F hash seeds)) values ∧
      Settled w (block.points.mapM (Tsig.F hash second)) others ∧
      cs' = { cs with
        wires := cs.wires ++ [values.flatMap bitsOfDigest]
        shadow := cs.shadow ++ [others.flatMap bitsOfDigest]
        circuits := cs.circuits ++ [block.circuit (select cs.pub)] } := by
  unfold Instr.clearStep at h
  simp only [ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨o, ho, h2⟩ := h.bind_inv
  unfold Instr.clear at ho
  obtain ⟨values, hv, ho1⟩ := ho.bind_inv
  obtain ⟨others, hot, ho2⟩ := ho1.bind_inv
  have e := Settled.unique ho2 (Settled.of_pure _ _)
  subst e
  exact ⟨values, others, hv, hot, Settled.unique h2 (Settled.of_pure _ _)⟩

variable (real : Hash C (OracleComp (unifSpec + hs)))

/-- One step of the clear evaluation keeps the count of the wires of the batch, and a step that
is not a public step does not abort. -/
private theorem clearStep_shape (R : Run C P) {w : World hs C} {cs cs' : ClearState P} {i : Instr P}
    {s s' : Sym}
    (h : Settled w (Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds)
      cs i) cs')
    (next : i.next s = some s') (ok : cs.failed = false) :
    ((∀ step, i ≠ .public step) → cs'.failed = false) ∧
      (cs'.failed = false → cs.wires.length = s.blocks.length →
        cs.shadow.length = s.blocks.length →
        cs'.wires.length = s'.blocks.length ∧ cs'.shadow.length = s'.blocks.length) := by
  cases i with
  | input block select =>
    obtain ⟨values, others, -, -, rfl⟩ := clearStep_input _ _ _ h ok
    simp only [Instr.next] at next
    split_ifs at next
    cases next
    exact ⟨fun _ => ok, fun _ h1 h2 => by simp [h1, h2]⟩
  | «public» step =>
    simp only [Instr.next] at next
    split_ifs at next
    cases next
    refine ⟨fun hn => absurd rfl (hn step), fun hf h1 h2 => ?_⟩
    obtain ⟨_, _, hw, hsw⟩ := clearStep_public real h hf
    exact ⟨hw ▸ h1, hsw ▸ h2⟩
  | _ =>
    simp only [Instr.next] at next
    split_ifs at next
    cases next
    simp only [Instr.clearStep, ok, Instr.clear, Bool.false_eq_true, ↓reduceIte,
      pure_bind] at h
    obtain rfl := Settled.unique h (Settled.of_pure _ _)
    refine ⟨fun _ => ?_, fun _ h1 h2 => ?_⟩ <;> (try split_ifs) <;> simp_all [layerEval]

/-- Before an abort, clear evaluation has one wire list per block. A prefix without a public
step preserves a running evaluation. -/
theorem clear_shape (R : Run C P) {w : World hs C} :
    ∀ (p : Program P) (s₀ s : Sym) (cs₀ cs : ClearState P),
      Settled w (Program.clearFrom (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds)
        p cs₀) cs →
      Program.symFrom s₀ p = some s → cs₀.failed = false →
      ((∀ i ∈ p, ∀ step, i ≠ .public step) → cs.failed = false) ∧
        (cs.failed = false → cs₀.wires.length = s₀.blocks.length →
          cs₀.shadow.length = s₀.blocks.length →
          cs.wires.length = s.blocks.length ∧ cs.shadow.length = s.blocks.length)
  | [], s₀, s, cs₀, cs, h, hsym, ok => by
    obtain rfl : s₀ = s := by simpa [Program.symFrom] using hsym
    obtain rfl : cs₀ = cs := Settled.unique (Settled.of_pure _ _) h
    exact ⟨fun _ => ok, fun _ h1 h2 => ⟨h1, h2⟩⟩
  | i :: p, s₀, s, cs₀, cs, h, hsym, ok => by
    cases hn : i.next s₀ with
    | none => simp [Program.symFrom, hn] at hsym
    | some s₁ =>
      have hsym' : Program.symFrom s₁ p = some s := by simpa [Program.symFrom, hn] using hsym
      simp only [Program.clearFrom, List.foldlM_cons] at h
      obtain ⟨cs₁, h1, h2⟩ := h.bind_inv
      have step := clearStep_shape real R h1 hn ok
      by_cases f1 : cs₁.failed = false
      · have ih := clear_shape R p s₁ s cs₁ cs h2 hsym' f1
        exact ⟨fun np => ih.1 fun j hj => np j (List.mem_cons_of_mem _ hj),
          fun hf a b => ih.2 hf (step.2 f1 a b).1 (step.2 f1 a b).2⟩
      · have f1' : cs₁.failed = true := by simpa using f1
        have h2' := h2
        rw [show p.foldlM (Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed
            (some R.emuSeeds)) cs₁ = pure cs₁ from clearFrom_failed _ _ _ p cs₁ f1'] at h2'
        obtain rfl : cs₁ = cs := Settled.unique (Settled.of_pure _ _) h2'
        exact ⟨fun np => absurd (step.1 (np i (by simp))) f1, fun hf => absurd hf f1⟩

end Shape

/-! ## The step of `input` at one operator -/

section Exec

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The hash calls of `input` at one operator. -/
def inputLocal (hash : Hash C (OracleComp (unifSpec + hs))) (block : Block) (a : ExecState C P) :
    OracleComp (unifSpec + hs) (List (List Bit)) :=
  C.terms.mapM fun T => if a.ctx.self ∈ C.holders T then
    block.points.flatMapM fun x => bitsOfDigest <$> hash.prf (a.ctx.keys.seed T) x else pure []

/-- The state after `input` from the results of its hash calls. -/
def inputSet (block : Block) (select : P → ℕ) (a : ExecState C P) (r : List (List Bit)) :
    ExecState C P :=
  { a with
    blocks := a.blocks ++ [fun T => r.getD (C.terms.idxOf T) []]
    births := a.births ++ [(block.points, block.circuit (select a.pub))] }

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `input` at one operator is a program with no round. -/
theorem exec_input (hash : Hash C (OracleComp (unifSpec + hs))) (mode : ReshareMode)
    (em : Option (Emulation C)) (block : Block) (select : P → ℕ) (a : ExecState C P) :
    (Program.exec hash K mode em ([.input block select] : Program P)).runFrom a =
      zeroRound (inputLocal hash block a) (fun r => some (inputSet block select a r)) := by
  unfold zeroRound
  simp only [Program.exec, Instr.exec, ExecM.runFrom, party, inputShares]
  simp
  rfl

end Exec

/-- The wires of term `T` of the new block from the PRF values `pv`. -/
def inputWires (pv : Seed → Tsig.Point → Digest) (block : Block) (a : ExecState C P)
    (T : C.Term) : List Bit :=
  if a.ctx.self ∈ C.holders T then
    block.points.flatMap fun x => bitsOfDigest (pv (a.ctx.keys.seed T) x)
  else []

/-- The state after `input` with the PRF values `pv`. -/
def inputState (pv : Seed → Tsig.Point → Digest) (block : Block) (select : P → ℕ)
    (a : ExecState C P) : ExecState C P :=
  { a with
    blocks := a.blocks ++ [inputWires pv block a]
    births := a.births ++ [(block.points, block.circuit (select a.pub))] }

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Installing the input wires of every term gives the state after the input instruction. -/
theorem inputSet_map (pv : Seed → Tsig.Point → Digest) (block : Block) (select : P → ℕ)
    (a : ExecState C P) :
    inputSet block select a (C.terms.map (inputWires pv block a)) =
      inputState pv block select a := by
  have cell : (fun T => (C.terms.map (inputWires pv block a)).getD (C.terms.idxOf T) []) =
      inputWires pv block a := by
    funext T
    have hm : T ∈ C.terms := Finset.mem_toList.2 (Finset.mem_univ T)
    have hl := List.idxOf_lt_length_of_mem hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
      List.getElem_idxOf hl]
    rfl
  simp only [inputSet, inputState, cell]

/-- The hash calls of `input` read only cached values when each PRF value of a held term is
cached. -/
theorem inputLocal_settled (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (block : Block) (w : World hs C) (pv : Seed → Tsig.Point → Digest) (a : ExecState C P)
    (h : ∀ T, a.ctx.self ∈ C.holders T → ∀ x ∈ block.points,
      Settled w (hash.prf (a.ctx.keys.seed T) x) (pv (a.ctx.keys.seed T) x)) :
    Settled w (inputLocal hash block a) (C.terms.map (inputWires pv block a)) := by
  refine Settled.mapM' C.terms fun T _ => ?_
  unfold inputWires
  split
  · next hT => exact Settled.flatMapM' _ fun x hx => (h T hT x hx).map' bitsOfDigest
  · exact Settled.of_pure _ _

/-! ## The new states -/

section States

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The schedule after `input`. -/
theorem Scheduled.input {s : Sym} {label : ℕ} {ctx : Context C} {a : ExecState C P}
    (pv : Seed → Tsig.Point → Digest) (block : Block) (select : P → ℕ)
    (h : Scheduled s label ctx a) (hst : s.stage = .idle ∨ s.stage = .inputs)
    (hl : s.layers = 0) (hc : block.circuit (select a.pub) = block.circuit 0) :
    Scheduled { s with stage := .inputs, blocks := s.blocks ++ [block] } label ctx
      (inputState pv block select a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have w0 : s.pendingWidth = 0 := by rcases hst with e | e <;> simp [Sym.pendingWidth, e]
  have t0 : s.tupleCounts = [] := by rcases hst with e | e <;> simp [Sym.tupleCounts, e, hl]
  refine ⟨h1, ?_, ?_, h4, ?_, ?_, fun _ => h7 w0, h8, h9, h10⟩
  · simp [inputState, h2, hc]
  · simp [inputState, h3]
  · rw [show (inputState pv block select a).tuples = a.tuples from rfl, h5, t0]
    simp [Sym.tupleCounts, hl]
  · rw [show (inputState pv block select a).pending = a.pending from rfl, h6, w0]
    simp [Sym.pendingWidth]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The same copies of a term and the same new wires of it give the same copies after `input`. -/
theorem SameAt.input {T : C.Term} {a b : ExecState C P} (pv : Seed → Tsig.Point → Digest)
    (block : Block) (select : P → ℕ) (h : SameAt T a b)
    (hw : inputWires pv block a T = inputWires pv block b T) :
    SameAt T (inputState pv block select a) (inputState pv block select b) := by
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2⟩
  simp only [inputState, List.map_append, List.map_cons, List.map_nil, h.1, hw]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The copies before `input` are the same when the copies after it are the same. -/
private theorem SameAt.of_input {T : C.Term} {a b : ExecState C P} (pv : Seed → Tsig.Point → Digest)
    (block : Block) (select : P → ℕ)
    (h : SameAt T (inputState pv block select a) (inputState pv block select b))
    (hl : a.blocks.length = b.blocks.length) : SameAt T a b := by
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2⟩
  have e := h.1
  simp only [inputState, List.map_append] at e
  exact (List.append_inj e (by simp [hl])).1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The new wires of a held term are the bits of the PRF values on its seed. -/
theorem inputWires_of_ctx {pv : Seed → Tsig.Point → Digest} {block : Block} {a : ExecState C P}
    {i : C.Party} {param : PublicParam} {seeds : C.Term → Seed} {pair : C.Pair → Seed}
    (h : a.ctx = contextOf i (keysOn param seeds pair i)) {T : C.Term} (hT : i ∈ C.holders T) :
    inputWires pv block a T = block.points.flatMap fun x => bitsOfDigest (pv (seeds T) x) := by
  simp [inputWires, h, contextOf, keysOn, hT]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A term that an operator lacks has no new wires at it. -/
private theorem inputWires_of_ctx_not {pv : Seed → Tsig.Point → Digest} {block : Block}
    {a : ExecState C P} {i : C.Party} {param : PublicParam} {seeds : C.Term → Seed} {pair : C.Pair → Seed}
    (h : a.ctx = contextOf i (keysOn param seeds pair i)) {T : C.Term} (hT : i ∉ C.holders T) :
    inputWires pv block a T = [] := by
  simp [inputWires, h, contextOf, hT]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With all honest operators, a sharing whose copy at each honest holder of `T` is `c T` has the
value `∑ T, c T`. -/
private theorem total_eq_sum (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (f : ExecState C P → C.Term → Bit) (c : C.Term → Bit) (live : AllLive D st)
    (h : ∀ i, i ∉ D.1 → ∀ T, i ∈ C.holders T → ∀ a, st i = some a → f a T = c T) :
    total D st f = ∑ T, c T := by
  unfold total
  refine Finset.sum_congr rfl fun T _ => ?_
  obtain ⟨i, hs⟩ := supplier_some D T
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (live i (supplier_honest hs))
  simpa [hs, ha] using h i (supplier_honest hs) T (supplier_holds hs) a ha

variable {W σ : Type} (D : Coalition C) (pv : Seed → Tsig.Point → Digest) (block : Block)
  (select : P → ℕ) (n : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A clean cut after `input` comes from a clean cut before it. -/
private theorem input_clean {c : Cut C P W σ} (len : ∀ i a, c.1.2 i = some a → a.blocks.length = n)
    (corrupt : ∀ i ∈ D.1, c.1.2 i = none)
    (h : Clean D (mapCut D (inputState pv block select) c).1.2) : Clean D c.1.2 := by
  refine ⟨fun i hi => ?_, fun T => ?_, fun i j a b ha hb T hi hj => ?_, fun k g => ?_⟩
  · have := h.1 i hi
    simpa [mapCut, hi] using this
  · have := h.2.1 T
    rw [supplied_mapCut, Option.isSome_map] at this
    exact this
  · have hiD : i ∉ D.1 := fun m => by simp [corrupt i m] at ha
    have hjD : j ∉ D.1 := fun m => by simp [corrupt j m] at hb
    have same := h.2.2.1 i j (inputState pv block select a) (inputState pv block select b)
      (by simp [mapCut, hiD, ha]) (by simp [mapCut, hjD, hb]) T hi hj
    exact same.of_input pv block select ((len i a ha).trans (len j b hb).symm)
  · have e : deviation D (mapCut D (inputState pv block select) c).1.2 k g =
        deviation D c.1.2 k g := by
      simp only [deviation, total_mapCut]
      rfl
    rw [← e]
    exact h.2.2.2 k g

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In a clean cut after `input` the wires are a sharing of the clear wires with one more block,
whose value is the sum over the terms of the new wires. -/
theorem input_correct {c : Cut C P W σ} {s : Sym} {wires : List (List Bit)}
    {pending pending' : List Bit} {param : PublicParam} (seeds : C.Term → Seed) (pair : C.Pair → Seed) (nw : List Bit)
    (ctx : ∀ i a, c.1.2 i = some a → a.ctx = contextOf i (keysOn param seeds pair i))
    (len : ∀ i a, c.1.2 i = some a → a.blocks.length = s.blocks.length)
    (corrupt : ∀ i ∈ D.1, c.1.2 i = none) (lw : wires.length = s.blocks.length)
    (hnw : ∀ w, ∑ T, (block.points.flatMap fun x => bitsOfDigest (pv (seeds T) x)).getD w 0 =
      nw.getD w 0) (hlen : nw.length = block.points.length * 128)
    (h : Correct D c.1.2 s wires pending) :
    Correct D (mapCut D (inputState pv block select) c).1.2
      { s with stage := .inputs, blocks := s.blocks ++ [block] } (wires ++ [nw]) pending' := by
  intro cl'
  have cl := input_clean D pv block select s.blocks.length len corrupt cl'
  obtain ⟨hw, _, _, hcopy⟩ := h cl
  refine ⟨fun k w => ?_, fun hs' => by simp at hs', by simp [lw], fun k T a' hk ha' => ?_⟩
  rw [total_mapCut]
  rcases lt_trichotomy k s.blocks.length with hk | rfl | hk
  · have e : total D c.1.2 (fun a T =>
          (((inputState pv block select a).blocks[k]?).map fun b => (b T).getD w 0).getD 0) =
        total D c.1.2 (fun a T => ((a.blocks[k]?).map fun b => (b T).getD w 0).getD 0) := by
      refine total_congr D c.1.2 fun i a ha T => ?_
      have hk' : k < a.blocks.length := (len i a ha) ▸ hk
      simp [inputState, List.getElem?_append_left hk']
    rw [e, hw k w, List.getD_append _ _ _ _ (lw ▸ hk)]
  · rw [List.getD_append_right _ _ _ _ (le_of_eq lw), lw, Nat.sub_self, List.getD_cons_zero,
      ← hnw w]
    refine total_eq_sum D c.1.2 _ _ cl.1 fun i _ T hT a ha => ?_
    have hk : a.blocks.length = s.blocks.length := len i a ha
    simp [inputState, ← hk, inputWires_of_ctx (ctx i a ha) hT]
  · rw [List.getD_eq_default (l := wires ++ [nw]) (d := []) (n := k) (by simp; omega)]
    refine (total_eq_sum D c.1.2 _ (fun _ => 0) cl.1 fun i _ T _ a ha => ?_).trans (by simp)
    have hk' : (a.blocks ++ [inputWires pv block a]).length ≤ k := by simp [len i a ha]; omega
    simp [inputState, List.getElem?_eq_none hk']
  · rw [supplied_mapCut] at ha'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    obtain ⟨i, hi⟩ := supplier_some D T
    rw [hi, Option.bind_some] at ha
    have hla : a.blocks.length = s.blocks.length := len i a ha
    simp only [List.length_append, List.length_singleton] at hk
    simp only [inputState]
    rcases Nat.lt_or_ge k s.blocks.length with hk' | hk'
    · rw [List.getD_append _ _ _ _ (hla ▸ hk'), List.getD_append _ _ _ _ (lw ▸ hk')]
      exact hcopy k T a hk' (by rw [hi, Option.bind_some]; exact ha)
    · obtain rfl : k = s.blocks.length := by omega
      rw [List.getD_append_right _ _ _ _ (le_of_eq hla), hla, Nat.sub_self, List.getD_cons_zero,
        List.getD_append_right _ _ _ _ (le_of_eq lw), lw, Nat.sub_self, List.getD_cons_zero,
        inputWires_of_ctx (ctx i a ha) (supplier_holds hi), hlen, input_length_flatMap_bits]

end States

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each holder obtains the input wires of a term from the same dealt seed. -/
private theorem RecordedCopies.input {W σ : Type} (D : Coalition C) (pv : Seed → Tsig.Point → Digest)
    (block : Block) (select : P → ℕ) {c : Cut C P W σ} (h : RecordedCopies c.1.2)
    {param : PublicParam} (seeds : C.Term → Seed) (pair : C.Pair → Seed)
    (ctx : ∀ i a, c.1.2 i = some a → a.ctx = contextOf i (keysOn param seeds pair i)) :
    RecordedCopies (mapCut D (inputState pv block select) c).1.2 :=
  h.map D _ (fun _ => rfl) fun i j a b ha hb T hi hj same =>
    same.input pv block select (by rw [inputWires_of_ctx (ctx i a ha) hi,
      inputWires_of_ctx (ctx j b hb) hj])

/-! ## The relation after `input` -/

section Relation

variable (real : Hash C (OracleComp (unifSpec + hs)))

/-- The cached PRF values of the world `w`. -/
def cachedPrf (D : Coalition C) (w : World hs C) (seed : Seed) (x : Tsig.Point) : Digest :=
  settledValue w ((hiddenHash real D).toHash.prf seed x) ⟨0, 0⟩

/-- The cached sums of PRF values of some points. -/
private theorem Settled.Fs_inv (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (seeds : C.Term → Seed) (points : List Tsig.Point) {w : World hs C} {values : List Digest}
    (h : Settled w (points.mapM (Tsig.F hash seeds)) values) :
    (∀ T, ∀ x ∈ points,
      Settled w (hash.prf (seeds T) x) (settledValue w (hash.prf (seeds T) x) ⟨0, 0⟩)) ∧
      values = points.map fun x =>
        (C.terms.map fun T => settledValue w (hash.prf (seeds T) x) ⟨0, 0⟩).foldl Tsig.xor
          ⟨0, 0⟩ := by
  obtain ⟨h1, e⟩ := Settled.mapM_inv (⟨0, 0⟩ : Digest) points h
  refine ⟨fun T x hx => (Settled.F_inv hash seeds x (h1 x hx)).1 T, ?_⟩
  rw [e]
  exact List.map_congr_left fun x hx => (Settled.F_inv hash seeds x (h1 x hx)).2

/-- Before `input` the clear evaluation of the prefix has no abort and one list of wires for each
block, each PRF value of the new block on the two lists of seeds is cached, and the clear step of
`input` is cached. -/
private theorem Related.inputCells (R : Run C P) (proper : R.Proper) {σ : Type} {pre : Program P}
    {s : Sym} (block : Block) (select : P → ℕ) {cL cR : Cut C P (World hs C) σ}
    (hsym : pre.symFrom Sym.start = some s)
    (path : pre ++ [.input block select] <+: R.program) (rel : Related real R pre s cL cR) :
    ∃ cs, Settled cL.2 (R.clear real pre) cs ∧ cs.failed = false ∧
      cs.wires.length = s.blocks.length ∧ cs.shadow.length = s.blocks.length ∧
      (∀ T, ∀ x ∈ block.points,
        Settled cL.2 ((hiddenHash real R.D).toHash.prf (R.dealing.seed T) x)
          (cachedPrf real R.D cL.2 (R.dealing.seed T) x) ∧
        Settled cL.2 ((hiddenHash real R.D).toHash.prf (R.emuSeeds T) x)
          (cachedPrf real R.D cL.2 (R.emuSeeds T) x)) ∧
      Settled cL.2 (Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds)
        cs (.input block select))
        { cs with
          wires := cs.wires ++ [(block.points.map fun x =>
            (C.terms.map fun T => cachedPrf real R.D cL.2 (R.dealing.seed T) x).foldl Tsig.xor
              ⟨0, 0⟩).flatMap bitsOfDigest]
          shadow := cs.shadow ++ [(block.points.map fun x =>
            (C.terms.map fun T => cachedPrf real R.D cL.2 (R.emuSeeds T) x).foldl Tsig.xor
              ⟨0, 0⟩).flatMap bitsOfDigest]
          circuits := cs.circuits ++ [block.circuit (select cs.pub)] } := by
  obtain ⟨full, hfL, -, -⟩ := rel.clear
  obtain ⟨rest, hrest⟩ := path
  have e : R.clear real R.program = R.clear real (pre ++ [Instr.input block select]) >>= fun cs =>
      Program.clearFrom (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds) rest cs := by
    rw [← hrest]
    simp [Run.clear, Program.clearFrom, List.foldlM_append]
  rw [e] at hfL
  obtain ⟨cs', h1, -⟩ := hfL.bind_inv
  rw [Run.clear_append] at h1
  obtain ⟨cs, h0, hstep⟩ := h1.bind_inv
  have shape := clear_shape real R pre Sym.start s (ClearState.start R.pub) cs h0 hsym rfl
  have last : (pre ++ Instr.input block select :: rest).publicLast = true := by
    have := proper.2.2.1
    rw [← hrest, List.append_assoc, List.singleton_append] at this
    exact this
  have ok := shape.1 (noPublic_of_path pre rest _ (fun step h => by cases h) last)
  obtain ⟨lw, lsh⟩ := shape.2 ok rfl rfl
  obtain ⟨values, others, hv, hot, hcs'⟩ := clearStep_input _ _ _ hstep ok
  obtain ⟨cv, ev⟩ := Settled.Fs_inv _ _ _ hv
  obtain ⟨co, eo⟩ := Settled.Fs_inv _ _ _ hot
  rw [hcs', ev, eo] at hstep
  exact ⟨cs, h0, ok, lw, lsh, fun T x hx => ⟨cv T x hx, co T x hx⟩, hstep⟩

/-- The relation after `input`. Each honest operator appends the wires of the cached PRF values of
its terms. -/
private theorem Related.input (R : Run C P) (proper : R.Proper) {σ : Type} {pre : Program P} {s : Sym}
    (block : Block) (select : P → ℕ) {cL cR : Cut C P (World hs C) σ}
    (hsym : pre.symFrom Sym.start = some s) (hst : s.stage = .idle ∨ s.stage = .inputs)
    (path : pre ++ [.input block select] <+: R.program) (rel : Related real R pre s cL cR) :
    Related real R (pre ++ [.input block select])
      { s with stage := .inputs, blocks := s.blocks ++ [block] }
      (mapCut R.D (inputState (cachedPrf real R.D cL.2) block select) cL)
      (mapCut R.D (inputState (cachedPrf real R.D cL.2) block select) cR) := by
  have label : R.label (pre ++ [Instr.input block select]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels]
  have hl0 : s.layers = 0 := layers_of_symFrom pre Sym.start s hsym (fun _ => rfl) hst
  have hc : ∀ k, block.circuit k = block.circuit 0 :=
    circuit_of_static (static_of_mem (select := select) proper.1 (path.subset (by simp)))
  obtain ⟨cs, hcs, ok, lw, lsh, _, hstep⟩ := rel.inputCells real R proper block select hsym path
  obtain ⟨cs₀, hcs₀, hcorr⟩ := rel.correct
  obtain rfl : cs = cs₀ := Settled.unique hcs hcs₀
  obtain ⟨hcirc, hCL, hCR⟩ := hcorr ok
  have ctxL : ∀ i a, cL.1.2 i = some a →
      a.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) := fun i a ha =>
    (rel.scheduleL i a ha).1
  have ctxR : ∀ i a, cR.1.2 i = some a →
      a.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) := fun i a ha =>
    (rel.scheduleR i a ha).1
  have lenL : ∀ i a, cL.1.2 i = some a → a.blocks.length = s.blocks.length := fun i a ha =>
    (rel.scheduleL i a ha).2.2.1
  have lenR : ∀ i a, cR.1.2 i = some a → a.blocks.length = s.blocks.length := fun i a ha =>
    (rel.scheduleR i a ha).2.2.1
  have corruptL : ∀ i ∈ R.D.1, cL.1.2 i = none := fun i hi => (rel.corrupt i hi).1
  have corruptR : ∀ i ∈ R.D.1, cR.1.2 i = none := fun i hi => (rel.corrupt i hi).2
  refine
    { adversary := rel.adversary
      corrupt := fun i hi => ⟨by simp [mapCut, hi], by simp [mapCut, hi]⟩
      live := fun i => by by_cases hi : i ∈ R.D.1 <;> simp [mapCut, hi, rel.live i]
      scheduleL := fun i a' h => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
        rw [label]
        exact (rel.scheduleL i a ha).input _ block select hst hl0 (hc _)
      scheduleR := fun i a' h => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
        rw [label]
        exact (rel.scheduleR i a ha).input _ block select hst hl0 (hc _)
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
        refine (rel.known i a b ha hb T hT).input _ block select ?_
        by_cases hiT : i ∈ C.holders T
        · rw [inputWires_of_ctx (ctxL i a ha) hiT, inputWires_of_ctx (ctxR i b hb) hiT]
          simp [Run.emuSeeds, Dealing.emuSeeds, hT]
        · rw [inputWires_of_ctx_not (ctxL i a ha) hiT, inputWires_of_ctx_not (ctxR i b hb) hiT]
      lackedL := fun i j a' b' hi hj T hT hiT hjT => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some hi
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hj
        refine (rel.lackedL i j a b ha hb T hT hiT hjT).input _ block select ?_
        rw [inputWires_of_ctx (ctxL i a ha) hiT, inputWires_of_ctx (ctxL j b hb) hjT]
      lackedR := fun i j a' b' hi hj T hT hiT hjT => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some hi
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hj
        refine (rel.lackedR i j a b ha hb T hT hiT hjT).input _ block select ?_
        rw [inputWires_of_ctx (ctxR i a ha) hiT, inputWires_of_ctx (ctxR j b hb) hjT]
      deviations := ?_
      correct := ⟨_, by rw [Run.clear_append]; exact hcs.bind hstep, fun _ => ⟨?_,
        input_correct R.D _ block select R.dealing.seed R.dealing.pair _ ctxL lenL corruptL lw
          (fun w => sum_flatMap_bits _ _ w) ((input_length_flatMap_digests _).trans (by rw [List.length_map])) hCL,
        input_correct R.D _ block select R.emuSeeds R.emuPairs _ ctxR lenR corruptR lsh
          (fun w => sum_flatMap_bits _ _ w) ((input_length_flatMap_digests _).trans (by rw [List.length_map])) hCR⟩⟩
      rerandomized := fun h => by simp at h
      checked := fun h => by simp at h
      cleanChecked := fun h => by simp at h
      views := rel.views.map (fun _ => rfl) (by
        rcases hst with e | e <;> simp [Sym.historyBound, Sym.tupleCounts, Sym.circuits, e, hl0])
      recordedL := rel.recordedL.input R.D (cachedPrf real R.D cL.2) block select R.dealing.seed
        R.dealing.pair ctxL
      recordedR := rel.recordedR.input R.D (cachedPrf real R.D cL.2) block select R.emuSeeds
        R.emuPairs ctxR
      tailsR := rel.tailsR.of_tuples fun i a' h => by
        obtain ⟨_, a, ha, rfl⟩ := mapCut_some h; exact ⟨a, ha, rfl⟩ }
  · intro hl hsplit k g
    have dev : ∀ (c : Cut C P (World hs C) σ) k g,
        deviation R.D (mapCut R.D (inputState (cachedPrf real R.D cL.2) block select) c).1.2 k g =
          deviation R.D c.1.2 k g := by
      intro c k g
      simp only [deviation, total_mapCut]
      rfl
    have liveL : AllLive R.D cL.1.2 := by
      intro i hi
      have := hl i hi
      simpa [mapCut, hi] using this
    have splitL : NoSplit cL.1.2 := by
      intro i j a b ha hb T hi hj
      have hiD : i ∉ R.D.1 := fun m => by simp [corruptL i m] at ha
      have hjD : j ∉ R.D.1 := fun m => by simp [corruptL j m] at hb
      have same := hsplit i j (inputState (cachedPrf real R.D cL.2) block select a)
        (inputState (cachedPrf real R.D cL.2) block select b) (by simp [mapCut, hiD, ha]) (by simp [mapCut, hjD, hb]) T hi hj
      exact same.of_input _ block select ((lenL i a ha).trans (lenL j b hb).symm)
    rw [dev, dev]
    exact rel.deviations liveL splitL k g
  · show cs.circuits ++ [block.circuit (select cs.pub)] = (s.blocks ++ [block]).map (·.circuit 0)
    rw [hcirc, hc]
    simp [Sym.circuits]

end Relation

/-! ## The contract of `input` -/

section Contract

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- When the PRF inputs are cached, an operator computes its input state and preserves the
world. -/
private theorem inputResult_run (D : Coalition C) (block : Block) (select : P → ℕ) {σ : Type}
    (c : Cut C P (World hs C) σ) (pv : Seed → Tsig.Point → Digest)
    (cells : ∀ i a, i ∉ D.1 → c.1.2 i = some a → ∀ T, a.ctx.self ∈ C.holders T →
      ∀ x ∈ block.points,
        Settled c.2 ((hiddenHash real D).toHash.prf (a.ctx.keys.seed T) x)
          (pv (a.ctx.keys.seed T) x))
    (i : C.Party) :
    (if i ∈ D.1 then pure none else
      localResult (inputLocal (hiddenHash real D) block)
        (fun a r => some (inputSet block select a r)) c.1.2 i).run c.2 =
      pure ((mapCut D (inputState pv block select) c).1.2 i, c.2) := by
  by_cases hi : i ∈ D.1
  · simp [hi, mapCut]
  · simp only [hi, ite_false]
    unfold localResult
    cases ha : c.1.2 i with
    | none => simp [mapCut, hi, ha]
    | some a =>
      have hset := inputLocal_settled (hiddenHash real D) block c.2 pv a (cells i a hi ha)
      unfold Settled at hset
      simp only [StateT.run_map, hset, map_pure, mapCut, hi, ha, inputSet_map, ite_false,
        Option.map_some]

/-- The contract of `input`, in each reshare mode. -/
theorem inputContract [Fintype E] (mode : ReshareMode) : InputContract real K mode P := by
  intro block select R proper s s' pre next path hsym net admits
  obtain ⟨net₀, rfl⟩ := admits
  intro (cL : Cut C P (World hs C) net₀.State) (cR : Cut C P (World hs C) net₀.State) h fuel _
  obtain ⟨s₀, hs₀, rel⟩ := h
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have next' := next
  simp only [Instr.next] at next'
  split_ifs at next' with hc
  cases next'
  show Transports 0 (R.Rel real net₀.State (pre ++ [.input block select]))
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K mode none [.input block select]) cL)
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) [.input block select]) cR)
  rw [phase_zeroRound R.D (liftNet net₀) fuel _ _ _
      (exec_input K (hiddenHash real R.D) mode none block select) cL,
    phase_zeroRound R.D (liftNet net₀) fuel _ _ _
      (exec_input K (hiddenHash real R.D) mode (some ⟨R.D, R.shifts⟩) block select) cR]
  obtain ⟨cs, -, -, -, -, cells, -⟩ := rel.inputCells real R proper block select hs₀ path
  have keyOf : ∀ {seeds : C.Term → Seed} {pairs : C.Pair → Seed} {i : C.Party} {a : ExecState C P}
      {T : C.Term}, a.ctx = contextOf i (keysOn R.param seeds pairs i) → a.ctx.self ∈ C.holders T →
      a.ctx.keys.seed T = seeds T := by
    intro seeds pairs i a T h hT
    rw [h] at hT ⊢
    have hT' : i ∈ C.holders T := hT
    simp [contextOf, keysOn, hT']
  have runL := inputResult_run real R.D block select cL (cachedPrf real R.D cL.2)
    (fun i a _ ha T hT x hx => by
      rw [keyOf (rel.scheduleL i a ha).1 hT]
      exact (cells T x hx).1)
  have runR := inputResult_run real R.D block select cR (cachedPrf real R.D cL.2)
    (fun i a _ ha T hT x hx => by
      rw [keyOf (rel.scheduleR i a ha).1 hT]
      exact Settled.liftStreams_transfer (cells T x hx).2 rel.hash)
  have seq := transports_sequenceFin (fun wL wR : World hs C => wL = cL.2 ∧ wR = cR.2)
    (fun i => if i ∈ R.D.1 then pure none else
      localResult (inputLocal (hiddenHash real R.D) block)
        (fun a r => some (inputSet block select a r)) cL.1.2 i)
    (fun i => if i ∈ R.D.1 then pure none else
      localResult (inputLocal (hiddenHash real R.D) block)
        (fun a r => some (inputSet block select a r)) cR.1.2 i)
    (fun i a b =>
      a = (mapCut R.D (inputState (cachedPrf real R.D cL.2) block select) cL).1.2 i ∧
      b = (mapCut R.D (inputState (cachedPrf real R.D cL.2) block select) cR).1.2 i)
    (fun i wL wR hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      rw [runL i, runR i]
      exact transports_pure _ _ _ ⟨⟨rfl, rfl⟩, rfl, rfl⟩)
    cL.2 cR.2 ⟨rfl, rfl⟩
  have fin := transports_bind_run (ε' := 0)
    (S := fun (a b : (net₀.State × (C.Party → Option (ExecState C P))) × World hs C) =>
      R.Rel real net₀.State (pre ++ [.input block select]) a b)
    (f := fun os => pure (cL.1.1, os)) (g := fun os => pure (cR.1.1, os)) seq
    fun a b hab => by
      obtain ⟨hq, ha2, hb2⟩ := hab
      have ea : ((cL.1.1, a.1), a.2) =
          mapCut R.D (inputState (cachedPrf real R.D cL.2) block select) cL := by
        rw [ha2, show a.1 = fun i =>
          (mapCut R.D (inputState (cachedPrf real R.D cL.2) block select) cL).1.2 i from
          funext fun i => (hq i).1]
        rfl
      have eb : ((cR.1.1, b.1), b.2) =
          mapCut R.D (inputState (cachedPrf real R.D cL.2) block select) cR := by
        rw [hb2, show b.1 = fun i =>
          (mapCut R.D (inputState (cachedPrf real R.D cL.2) block select) cR).1.2 i from
          funext fun i => (hq i).2]
        rfl
      simp only [StateT.run_pure]
      rw [ea, eb]
      exact transports_pure _ _ _ ⟨_, symFrom_append_single hs₀ next,
        rel.input real R proper block select hs₀ hc.1 path⟩
  rw [zero_add] at fin
  exact fin

end Contract

end ThresholdLeanXmss.Mpc

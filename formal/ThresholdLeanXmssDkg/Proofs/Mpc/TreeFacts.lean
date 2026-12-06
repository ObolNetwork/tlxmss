module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Statements

/-!
# Symbolic execution of a batch

The symbolic states at batch boundaries determine the round count. Costs and rounds add when
programs run in sequence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {P : Type}

/-! ## Lists -/

/-- The maximum of a list of natural numbers bounds every entry. -/
theorem mem_le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max 0 := by
  rw [List.foldl_max_eq_max (List.ne_nil_of_mem hx)]
  exact (List.le_max_of_mem hx).trans (le_max_right _ _)

/-- Each chunk contains an element and takes all its elements from the input. -/
theorem chunks_mem {α : Type} {size : ℕ} {items c : List α} (hc : c ∈ chunks size items) :
    c ≠ [] ∧ ∀ x ∈ c, x ∈ items := by
  simp only [chunks, List.mem_map, List.mem_range] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  refine ⟨?_, fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)⟩
  have hsize : 0 < size := by
    rcases Nat.eq_zero_or_pos size with h | h
    · subst h; simp at hk
    · exact h
  have h1 : (k + 1) * size ≤ items.length + size - 1 := (Nat.le_div_iff_mul_le hsize).1 hk
  have h2 : size * k < items.length := by
    rw [Nat.add_mul, one_mul] at h1
    rw [Nat.mul_comm]; omega
  simp only [ne_eq, List.take_eq_nil_iff, List.drop_eq_nil_iff, not_or]
  omega

/-- Mapping the entries preserves the chunk boundaries. -/
theorem chunks_map {α β : Type} (f : α → β) (size : ℕ) (items : List α) :
    chunks size (items.map f) = (chunks size items).map (List.map f) := by
  simp [chunks, List.map_take, List.map_drop]

/-- For a positive size, the chunk count rounds the length divided by the size up to the next
integer. Size zero gives no chunks. -/
theorem chunks_length {α : Type} (size : ℕ) (items : List α) :
    (chunks size items).length = (items.length + size - 1) / size := by
  simp [chunks]

/-! ## The symbolic run of a concatenation -/

/-- Symbolic execution of a suffix starts at the state reached by the prefix. -/
theorem Program.symFrom_append (s : Sym) (p q : Program P) :
    Program.symFrom s (p ++ q) = (Program.symFrom s p).bind fun s' => Program.symFrom s' q := by
  induction p generalizing s with
  | nil => simp [Program.symFrom]
  | cons i p ih =>
    simp only [List.cons_append, Program.symFrom]
    cases i.next s <;> simp [ih]

/-- The cost of a concatenation includes the suffix only when the prefix reaches a symbolic
state. -/
theorem Program.sumFrom_append {M : Type} [AddMonoid M] (f : Sym → Instr P → M) (s : Sym)
    (p q : Program P) :
    Program.sumFrom f s (p ++ q) = Program.sumFrom f s p +
      (match Program.symFrom s p with
        | some s' => Program.sumFrom f s' q
        | none => 0) := by
  induction p generalizing s with
  | nil => simp [Program.sumFrom, Program.symFrom]
  | cons i p ih =>
    simp only [List.cons_append, Program.sumFrom, Program.symFrom]
    cases i.next s with
    | none => simp
    | some s' => simp [ih, add_assoc]

private theorem Program.sumFrom_eq_zero {M : Type} [AddMonoid M] (f : Sym → Instr P → M) (p : Program P)
    (h : ∀ s, ∀ i ∈ p, f s i = 0) (s : Sym) : Program.sumFrom f s p = 0 := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih =>
    simp only [Program.sumFrom, h s i List.mem_cons_self, zero_add]
    cases i.next s with
    | none => rfl
    | some s' => exact ih (fun s j hj => h s j (List.mem_cons_of_mem i hj)) s'

/-- An upper bound on each instruction cost bounds their sum along the program. -/
theorem Program.sumFrom_mono (f g : Sym → Instr P → ℕ) (h : ∀ s i, f s i ≤ g s i) (p : Program P)
    (s : Sym) : Program.sumFrom f s p ≤ Program.sumFrom g s p := by
  induction p generalizing s with
  | nil => exact le_rfl
  | cons i p ih =>
    simp only [Program.sumFrom]
    cases i.next s with
    | none => simpa using h s i
    | some s' => exact Nat.add_le_add (h s i) (ih s')

/-! ## The symbolic run of a batch -/

private theorem symFrom_inputs (bs : List (Block × (P → ℕ))) (s : Sym)
    (hstage : s.stage = .idle ∨ s.stage = .inputs) (hne : bs ≠ [])
    (hwf : ∀ b ∈ bs, b.1.wellFormed = true) :
    Program.symFrom s (bs.map fun b => (.input b.1 b.2 : Instr P)) =
      some { s with stage := .inputs, blocks := s.blocks ++ bs.map (·.1) } := by
  induction bs generalizing s with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    have hb : b.1.wellFormed = true := hwf b List.mem_cons_self
    have hnext : (Instr.input b.1 b.2 : Instr P).next s =
        some { s with stage := .inputs, blocks := s.blocks ++ [b.1] } := by
      simp [Instr.next, hstage, hb]
    by_cases hbs : bs = []
    · subst hbs; simp [Program.symFrom, hnext]
    · have := ih { s with stage := .inputs, blocks := s.blocks ++ [b.1] } (Or.inr rfl) hbs
        (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, Program.symFrom, hnext, Option.bind_some, this]
      simp

private theorem symFrom_ands (n : ℕ) (s : Sym) (hstage : s.stage = .inputs ∨ s.stage = .layers) :
    ∃ s', Program.symFrom s (List.replicate n (.and : Instr P)) = some s' ∧
      (s'.stage = .inputs ∨ s'.stage = .layers) ∧ s'.blocks = s.blocks ∧
      s'.layers = s.layers + n ∧ s'.batches = s.batches := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl, hstage, rfl, rfl, rfl⟩
  | succ n ih =>
    have hnext : (Instr.and : Instr P).next s =
        some { s with stage := .layers, layers := s.layers + 1 } := by
      simp [Instr.next, hstage]
    obtain ⟨s', h1, h2, h3, h4, h5⟩ :=
      ih { s with stage := .layers, layers := s.layers + 1 } (Or.inr rfl)
    refine ⟨s', ?_, h2, h3, ?_, h5⟩
    · simp only [List.replicate_succ, Program.symFrom, hnext, Option.bind_some, h1]
    · rw [h4]; show s.layers + 1 + n = s.layers + (n + 1); omega

private theorem rounds_ands (mode : ReshareMode) (n : ℕ) (s : Sym)
    (hstage : s.stage = .inputs ∨ s.stage = .layers) (hn : s.layers + n ≤ s.depth) :
    Program.rounds mode s (List.replicate n (.and : Instr P)) = n * mode.rounds := by
  induction n generalizing s with
  | zero => simp [Program.rounds, Program.sumFrom]
  | succ n ih =>
    have hnext : (Instr.and : Instr P).next s =
        some { s with stage := .layers, layers := s.layers + 1 } := by
      simp [Instr.next, hstage]
    have hrest := ih { s with stage := .layers, layers := s.layers + 1 } (Or.inr rfl)
      (by simp only [Sym.depth] at hn ⊢; omega)
    simp only [Program.rounds, List.replicate_succ, Program.sumFrom, hnext] at hrest ⊢
    rw [hrest]
    simp only [Instr.rounds, show s.layers < s.depth by omega, ite_true]
    ring

private theorem tail_facts (mode : ReshareMode) (s : Sym) (hstage : s.stage = .inputs ∨ s.stage = .layers)
    (store : List (List Bit) → P → P) :
    Program.symFrom s [.out, .rerand, .check, (.open store : Instr P)] =
        some ⟨.idle, [], 0, s.batches + 1⟩ ∧
      Program.rounds mode s [.out, .rerand, .check, (.open store : Instr P)] =
        2 * halvings s.tupleBits + 6 := by
  have hout : (Instr.out : Instr P).next s = some { s with stage := .selected } := by
    simp [Instr.next, hstage]
  constructor
  · simp only [Program.symFrom, hout, Option.bind_some]
    simp [Instr.next]
  · simp only [Program.rounds, Program.sumFrom, hout]
    simp [Instr.next, Instr.rounds, Sym.tupleBits]
    ring

private theorem rounds_inputs (mode : ReshareMode) (bs : List (Block × (P → ℕ))) (s : Sym) :
    Program.rounds mode s (bs.map fun b => (.input b.1 b.2 : Instr P)) = 0 := by
  apply Program.sumFrom_eq_zero
  intro s i hi
  simp only [List.mem_map] at hi
  obtain ⟨b, -, rfl⟩ := hi
  rfl

private theorem batchProgram_eq (bs : List (Block × (P → ℕ))) (store : List (List Bit) → P → P) :
    batchProgram bs store = ((bs.map fun b => .input b.1 b.2) ++
      List.replicate ((bs.map fun b => Dkg.depth b.1.menu).foldl max 0) .and) ++
      [.out, .rerand, .check, .open store] := rfl

/-- The suffix contributes its rounds from the symbolic state reached by the prefix. -/
theorem Program.rounds_append (mode : ReshareMode) (s : Sym) (p q : Program P) :
    Program.rounds mode s (p ++ q) = Program.rounds mode s p +
      (match Program.symFrom s p with
        | some s' => Program.rounds mode s' q
        | none => 0) :=
  Program.sumFrom_append _ s p q

/-- From a batch boundary, symbolic execution determines the intermediate states, final state
and number of rounds. -/
theorem batch_facts (mode : ReshareMode) (k : ℕ) (bs : List (Block × (P → ℕ)))
    (store : List (List Bit) → P → P) (hne : bs ≠ []) (hwf : ∀ b ∈ bs, b.1.wellFormed = true) :
    ∃ sA, Program.symFrom ⟨.idle, [], 0, k⟩ ((bs.map fun b => (.input b.1 b.2 : Instr P)) ++
        List.replicate ((bs.map fun b => Dkg.depth b.1.menu).foldl max 0) .and) = some sA ∧
      (sA.stage = .inputs ∨ sA.stage = .layers) ∧ sA.blocks = bs.map (·.1) ∧
      sA.layers = (bs.map fun b => Dkg.depth b.1.menu).foldl max 0 ∧
      Program.symFrom ⟨.idle, [], 0, k⟩ (batchProgram bs store) = some ⟨.idle, [], 0, k + 1⟩ ∧
      Program.rounds mode ⟨.idle, [], 0, k⟩ (batchProgram bs store) =
        (bs.map fun b => Dkg.depth b.1.menu).foldl max 0 * mode.rounds +
          (2 * halvings sA.tupleBits + 6) := by
  set d := (bs.map fun b => Dkg.depth b.1.menu).foldl max 0 with hd
  set sI : Sym := ⟨.inputs, bs.map (·.1), 0, k⟩ with hsI
  have hI : Program.symFrom ⟨.idle, [], 0, k⟩ (bs.map fun b => (.input b.1 b.2 : Instr P)) =
      some sI := by
    rw [symFrom_inputs (P := P) bs ⟨.idle, [], 0, k⟩ (Or.inl rfl) hne hwf]; simp [hsI]
  obtain ⟨sA, hA1, hA2, hA3, hA4, hA5⟩ := symFrom_ands (P := P) d sI (Or.inl rfl)
  have hdepth : sI.depth = d := by simp [hsI, Sym.depth, hd, List.map_map, Function.comp_def]
  have hsymA : Program.symFrom ⟨.idle, [], 0, k⟩ ((bs.map fun b => (.input b.1 b.2 : Instr P)) ++
      List.replicate d .and) = some sA := by
    rw [Program.symFrom_append, hI, Option.bind_some, hA1]
  obtain ⟨hT1, hT2⟩ := tail_facts mode sA hA2 store
  refine ⟨sA, hsymA, hA2, by simp [hA3, hsI], by simp [hA4, hsI], ?_, ?_⟩
  · rw [batchProgram_eq, Program.symFrom_append, hsymA, Option.bind_some, hT1, hA5]
  · rw [batchProgram_eq, Program.rounds_append, hsymA]
    dsimp only
    rw [Program.rounds_append, hI]
    dsimp only
    rw [rounds_inputs, rounds_ands mode d sI (Or.inl rfl) (by rw [hdepth]; simp [hsI]), hT2]
    ring

end ThresholdLeanXmss.Mpc

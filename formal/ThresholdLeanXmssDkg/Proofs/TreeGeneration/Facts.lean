module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Program
public import ThresholdLeanXmssDkg.Proofs.Mpc.Relation

/-!
# Instruction structure and bounds of tree generation

The batch structure determines the rounds and labels of the program and restricts its public
hash calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

variable {C : Committee} {P : Type}

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

/-! ## Counts -/

private theorem foldl_max_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x)
    (a b : ℕ) (hab : a ≤ b) : (l.map f).foldl max a ≤ (l.map g).foldl max b := by
  induction l generalizing a b with
  | nil => simpa
  | cons x l ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ _
      (max_le_max hab (h x List.mem_cons_self))

/-- Taking successive maxima preserves a common bound on the starting value and all entries. -/
theorem foldl_max_le (l : List ℕ) (D a : ℕ) (h : ∀ x ∈ l, x ≤ D) (ha : a ≤ D) :
    l.foldl max a ≤ D := by
  induction l generalizing a with
  | nil => simpa
  | cons x l ih =>
    simp only [List.foldl_cons]
    exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (max_le ha (h x List.mem_cons_self))

private theorem halvedLength_lt (n : ℕ) (h : 1 < n) : halvedLength n < n := by
  unfold halvedLength; split_ifs <;> omega

private theorem halvingSteps_le : ∀ n k : ℕ, n ≤ 2 ^ k → halvingSteps n ≤ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk
  rw [halvingSteps]
  split_ifs with h1
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
      rcases k with _ | k
      · simp at hk; omega
      · exact ⟨k, rfl⟩
    have hhalf : halvedLength n ≤ 2 ^ k := by
      rw [pow_succ] at hk
      unfold halvedLength
      split_ifs with h16
      · have hk3 : 3 ≤ k := by
          by_contra hlt
          have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have e : 2 ^ k = 2 ^ 3 * 2 ^ (k - 3) := by rw [← pow_add]; congr 1; omega
        rw [e] at hk ⊢
        omega
      · omega
    have := ih _ (halvedLength_lt n h1) k hhalf
    omega
  · omega

private theorem sliceWidth_le (t : ℕ) : sliceWidth t ≤ t + 512 := by
  unfold sliceWidth sliceLength wordBits sliceBits
  norm_num
  omega

private theorem halvings_le_of_le {t : ℕ} (h : t ≤ 2 ^ 63) : halvings t ≤ 71 := by
  unfold halvings sliceBits
  have := halvingSteps_le (sliceWidth t) 64
    (le_trans (sliceWidth_le t) (by norm_num; omega))
  omega

private theorem sum_range_getD_le {α : Type} (layers : List (List α)) (d : ℕ) :
    ((List.range d).map fun l => (layers.getD l []).length).sum ≤ (layers.map List.length).sum := by
  induction d generalizing layers with
  | zero => simp
  | succ d ih =>
    cases layers with
    | nil => simp
    | cons a ls =>
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        List.getD_cons_zero, List.getD_cons_succ]
      have := ih ls
      omega

private theorem tupleBits_le (blocks : List Block) (d W : ℕ)
    (h : ∀ b ∈ blocks, ((List.range d).map fun l => b.gatesAt l).sum + b.outputs ≤ W) :
    ((List.range d).map fun l => (blocks.map (·.gatesAt l)).sum).sum +
      (blocks.map Block.outputs).sum ≤ blocks.length * W := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have hb : (List.map b.gatesAt (List.range d)).sum + b.outputs ≤ W := h b List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, List.length_cons]
    rw [Nat.succ_mul]
    omega

private theorem div_ceil_le (n size : ℕ) : (n + size - 1) / size ≤ n := by
  rcases size with _ | s
  · simp
  · rcases n with _ | n
    · exact (Nat.div_eq_of_lt (by omega)).le
    · exact Nat.div_le_of_le_mul (by rw [show n + 1 + (s + 1) - 1 = n + 1 + s by omega]; nlinarith)

/-! ## The batches -/

/-- The AND layers of a batch. -/
def batchDepth (c : List (Block × (P → ℕ))) : ℕ := (c.map fun b => Dkg.depth b.1.menu).foldl max 0

/-- The symbolic state of the batch `c` with the tag `k` at its check. -/
def batchSym (c : List (Block × (P → ℕ))) (k : ℕ) : Sym :=
  ⟨.rerandomized, c.map (·.1), batchDepth c, k⟩

/-- The rounds of a batch. -/
def batchRounds (mode : ReshareMode) (c : List (Block × (P → ℕ))) : ℕ :=
  batchDepth c * mode.rounds + (2 * halvings (batchSym c 0).tupleBits + 6)

private theorem sumFrom_batches {M : Type} [AddCommMonoid M] (f : Sym → Instr P → M)
    (store : List (List Bit) → P → P) (g : ℕ → List (Block × (P → ℕ)) → M)
    (batches : List (List (Block × (P → ℕ)))) (k : ℕ)
    (h : ∀ c ∈ batches, c ≠ [] ∧ ∀ b ∈ c, b.1.wellFormed = true)
    (hf : ∀ c ∈ batches, ∀ k, Program.sumFrom f ⟨.idle, [], 0, k⟩ (batchProgram c store) = g k c) :
    Program.sumFrom f ⟨.idle, [], 0, k⟩ (batches.flatMap fun c => batchProgram c store) =
      ((batches.zipIdx k).map fun ck => g ck.2 ck.1).sum := by
  induction batches generalizing k with
  | nil => simp [Program.sumFrom]
  | cons c cs ih =>
    obtain ⟨hne, hwf⟩ := h c List.mem_cons_self
    obtain ⟨_, _, _, _, _, hsym, _⟩ := batch_facts ReshareMode.peer k c store hne hwf
    rw [List.flatMap_cons, Program.sumFrom_append, hsym]
    dsimp only
    rw [hf c List.mem_cons_self k, ih (k + 1) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
      (fun c' hc' => hf c' (List.mem_cons_of_mem _ hc'))]
    simp [List.zipIdx_cons]

private theorem tupleBits_eq {s : Sym} {c : List (Block × (P → ℕ))} (k : ℕ) (h3 : s.blocks = c.map (·.1))
    (h4 : s.layers = batchDepth c) : s.tupleBits = (batchSym c k).tupleBits := by
  simp only [Sym.tupleBits, batchSym, h3, h4]

private theorem batch_rounds (mode : ReshareMode) (k : ℕ) (c : List (Block × (P → ℕ)))
    (store : List (List Bit) → P → P) (hne : c ≠ []) (hwf : ∀ b ∈ c, b.1.wellFormed = true) :
    Program.rounds mode ⟨.idle, [], 0, k⟩ (batchProgram c store) = batchRounds mode c := by
  obtain ⟨sA, -, -, h3, h4, -, hr⟩ := batch_facts mode k c store hne hwf
  rw [hr, batchRounds, tupleBits_eq 0 h3 h4]
  rfl

/-! ## The batches of `treeGen` -/

/-- The batches of `treeGen`. -/
def genBatches (circuits : RowCircuits) (size : ℕ) (publicParam : PublicParam) (tree : Tree)
    (count : ℕ) : List (List (Block × (GenPub → ℕ))) :=
  chunks size ((genKinds tree count).map (genBlock circuits publicParam))

/-- Each key contributes one block per chain and one commitment block. -/
theorem genKinds_length (tree : Tree) (count : ℕ) : (genKinds tree count).length = count * (V + 1) := by
  simp [genKinds, List.length_flatMap, Nat.mul_add]

private theorem genBatches_length (circuits : RowCircuits) (size : ℕ) (publicParam : PublicParam)
    (tree : Tree) (count : ℕ) :
    (genBatches circuits size publicParam tree count).length =
      (count * (V + 1) + size - 1) / size := by
  rw [genBatches, chunks_length, List.length_map, genKinds_length]

private theorem genBatches_ok (circuits : RowCircuits)
    (hout : ∀ publicParam kind, 0 < (circuits publicParam kind).outputs.length) (size : ℕ)
    (publicParam : PublicParam) (tree : Tree) (count : ℕ) :
    ∀ c ∈ genBatches circuits size publicParam tree count,
      c ≠ [] ∧ ∀ b ∈ c, b.1.wellFormed = true := by
  intro c hc
  obtain ⟨hne, hmem⟩ := chunks_mem hc
  refine ⟨hne, fun b hb => ?_⟩
  obtain ⟨kind, -, rfl⟩ := List.mem_map.1 (hmem b hb)
  exact genBlock_wellFormed circuits hout publicParam kind

private theorem genBatches_length_le (circuits : RowCircuits) (size : ℕ) (publicParam : PublicParam)
    (tree : Tree) (count : ℕ) :
    ∀ c ∈ genBatches circuits size publicParam tree count,
      c.length ≤ min size (count * (V + 1)) := by
  intro c hc
  simp only [genBatches, chunks, List.mem_map, List.mem_range] at hc
  obtain ⟨k, -, rfl⟩ := hc
  simp only [List.length_take, List.length_drop, List.length_map, genKinds_length]
  omega

/-- A ceremony instruction is an input from its block list or one of the fixed batch
instructions. -/
theorem mem_ceremonyProgram {size : ℕ} {items : List (Block × (P → ℕ))}
    {store : List (List Bit) → P → P} {i : Instr P} (h : i ∈ ceremonyProgram size items store) :
    (∃ b ∈ items, i = .input b.1 b.2) ∨ i = .and ∨ i = .out ∨ i = .rerand ∨ i = .check ∨
      i = .open store := by
  simp only [ceremonyProgram, List.mem_flatMap] at h
  obtain ⟨c, hc, hi⟩ := h
  have hmem := (chunks_mem hc).2
  simp only [batchProgram, List.mem_append, List.mem_map, List.mem_cons,
    List.mem_nil_iff, or_false] at hi
  rcases hi with (⟨b, hb, rfl⟩ | hi) | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, hmem b hb, rfl⟩
  · exact Or.inr (Or.inl (List.eq_of_mem_replicate hi))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

section TreeGen

variable (circuits : RowCircuits) (size : ℕ) (publicParam : PublicParam) (tree : Tree) (count : ℕ)

private theorem treeGen_symFrom_ceremony
    (hout : ∀ publicParam kind, 0 < (circuits publicParam kind).outputs.length) :
    Program.symFrom Sym.start (ceremonyProgram size
        ((genKinds tree count).map (genBlock (P := GenPub) circuits publicParam))
        (fun values pub => { pub with opened := pub.opened ++ values })) =
      some ⟨.idle, [], 0, (genBatches circuits size publicParam tree count).length⟩ := by
  rw [ceremonyProgram]
  rw [show chunks size ((genKinds tree count).map (genBlock (P := GenPub) circuits publicParam)) =
    genBatches circuits size publicParam tree count from rfl]
  rw [show (Sym.start : Sym) = ⟨.idle, [], 0, 0⟩ from rfl, symFrom_batches _ _ 0
    (genBatches_ok circuits hout size publicParam tree count), zero_add]

/-! ## The rounds -/

/-- The round count sums the rounds of the tree's batches. -/
theorem treeGen_rounds (hout : ∀ publicParam kind, 0 < (circuits publicParam kind).outputs.length)
    (mode : ReshareMode) :
    Program.rounds mode Sym.start (treeGen (C := C) circuits size publicParam tree count) =
      ((genBatches circuits size publicParam tree count).map (batchRounds mode)).sum := by
  unfold treeGen
  rw [Program.rounds_append, treeGen_symFrom_ceremony circuits size publicParam tree count hout]
  dsimp only
  rw [Program.rounds, ceremonyProgram]
  rw [show chunks size ((genKinds tree count).map (genBlock (P := GenPub) circuits publicParam)) =
    genBatches circuits size publicParam tree count from rfl]
  rw [show (Sym.start : Sym) = ⟨.idle, [], 0, 0⟩ from rfl,
    sumFrom_batches _ _ (fun _ c => batchRounds mode c) _ 0
      (genBatches_ok circuits hout size publicParam tree count)
      (fun c hc k => batch_rounds mode k c _ (genBatches_ok circuits hout size publicParam tree
        count c hc).1 (genBatches_ok circuits hout size publicParam tree count c hc).2)]
  rw [show (fun ck : List (Block × (GenPub → ℕ)) × ℕ => batchRounds mode ck.1) =
      batchRounds mode ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]
  simp [Program.rounds, Program.sumFrom, Instr.rounds]
  rfl

private theorem genBlock_bits (W : ℕ)
    (hW : ∀ kind, ((circuits publicParam kind).layers.map List.length).sum +
      (circuits publicParam kind).outputs.length ≤ W)
    (kind : RowKind) (d : ℕ) :
    ((List.range d).map fun l => (genBlock (P := GenPub) circuits publicParam kind).1.gatesAt l).sum +
      (genBlock (P := GenPub) circuits publicParam kind).1.outputs ≤ W := by
  have h1 := sum_range_getD_le (circuits publicParam kind).layers d
  have h2 := hW kind
  simp only [genBlock, Block.gatesAt, Block.outputs, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, Nat.zero_max]
  omega

private theorem genBatch_bounds (D W : ℕ) (hD : ∀ kind, (circuits publicParam kind).layers.length ≤ D)
    (hW : ∀ kind, ((circuits publicParam kind).layers.map List.length).sum +
      (circuits publicParam kind).outputs.length ≤ W) :
    ∀ c ∈ genBatches circuits size publicParam tree count,
      batchDepth c ≤ D ∧ (batchSym c 0).tupleBits ≤ min size (count * (V + 1)) * W := by
  intro c hc
  have hmem := (chunks_mem hc).2
  constructor
  · refine foldl_max_le _ _ _ (fun x hx => ?_) (Nat.zero_le _)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨kind, -, rfl⟩ := List.mem_map.1 (hmem b hb)
    simp only [genBlock, Dkg.depth, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      Nat.zero_max]
    exact hD kind
  · refine le_trans ?_ (Nat.mul_le_mul_right W (genBatches_length_le circuits size publicParam tree
      count c hc))
    have := tupleBits_le (c.map (·.1)) (batchDepth c) W (fun b hb => by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      obtain ⟨kind, -, rfl⟩ := List.mem_map.1 (hmem b' hb')
      exact genBlock_bits circuits publicParam W hW kind _)
    simpa [batchSym, Sym.tupleBits] using this

/-! ## The run is proper -/

private theorem depth_circuits_le (s : Sym) : depth s.circuits ≤ s.depth := by
  unfold Sym.circuits Sym.depth Dkg.depth
  rw [List.map_map]
  refine foldl_max_map_le _ _ _ (fun b _ => ?_) 0 0 le_rfl
  show (b.circuit 0).layers.length ≤ Dkg.depth b.menu
  unfold Block.circuit Dkg.depth
  cases h : b.menu with
  | nil => simp
  | cons c cs =>
    simp only [Nat.zero_min, List.getElem?_cons_zero, Option.getD_some]
    exact mem_le_foldl_max (List.mem_map_of_mem List.mem_cons_self)

private theorem labels_le_rounds (s : Sym) (i : Instr P) : i.labels s ≤ i.rounds .peer s := by
  cases i with
  | and =>
    simp only [Instr.labels, Instr.rounds, ReshareMode.rounds]
    have := depth_circuits_le s
    split_ifs <;> omega
  | check => simp only [Instr.labels, Instr.rounds]; omega
  | _ => simp [Instr.labels, Instr.rounds]

private theorem labels_le_rounds_program (s : Sym) (p : Program P) :
    p.labels s ≤ Program.rounds .peer s p :=
  Program.sumFrom_mono _ _ labels_le_rounds p s

/-- Tree generation uses a fixed instruction list. -/
theorem treeGen_static : (treeGen (C := C) circuits size publicParam tree count).static = true := by
  unfold Program.static treeGen
  rw [List.all_eq_true]
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · rcases mem_ceremonyProgram hi with ⟨b, hb, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨kind, -, rfl⟩ := List.mem_map.1 hb; rfl
    all_goals rfl
  · obtain rfl := List.mem_singleton.1 hi; rfl

/-- The tree computes its public result after the ceremony instructions. -/
theorem treeGen_publicLast :
    (treeGen (C := C) circuits size publicParam tree count).publicLast = true := by
  unfold Program.publicLast treeGen
  rw [List.dropWhile_append_of_pos]
  · rfl
  · intro i hi
    rcases mem_ceremonyProgram hi with ⟨b, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The circuit depth, gate count, output count and number of keys bound every tree generation
label below `labelSpace`. -/
theorem treeGen_labels_lt (hout : ∀ publicParam kind, 0 < (circuits publicParam kind).outputs.length)
    (hcount : count ≤ 2 ^ 16) (D W : ℕ) (hD : ∀ kind, (circuits publicParam kind).layers.length ≤ D)
    (hW : ∀ kind, ((circuits publicParam kind).layers.map List.length).sum +
      (circuits publicParam kind).outputs.length ≤ W) (hD32 : D ≤ 2 ^ 32) (hW32 : W ≤ 2 ^ 32) :
    (treeGen (C := C) circuits size publicParam tree count).labels Sym.start < labelSpace := by
  refine lt_of_le_of_lt (labels_le_rounds_program _ _) ?_
  rw [treeGen_rounds circuits size publicParam tree count hout .peer]
  have hlen : (genBatches circuits size publicParam tree count).length ≤ 2 ^ 16 * 59 := by
    rw [genBatches_length]
    refine le_trans (div_ceil_le _ _) ?_
    simp only [V]
    omega
  have hle : ((genBatches circuits size publicParam tree count).map (batchRounds .peer)).sum ≤
      (genBatches circuits size publicParam tree count).length * (2 ^ 32 + 149) := by
    rw [← List.length_map (f := batchRounds .peer), ← smul_eq_mul]
    refine List.sum_le_length_nsmul _ _ fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hd, hb⟩ := genBatch_bounds circuits size publicParam tree count D W hD hW c hc
    have hm : min size (count * (V + 1)) * W ≤ 2 ^ 63 := by
      have h1 : min size (count * (V + 1)) ≤ 2 ^ 16 * 59 := by simp only [V]; omega
      calc min size (count * (V + 1)) * W ≤ (2 ^ 16 * 59) * 2 ^ 32 := Nat.mul_le_mul h1 hW32
        _ ≤ 2 ^ 63 := by norm_num
    have hh := halvings_le_of_le (le_trans hb hm)
    unfold batchRounds
    simp only [ReshareMode.rounds, mul_one]
    omega
  refine lt_of_le_of_lt hle (lt_of_le_of_lt (Nat.mul_le_mul_right _ hlen) ?_)
  unfold labelSpace
  norm_num

/-! ## The hash inputs of the public step -/

/-- A lane input of a leaf or of a node of `Th` on the layer `layer`. -/
def TreeInput (publicParam : PublicParam) (layer : Layer) (input : Array UInt64) : Prop :=
  (∃ e payload, input = thInput publicParam (.leaf layer e) payload) ∨
    ∃ level index payload, input = thInput publicParam (.node layer level index) payload

private theorem nodeGo_treeInput (layer : Layer) (leaves : ℕ → OracleComp PublicSpec Digest)
    (hl : ∀ j, AllQueriesSatisfy (leaves j) (TreeInput publicParam layer)) :
    ∀ level j, AllQueriesSatisfy
      (Merkle.node.go (nodeHash (publicHash (C := C)).lanes publicParam layer) leaves level j)
      (TreeInput publicParam layer)
  | 0, j => hl j
  | level + 1, j => by
    simp only [Merkle.node.go]
    refine allQueriesSatisfy_bind (nodeGo_treeInput layer leaves hl level (2 * j)) fun _ =>
      allQueriesSatisfy_bind (nodeGo_treeInput layer leaves hl level (2 * j + 1)) fun _ => ?_
    simp only [nodeHash, th, publicHash]
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    exact (allQueriesSatisfy_query_iff _ _).2 (Or.inr ⟨_, _, _, rfl⟩)

private theorem treeRoot_treeInput (layer : Layer) (ends : ℕ → Vector Digest V) (j : ℕ) :
    AllQueriesSatisfy (Tsig.treeRoot (publicHash (C := C)) publicParam layer ends j)
      (TreeInput publicParam layer) := by
  unfold Tsig.treeRoot Merkle.node
  refine nodeGo_treeInput publicParam layer _ (fun e => ?_) _ _
  simp only [otsLeafHash, th, publicHash]
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  exact (allQueriesSatisfy_query_iff _ _).2 (Or.inl ⟨_, _, rfl⟩)

/-- The public step of `treeGen` asks `H` only at leaf and node inputs of `Th` on the layer of the
tree. Each other instruction has no hash call of a public step. -/
theorem treeGen_admissible :
    ∀ i ∈ treeGen (C := C) circuits size publicParam tree count,
      i.Admissible (TreeInput publicParam (treeLayer tree)) := by
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · rcases mem_ceremonyProgram hi with ⟨b, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;> trivial
  · obtain rfl := List.mem_singleton.1 hi
    intro pub
    apply (allQueriesSatisfy_def _ _).mp
    exact allQueriesSatisfy_bind (treeRoot_treeInput publicParam _ _ _) fun _ =>
      allQueriesSatisfy_pure _ _

end TreeGen

end ThresholdLeanXmss.Dkg.TreeGeneration

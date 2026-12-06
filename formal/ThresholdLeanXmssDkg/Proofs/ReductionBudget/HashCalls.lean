module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Facts
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.DealerReduction
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Programs

/-!
# Forwarded calls in the instruction list of a tree

Each input contributes its PRF points.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Dkg

variable {C : Committee} {P : Type}

/-- The forwarded calls of an instruction, allowing one evaluation of a Merkle root for a public step. -/
def instrCalls (C : Committee) : Instr P → ℕ
  | .input block _ => block.points.length * C.terms.length
  | .public _ => 2 * 2 ^ LAYER_HEIGHT - 1
  | _ => 0

private theorem batchSum (bs : List (Block × (P → ℕ))) (store : List (List Bit) → P → P) :
    ((batchProgram bs store).map (instrCalls C)).sum =
      (bs.map fun b => b.1.points.length * C.terms.length).sum := by
  simp [batchProgram, instrCalls, Function.comp_def]

private theorem batchesSum (bs : List (List (Block × (P → ℕ)))) (store : List (List Bit) → P → P) :
    ((bs.flatMap fun b => batchProgram b store).map (instrCalls C)).sum =
      (bs.flatten.map fun b => b.1.points.length * C.terms.length).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.flatMap_cons, List.flatten_cons, List.map_append, List.sum_append, batchSum, ih]

/-- The points of the row blocks and the commitment blocks, counting one PRF per term. -/
theorem genKinds_sum (tree : Tree) (count : ℕ) :
    ((genKinds tree count).map fun k => k.points.length * C.terms.length).sum =
      count * (3 * V + 1) * C.terms.length := by
  have rows (l : List ℕ) : ((l.flatMap fun k =>
      (List.finRange V).map fun i => RowKind.chainRow (treeLayer tree) (treeKey tree k) i).map
        fun k => k.points.length * C.terms.length).sum = l.length * (V * (3 * C.terms.length)) := by
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp [RowKind.points, Function.comp_def, Nat.add_mul, Nat.add_comm]
  unfold genKinds
  rw [List.map_append, List.sum_append, rows, List.length_range]
  simp [Function.comp_def, RowKind.points]
  ring

/-- A positive batch size includes every PRF point and the final public root. -/
theorem treeGen_sum_of_pos (circuits : RowCircuits) {size : ℕ} (h : 0 < size)
    (p : PublicParam) (tree : Tree) :
    ((treeGen (C := C) circuits size p tree (2 ^ LAYER_HEIGHT)).map (instrCalls C)).sum =
      genPoints * C.terms.length + (2 * 2 ^ LAYER_HEIGHT - 1) := by
  simp only [treeGen, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, instrCalls]
  unfold ceremonyProgram
  rw [batchesSum, chunks_flatten _ h _, List.map_map]
  exact congrArg (· + (2 * 2 ^ LAYER_HEIGHT - 1)) (genKinds_sum (C := C) tree _)

/-- One clear or operator evaluation spends at most one PRF per point and term, plus its root.
A batch size of zero omits all input instructions. -/
theorem treeGen_sum (circuits : RowCircuits) (size : ℕ) (p : PublicParam) (tree : Tree) :
    ((treeGen (C := C) circuits size p tree (2 ^ LAYER_HEIGHT)).map (instrCalls C)).sum ≤
      genPoints * C.terms.length + (2 * 2 ^ LAYER_HEIGHT - 1) := by
  simp only [treeGen, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, instrCalls]
  apply Nat.add_le_add_right
  unfold ceremonyProgram
  rw [batchesSum]
  cases size with
  | zero => simp [chunks]
  | succ n =>
    rw [chunks_flatten _ (Nat.zero_lt_succ _) _, List.map_map]
    exact (genKinds_sum (C := C) tree (2 ^ LAYER_HEIGHT)).le

/-- The sum of one clear evaluation, all operator evaluations and the top votes. -/
def ceremonyCalls (C : Committee) : ℕ :=
  (C.n + 1) * (genPoints * C.terms.length + (2 * 2 ^ LAYER_HEIGHT - 1)) + C.n * 2 ^ LAYER_HEIGHT

/-- For at least two operators the existing ceremony allowance covers all the evaluations and votes. -/
theorem ceremonyCalls_le (hn : 2 ≤ C.n) : ceremonyCalls C ≤ genReductionCalls C := by
  rw [ceremonyCalls, terms_length_eq, genReductionCalls, pow_add]
  generalize (2 ^ LAYER_HEIGHT) = N
  generalize hP : genPoints * termCount C = P
  have eq : 2 * termCount C * genPoints = 2 * P := by rw [← hP]; ring
  rw [eq]
  have hroot := Nat.mul_le_mul_left (C.n + 1) (Nat.sub_le (2 * N) 1)
  have hP' := Nat.mul_le_mul_right P hn
  have hN := Nat.mul_le_mul_right N hn
  nlinarith

/-- The singleton has one term. Its two full roots and the extra top vote exceed the allowance. -/
theorem singleton_count (C : Committee) (hn : C.n = 1) :
    genPoints = 11468800 ∧ genReductionCalls C = 23199744 ∧
      ceremonyCalls C = 23265278 ∧ ceremonyCalls C - genReductionCalls C = 65534 := by
  have ht : C.t = 1 := by have := C.one_le_t; unfold Committee.n at hn; omega
  rw [ceremonyCalls, terms_length_eq, genReductionCalls, termCount, hn, ht]
  decide

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

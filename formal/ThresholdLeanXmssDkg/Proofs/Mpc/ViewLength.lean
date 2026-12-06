module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Relation

/-!
# View lengths before a check

Honest holders of each term have views of the same length in both runs. The batch's tuple bit
count bounds this length.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {C : Committee} {P : Type}

private theorem foldl_max_ge (l : List ℕ) : ∀ acc, acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l with
  | nil => exact fun acc => ⟨le_rfl, by simp⟩
  | cons y l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (max acc y)
    refine ⟨(le_max_left acc y).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right acc x).trans h1
    · exact h2 x hx

private theorem Block.gates_le_gatesAt (b : Block) (l : ℕ) :
    ((b.circuit 0).layers.getD l []).length ≤ b.gatesAt l := by
  unfold Block.circuit Block.gatesAt
  cases hm : b.menu with
  | nil => simp
  | cons c cs =>
    refine (foldl_max_ge _ 0).2 _ ?_
    simp

private theorem Block.outputs_le (b : Block) : (b.circuit 0).outputs.length ≤ b.outputs := by
  unfold Block.circuit Block.outputs
  cases hm : b.menu with
  | nil => simp
  | cons c cs =>
    refine (foldl_max_ge _ 0).2 _ ?_
    simp

private theorem length_layerGates (cs : List Circuit) (l : ℕ) :
    (layerGates cs l).length = (cs.map fun c => (c.layers.getD l []).length).sum := by
  unfold layerGates
  rw [List.length_flatMap]
  conv_rhs => rw [← List.zipIdx_map_fst 0 cs, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨c, k⟩ := p
  simp

/-- The number of circuit outputs is the sum of the output counts of the circuits. -/
theorem length_circuitOutputs (cs : List Circuit) :
    (circuitOutputs cs).length = (cs.map fun c => c.outputs.length).sum := by
  unfold circuitOutputs
  rw [List.length_flatMap]
  conv_rhs => rw [← List.zipIdx_map_fst 0 cs, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨c, k⟩ := p
  simp

private theorem sum_range_mono (f : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    ((List.range m).map f).sum ≤ ((List.range n).map f).sum := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp [List.range_succ])

/-- The tuple bits of the open batch are at most its bound `tupleBits`. -/
theorem Sym.tupleCounts_sum_le (s : Sym) : s.tupleCounts.sum ≤ s.tupleBits := by
  have gates : ∀ l, (layerGates s.circuits l).length ≤ (s.blocks.map (·.gatesAt l)).sum := by
    intro l
    rw [length_layerGates, Sym.circuits, List.map_map]
    exact List.sum_le_sum fun b _ => b.gates_le_gatesAt l
  have outs : (circuitOutputs s.circuits).length ≤ (s.blocks.map Block.outputs).sum := by
    rw [length_circuitOutputs, Sym.circuits, List.map_map]
    exact List.sum_le_sum fun b _ => b.outputs_le
  have layers : ((List.range (min s.layers (Dkg.depth s.circuits))).map fun l =>
      (layerGates s.circuits l).length).sum ≤
      ((List.range s.layers).map fun l => (s.blocks.map (·.gatesAt l)).sum).sum :=
    (sum_range_mono _ (min_le_left _ _)).trans (List.sum_le_sum fun l _ => gates l)
  unfold Sym.tupleCounts Sym.tupleBits
  split_ifs <;> simp only [List.sum_append, List.sum_cons, List.sum_nil] <;> omega

/-- Before the check, the batch's tuple bit count bounds the common view length. Rounding the
view budget up to a power of two also bounds this length. -/
theorem Views.before_check {s : Sym} {stL stR : C.Party → Option (ExecState C P)}
    (h : Views s stL stR) (hst : s.stage = .rerandomized) :
    ∃ len : C.Term → ℕ, (∀ T, len T ≤ s.tupleCounts.sum) ∧
      (∀ T, len T ≤ 2 ^ Nat.clog 2 s.viewBits) ∧
      (∀ i a, stL i = some a → ∀ T, i ∈ C.holders T → (a.run.history T).length = len T) ∧
      ∀ i a, stR i = some a → ∀ T, i ∈ C.holders T → (a.run.history T).length = len T := by
  obtain ⟨len, hb, eL, eR⟩ := h
  have b : ∀ T, len T ≤ s.tupleCounts.sum := fun T => by
    simpa [Sym.historyBound, hst] using hb T
  refine ⟨len, b, fun T => ?_, eL, eR⟩
  refine (b T).trans ((s.tupleCounts_sum_le).trans ?_)
  refine le_trans ?_ (Nat.le_pow_clog (by norm_num) _)
  simp [Sym.viewBits, viewBitsOf]

end ThresholdLeanXmss.Mpc

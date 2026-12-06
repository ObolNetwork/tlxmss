module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Facts
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.DealerOutputs

/-!
# The clear evaluation of `treeGen` is the tree of the dealer

The layers of a batch in the clear are the layers of each circuit, so the opened values of a batch
are the values of its circuits.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {P : Type}

/-! ## The layers of one circuit -/

/-- One AND layer of one circuit in the clear. -/
def stepLayer (c : Circuit) (l : ℕ) (w : List Bit) : List Bit :=
  w ++ (c.layers.getD l []).map fun ab => ab.1.eval w * ab.2.eval w

/-- The layers `l` to `l + n - 1` of one circuit in the clear. -/
def iterLayers (c : Circuit) : ℕ → ℕ → List Bit → List Bit
  | _, 0, w => w
  | l, n + 1, w => iterLayers c (l + 1) n (stepLayer c l w)

private theorem iterLayers_eq (c : Circuit) : ∀ (n l : ℕ) (w : List Bit), c.layers.length ≤ l + n →
    iterLayers c l n w =
      (c.layers.drop l).foldl (fun w layer => w ++ layer.map fun ab => ab.1.eval w * ab.2.eval w) w
  | 0, l, w, h => by simp [iterLayers, List.drop_eq_nil_of_le (show c.layers.length ≤ l by omega)]
  | n + 1, l, w, h => by
    rw [iterLayers, iterLayers_eq c n (l + 1) _ (by omega)]
    by_cases hl : l < c.layers.length
    · rw [List.drop_eq_getElem_cons hl, List.foldl_cons, stepLayer, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hl, Option.getD_some]
    · rw [List.drop_eq_nil_of_le (show c.layers.length ≤ l by omega),
        List.drop_eq_nil_of_le (show c.layers.length ≤ l + 1 by omega), stepLayer,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp

/-- Evaluating enough layers supplies the wire values for every circuit output. -/
theorem eval_eq_iterLayers (c : Circuit) (n : ℕ) (h : c.layers.length ≤ n) (x : List Bit) :
    c.eval x = c.outputs.map (·.eval (iterLayers c 0 n x)) := by
  rw [iterLayers_eq c n 0 x (by omega), List.drop_zero]
  rfl

/-! ## The layers of a batch -/

/-- The gates of a layer of the circuits `cs`, with the indices from `n`. -/
private def gatesFrom (cs : List Circuit) (n l : ℕ) : List (ℕ × Affine × Affine) :=
  (cs.zipIdx n).flatMap fun ck => (ck.1.layers.getD l []).map fun ab => (ck.2, ab)

/-- `layerEval` with the indices of the blocks from `n`. -/
private def layerEvalFrom (gates : List (ℕ × Affine × Affine)) (blocks : List (List Bit)) (n : ℕ) :
    List (List Bit) :=
  (blocks.zipIdx n).map fun wk =>
    wk.1 ++ ((gates.filter (·.1 = wk.2)).map fun g => g.2.1.eval wk.1 * g.2.2.eval wk.1)

private theorem layerEval_eq (cs : List Circuit) (l : ℕ) (blocks : List (List Bit)) :
    layerEval (layerGates cs l) blocks = layerEvalFrom (gatesFrom cs 0 l) blocks 0 := rfl

private theorem gatesFrom_cons (c : Circuit) (cs : List Circuit) (n l : ℕ) :
    gatesFrom (c :: cs) n l = (c.layers.getD l []).map (fun ab => (n, ab)) ++ gatesFrom cs (n + 1) l :=
  rfl

private theorem gatesFrom_filter_lt (cs : List Circuit) (n l k : ℕ) (hk : k < n) :
    (gatesFrom cs n l).filter (·.1 = k) = [] := by
  rw [List.filter_eq_nil_iff]
  intro g hg
  simp only [gatesFrom, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨⟨c, j⟩, hj, ab, -, rfl⟩ := hg
  have := (List.mem_zipIdx hj).1
  simp only [decide_eq_true_eq]
  omega

private theorem filter_map_pair (L : List (Affine × Affine)) (n k : ℕ) :
    (L.map fun ab => (n, ab)).filter (·.1 = k) = if n = k then L.map (fun ab => (n, ab)) else [] := by
  split_ifs with h
  · rw [List.filter_eq_self]
    intro g hg
    obtain ⟨ab, -, rfl⟩ := List.mem_map.1 hg
    simp [h]
  · rw [List.filter_eq_nil_iff]
    intro g hg
    obtain ⟨ab, -, rfl⟩ := List.mem_map.1 hg
    simp [h]

private theorem layerEvalFrom_eq (l : ℕ) : ∀ (cs : List Circuit) (ws : List (List Bit)) (n : ℕ)
    (G : List (ℕ × Affine × Affine)), ws.length = cs.length →
    (∀ k, n ≤ k → G.filter (·.1 = k) = (gatesFrom cs n l).filter (·.1 = k)) →
    layerEvalFrom G ws n = (cs.zip ws).map fun cw => stepLayer cw.1 l cw.2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _ => absurd hlen (by simp)
  | _ :: _, [], _, _, hlen, _ => absurd hlen (by simp)
  | c :: cs, w :: ws, n, G, hlen, hG => by
    have hhead : G.filter (·.1 = n) = (c.layers.getD l []).map (fun ab => (n, ab)) := by
      rw [hG n le_rfl, gatesFrom_cons, List.filter_append, gatesFrom_filter_lt cs (n + 1) l n
        (by omega), List.append_nil, filter_map_pair, ite_eq_left rfl]
    have htail := layerEvalFrom_eq l cs ws (n + 1) G (by simpa using hlen) fun k hk => by
      rw [hG k (by omega), gatesFrom_cons, List.filter_append, filter_map_pair,
        ite_eq_right (by omega), List.nil_append]
    simp only [layerEvalFrom, List.zipIdx_cons, List.map_cons, List.zip_cons_cons] at htail ⊢
    rw [htail, hhead, List.map_map]
    rfl

/-- A batch layer applies each circuit's layer to that circuit's wires. -/
theorem layerEval_layerGates (cs : List Circuit) (l : ℕ) (ws : List (List Bit))
    (h : ws.length = cs.length) :
    layerEval (layerGates cs l) ws = (cs.zip ws).map fun cw => stepLayer cw.1 l cw.2 := by
  rw [layerEval_eq]
  exact layerEvalFrom_eq l cs ws 0 _ h fun _ _ => rfl

/-- Pairing the circuit list again preserves the circuit attached to each mapped result. -/
theorem zip_map_zip {α β γ : Type} : ∀ (cs : List α) (xs : List β) (f : α × β → γ),
    cs.zip ((cs.zip xs).map f) = (cs.zip xs).map fun p => (p.1, f p)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, x :: xs, f => by
    simp only [List.zip_cons_cons, List.map_cons, zip_map_zip cs xs f]

/-! ## The outputs of a batch -/

/-- `circuitOutputs` with the indices of the circuits from `n`. -/
def outputsFrom (cs : List Circuit) (n : ℕ) : List (ℕ × Affine) :=
  (cs.zipIdx n).flatMap fun ck => ck.1.outputs.map fun a => (ck.2, a)

/-- Reading the collected output wires gives the concatenation of the individual circuit
outputs. -/
theorem outputsFrom_eval (G : Circuit × List Bit → List Bit) : ∀ (cs : List Circuit)
    (xs : List (List Bit)) (n : ℕ) (W : List (List Bit)), xs.length = cs.length →
    (∀ j, j < cs.length → W.getD (n + j) [] = ((cs.zip xs).map G).getD j []) →
    (outputsFrom cs n).map (fun ka => ka.2.eval (W.getD ka.1 [])) =
      ((cs.zip xs).map fun p => p.1.outputs.map (·.eval (G p))).flatten
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _ => absurd hlen (by simp)
  | _ :: _, [], _, _, hlen, _ => absurd hlen (by simp)
  | c :: cs, x :: xs, n, W, hlen, hW => by
    have h0 := hW 0 (by simp)
    have htail := outputsFrom_eval G cs xs (n + 1) W (by simpa using hlen) fun j hj => by
      have := hW (j + 1) (by simp; omega)
      rw [show n + (j + 1) = n + 1 + j by omega] at this
      simpa using this
    simp only [outputsFrom, List.zipIdx_cons, List.flatMap_cons, List.map_append, List.zip_cons_cons,
      List.map_cons, List.flatten_cons, Nat.add_zero] at h0 htail ⊢
    rw [htail, List.map_map]
    simp only [List.getD_eq_getElem?_getD] at h0
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp [h0]

/-! ## The opened parts -/

/-- The first width selects the initial opened bits and shifts the offsets for the remaining
widths. -/
theorem parts_cons (w : ℕ) (ws : List ℕ) (opened : ℕ → Bit) :
    parts (w :: ws) opened = vector w opened :: parts ws (fun g => opened (w + g)) := by
  simp only [parts, List.zipIdx_cons, List.map_cons, List.take_zero, List.sum_nil, Nat.zero_add,
    List.zipIdx_succ, List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨width, k⟩ _ => ?_
  simp [List.take_succ_cons, Nat.add_assoc]

/-- Splitting a flattened opening at its original widths recovers each vector of bits. -/
theorem parts_flatten : ∀ (vs : List (List Bit)) (opened : ℕ → Bit),
    (∀ g, opened g = vs.flatten.getD g 0) → parts (vs.map List.length) opened = vs
  | [], _, _ => rfl
  | v :: vs, opened, h => by
    rw [List.map_cons, parts_cons, parts_flatten vs _ fun g => by
      rw [h, List.flatten_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]]
    congr 1
    apply List.ext_getElem
    · simp [vector]
    · intro g h1 h2
      simp only [vector, List.getElem_map, List.getElem_range, h, List.flatten_cons,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simpa [vector] using h1), List.getElem?_eq_getElem h2,
        Option.getD_some]

/-! ## The steps in the clear with a fixed hash -/

section Steps

variable (hash : Tsig.Hash C Id) (seeds : C.Term → Seed)

/-- Lifting a fixed hash gives the deterministic threshold value at each point. -/
theorem F_pureHash (p : Tsig.Point) :
    Tsig.F (pureHash (hs := hs) hash) seeds p = pure (Tsig.F hash seeds p).run := by
  simp only [Tsig.F, pureHash, List.mapM_pure, pure_bind, Id.run_bind, mapM_run, Id.run_pure]

private theorem clearStep_of_clear {s s' : ClearState P} {i : Instr P} (hf : s.failed = false)
    (h : i.clear (pureHash (hs := hs) hash) seeds none s = pure (some s')) :
    Instr.clearStep (pureHash (hs := hs) hash) seeds none s i = pure s' := by
  unfold Instr.clearStep
  rw [ite_eq_right (by simp [hf]), h, pure_bind]

private theorem clear_input (s : ClearState P) (block : Block) (select : P → ℕ) :
    (Instr.input block select).clear (pureHash (hs := hs) hash) seeds none s =
      pure (some { s with
        wires := s.wires ++ [(block.points.map fun p => (Tsig.F hash seeds p).run).flatMap bitsOfDigest]
        shadow := s.shadow ++ [[]]
        circuits := s.circuits ++ [block.circuit (select s.pub)] }) := by
  have hF : Tsig.F (pureHash (hs := hs) hash) seeds = fun p => pure (Tsig.F hash seeds p).run :=
    funext (F_pureHash hash seeds)
  simp only [Instr.clear, hF, List.mapM_pure, pure_bind]
  rfl

private theorem clear_and (s : ClearState P) (h : s.layer < depth s.circuits) :
    (Instr.and : Instr P).clear (pureHash (hs := hs) hash) seeds none s =
      pure (some { s with
        wires := layerEval (layerGates s.circuits s.layer) s.wires
        shadow := layerEval (layerGates s.circuits s.layer) s.shadow
        layer := s.layer + 1 }) := by
  simp only [Instr.clear, ite_eq_left h]

private theorem clear_out (s : ClearState P) :
    (Instr.out : Instr P).clear (pureHash (hs := hs) hash) seeds none s =
      pure (some { s with pending :=
        ((outputsFrom s.circuits 0).map fun ka => ka.2.eval (s.wires.getD ka.1 []),
          (outputsFrom s.circuits 0).map fun ka => ka.2.eval (s.shadow.getD ka.1 [])) }) := rfl

private theorem clear_inputs :
    ∀ (c : List (Block × (P → ℕ))) (s : ClearState P), s.failed = false →
      (c.map fun b => (Instr.input b.1 b.2 : Instr P)).foldlM
          (Instr.clearStep (pureHash (hs := hs) hash) seeds none) s =
        pure { s with
          wires := s.wires ++ c.map fun b =>
            (b.1.points.map fun p => (Tsig.F hash seeds p).run).flatMap bitsOfDigest
          shadow := s.shadow ++ c.map fun _ => []
          circuits := s.circuits ++ c.map fun b => b.1.circuit (b.2 s.pub) }
  | [], s, _ => by simp
  | b :: c, s, hf => by
    rw [List.map_cons, List.foldlM_cons, clearStep_of_clear (hs := hs) hash seeds hf
      (clear_input (hs := hs) hash seeds s b.1 b.2), pure_bind, clear_inputs c]
    all_goals first | exact hf | simp

private theorem clear_ands (cs : List Circuit) (pend : List Bit × List Bit) (pub : P)
    (ops : List (List Bit × List Bit)) : ∀ (n l : ℕ) (ws sh : List (List Bit)),
    l + n ≤ depth cs → ws.length = cs.length →
    ∃ sh', (List.replicate n (Instr.and : Instr P)).foldlM
        (Instr.clearStep (pureHash (hs := hs) hash) seeds none) ⟨ws, sh, cs, l, pend, pub, ops, false⟩ =
      pure ⟨(cs.zip ws).map (fun p => iterLayers p.1 l n p.2), sh', cs, l + n, pend, pub, ops, false⟩
  | 0, l, ws, sh, _, hlen => ⟨sh, by
      simp only [List.replicate_zero, List.foldlM_nil, Nat.add_zero]
      congr
      apply List.ext_getElem (by simp [hlen])
      intro j h1 h2
      simp [iterLayers]⟩
  | n + 1, l, ws, sh, hd, hlen => by
    have hstep := clearStep_of_clear (hs := hs) hash seeds (s := ⟨ws, sh, cs, l, pend, pub, ops, false⟩)
      rfl (clear_and (hs := hs) hash seeds _ (show l < depth cs by omega))
    obtain ⟨sh', hrest⟩ := clear_ands cs pend pub ops n (l + 1)
      (layerEval (layerGates cs l) ws) (layerEval (layerGates cs l) sh) (by omega)
      (by rw [layerEval_layerGates cs l ws hlen]; simp [hlen])
    refine ⟨sh', ?_⟩
    rw [List.replicate_succ, List.foldlM_cons, hstep, pure_bind]
    dsimp only
    rw [hrest, layerEval_layerGates cs l ws hlen, zip_map_zip, List.map_map,
      show l + 1 + n = l + (n + 1) by omega]
    rfl

/-- The input bits of a block of the kind `kind` in the clear. -/
def kindInput (kind : RowKind) : List Bit :=
  (kind.points.map fun p => (Tsig.F hash seeds p).run).flatMap bitsOfDigest

private theorem clear_tail (cs : List Circuit) (W sh : List (List Bit)) (l : ℕ) (pub : P)
    (ops : List (List Bit × List Bit)) (store : List (List Bit) → P → P) :
    [Instr.out, Instr.rerand, Instr.check, Instr.open store].foldlM
        (Instr.clearStep (pureHash (hs := hs) hash) seeds none) ⟨W, sh, cs, l, ([], []), pub, ops, false⟩ =
      pure ⟨[], [], [], 0, ([], []),
        store (parts (cs.map (·.outputs.length)) fun g =>
          ((outputsFrom cs 0).map fun ka => ka.2.eval (W.getD ka.1 [])).getD g 0) pub,
        ops ++ [((outputsFrom cs 0).map fun ka => ka.2.eval (W.getD ka.1 []),
          (outputsFrom cs 0).map fun ka => ka.2.eval (sh.getD ka.1 []))], false⟩ := by
  rw [List.foldlM_cons, clearStep_of_clear (hs := hs) hash seeds rfl (clear_out (hs := hs) hash seeds _),
    pure_bind, List.foldlM_cons, clearStep_of_clear (hs := hs) hash seeds rfl rfl, pure_bind,
    List.foldlM_cons, clearStep_of_clear (hs := hs) hash seeds rfl rfl, pure_bind,
    List.foldlM_cons, clearStep_of_clear (hs := hs) hash seeds rfl rfl, pure_bind, List.foldlM_nil]

private theorem clear_batch (circuits : RowCircuits) (publicParam : PublicParam) (ks : List RowKind)
    (store : List (List Bit) → P → P) (pub : P) (ops : List (List Bit × List Bit)) :
    ∃ o, (batchProgram (ks.map (genBlock (P := P) circuits publicParam)) store).foldlM
        (Instr.clearStep (pureHash (hs := hs) hash) seeds none) ⟨[], [], [], 0, ([], []), pub, ops, false⟩ =
      pure ⟨[], [], [], 0, ([], []),
        store (ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)) pub,
        ops ++ [o], false⟩ := by
  have hd : ((ks.map (genBlock (P := P) circuits publicParam)).map fun b => Dkg.depth b.1.menu).foldl
      max 0 = depth (ks.map (circuits publicParam)) := by
    simp [genBlock, Dkg.depth, List.map_map, Function.comp_def]
  have h1 : ((ks.map (genBlock (P := P) circuits publicParam)).map fun b =>
      (b.1.points.map fun p => (Tsig.F hash seeds p).run).flatMap bitsOfDigest) =
      ks.map (kindInput hash seeds) := by
    rw [List.map_map]; rfl
  have h2 : ((ks.map (genBlock (P := P) circuits publicParam)).map fun b => b.1.circuit (b.2 pub)) =
      ks.map (circuits publicParam) := by
    rw [List.map_map]; rfl
  have h3 : ((ks.map (genBlock (P := P) circuits publicParam)).map fun _ => ([] : List Bit)) =
      ks.map fun _ => [] := by
    rw [List.map_map]; rfl
  obtain ⟨sh', hands⟩ := clear_ands (hs := hs) hash seeds (ks.map (circuits publicParam)) ([], []) pub ops
    (depth (ks.map (circuits publicParam))) 0 (ks.map (kindInput hash seeds)) (ks.map fun _ => [])
    (by omega) (by simp)
  have hz : (ks.map (circuits publicParam)).zip (ks.map (kindInput hash seeds)) =
      ks.map fun k => (circuits publicParam k, kindInput hash seeds k) := List.zip_map'
  refine ⟨?o, ?_⟩
  rotate_left
  rw [batchProgram, List.foldlM_append, List.foldlM_append,
    clear_inputs (hs := hs) hash seeds _ _ rfl, pure_bind]
  simp only [List.nil_append, h1, h2, h3]
  rw [hd, hands, pure_bind, clear_tail]
  have hP1 : (outputsFrom (ks.map (circuits publicParam)) 0).map (fun ka => ka.2.eval
      ((((ks.map (circuits publicParam)).zip (ks.map (kindInput hash seeds))).map fun p =>
        iterLayers p.1 0 (depth (ks.map (circuits publicParam))) p.2).getD ka.1 [])) =
      (ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)).flatten := by
    rw [outputsFrom_eval (fun p => iterLayers p.1 0 (depth (ks.map (circuits publicParam))) p.2) _
      (ks.map (kindInput hash seeds)) 0 _ (by simp) (fun j _ => by rw [Nat.zero_add]), hz,
      List.map_map]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    dsimp only [Function.comp_apply]
    have hmem : (circuits publicParam k).layers.length ∈
        (ks.map (circuits publicParam)).map (·.layers.length) :=
      List.mem_map.2 ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, rfl⟩
    exact (eval_eq_iterLayers _ _ (mem_le_foldl_max hmem) _).symm
  have hw : (ks.map (circuits publicParam)).map (·.outputs.length) =
      (ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)).map List.length := by
    simp [Circuit.eval, Function.comp_def]
  rw [show ∀ O : ℕ → Bit, (∀ g, O g =
      (ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)).flatten.getD g 0) →
      parts ((ks.map (circuits publicParam)).map (·.outputs.length)) O =
        ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k) from
      fun O hO => by rw [hw]; exact parts_flatten _ O hO]
  intro g
  exact congrArg (·.getD g 0) hP1

private theorem clear_batches (circuits : RowCircuits) (publicParam : PublicParam) :
    ∀ (Ks : List (List RowKind)) (opened : List (List Bit)) (ops : List (List Bit × List Bit)),
    ∃ ops', (Ks.flatMap fun ks => batchProgram (ks.map (genBlock (P := GenPub) circuits publicParam))
        (fun values pub => { pub with opened := pub.opened ++ values })).foldlM
        (Instr.clearStep (pureHash (hs := hs) hash) seeds none)
        (⟨[], [], [], 0, ([], []), ⟨opened, none⟩, ops, false⟩ : ClearState GenPub) =
      pure (⟨[], [], [], 0, ([], []), ⟨opened ++ (Ks.map fun ks => ks.map fun k =>
        (circuits publicParam k).eval (kindInput hash seeds k)).flatten, none⟩, ops', false⟩ :
          ClearState GenPub)
  | [], opened, ops => ⟨ops, by simp⟩
  | ks :: Ks, opened, ops => by
    obtain ⟨o, h1⟩ := clear_batch (hs := hs) hash seeds circuits publicParam ks
      (fun values pub => { pub with opened := pub.opened ++ values }) (⟨opened, none⟩ : GenPub) ops
    obtain ⟨ops', h2⟩ := clear_batches circuits publicParam Ks
      (opened ++ ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)) (ops ++ [o])
    refine ⟨ops', ?_⟩
    rw [List.flatMap_cons, List.foldlM_append, h1, pure_bind]
    dsimp only
    rw [h2]
    simp

/-! ## The public step -/

private theorem simulateQ_nodeGo (publicParam : PublicParam) (layer : Layer)
    (leavesP : ℕ → OracleComp PublicSpec Digest) (leavesI : ℕ → Id Digest)
    (hl : ∀ e, simulateQ (publicImpl (pureHash (hs := hs) hash)) (leavesP e) = pure (leavesI e).run) :
    ∀ level j, simulateQ (publicImpl (pureHash (hs := hs) hash))
      (Merkle.node.go (nodeHash (publicHash (C := C)).lanes publicParam layer) leavesP level j) =
      pure (Merkle.node.go (nodeHash hash.lanes publicParam layer) leavesI level j).run
  | 0, j => hl j
  | level + 1, j => by
    simp only [Merkle.node.go, simulateQ_bind, simulateQ_nodeGo publicParam layer leavesP leavesI hl
      level, pure_bind, Id.run_bind]
    simp only [nodeHash, th, publicHash, simulateQ_bind, simulateQ_pure, pureHash, Id.run_bind,
      Id.run_pure]
    rfl

/-- The public handler for a fixed hash computes the same Merkle root as direct evaluation. -/
theorem simulateQ_treeRoot (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (j : ℕ) :
    simulateQ (publicImpl (pureHash (hs := hs) hash))
        (Tsig.treeRoot (publicHash (C := C)) publicParam layer ends j) =
      pure (Tsig.treeRoot hash publicParam layer ends j).run := by
  unfold Tsig.treeRoot Merkle.node
  refine simulateQ_nodeGo hash publicParam layer _ _ (fun e => ?_) _ _
  simp only [otsLeafHash, th, publicHash, simulateQ_bind, simulateQ_pure, pureHash, Id.run_bind,
    Id.run_pure]
  rfl

/-! ## The opened values of `treeGen` -/

private theorem genKinds_rows_length (tree : Tree) (count : ℕ) :
    ((List.range count).flatMap fun k =>
      (List.finRange V).map fun i => RowKind.chainRow (treeLayer tree) (treeKey tree k) i).length =
      V * count := by
  rw [length_flatMap_eq _ V (by simp), List.length_range]

private theorem getElem?_genKinds_row (tree : Tree) (count k i : ℕ) (hk : k < count) (hi : i < V) :
    (genKinds tree count)[V * k + i]? = some (.chainRow (treeLayer tree) (treeKey tree k) ⟨i, hi⟩) := by
  rw [genKinds, List.getElem?_append_left (by rw [genKinds_rows_length]; nlinarith),
    getElem?_flatMap_const _ V (by simp) _ _ _ hi]
  simp [List.getElem?_range hk, hi]

private theorem getElem?_genKinds_commitment (tree : Tree) (count k : ℕ) (hk : k < count) :
    (genKinds tree count)[V * count + k]? = some (.commitment (treeLayer tree) (treeKey tree k)) := by
  rw [genKinds, List.getElem?_append_right (by rw [genKinds_rows_length]; omega),
    genKinds_rows_length, Nat.add_sub_cancel_left]
  simp [List.getElem?_range hk]

/-- The reference circuit emits the bits of the masked row entries followed by the chain end. -/
theorem reference_chainRow (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) :
    (RowKind.reference hash publicParam (fun p => (Tsig.F hash seeds p).run) (.chainRow layer e i)).run =
      bitsOfDigest (chainRowAt hash publicParam seeds layer e i).run.1 ++
        bitsOfDigest (chainRowAt hash publicParam seeds layer e i).run.2.1 ++
        bitsOfDigest (chainRowAt hash publicParam seeds layer e i).run.2.2 := by
  simp only [RowKind.reference, chainRowAt, Id.run_bind, Id.run_pure]

/-- The dealer's chain rows and randomizer commitments supply the opened values of the tree
batches. -/
theorem genOpened_dealer (publicParam : PublicParam) (tree : Tree) :
    genOpened (2 ^ LAYER_HEIGHT) ((genKinds tree (2 ^ LAYER_HEIGHT)).map fun k =>
        (k.reference hash publicParam fun p => (Tsig.F hash seeds p).run).run) =
      ⟨Vector.ofFn fun k => (ofFnInOrder V fun i =>
          chainRowAt hash publicParam seeds (treeLayer tree) (treeKey tree k.val) i).run,
        Vector.ofFn fun k => (do
          commitmentAt hash publicParam (treeLayer tree) (treeKey tree k.val)
            (← Tsig.F hash seeds (.randomizer (treeLayer tree) (treeKey tree k.val))) : Id Digest).run,
        ⟨0, 0⟩⟩ := by
  simp only [genOpened, GenTree.mk.injEq, and_true]
  constructor
  · apply Vector.ext
    intro k hk
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn, hk, ite_true, HashSig.ofFnInOrder_run, List.getD_eq_getElem?_getD,
      List.getElem?_map, getElem?_genKinds_row tree _ k i hk hi, Option.map_some, Option.getD_some,
      reference_chainRow]
    obtain ⟨h0, h1, h2⟩ := digestAt_row (chainRowAt hash publicParam seeds (treeLayer tree)
      (treeKey tree k) ⟨i, hi⟩).run.1 (chainRowAt hash publicParam seeds (treeLayer tree)
      (treeKey tree k) ⟨i, hi⟩).run.2.1 (chainRowAt hash publicParam seeds (treeLayer tree)
      (treeKey tree k) ⟨i, hi⟩).run.2.2
    rw [h0, h1, h2]
  · apply Vector.ext
    intro k hk
    simp only [Vector.getElem_ofFn, hk, ite_true, List.getD_eq_getElem?_getD, List.getElem?_map,
      getElem?_genKinds_commitment tree _ k hk, Option.map_some, Option.getD_some, RowKind.reference,
      Id.run_map, Id.run_bind, digestAt_bitsOfDigest]

end Steps

/-- The clear evaluation of `treeGen` with all leaf keys gives the tree of the dealer, for each
fixed hash that the circuits compute. -/
theorem treeGenComputesDealer (circuits : RowCircuits) :
    TreeGenComputesDealer (hs := hs) (C := C) circuits := by
  intro hash hcomp size hsize publicParam seeds tree
  obtain ⟨ops', hcer⟩ := clear_batches (hs := hs) hash seeds circuits publicParam
    (chunks size (genKinds tree (2 ^ LAYER_HEIGHT))) [] []
  have hvals : ((chunks size (genKinds tree (2 ^ LAYER_HEIGHT))).map fun ks => ks.map fun k =>
      (circuits publicParam k).eval (kindInput hash seeds k)).flatten =
      (genKinds tree (2 ^ LAYER_HEIGHT)).map fun k =>
        (k.reference hash publicParam fun p => (Tsig.F hash seeds p).run).run := by
    rw [← List.map_flatten, chunks_flatten size hsize]
    exact List.map_congr_left fun k _ => hcomp publicParam k _
  rw [hvals, List.nil_append] at hcer
  unfold Program.clear Program.clearFrom treeGen ceremonyProgram
  rw [List.foldlM_append, chunks_map, List.flatMap_map,
    show (ClearState.start (⟨[], none⟩ : GenPub)) = ⟨[], [], [], 0, ([], []), ⟨[], none⟩, [], false⟩
      from rfl, hcer, pure_bind]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  unfold Instr.clearStep
  rw [ite_eq_right (by simp)]
  simp only [Instr.clear, simulateQ_bind, simulateQ_treeRoot, simulateQ_pure, pure_bind,
    Option.map_some, genOpened_dealer, map_pure]
  rw [dealerTree_run]

end ThresholdLeanXmss.Dkg.TreeGeneration

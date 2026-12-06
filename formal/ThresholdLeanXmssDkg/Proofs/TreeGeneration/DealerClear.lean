module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Clear
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.DealerReduction

/-!
# The clear evaluation of `treeGen` on two lists of seeds

With a fixed hash, the clear evaluation on two lists of seeds opens in each batch the values of the
circuits on each list.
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

section Steps

variable (hash : Tsig.Hash C Id) (seeds : C.Term → Seed) (second : Option (C.Term → Seed))

/-- The input bits of the points `points` on the second seeds, or nothing with no second seeds. -/
def shadowBits (points : List Tsig.Point) : List Bit :=
  match second with
  | some seeds' => (points.map fun p => (Tsig.F hash seeds' p).run).flatMap bitsOfDigest
  | none => []

private theorem clearStep_of_clear_two {s s' : ClearState P} {i : Instr P} (hf : s.failed = false)
    (h : i.clear (pureHash (hs := hs) hash) seeds second s = pure (some s')) :
    Instr.clearStep (pureHash (hs := hs) hash) seeds second s i = pure s' := by
  unfold Instr.clearStep
  rw [ite_eq_right (by simp [hf]), h, pure_bind]

/-- A clear input evaluates its block on both sets of seeds. -/
theorem clear_input_two (s : ClearState P) (block : Block) (select : P → ℕ) :
    (Instr.input block select).clear (pureHash (hs := hs) hash) seeds second s =
      pure (some { s with
        wires := s.wires ++ [(block.points.map fun p => (Tsig.F hash seeds p).run).flatMap bitsOfDigest]
        shadow := s.shadow ++ [shadowBits hash second block.points]
        circuits := s.circuits ++ [block.circuit (select s.pub)] }) := by
  have hF : ∀ seeds' : C.Term → Seed,
      Tsig.F (pureHash (hs := hs) hash) seeds' = fun p => pure (Tsig.F hash seeds' p).run :=
    fun seeds' => funext (F_pureHash hash seeds')
  cases second with
  | none =>
    simp only [Instr.clear, hF, List.mapM_pure, pure_bind]
    rfl
  | some seeds' =>
    simp only [Instr.clear, hF, List.mapM_pure, pure_bind]
    rfl

private theorem clear_inputs_two :
    ∀ (c : List (Block × (P → ℕ))) (s : ClearState P), s.failed = false →
      (c.map fun b => (Instr.input b.1 b.2 : Instr P)).foldlM
          (Instr.clearStep (pureHash (hs := hs) hash) seeds second) s =
        pure { s with
          wires := s.wires ++ c.map fun b =>
            (b.1.points.map fun p => (Tsig.F hash seeds p).run).flatMap bitsOfDigest
          shadow := s.shadow ++ c.map fun b => shadowBits hash second b.1.points
          circuits := s.circuits ++ c.map fun b => b.1.circuit (b.2 s.pub) }
  | [], s, _ => by simp
  | b :: c, s, hf => by
    rw [List.map_cons, List.foldlM_cons, clearStep_of_clear_two (hs := hs) hash seeds second hf
      (clear_input_two (hs := hs) hash seeds second s b.1 b.2), pure_bind, clear_inputs_two c]
    all_goals first | exact hf | simp

private theorem clear_ands_two (cs : List Circuit) (pend : List Bit × List Bit) (pub : P)
    (ops : List (List Bit × List Bit)) : ∀ (n l : ℕ) (ws sh : List (List Bit)),
    l + n ≤ depth cs → ws.length = cs.length → sh.length = cs.length →
    (List.replicate n (Instr.and : Instr P)).foldlM
        (Instr.clearStep (pureHash (hs := hs) hash) seeds second)
        ⟨ws, sh, cs, l, pend, pub, ops, false⟩ =
      pure ⟨(cs.zip ws).map (fun p => iterLayers p.1 l n p.2),
        (cs.zip sh).map (fun p => iterLayers p.1 l n p.2), cs, l + n, pend, pub, ops, false⟩
  | 0, l, ws, sh, _, hlen, hsh => by
      simp only [List.replicate_zero, List.foldlM_nil, Nat.add_zero]
      congr
      · apply List.ext_getElem (by simp [hlen])
        intro j h1 h2
        simp [iterLayers]
      · apply List.ext_getElem (by simp [hsh])
        intro j h1 h2
        simp [iterLayers]
  | n + 1, l, ws, sh, hd, hlen, hsh => by
    have hand : (Instr.and : Instr P).clear (pureHash (hs := hs) hash) seeds second
        ⟨ws, sh, cs, l, pend, pub, ops, false⟩ =
        pure (some ⟨layerEval (layerGates cs l) ws, layerEval (layerGates cs l) sh, cs, l + 1, pend,
          pub, ops, false⟩) := by
      simp only [Instr.clear, ite_eq_left (show l < depth cs by omega)]
    have hstep := clearStep_of_clear_two (hs := hs) hash seeds second
      (s := ⟨ws, sh, cs, l, pend, pub, ops, false⟩) rfl hand
    have hrest := clear_ands_two cs pend pub ops n (l + 1)
      (layerEval (layerGates cs l) ws) (layerEval (layerGates cs l) sh) (by omega)
      (by rw [layerEval_layerGates cs l ws hlen]; simp [hlen])
      (by rw [layerEval_layerGates cs l sh hsh]; simp [hsh])
    rw [List.replicate_succ, List.foldlM_cons, hstep, pure_bind, hrest,
      layerEval_layerGates cs l ws hlen, layerEval_layerGates cs l sh hsh, zip_map_zip, zip_map_zip,
      List.map_map, List.map_map, show l + 1 + n = l + (n + 1) by omega]
    rfl

private theorem clear_tail_two (cs : List Circuit) (W sh : List (List Bit)) (l : ℕ) (pub : P)
    (ops : List (List Bit × List Bit)) (store : List (List Bit) → P → P) :
    [Instr.out, Instr.rerand, Instr.check, Instr.open store].foldlM
        (Instr.clearStep (pureHash (hs := hs) hash) seeds second)
        ⟨W, sh, cs, l, ([], []), pub, ops, false⟩ =
      pure ⟨[], [], [], 0, ([], []),
        store (parts (cs.map (·.outputs.length)) fun g =>
          ((outputsFrom cs 0).map fun ka => ka.2.eval (W.getD ka.1 [])).getD g 0) pub,
        ops ++ [((outputsFrom cs 0).map fun ka => ka.2.eval (W.getD ka.1 []),
          (outputsFrom cs 0).map fun ka => ka.2.eval (sh.getD ka.1 []))], false⟩ := by
  rw [List.foldlM_cons, clearStep_of_clear_two (hs := hs) hash seeds second rfl rfl,
    pure_bind, List.foldlM_cons, clearStep_of_clear_two (hs := hs) hash seeds second rfl rfl,
    pure_bind, List.foldlM_cons, clearStep_of_clear_two (hs := hs) hash seeds second rfl rfl,
    pure_bind, List.foldlM_cons, clearStep_of_clear_two (hs := hs) hash seeds second rfl rfl,
    pure_bind, List.foldlM_nil]
  rfl

/-- The outputs of the circuits of `ks` on the inputs `xs`, after all layers. -/
private theorem outputs_batch (circuits : RowCircuits) (publicParam : PublicParam) (ks : List RowKind)
    (xs : RowKind → List Bit) :
    (outputsFrom (ks.map (circuits publicParam)) 0).map (fun ka => ka.2.eval
      ((((ks.map (circuits publicParam)).zip (ks.map xs)).map fun p =>
        iterLayers p.1 0 (depth (ks.map (circuits publicParam))) p.2).getD ka.1 [])) =
      (ks.map fun k => (circuits publicParam k).eval (xs k)).flatten := by
  have hz : (ks.map (circuits publicParam)).zip (ks.map xs) =
      ks.map fun k => (circuits publicParam k, xs k) := List.zip_map'
  rw [outputsFrom_eval (fun p => iterLayers p.1 0 (depth (ks.map (circuits publicParam))) p.2) _
    (ks.map xs) 0 _ (by simp) (fun j _ => by rw [Nat.zero_add]), hz, List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  dsimp only [Function.comp_apply]
  have hmem : (circuits publicParam k).layers.length ∈
      (ks.map (circuits publicParam)).map (·.layers.length) :=
    List.mem_map.2 ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, rfl⟩
  exact (eval_eq_iterLayers _ _ (mem_le_foldl_max hmem) _).symm

/-- A clear batch stores the first circuit outputs and records the pair of openings from both
seed lists. -/
theorem clear_batch_two (circuits : RowCircuits) (publicParam : PublicParam) (ks : List RowKind)
    (store : List (List Bit) → P → P) (pub : P) (ops : List (List Bit × List Bit)) :
    (batchProgram (ks.map (genBlock (P := P) circuits publicParam)) store).foldlM
        (Instr.clearStep (pureHash (hs := hs) hash) seeds second)
        ⟨[], [], [], 0, ([], []), pub, ops, false⟩ =
      pure ⟨[], [], [], 0, ([], []),
        store (ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)) pub,
        ops ++ [((ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)).flatten,
          (ks.map fun k => (circuits publicParam k).eval
            (shadowBits hash second k.points)).flatten)], false⟩ := by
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
  have h3 : ((ks.map (genBlock (P := P) circuits publicParam)).map fun b =>
      shadowBits hash second b.1.points) = ks.map fun k => shadowBits hash second k.points := by
    rw [List.map_map]; rfl
  have hands := clear_ands_two (hs := hs) hash seeds second (ks.map (circuits publicParam)) ([], [])
    pub ops (depth (ks.map (circuits publicParam))) 0 (ks.map (kindInput hash seeds))
    (ks.map fun k => shadowBits hash second k.points) (by omega) (by simp) (by simp)
  rw [batchProgram, List.foldlM_append, List.foldlM_append,
    clear_inputs_two (hs := hs) hash seeds second _ _ rfl, pure_bind]
  simp only [List.nil_append, h1, h2, h3]
  rw [hd, hands, pure_bind, clear_tail_two, outputs_batch circuits publicParam ks,
    outputs_batch circuits publicParam ks]
  have hw : (ks.map (circuits publicParam)).map (·.outputs.length) =
      (ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)).map List.length := by
    simp [Circuit.eval, Function.comp_def]
  rw [hw, parts_flatten _ _ fun g => rfl]

/-- Each clear batch opens the values of its circuits on each of the two seed lists. -/
theorem clear_batches_two (circuits : RowCircuits) (publicParam : PublicParam) :
    ∀ (Ks : List (List RowKind)) (opened : List (List Bit)) (ops : List (List Bit × List Bit)),
    (Ks.flatMap fun ks => batchProgram (ks.map (genBlock (P := GenPub) circuits publicParam))
        (fun values pub => { pub with opened := pub.opened ++ values })).foldlM
        (Instr.clearStep (pureHash (hs := hs) hash) seeds second)
        (⟨[], [], [], 0, ([], []), ⟨opened, none⟩, ops, false⟩ : ClearState GenPub) =
      pure (⟨[], [], [], 0, ([], []), ⟨opened ++ (Ks.map fun ks => ks.map fun k =>
        (circuits publicParam k).eval (kindInput hash seeds k)).flatten, none⟩,
        ops ++ Ks.map (fun ks =>
          ((ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)).flatten,
            (ks.map fun k => (circuits publicParam k).eval
              (shadowBits hash second k.points)).flatten)), false⟩ : ClearState GenPub)
  | [], opened, ops => by simp
  | ks :: Ks, opened, ops => by
    rw [List.flatMap_cons, List.foldlM_append, clear_batch_two (hs := hs) hash seeds second circuits
      publicParam ks (fun values pub => { pub with opened := pub.opened ++ values })
      (⟨opened, none⟩ : GenPub) ops, pure_bind]
    dsimp only
    rw [clear_batches_two circuits publicParam Ks]
    simp

/-! ## The openings of `treeGen` with a fixed hash -/

/-- The openings of the clear evaluation of `treeGen` on the seeds `seeds` and on the second seeds
`second`. -/
theorem treeGen_clear_openings (circuits : RowCircuits) (size : ℕ) (publicParam : PublicParam)
    (tree : Tree) (count : ℕ) :
    (·.openings) <$> (treeGen (C := C) circuits size publicParam tree count).clearFrom
        (pureHash (hs := hs) hash) seeds second (ClearState.start ⟨[], none⟩) =
      pure ((chunks size (genKinds tree count)).map fun ks =>
        ((ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)).flatten,
          (ks.map fun k => (circuits publicParam k).eval
            (shadowBits hash second k.points)).flatten)) := by
  have hb := clear_batches_two (hs := hs) hash seeds second circuits publicParam
    (chunks size (genKinds tree count)) [] []
  unfold Program.clearFrom treeGen ceremonyProgram
  rw [List.foldlM_append, chunks_map, List.flatMap_map,
    show (ClearState.start (⟨[], none⟩ : GenPub)) = ⟨[], [], [], 0, ([], []), ⟨[], none⟩, [], false⟩
      from rfl, hb, pure_bind]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  unfold Instr.clearStep
  simp only [Bool.false_eq_true, ↓reduceIte, Instr.clear, simulateQ_bind, simulateQ_treeRoot,
    simulateQ_pure, pure_bind, Option.map_some, map_pure, List.nil_append]

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (by simp)

/-- Combining two mapped copies of one list equals mapping their pointwise combination. -/
theorem zipWith_map_map {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) :
    ∀ l : List α, List.zipWith f (l.map g) (l.map h) = l.map fun x => f (g x) (h x)
  | [] => rfl
  | x :: l => by simp [zipWith_map_map f g h l]

/-- The leak of the tree of the dealer is the list of the values of the circuits on the seeds of
the dealer, in the batches of `treeGen`. -/
theorem genLeak_dealerTree (circuits : RowCircuits) (hcomp : RowCircuitsCompute circuits hash)
    (size : ℕ) (publicParam : PublicParam) (tree : Tree) :
    genLeak size (dealerTree hash publicParam seeds tree).run =
      (chunks size (genKinds tree (2 ^ LAYER_HEIGHT))).map fun ks =>
        (ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)).flatten := by
  have href : ∀ k, (circuits publicParam k).eval (kindInput hash seeds k) =
      (k.reference hash publicParam fun p => (Tsig.F hash seeds p).run).run :=
    fun k => hcomp publicParam k _
  have hchunks : ((chunks size (genKinds tree (2 ^ LAYER_HEIGHT))).map fun ks =>
      (ks.map fun k => (circuits publicParam k).eval (kindInput hash seeds k)).flatten) =
      (chunks size ((genKinds tree (2 ^ LAYER_HEIGHT)).map fun k =>
        (circuits publicParam k).eval (kindInput hash seeds k))).map List.flatten := by
    rw [chunks_map, List.map_map]
    rfl
  rw [hchunks, genLeak]
  refine congrArg (fun l => (chunks size l).map List.flatten) ?_
  rw [genKinds, List.map_append, dealerTree_run]
  dsimp only
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [List.map_flatMap, ← map_val_finRange, List.flatMap_map]
    refine List.flatMap_congr fun k _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, href, reference_chainRow, Fin.getElem_fin, Vector.getElem_ofFn,
      HashSig.ofFnInOrder_run]
  · rw [List.map_map, ← map_val_finRange, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, href, RowKind.reference, Fin.getElem_fin, Vector.getElem_ofFn, Id.run_map,
      Id.run_bind]

end Steps

end ThresholdLeanXmss.Dkg.TreeGeneration

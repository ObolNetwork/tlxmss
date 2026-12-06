module

public import ThresholdLeanXmssTest.Dkg.SoloParty

/-!
# Exact work of the singleton operator's test program

One input batch, two successful exchanges, and the last public step return a top tree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT genKinds

variable {E : Type} [Field E] [Algebra Bit E] (aes : Aes) (K : Constants single E)
abbrev SoloTreeQueries.H := hiddenHash (romHash single aes) noCoalition

open SoloTreeQueries (H)
abbrev SoloTreeQueries.W := worldCharge single

open SoloTreeQueries (W)
abbrev SoloTreeQueries.rows (p : PublicParam) :=
  (genKinds Tree.top (2 ^ LAYER_HEIGHT)).map (genBlock (P := GenPub) testCircuits p)

open SoloTreeQueries (rows)

private theorem rowCost (p : PublicParam) :
    ((rows p).map (fun b => b.1.points.length)).sum = genPoints := by
  have hp := genKinds_sum (C := single) Tree.top (2 ^ LAYER_HEIGHT)
  simpa only [rows, List.map_map, Function.comp_def, genBlock, single_terms, Nat.mul_one, genPoints] using hp

private theorem rowMenu (p : PublicParam) {b : Block × (GenPub → ℕ)} (hb : b ∈ rows p) :
    b.1.menu = [testCircuit .top] := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
  simp only [genBlock, fixtureCircuit p .top _ hk, treeLayer]

private theorem rowsDepth (p : PublicParam) : batchDepth (rows p) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply foldl_max_le _ 0 0 _ le_rfl
  intro n hn
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hn
  rw [rowMenu p hb]
  decide

private theorem rowBatch (em : Option (Emulation single)) (p : PublicParam) (store : List (List Bit) → GenPub → GenPub)
    (st : ExecState single GenPub) (h : emptyOutputs st) :
    Solo W ((Program.exec (H aes) K .peer em (batchProgram (rows p) store)).runFrom st)
      genPoints 2 (fun _ => True) := by
  unfold batchProgram
  rw [show ((rows p).map fun b => Dkg.depth b.1.menu).foldl max 0 = 0 from rowsDepth p]
  simp only [List.replicate_zero, List.append_nil]
  rw [exec_runFrom_append]
  have hi := singleInputs aes K em (rows p) st (fun b hb pub => ?_) h
  · rw [rowCost] at hi
    simpa only [Nat.add_zero, Nat.zero_add] using hi.bind (fun a ha => singleBatchTail aes K em a ha store)
  simp [Block.circuit,rowMenu p hb,testCircuit]

private def finishRoot (p : PublicParam) (pub : GenPub) : OracleComp PublicSpec (Option GenPub) := do
  let tree := genOpened (2 ^ LAYER_HEIGHT) pub.opened
  let root ← Tsig.treeRoot (publicHash (C := single)) p (treeLayer Tree.top) tree.ends (treeNode Tree.top)
  pure (some { pub with output := some { tree with root := root } })

omit [Field E] [Algebra Bit E] in
private theorem finish_local {α : Type} (a : ExecState single GenPub)
    (draw : OracleComp (unifSpec + StreamWorld HashSig.HashSpec single) α)
    (f : α → GenPub) {n : ℕ} (hc : ExactCalls W draw n) :
    Solo W (zeroRound (E := E) (C := single)
      (draw >>= fun x => pure (some (f x))) (fun r => r.map (withPub a)))
      n 0 (fun _ => True) := by
  unfold zeroRound
  have live : ∀ v ∈ support (draw >>= fun x => pure (some (f x))), Option.isSome v = true := by
    intro _ hv
    obtain ⟨_,rfl⟩ := exists_eq_of_mem_support_bind_pure _ _ hv
    rfl
  refine (solo_local _ (hc.bind (m := 0) fun _ => tracks_pure _ rfl) live).bind (m := 0) (s := 0) ?_
  rintro (_ | v) hv
  · contradiction
  · exact solo_pure _ trivial

private theorem finish_exact (p : PublicParam) (em : Option (Emulation single)) (a : ExecState single GenPub) :
    Solo W ((Program.exec (H aes) K .peer em [Instr.public (finishRoot p)]).runFrom a)
      (2 * 2 ^ LAYER_HEIGHT - 1) 0 (fun _ => True) := by
  rw [exec_public]
  simp only [finishRoot, simulateQ_bind, simulateQ_pure]
  exact finish_local a _ _ (root_exact aes noCoalition _ _ _ _)

private theorem program_eq (p : PublicParam) :
    treeGen (C := single) testCircuits testSize p .top (2 ^ LAYER_HEIGHT) =
    batchProgram (rows p) (fun values pub => { pub with opened := pub.opened ++ values }) ++
    [.public (finishRoot p)] := by
  unfold treeGen ceremonyProgram
  rw [fixture_chunks (rows p) (by simp only [rows,List.length_map,genKinds_length,testSize])]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

attribute [local irreducible] treeGen genOpened testSize batchProgram finishRoot

/-- For every seed and shift the singleton returns its computed top tree in two rounds and pays for
all PRF points and the complete Merkle root. -/
theorem party_top_exact (shifts : List (List Bit)) (session : ℕ) (key : Tsig.Keys single) :
    Solo W (emulatedCeremonyParty (H aes) K testCircuits testSettings noCoalition shifts session
      onlyOperator (some key) Tree.top)
      (genPoints + (2 * 2 ^ LAYER_HEIGHT - 1)) 2 (fun _ => True) := by
  simp only [emulatedCeremonyParty, treeGen_party]
  rw [map_eq_bind_pure_comp]
  suffices h : Solo W ((Program.exec (H aes) K .peer (some ⟨noCoalition,shifts⟩)
    (treeGen (C := single) testCircuits testSize key.publicParam .top (2 ^ LAYER_HEIGHT))).runFrom
      (ExecState.start (contextOf onlyOperator key) ⟨[],none⟩ session))
      (genPoints + (2 * 2 ^ LAYER_HEIGHT - 1)) 2 (fun _ => True) from
    h.bind (m := 0) (s := 0) fun _ _ => solo_pure _ trivial
  rw [program_eq, exec_runFrom_append]
  exact (rowBatch aes K _ _ _ _ ⟨by simp [ExecState.start],rfl⟩).bind fun a _ => finish_exact aes K _ _ a

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

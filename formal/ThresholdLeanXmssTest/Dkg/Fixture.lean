module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.HashCalls

/-!
# Row circuits for the singleton budget test

The top uses zero-width outputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

attribute [local irreducible] LAYER_HEIGHT

def testSize : ℕ := 2 ^ LAYER_HEIGHT * (V + 1)
def testSettings : Settings := ⟨.peer, testSize⟩
def testCircuit : Layer → Circuit
  | .top => ⟨[],[]⟩
  | .bottom => ⟨[],[⟨[],0⟩]⟩
def testCircuits : RowCircuits
  | _, .chainRow l _ _ | _, .commitment l _ => testCircuit l

theorem size_pos : 0 < testSize := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)

/-- In either tree all row kinds select their layer's circuit. -/
theorem fixtureCircuit (p : PublicParam) (tree : Tree) {kind : RowKind} (count : ℕ)
    (h : kind ∈ genKinds tree count) : testCircuits p kind = testCircuit (treeLayer tree) := by
  rw [genKinds, List.mem_append] at h
  rcases h with hr | hc
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    rfl
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
    rfl

/-- At the test size all the blocks form a single batch. -/
theorem fixture_chunks {α : Type} (l : List α) (hl : l.length = testSize) : chunks testSize l = [l] := by
  have h : (testSize + testSize - 1) / testSize = 1 := by
    apply Nat.div_eq_of_lt_le <;> have := size_pos <;> omega
  simp [chunks, hl, h, List.take_of_length_le (le_of_eq hl)]

private theorem blocks_eq {P : Type} (p : PublicParam) (tree : Tree) (count : ℕ) :
    (genKinds tree count).map (genBlock (P := P) testCircuits p) =
      (genKinds tree count).map (genBlock (fun _ _ => testCircuit (treeLayer tree)) p) := by
  apply List.map_congr_left
  intro k hk
  simp only [genBlock, fixtureCircuit p tree count hk]

private theorem batch_min (bs : List (Block × (GenPub → ℕ))) :
    2 ≤ ([bs].map (batchRounds .peer)).sum := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, batchRounds]
  omega

attribute [local irreducible] genKinds treeGen batchRounds

/-- The zero-width top program still gets at least two exchanges from the worst tree's fuel. -/
theorem fixture_fuel (C : Committee) : 2 ≤ baseTreeFuel C testCircuits testSettings := by
  let p : PublicParam := ⟨0,0⟩
  let b : Fin (2 ^ LAYER_HEIGHT) := ⟨0,Nat.two_pow_pos _⟩
  let valid : RowCircuits := fun _ _ => testCircuit .bottom
  let bs := (genKinds (.bottom b) (2 ^ LAYER_HEIGHT)).map (genBlock (P := GenPub) valid p)
  have changeCircuits : treeGen (C := C) testCircuits testSize p (.bottom b) (2 ^ LAYER_HEIGHT) =
      treeGen (C := C) valid testSize p (.bottom b) (2 ^ LAYER_HEIGHT) := by
    unfold treeGen
    rw [blocks_eq]
    rfl
  have h := Finset.le_sup (f := fun x : PublicParam × Option (Fin (2 ^ LAYER_HEIGHT)) =>
      Program.rounds testSettings.mode Sym.start (treeGen (C := C) testCircuits testSettings.batchSize x.1
        (match x.2 with | none => Tree.top | some i => Tree.bottom i) (2 ^ LAYER_HEIGHT)))
      (Finset.mem_univ (p, some b))
  change Program.rounds .peer Sym.start (treeGen (C := C) testCircuits testSize p (.bottom b) _) ≤ _ at h
  apply le_trans _ h
  rw [changeCircuits, treeGen_rounds valid testSize p (.bottom b) _ (fun _ _ => Nat.zero_lt_succ 0)]
  change 2 ≤ ((chunks testSize bs).map (batchRounds .peer)).sum
  have hl : bs.length = testSize := by simp only [bs, List.length_map, genKinds_length, testSize]
  rw [fixture_chunks bs hl]
  exact batch_min bs

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

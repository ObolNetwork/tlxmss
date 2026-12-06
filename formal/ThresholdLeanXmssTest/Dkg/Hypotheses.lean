module

public import ThresholdLeanXmssTest.Dkg.SearchForger

/-!
# Witnesses for the hypotheses of security preservation

With a constant byte table, linear row circuits and a forger with zero calls meet the hypotheses
together at 16-of-31.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Hypotheses

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

private def wires (start : ℕ) : List Affine :=
  List.ofFn fun i : Fin 128 => ⟨[start + i.val], 0⟩

private def constants (d : Digest) : List Affine := (bitsOfDigest d).map fun b => ⟨[], b⟩

private def rows : RowCircuits := fun _ kind => ⟨[], match kind with
  | .chainRow .. => wires 128 ++ wires 256 ++ constants ⟨0, 0⟩
  | .commitment .. => constants ⟨0, 0⟩⟩

private theorem read_wires (before after : List Bit) (d : Digest) :
    ((wires before.length).map (·.eval (before ++ (bitsOfDigest d ++ after)))) = bitsOfDigest d := by
  apply List.ext_getElem
  · simp only [List.length_map, wires, List.length_ofFn, input_length_bitsOfDigest]
  · intro i hi hj
    have h := List.getElem?_append_right (l₁ := before) (l₂ := bitsOfDigest d ++ after)
      (i := before.length + i) (by omega)
    simp only [List.getElem_map, wires, List.getElem_ofFn, Affine.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.getD_eq_getElem?_getD, h,
      Nat.add_sub_cancel_left, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
      Option.getD_some]

private theorem read_constants (d : Digest) (input : List Bit) :
    (constants d).map (·.eval input) = bitsOfDigest d := by
  simp [constants, Affine.eval, List.map_map, Function.comp_def]

private theorem computes (C : Committee) : RowCircuitsCompute rows (fixedHash C (fun _ => 0)) := by
  intro P kind F
  have zeroLane : halfOf 0 (HashSig.ofOutputLanes (0 : HashSig.HashOutput)) = ⟨0, 0⟩ := by decide
  cases kind with
  | commitment layer e =>
    simp only [rows, Circuit.eval, List.foldl_nil, RowKind.reference, commitmentAt, fixedHash,
      Tsig.Hash.ofBytes, Id.run, pure, Bind.bind, Functor.map, zeroLane, read_constants]
  | chainRow layer e i =>
    let a := bitsOfDigest (F (.chain layer e i ⟨0, by decide⟩))
    let b := F (.chain layer e i ⟨1, by decide⟩)
    let c := F (.chain layer e i ⟨2, by decide⟩)
    have zeroXor (d : Digest) : Tsig.xor ⟨0, 0⟩ d = d := by
      cases d
      simp [Tsig.xor]
    simp only [rows, Circuit.eval, List.foldl_nil, RowKind.reference, chainStep, th, fixedHash,
      Tsig.Hash.ofBytes, Id.run, pure, Bind.bind, zeroLane]
    change ((wires 128 ++ wires 256 ++ constants ⟨0, 0⟩).map
      (·.eval (a ++ (bitsOfDigest b ++ (bitsOfDigest c ++ []))))) =
      bitsOfDigest (Tsig.xor ⟨0, 0⟩ b) ++ bitsOfDigest (Tsig.xor ⟨0, 0⟩ c) ++ bitsOfDigest ⟨0, 0⟩
    have h₁ := read_wires a (bitsOfDigest c ++ []) b
    have h₂ := read_wires (a ++ bitsOfDigest b) [] c
    simp only [a, input_length_bitsOfDigest, List.length_append, List.append_assoc] at h₁ h₂
    simp only [a, List.map_append, read_constants, h₁, h₂, zeroXor]

private theorem bounded : RowCircuitsBounded rows := by
  intro P kind
  cases kind <;> simp only [rows, wires, constants, List.length_append, List.length_ofFn,
    List.length_map, input_length_bitsOfDigest, List.length_nil, List.map_nil, List.sum_nil] <;> decide

/-- The 16-of-31 committee, positive batch size, bounded circuits for the fixed table and the
three budgets of a zero-call forger witness the hypotheses together. -/
theorem hypotheses (E : Type) (forgery : Tsig.Forgery) :
    let C : Committee := ⟨16, by decide⟩
    let settings : Settings := ⟨.peer, 128⟩
    ∃ circuits : RowCircuits, ∃ A : DkgForger HashSpec C E,
      RowCircuitsCompute circuits (fixedHash C (fun _ => 0)) ∧ RowCircuitsBounded circuits ∧
      2 ≤ C.n ∧ C.n ≤ 32 ∧ 0 < settings.batchSize ∧ DkgForgerHashBounded circuits settings (2^16 + 1) A 0 ∧
      DkgForgerRequestBounded A 0 ∧ DkgForgerTopBounded A 0 := by
  intro C settings
  exact ⟨rows, searchDkgTopForger forgery, computes C, bounded, by decide, by decide, by decide,
    searchDkgTopForger_budgets rows settings _ forgery⟩

/-- A bounded circuit with a one-bit output fails to compute the commitment at the zero table. -/
theorem wrongCommitment (C : Committee) :
    ∃ circuits : RowCircuits, RowCircuitsBounded circuits ∧
      ¬ RowCircuitsCompute circuits (fixedHash C (fun _ => 0)) := by
  let short : RowCircuits := fun _ _ => ⟨[], [⟨[], 0⟩]⟩
  refine ⟨short, fun _ _ => by decide, fun h => ?_⟩
  have eq := congrArg List.length (h ⟨0, 0⟩ (.commitment .top 0) (fun _ => ⟨0, 0⟩))
  change 1 = (bitsOfDigest _).length at eq
  rw [input_length_bitsOfDigest] at eq
  contradiction

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Hypotheses

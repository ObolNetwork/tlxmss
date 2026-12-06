module

public import EthLib.Cryptography.Proofs.Xmss.QueryBound
public import ThresholdLeanXmssDkg.Proofs.Encoding
public import ThresholdLeanXmssDkg.Proofs.Bounds
public import ThresholdLeanXmss.Proofs.Correctness

/-!
# Chain rows and top trees at a fixed hash

Digest decoding recovers the opened rows. The chain ends determine the dealer's Merkle root.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open EthLib.Cryptography.SufCma (runIn)
open OracleComp OracleSpec

/-! ## Lists of blocks of one length -/

/-- Entry `m i + j` of a flat map of blocks of length `m` is entry `j` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (f : α → List β) (m : ℕ) (hf : ∀ x, (f x).length = m)
    (L : List α) (i j : ℕ) (hj : j < m) : (L.flatMap f)[m * i + j]? = L[i]?.bind fun x =>
        (f x)[j]? := by
  induction L generalizing i with
  | nil => simp
  | cons x L ih =>
      rw [List.flatMap_cons]
      cases i with
      | zero =>
          rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (show j <
              (f x).length by rw [hf]; exact hj)]
          simp
      | succ i =>
          rw [List.getElem?_append_right (by rw [hf]; nlinarith), hf, show m *
              (i + 1) + j - m = m * i + j by
            rw [Nat.mul_succ]; omega]
          simpa using ih i

end ThresholdLeanXmss.Dkg

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

/- A concrete height or trial count would let Lean unfold a whole tree or search. -/
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-! ## Bits of digests -/

/-- Digest decoding depends only on the prefix that fills its two lanes. -/
private theorem digestOfBits_append {bits : List Bit} (h : bits.length = 128) (rest : List Bit) :
    digestOfBits (bits ++ rest) = digestOfBits bits := by
  have hget : ∀ k < 128, (bits ++ rest).getD k 0 = bits.getD k 0 := fun k hk => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < bits.length by
      omega)]
  have hlo : ∑ k ∈ Finset.range 64, ((bits ++ rest).getD k 0).val * 2 ^ k =
      ∑ k ∈ Finset.range 64, (bits.getD k 0).val * 2 ^ k :=
    Finset.sum_congr rfl fun k hk => by rw [hget k (by simp at hk; omega)]
  have hhi : ∑ k ∈ Finset.range 64, ((bits ++ rest).getD (64 + k) 0).val * 2 ^ k =
      ∑ k ∈ Finset.range 64, (bits.getD (64 + k) 0).val * 2 ^ k :=
    Finset.sum_congr rfl fun k hk => by rw [hget (64 + k) (by simp at hk; omega)]
  simp only [digestOfBits, hlo, hhi]

private theorem length_bitsOfDigest (d : Digest) : (bitsOfDigest d).length = 128 := by
  simp only [bitsOfDigest, List.length_ofFn]

/-- Reading a digest at the start of its bit encoding recovers the digest. -/
theorem digestAt_bitsOfDigest (d : Digest) : digestAt (bitsOfDigest d) 0 = d := by
  simp [digestAt, digestOfBits_bitsOfDigest]

/-- The three digests of an opened row. -/
theorem digestAt_row (a b c : Digest) :
    digestAt (bitsOfDigest a ++ bitsOfDigest b ++ bitsOfDigest c) 0 = a ∧
      digestAt (bitsOfDigest a ++ bitsOfDigest b ++ bitsOfDigest c) 1 = b ∧
      digestAt (bitsOfDigest a ++ bitsOfDigest b ++ bitsOfDigest c) 2 = c := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [digestAt, Nat.mul_zero, List.drop_zero, List.append_assoc]
    rw [digestOfBits_append (length_bitsOfDigest a), digestOfBits_bitsOfDigest]
  · simp only [digestAt, Nat.mul_one, List.append_assoc]
    rw [List.drop_left' (length_bitsOfDigest a), digestOfBits_append (length_bitsOfDigest b),
      digestOfBits_bitsOfDigest]
  · simp only [digestAt, List.append_assoc]
    rw [show 128 * 2 = 128 + 128 from rfl, ← List.drop_drop,
      List.drop_left' (length_bitsOfDigest a), List.drop_left' (length_bitsOfDigest b),
      digestOfBits_bitsOfDigest]

/-! ## Trees over leaves that agree in range -/

section Merkle

variable {m : Type → Type} [Monad m] {α : Type} (hash : Merkle.Position → α → α → m α)

/-- A node reads only the leaves below it. -/
theorem node_congr_leaves (leaves leaves' : ℕ → m α) :
    ∀ (level j : ℕ), (∀ k, j * 2 ^ level ≤ k → k < (j + 1) * 2 ^ level → leaves k = leaves' k) →
      Merkle.node hash leaves ⟨level, j⟩ = Merkle.node hash leaves' ⟨level, j⟩
  | 0, j, h => by
      rw [Merkle.node_zero, Merkle.node_zero, h j (by simp) (by simp)]
  | level + 1, j, h => by
      rw [Merkle.node_succ, Merkle.node_succ,
        node_congr_leaves leaves leaves' level (2 * j) fun k h1 h2 =>
          h k (by rw [pow_succ]; nlinarith) (by rw [pow_succ]; nlinarith),
        node_congr_leaves leaves leaves' level (2 * j + 1) fun k h1 h2 =>
          h k (by rw [pow_succ]; nlinarith) (by rw [pow_succ]; nlinarith)]

end Merkle

/-! ## Batches and the jobs of each run -/

private theorem chunks_flatten_aux {β : Type} (size : ℕ) (l : List β) :
    ∀ m, ((List.range m).map fun k => (l.drop (size * k)).take size).flatten = l.take (size * m)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, chunks_flatten_aux size l m]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [show size * (m + 1) = size * m + size by ring, List.take_add]

/-- The chunks of a positive size give back the list. -/
theorem chunks_flatten {β : Type} (size : ℕ) (hsize : 0 < size) (l : List β) :
    (chunks size l).flatten = l := by
  unfold chunks
  rw [chunks_flatten_aux]
  refine List.take_of_length_le ?_
  have := Nat.div_add_mod (l.length + size - 1) size
  have := Nat.mod_lt (l.length + size - 1) hsize
  nlinarith [Nat.sub_add_cancel (show 1 ≤ l.length + size by omega)]

/-! ## A fixed hash -/

section Fixed

variable (hash : Tsig.Hash C Id)

/-- With a fixed hash, chain `i` starts at `F` of position 0 of chain `i`. -/
theorem chainStarts_thresholdPrf (seeds : C.Term → Seed) (publicParam : PublicParam)
    (layer : Layer) (e : UInt32) :
    (chainStarts publicParam (Tsig.thresholdPrf hash seeds) layer e).run =
      Vector.ofFn fun i => (Tsig.F hash seeds (.chain layer e i ⟨0, by decide⟩)).run := by
  apply Vector.ext
  intro i hi
  simp only [chainStarts, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_pure,
    getElem_cast_flatMap_halves _ _ i hi, Vector.getElem_ofFn]
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · have hi' : (⟨2 * (i / 2), by simp only [V] at *; omega⟩ : Fin V) = ⟨i, hi⟩ :=
      Fin.ext (by simp only; omega)
    simp only [Tsig.thresholdPrf, Id.run_bind, Id.run_pure, halfOf, h2, hi']
    rfl
  · have hi' : (⟨2 * (i / 2) + 1, by simp only [V] at *; omega⟩ : Fin V) = ⟨i, hi⟩ :=
      Fin.ext (by simp only; omega)
    simp only [Tsig.thresholdPrf, Id.run_bind, Id.run_pure, halfOf, h2, hi']
    rfl

/-- In the identity monad, a monadic map is a map. -/
theorem mapM_run {α β : Type} (f : α → Id β) (l : List α) :
    (l.mapM f).run = l.map fun a => (f a).run := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

/-- With a fixed hash, the chain ends of a key walk each chain from `F` of its position 0. -/
theorem chainEnds_run (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    (Tsig.chainEnds hash publicParam seeds layer e).run = Vector.ofFn fun i =>
      (chain hash.lanes publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide)
        (Tsig.F hash seeds (.chain layer e i ⟨0, by decide⟩)).run).run := by
  simp only [Tsig.chainEnds, Id.run_bind, chainStarts_thresholdPrf, HashSig.ofFnInOrder_run,
    Fin.getElem_fin, Vector.getElem_ofFn]

/-- With a fixed hash, the top tree has the chain ends of `chainEnds` and the root over them. -/
theorem topTree_run (seeds : C.Term → Seed) (publicParam : PublicParam) :
    (Tsig.topTree hash publicParam seeds).run =
      ⟨Vector.ofFn fun b => (Tsig.chainEnds hash publicParam seeds .top (topKey b)).run,
        (Tsig.treeRoot hash publicParam .top (fun e => (Vector.ofFn fun b =>
          (Tsig.chainEnds hash publicParam seeds .top (topKey b)).run)[e]?.getD
            (Vector.replicate V ⟨0, 0⟩)) 0).run⟩ := by
  simp only [Tsig.topTree, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_pure, topKey]

end Fixed

end ThresholdLeanXmss.Dkg

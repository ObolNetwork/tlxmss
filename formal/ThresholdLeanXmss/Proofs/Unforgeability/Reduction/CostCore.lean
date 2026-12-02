module

public import ThresholdLeanXmss.Proofs.Correctness.Statement
public import EthLib.Cryptography.Proofs.Xmss.QueryBound
public import EthLib.Cryptography.Proofs.Hash.Keccak.QueryBound

/-!
# The padded blocks of the threshold algorithms

Each call of `H` on `k` lanes is charged at most `hashBlocks k`. Each call of the PRF of a term and
of a mask is charged at most one block. Then each algorithm of the threshold signing is charged a
sum of blocks. `M` is the count of the terms, `n` the count of the operators, `L = 2^16` and
`Z = 2^32`.

| Algorithm | Blocks |
| --- | --- |
| `F` | `M` |
| `eval` | `M + n` |
| `chainEnds` | `58 M + 174` |
| `treeRoot`, `treePath` | `9 L` |
| `topTree` | `L (58 M + 183)` |
| `otsSign` under `thresholdPrf` | `59 M + Z + 175` |
| `bottomTree` | `L (175 M + 193) + 59 M + Z + 268` |
| `signRound2` | `Z + 2 + 58 (M + n)` |
| `honestSignature` | `L (175 M + 202) + 118 M + 2 Z + 443` |

The walk follows `DistinguisherBudgetWalk.lean`, with the charged loops of EthLib
`Xmss/QueryBound.lean`. Each chain walk of a signature is charged three steps, not the sum `106`
of the codeword.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.Cost

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (hashBlocks)
open PFunctor.FreeM (IsChargeBound isChargeBound_pure isChargeBound_map_iff')
open Tsig (Point Hash Keys Dealer SignerState TopTree BottomTree)

-- Unfolding the tree height or the trial count would build the whole loop when a bound is checked.
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

theorem hashBlocks_eight : hashBlocks 8 = 1 := rfl
theorem hashBlocks_onehundredtwenty : hashBlocks 120 = 8 := rfl

/-- A monadic map of a list is charged its length times the charge of one call. -/
theorem isChargeBound_mapM {ι : Type} {spec : OracleSpec ι} {c : ι → ℕ} {α β : Type}
    (f : α → OracleComp spec β) {k : ℕ} (hf : ∀ a, IsChargeBound (f a) c k) (l : List α) :
    IsChargeBound (l.mapM f) c (l.length * k) := by
  unfold List.mapM
  suffices h : ∀ acc, IsChargeBound (List.mapM.loop f l acc) c (l.length * k) from h []
  induction l with
  | nil => exact fun _ => isChargeBound_pure _
  | cons a l ih =>
      intro acc
      refine ((hf a).bind fun b => ih (b :: acc)).mono (le_of_eq ?_)
      simp only [List.length_cons]
      ring

/-- A Merkle node at the height of a tree, with each leaf charged `a` and each node `b`. -/
theorem node_le (a b : ℕ) : 2 ^ LAYER_HEIGHT * a + (2 ^ LAYER_HEIGHT - 1) * b ≤ 2 ^ LAYER_HEIGHT * (a + b) := by
  have := Nat.mul_le_mul_right b (Nat.sub_le (2 ^ LAYER_HEIGHT) 1)
  rw [Nat.mul_add]
  omega

section Generic

variable {ι : Type} {spec : OracleSpec ι} {c : ι → ℕ} {hash : Hash C (OracleComp spec)}
  (hlanes : ∀ x, IsChargeBound (hash.lanes x) c (hashBlocks x.size))
  (hprf : ∀ seed x, IsChargeBound (hash.prf seed x) c 1)
  (hmask : ∀ key x message J, IsChargeBound (hash.mask key x message J) c 1)

include hprf

theorem F_cost (seeds : C.Term → Seed) (x : Point) :
    IsChargeBound (Tsig.F hash seeds x) c C.terms.length :=
  ((isChargeBound_mapM _ (fun _ => hprf _ _) _).bind fun _ => isChargeBound_pure (B := 0) _).mono
    (by simp)

include hmask in
theorem eval_cost (keys : Keys C) (i : C.Party) (J : C.Quorum) (x : Point) (message : Message) :
    IsChargeBound (Tsig.eval hash keys i J x message) c (C.terms.length + C.n) := by
  refine ((isChargeBound_mapM _ (fun _ => hprf _ _) _).bind fun _ =>
    (isChargeBound_mapM _ (fun _ => hmask _ _ _ _) _).bind fun _ =>
      isChargeBound_pure (B := 0) _).mono ?_
  have h1 := List.length_filter_le (· ∈ Tsig.L J i) C.terms
  have h2 := List.length_filter_le (fun j => decide (j ∈ J.1 ∧ j ≠ i)) C.parties
  have h3 : C.parties.length = C.n := List.length_finRange
  simp only [Nat.mul_one, Nat.add_zero]
  omega

theorem thresholdPrf_prf_cost (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (j : Fin (V / 2)) (suffix : Array UInt64) :
    IsChargeBound (Tsig.thresholdPrf hash seeds publicParam (.prf layer e j) suffix) c
      (2 * C.terms.length) :=
  ((F_cost hprf _ _).bind fun _ => (F_cost hprf _ _).bind fun _ =>
    isChargeBound_pure (B := 0) _).mono (by omega)

include hlanes in
theorem thresholdPrf_rnd_cost (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (suffix : Array UInt64) :
    IsChargeBound (Tsig.thresholdPrf hash seeds publicParam (.rnd layer e) suffix) c
      (C.terms.length + hashBlocks (6 + suffix.size)) := by
  refine (F_cost hprf _ _).bind fun opened => ?_
  have h := hlanes (thInput publicParam (.rnd layer e) (opened.toArray ++ suffix))
  rwa [size_thInput, Array.size_append, show opened.toArray.size = 2 from rfl, ← Nat.add_assoc] at h

theorem chainStarts_cost (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer) (e : UInt32) :
    IsChargeBound (chainStarts publicParam (Tsig.thresholdPrf hash seeds) layer e) c (58 * C.terms.length) :=
  ((isChargeBound_ofFnInOrder_const (V / 2) _ fun _ => thresholdPrf_prf_cost hprf _ _ _ _ _ _).bind fun _ =>
    isChargeBound_pure (B := 0) _).mono (le_of_eq (by simp only [V]; ring))

include hlanes

theorem chainEnds_cost (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer) (e : UInt32) :
    IsChargeBound (Tsig.chainEnds hash publicParam seeds layer e) c (58 * C.terms.length + 174) :=
  ((chainStarts_cost hprf _ _ _ _).bind fun _ =>
    isChargeBound_ofFnInOrder_const V _ fun _ => isChargeBound_xmssChain hlanes _ _ _ _ _ _ _ _).mono
    (le_of_eq (by simp only [V, CHAIN_LENGTH, hashBlocks_eight]))

omit hprf in
theorem treeRoot_cost (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (j : ℕ) :
    IsChargeBound (Tsig.treeRoot hash publicParam layer ends j) c (2 ^ LAYER_HEIGHT * 9) :=
  (Merkle.isChargeBound_node (fun _ => isChargeBound_otsLeafHash hlanes _ _ _ _)
    (fun _ _ _ => isChargeBound_nodeHash hlanes _ _ _ _ _) _).mono
    (by simpa only [hashBlocks_eight, hashBlocks_onehundredtwenty] using node_le 8 1)

omit hprf in
theorem treePath_cost (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (e : ℕ) :
    IsChargeBound (Tsig.treePath hash publicParam layer ends e) c (2 ^ LAYER_HEIGHT * 9) := by
  unfold Tsig.treePath Merkle.path
  refine (Merkle.isChargeBound_siblings (fun _ => isChargeBound_otsLeafHash hlanes _ _ _ _)
    (fun _ _ _ => isChargeBound_nodeHash hlanes _ _ _ _ _) _ _).mono ?_
  simp only [hashBlocks_eight, hashBlocks_onehundredtwenty, Nat.zero_add]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem topTree_cost (publicParam : PublicParam) (seeds : C.Term → Seed) :
    IsChargeBound (Tsig.topTree hash publicParam seeds) c (2 ^ LAYER_HEIGHT * (58 * C.terms.length + 183)) :=
  ((isChargeBound_ofFnInOrder_const _ _ fun _ => chainEnds_cost hlanes hprf _ _ _ _).bind fun _ =>
    (treeRoot_cost hlanes _ _ _ _).bind fun _ => isChargeBound_pure (B := 0) _).mono
    (le_of_eq (by ring))

theorem chainRow_cost (publicParam : PublicParam) (seeds : C.Term → Seed) (e : UInt32) (i : Fin V) :
    IsChargeBound (Tsig.chainRow hash publicParam seeds e i) c (3 * C.terms.length + 3) :=
  ((F_cost hprf _ _).bind fun _ => (F_cost hprf _ _).bind fun _ => (F_cost hprf _ _).bind fun _ =>
    (isChargeBound_chainStep hlanes _ _ _ _ _ _).bind fun _ =>
      (isChargeBound_chainStep hlanes _ _ _ _ _ _).bind fun _ =>
        (isChargeBound_chainStep hlanes _ _ _ _ _ _).bind fun _ => isChargeBound_pure (B := 0) _).mono
    (le_of_eq (by simp only [hashBlocks_eight]; ring))

omit hprf in
theorem commitment_cost (publicParam : PublicParam) (e : UInt32) (ρ : Digest) :
    IsChargeBound (Tsig.commitment hash publicParam e ρ) c 1 :=
  ((hlanes _).bind fun _ => isChargeBound_pure (B := 0) _).mono (show hashBlocks 8 + 0 ≤ 1 by decide)

/-- A one-time signature under `thresholdPrf` is the base, at most `2^32` digests, the starts and
at most three steps on each chain. -/
theorem otsSign_cost (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) :
    IsChargeBound (otsSign hash.lanes publicParam (Tsig.thresholdPrf hash seeds) layer e msg) c
      (59 * C.terms.length + hashBlocks (6 + msg.size) + MAX_RANDOMIZER_TRIALS * hashBlocks (6 + msg.size) +
        174) := by
  unfold otsSign Internal.otsSignTrials
  refine (((thresholdPrf_rnd_cost hlanes hprf seeds publicParam layer e msg).bind fun _ =>
    isChargeBound_pure (B := 0) _).bind fun base =>
      (isChargeBound_findCodeword hlanes publicParam layer e msg base 0 MAX_RANDOMIZER_TRIALS).bind
        (B₂ := 58 * C.terms.length + 174) fun r => ?_).mono ?_
  · rcases r with _ | ⟨rho, x⟩
    · exact isChargeBound_pure _
    · refine (chainStarts_cost hprf _ _ _ _).bind fun starts =>
        ((isChargeBound_ofFnInOrder_const (n := 3) V _ fun i => (isChargeBound_xmssChain hlanes publicParam layer e i
          0 x[i] (by simp) starts[i]).mono ?_).bind fun _ => isChargeBound_pure (B := 0) _).mono
          (by simp [V])
      have := x[i].isLt
      simp only [hashBlocks_eight, CHAIN_LENGTH] at *
      omega
  · exact le_of_eq (by ring)

/-- A one-time signature on a message of at most two lanes, as each one of the threshold signing. -/
theorem otsSign_short_cost (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (hmsg : msg.size ≤ 4) :
    IsChargeBound (otsSign hash.lanes publicParam (Tsig.thresholdPrf hash seeds) layer e msg) c
      (59 * C.terms.length + MAX_RANDOMIZER_TRIALS + 175) := by
  have h : hashBlocks (6 + msg.size) = 1 := by
    unfold hashBlocks Hash.Keccak.blockCount Hash.Keccak.RATE_256
    omega
  refine (otsSign_cost hlanes hprf seeds publicParam layer e msg).mono ?_
  rw [h]
  omega

omit hprf in
theorem layerRoot_top_cost (publicParam : PublicParam) (e : ℕ) (root : Digest) (sig : LayerSignature) :
    IsChargeBound (layerRoot hash.lanes publicParam .top e root.toArray sig) c 93 :=
  (isChargeBound_layerRoot hlanes _ _ _ _ _).mono
    (show hashBlocks (6 + 2) + 84 * hashBlocks 8 + hashBlocks 120 ≤ 93 by decide)

theorem bottomTree_cost (publicParam : PublicParam) (seeds : C.Term → Seed) (top : TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    IsChargeBound (Tsig.bottomTree hash publicParam seeds top b) c
      (2 ^ LAYER_HEIGHT * (175 * C.terms.length + 193) + 59 * C.terms.length + MAX_RANDOMIZER_TRIALS + 268) := by
  have hcpk : IsChargeBound (HashSig.ofFnInOrder (2 ^ LAYER_HEIGHT) fun k =>
      HashSig.ofFnInOrder V fun i => Tsig.chainRow hash publicParam seeds (Tsig.bottomKey b k) i) c
      (2 ^ LAYER_HEIGHT * (V * (3 * C.terms.length + 3))) :=
    isChargeBound_ofFnInOrder_const _ _ fun _ => isChargeBound_ofFnInOrder_const _ _ fun _ =>
      chainRow_cost hlanes hprf _ _ _ _
  have hcom : IsChargeBound (HashSig.ofFnInOrder (2 ^ LAYER_HEIGHT) fun k => do
      Tsig.commitment hash publicParam (Tsig.bottomKey b k)
        (← Tsig.F hash seeds (.randomizer .bottom (Tsig.bottomKey b k)))) c
      (2 ^ LAYER_HEIGHT * (C.terms.length + 1)) :=
    isChargeBound_ofFnInOrder_const _ _ fun _ => (F_cost hprf _ _).bind fun _ => commitment_cost hlanes _ _ _
  unfold Tsig.bottomTree
  refine (hcpk.bind fun cpk => hcom.bind (B₂ := 2 ^ LAYER_HEIGHT * 9 + (59 * C.terms.length +
    MAX_RANDOMIZER_TRIALS + 175 + (2 ^ LAYER_HEIGHT * 9 + 93))) fun commitments => ?_).mono ?_
  · dsimp only
    refine (treeRoot_cost hlanes _ _ _ _).bind fun root =>
      (otsSign_short_cost hlanes hprf seeds publicParam .top (UInt32.ofNat b.val)
        (Hash.Keccak.Lanes2.toArray root) (Nat.le_of_ble_eq_true rfl)).bind (B₂ := 2 ^ LAYER_HEIGHT * 9 + 93) fun r => ?_
    rcases r with _ | ⟨randomizer, chainValues⟩
    · exact isChargeBound_pure _
    · refine ((treePath_cost hlanes _ _ _ _).bind fun _ =>
        (layerRoot_top_cost hlanes _ _ _ _).bind (B₂ := 0) fun _ => ?_).mono (le_of_eq (by ring))
      split <;> exact isChargeBound_pure (B := 0) _
  · simp only [V]
    ring_nf
    omega

theorem bottomOnce_cost (st : SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    IsChargeBound (Tsig.bottomOnce hash st b) c
      (2 ^ LAYER_HEIGHT * (175 * C.terms.length + 193) + 59 * C.terms.length + MAX_RANDOMIZER_TRIALS + 268) := by
  unfold Tsig.bottomOnce
  split
  · exact isChargeBound_pure _
  · exact ((bottomTree_cost hlanes hprf _ _ _ _).bind fun _ => isChargeBound_pure (B := 0) _).mono le_rfl

omit hprf in
theorem signCodeword_cost (publicParam : PublicParam) (cm : Digest) (e : UInt32) (message : Message) (ρ : Digest) :
    IsChargeBound (Tsig.signCodeword hash publicParam cm e message ρ) c (MAX_RANDOMIZER_TRIALS + 2) := by
  unfold Tsig.signCodeword
  refine ((commitment_cost hlanes _ _ _).bind (B₂ := MAX_RANDOMIZER_TRIALS + 1) fun _ => ?_).mono (by omega)
  split
  · exact isChargeBound_pure _
  · have h := hlanes (thInput publicParam (.rnd .bottom e) (ρ.toArray ++ message.toArray))
    rw [size_thInput, Array.size_append, show ρ.toArray.size = 2 from rfl,
      show message.toArray.size = 4 from rfl] at h
    refine (h.bind fun _ => isChargeBound_findCodeword hlanes _ _ _ _ _ _ _).mono ?_
    rw [show message.toArray.size = 4 from rfl]
    exact le_of_eq (by rw [show hashBlocks (4 + (2 + 4)) = 1 from rfl]; ring)

include hmask in
theorem signRound2_cost (keys : Keys C) (i : C.Party) (J : C.Quorum) (cm : Digest) (e : UInt32) (message : Message)
    (parts : C.Party → Digest) :
    IsChargeBound (Tsig.signRound2 hash keys i J cm e message parts) c
      (MAX_RANDOMIZER_TRIALS + 2 + 58 * (C.terms.length + C.n)) := by
  unfold Tsig.signRound2
  refine (signCodeword_cost hlanes _ _ _ _ _).bind fun r => ?_
  rcases r with _ | ⟨_, x⟩
  · exact isChargeBound_pure _
  · refine ((isChargeBound_ofFnInOrder_const (n := C.terms.length + C.n) V _ fun l => ?_).bind fun _ =>
      isChargeBound_pure (B := 0) _).mono (le_of_eq (by simp [V]))
    split
    · exact (isChargeBound_map_iff' _ _).2 (eval_cost hprf hmask _ _ _ _ _)
    · exact isChargeBound_pure _

theorem honestSignature_cost (dealer : Dealer C) (leafIndex : LeafIndex) (message : Message) :
    IsChargeBound (Tsig.honestSignature hash dealer leafIndex message) c
      (2 ^ LAYER_HEIGHT * (175 * C.terms.length + 202) + 118 * C.terms.length + 2 * MAX_RANDOMIZER_TRIALS +
        443) := by
  unfold Tsig.honestSignature
  refine ((bottomTree_cost hlanes hprf _ _ _ _).bind
    (B₂ := 59 * C.terms.length + MAX_RANDOMIZER_TRIALS + 175 + 2 ^ LAYER_HEIGHT * 9) fun r => ?_).mono ?_
  · rcases r with _ | tree
    · exact isChargeBound_pure _
    · refine (otsSign_short_cost hlanes hprf _ _ _ _ _ (Nat.le_of_ble_eq_true rfl)).bind fun r => ?_
      rcases r with _ | ⟨randomizer, chainValues⟩
      · exact isChargeBound_pure _
      · exact ((treePath_cost hlanes _ _ _ _).bind fun _ => isChargeBound_pure (B := 0) _).mono le_rfl
  · ring_nf
    omega

end Generic

end ThresholdLeanXmss.Reduction.Cost

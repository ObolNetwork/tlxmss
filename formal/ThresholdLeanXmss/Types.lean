module

public import EthLib.Cryptography.Xmss
public import VCVio.OracleComp.Constructions.SampleableType
public import VCVio.OracleComp.Constructions.BitVec
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort

/-!
# Threshold leanXMSS: types

The committee, the keys of one operator, the public trees, and the requests to the operators.

The sources are the note `doc/leanXMSS.pdf`, Sections 2.1 to 2.3, and PRAWNS, Figure 3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss

/-- A committee of `n = 2t - 1` operators, of which any `t` sign and at most `t - 1` are corrupt.

The note gives `n = 2t - 1` for its DKG configuration.

The Rust function `Group::new` in `src/prawns.rs` asserts `1 <= t <= 16`. -/
structure Committee where
  t : ℕ
  one_le_t : 1 ≤ t

namespace Committee

variable (C : Committee)

/-- The number of operators. -/
def n : ℕ := 2 * C.t - 1

/-- An operator. -/
abbrev Party := Fin C.n

/-- A term is a set of `t - 1` operators. The `t` operators outside it hold it. -/
abbrev Term := {T : Finset C.Party // T.card = C.t - 1}

/-- The `t` operators that hold a term. -/
def holders (T : C.Term) : Finset C.Party := T.1ᶜ

/-- `t` operators that sign together. -/
abbrev Quorum := {J : Finset C.Party // J.card = C.t}

/-- An unordered pair of distinct operators. It shares one key `K_ij`. -/
abbrev Pair := {p : C.Party × C.Party // p.1 < p.2}

/-- The pair of two distinct operators. -/
def pairOf (i j : C.Party) (h : i ≠ j) : C.Pair :=
  if hij : i < j then ⟨(i, j), hij⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) h.symm⟩

/-- All terms, in one fixed order that every operator uses. -/
def terms : List C.Term := (Finset.univ : Finset C.Term).toList

/-- All operators, in operator order. -/
def parties : List C.Party := List.finRange C.n

end Committee

end ThresholdLeanXmss

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4)
open OracleComp

variable {C : Committee} {m : Type → Type} [Monad m]

/-- The sum of two digests. -/
def xor (a b : Digest) : Digest := ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩

/-- A 128-bit value as two lanes, least significant first. -/
def lanes2 (value : BitVec 128) : Lanes2 :=
  ⟨UInt64.ofBitVec (value.extractLsb' 0 64), UInt64.ofBitVec (value.extractLsb' 64 64)⟩

/-- A 256-bit value as four lanes, least significant first. -/
def lanes4 (value : BitVec 256) : Lanes4 :=
  ⟨UInt64.ofBitVec (value.extractLsb' 0 64), UInt64.ofBitVec (value.extractLsb' 64 64),
    UInt64.ofBitVec (value.extractLsb' 128 64), UInt64.ofBitVec (value.extractLsb' 192 64)⟩

/-- The keys of one operator: `P`, `seed_T` of each held term and `K_ij` of each other operator. -/
structure Keys (C : Committee) where
  publicParam : PublicParam
  seed : C.Term → Seed
  pairKey : C.Party → Seed

/-- The public outputs of the top tree, namely the chain ends of each key and the root. -/
structure TopTree where
  chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)
  root : Digest

/-- The public outputs of a bottom tree.

A row of `cpk` is `(y_1 xor F(x_1), y_2 xor F(x_2), y_3)` of one chain. -/
structure BottomTree where
  cpk : Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT)
  commitments : Vector Digest (2 ^ LAYER_HEIGHT)
  root : Digest
  topSignature : LayerSignature

/-- The bottom tree of a leaf index. -/
def treeOf (leafIndex : LeafIndex) : Fin (2 ^ LAYER_HEIGHT) :=
  ⟨leafIndex.toNat / 2 ^ LAYER_HEIGHT, by
    have := leafIndex.toNat_lt; simp only [LAYER_HEIGHT] at *; omega⟩

/-- The place of a leaf index in its bottom tree. -/
def keyOf (leafIndex : LeafIndex) : Fin (2 ^ LAYER_HEIGHT) :=
  ⟨leafIndex.toNat % 2 ^ LAYER_HEIGHT, Nat.mod_lt _ (by decide)⟩

/-- Key `k` of bottom tree `b`. -/
def bottomKey (b k : Fin (2 ^ LAYER_HEIGHT)) : UInt32 := UInt32.ofNat (2 ^ LAYER_HEIGHT * b.val + k.val)

end ThresholdLeanXmss.Tsig

namespace ThresholdLeanXmss.Tsig

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss (PublicKey Signature Message Digest LeafIndex)
open EthLib.Cryptography.Xmss.Constants (LAYER_HEIGHT V)

/-- A request to the operators: `OCorrupt`, a bottom tree, or one round of `OSign`.

`OCorrupt` and `OSign` are oracles of PRAWNS, Figure 3, which has no tree request.

The note, Sections 2.1 and 2.2, gives the public trees, and the tree request has no source. -/
inductive Request (C : Committee)
  | corrupt (i : C.Party)
  | tree (b : Fin (2 ^ LAYER_HEIGHT))
  | round1 (i : C.Party) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message)
  | round2 (i : C.Party) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest)

/-- The answer to each request, or nothing when the operators refuse or fail. -/
def OperatorSpec (C : Committee) : OracleSpec (Request C)
  | .corrupt _ => Option (Keys C)
  | .tree _ => Option (BottomTree × Digest)
  | .round1 .. => Option Digest
  | .round2 .. => Option (Vector (Option Digest) V)

end ThresholdLeanXmss.Tsig

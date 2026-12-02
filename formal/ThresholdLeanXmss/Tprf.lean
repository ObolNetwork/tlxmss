module

public import ThresholdLeanXmss.Types

/-!
# Threshold leanXMSS: the threshold PRF

The PRF `F` as a sum of term PRFs, the share `Eval'` of one operator, and `Combine'`.

The source is PRAWNS, Sections 3.1 and 5, as the note and `doc/sign.md`, Section 2.1, adapt it.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4)
open OracleComp

variable {C : Committee} {m : Type → Type} [Monad m]

/-- A PRF point of PRAWNS, Section 3.1.

It is a position on a chain of key `e`, or the randomizer value of key `e`. -/
inductive Point
  | chain (layer : Layer) (e : UInt32) (i : Fin V) (mu : Fin CHAIN_LENGTH)
  | randomizer (layer : Layer) (e : UInt32)
deriving DecidableEq

/-- `enc(tau, mu, hi, lo)` of leanXMSS at free values of its fields. -/
def tweak (tau mu : ℕ) (hi : Fin (2 ^ 24)) (lo : UInt32) : Lanes2 :=
  ⟨lo.toUInt64 ||| (UInt64.ofNat hi.val <<< 32) ||| (UInt64.ofNat (tau + 32 * mu) <<< 56), 0⟩

/-- The 16 bytes of a point, with the type code 0 for a chain point and 7 for a randomizer. -/
def Point.encode : Point → Lanes2
  | .chain layer e i mu => tweak 0 mu.val (layerHi layer ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by decide)⟩) e
  | .randomizer layer e => tweak 7 0 (layerHi layer 0) e

/-- A tag of 32 bytes, namely a name and then the byte `_`. -/
def tag (name : String) : List UInt8 :=
  name.toUTF8.toList ++ List.replicate (32 - name.toUTF8.size) 95

/-- The bits of a quorum in four bytes, least significant first. -/
def quorumBytes (J : C.Quorum) : List UInt8 :=
  let bits := ∑ j ∈ J.1, 2 ^ j.val
  (List.range 4).map fun k => UInt8.ofNat (bits / 256 ^ k)

/-- The input `tag | seed_T | x` of the PRF of a term, 80 bytes. -/
def prfInput (seed : Seed) (x : Point) : ByteArray :=
  ⟨(tag "thlxmss-prf" ++ seed.bytes.toList ++ x.encode.bytes.toList).toArray⟩

/-- The input `tag | K_ij | x | m | J` of a mask of `Eval'`, 116 bytes. -/
def maskInput (key : Seed) (x : Point) (message : Message) (J : C.Quorum) : ByteArray :=
  ⟨(tag "thlxmss-mask" ++ key.bytes.toList ++ x.encode.bytes.toList ++ message.bytes.toList ++
    quorumBytes J).toArray⟩

/-! ## The hash -/

/-- The hash calls of the scheme.

They are `H` of leanXMSS, the PRF of a seed at a point, and the mask of a pair key. -/
structure Hash (C : Committee) (m : Type → Type) where
  lanes : Array UInt64 → m Lanes4
  prf : Seed → Point → m Digest
  mask : Seed → Point → Message → C.Quorum → m Digest

/-- The hash calls from one hash function.

The PRF hashes the tagged bytes `prfInput`, and the mask hashes the tagged bytes `maskInput`.

Each keeps the first 16 bytes of the output (`doc/sign.md`, Section 2.1). -/
def Hash.ofBytes (lanes : Array UInt64 → m Lanes4) (bytes : ByteArray → m (Vector UInt8 32)) : Hash C m where
  lanes := lanes
  prf seed x := (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$> bytes (prfInput seed x)
  mask key x message J := (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$> bytes (maskInput key x message J)

variable (hash : Hash C m)

/-- `F(x)`, the sum over all terms of the PRF of the seed of the term at `x` (PRAWNS, Section 5). -/
def F (seeds : C.Term → Seed) (x : Point) : m Digest := do
  let terms ← C.terms.mapM fun T => hash.prf (seeds T) x
  return terms.foldl xor ⟨0, 0⟩

/-- `L_i`, the terms whose first holder in `J` is operator `i` (PRAWNS, Section 5). -/
def L (J : C.Quorum) (i : C.Party) : Finset C.Term :=
  Finset.univ.filter fun T => (J.1 \ T.1).min = i

/-- `Eval'(sk'_i, J, x, ec)` of PRAWNS, Section 5.1, with the message as the evaluation context.

It adds one mask under the common key `K_ij` of each other signer, as the note, Section 2, does. -/
def eval (keys : Keys C) (i : C.Party) (J : C.Quorum) (x : Point) (message : Message) : m Digest := do
  let terms ← (C.terms.filter (· ∈ L J i)).mapM fun T => hash.prf (keys.seed T) x
  let masks ← (C.parties.filter fun j => j ∈ J.1 ∧ j ≠ i).mapM fun j => hash.mask (keys.pairKey j) x message J
  return (terms ++ masks).foldl xor ⟨0, 0⟩

/-- `Combine'`, the sum of the parts of the quorum. -/
def combine (J : C.Quorum) (parts : C.Party → Digest) : Digest :=
  (C.parties.filter (· ∈ J.1)).foldl (fun acc j => xor acc (parts j)) ⟨0, 0⟩

/-- The key derivation of leanXMSS from `F` (PRAWNS, Section 3.1).

The randomizer base is `R_0 = H(P | A_rnd | F(x_rnd) | M)`. -/
def thresholdPrf (seeds : C.Term → Seed) : SeedPrf m
  | _, .prf layer e j, _ => do
      let first ← F hash seeds (.chain layer e ⟨2 * j.val, by have := j.isLt; simp only [V] at *; omega⟩ ⟨0, by decide⟩)
      let second ← F hash seeds (.chain layer e ⟨2 * j.val + 1, by have := j.isLt; simp only [V] at *; omega⟩ ⟨0, by decide⟩)
      return ⟨first.lo, first.hi, second.lo, second.hi⟩
  | publicParam, .rnd layer e, suffix => do
      let opened ← F hash seeds (.randomizer layer e)
      hash.lanes (thInput publicParam (.rnd layer e) (opened.toArray ++ suffix))
  | _, _, _ => pure ⟨0, 0, 0, 0⟩

end ThresholdLeanXmss.Tsig

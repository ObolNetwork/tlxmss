module

public import ThresholdLeanXmssDkg.Hash

/-!
# The DKG: the byte layouts of the setup hashes

Each layout is `tag | parts` with no length field, as `tagged_hash` of `src/prawns.rs`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4)

variable {C : Committee} {m : Type → Type} [Monad m]

/-! ## Numbers and values in bytes -/

/-- The byte of a setup phase. -/
def phaseByte : Phase → UInt8
  | .seedGen => 0
  | .prss => 1

/-- The byte of a key kind. -/
def kindByte : KeyKind → UInt8
  | .parameter => 0
  | .term => 1
  | .pair => 2

/-- The byte of an operator.
Two operators have two bytes for `n ≤ 256`. -/
def partyByte (i : C.Party) : UInt8 := UInt8.ofNat i.val

/-- The bytes of some 32-byte values, in order. -/
def seedsBytes (parts : List Seed) : List UInt8 := parts.flatMap fun part => part.bytes.toList

/-- The bytes of some 16-byte values, in order. -/
def digestsBytes (values : List Digest) : List UInt8 := values.flatMap fun value =>
    value.bytes.toList

/-- The four bytes of an index below `2^32`, least significant first. -/
def u32Bytes (x : ℕ) : List UInt8 := (List.range 4).map fun k => UInt8.ofNat (x / 256 ^ k)

/-- The eight bytes of a number, least significant first. -/
def u64Bytes (x : ℕ) : List UInt8 := (List.range 8).map fun k => UInt8.ofNat (x / 256 ^ k)

/-- The digits of a number in base `2^64`, eight bytes each, least significant first. -/
def wideBytes (x : ℕ) : List UInt8 := (Nat.digits (2 ^ 64) x).flatMap u64Bytes

/-- The 64-bit word of at most 64 bits, least significant first. -/
def wordOfBits (bits : List Bit) : UInt64 :=
  UInt64.ofNat (bits.foldr (fun bit rest => bit.val + 2 * rest) 0)

/-- The words of the first `fuel` blocks of 64 bits of a list of bits. -/
def packWords : ℕ → List Bit → List UInt64
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, bits@(_ :: _) => wordOfBits (bits.take 64) :: packWords fuel (bits.drop 64)

/-- The words of a list of bits, as the crate packs them.
The last word has zero bits at its end. -/
def packBits (bits : List Bit) : List UInt64 := packWords bits.length bits

/-- A list of bits as its length and its words of 64 bits. -/
def bitsBytes (bits : List Bit) : List UInt8 :=
  u32Bytes bits.length ++ (packBits bits).flatMap fun word => u64Bytes word.toNat

/-! ## The layouts of the setup -/

/-- `"thlxmss-commit" | u8(phase) | u8(i) | u8(j) | reveal`, the commitment of `i` to its reveal to
`j`. -/
def commitBytes (phase : Phase) (i j : C.Party) (reveal : List Seed) : List UInt8 :=
  Tsig.tag "thlxmss-commit" ++ [phaseByte phase, partyByte i, partyByte j] ++ seedsBytes reveal

/-- `"thlxmss-derive" | u8(phase) | u8(kind) | parts`. -/
def deriveBytes (phase : Phase) (kind : KeyKind) (parts : List Seed) : List UInt8 :=
  Tsig.tag "thlxmss-derive" ++ [phaseByte phase, kindByte kind] ++ seedsBytes parts

/-- `"thlxmss-shared-keys" | u8(phase) | keys`. -/
def sharedKeysBytes (phase : Phase) (keys : List Seed) : List UInt8 :=
  Tsig.tag "thlxmss-shared-keys" ++ [phaseByte phase] ++ seedsBytes keys

/-- The seed vote `"thlxmss-vote" | 0 | P`, 49 bytes. -/
def voteSeedBytes (publicParam : PublicParam) : List UInt8 :=
  Tsig.tag "thlxmss-vote" ++ [0] ++ publicParam.bytes.toList

/-- The top vote `"thlxmss-vote" | 1 | leaves | root`, with the leaves in key order.

A leaf is the hash of the chain ends of one top key.
The vote has no chain end and no `P`. -/
def voteTopBytes (leaves : Vector Digest (2 ^ LAYER_HEIGHT)) (root : Digest) : List UInt8 :=
  Tsig.tag "thlxmss-vote" ++ [1] ++ digestsBytes leaves.toList ++ root.bytes.toList

/-- The 48 bytes of a row of `cpk`, namely the two masked values and the chain end. -/
def rowBytes (row : Digest × Digest × Digest) : List UInt8 :=
  row.1.bytes.toList ++ row.2.1.bytes.toList ++ row.2.2.bytes.toList

/-- The bytes of a layer signature, namely the randomizer, the chain values and the path. -/
def layerSignatureBytes (signature : LayerSignature) : List UInt8 :=
  signature.randomizer.bytes.toList ++ digestsBytes signature.chainValues.toList ++
    digestsBytes signature.path.toList

/-- The bottom vote `"thlxmss-vote" | 2 | u32(b) | rows | commitments | root | top signature`.

The rows are in key order and then in chain order.
The vote has no Merkle level below the root. -/
def voteBottomBytes (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) : List UInt8 :=
  Tsig.tag "thlxmss-vote" ++ [2] ++ u32Bytes b.val ++
    (tree.cpk.toList.flatMap fun rows => rows.toList.flatMap rowBytes) ++
    digestsBytes tree.commitments.toList ++ tree.root.bytes.toList ++
    layerSignatureBytes tree.topSignature

/-- `"thlxmss-copy" | values`. -/
def copyInput (values : List Bit) : ByteArray :=
  ⟨(Tsig.tag "thlxmss-copy" ++ bitsBytes values).toArray⟩

/-- `"thlxmss-history" | values`. -/
def historyInput (values : List Bit) : ByteArray :=
  ⟨(Tsig.tag "thlxmss-history" ++ bitsBytes values).toArray⟩

/-- `"thlxmss-digest" | salt | history`. -/
def digestInput (salt : List Bit) (history : Seed) : ByteArray :=
  ⟨(Tsig.tag "thlxmss-digest" ++ bitsBytes salt ++ history.bytes.toList).toArray⟩

/-- `"thlxmss-coin" | tag | label | values` for a tag and a label below `2^64`.

Each other input is the tag and the wide bytes of its code, with a length that no input of the
first form has. -/
def coinKeyInput (batchTag label : ℕ) (values : List Bit) : ByteArray :=
  if batchTag < 2 ^ 64 ∧ label < 2 ^ 64 then
    ⟨(Tsig.tag "thlxmss-coin" ++ u64Bytes batchTag ++ u64Bytes label ++ bitsBytes values).toArray⟩
  else
    ⟨(Tsig.tag "thlxmss-coin" ++
      wideBytes (Encodable.encode (batchTag, label, values.map ZMod.val))).toArray⟩

/-- `"thlxmss-expand" | key | index`.

An index below `2^64` has eight bytes, and a larger index has its wide bytes. -/
def expandInput (key : Seed) (index : ℕ) : ByteArray :=
  ⟨(Tsig.tag "thlxmss-expand" ++ key.bytes.toList ++
    if index < 2 ^ 64 then u64Bytes index else wideBytes index).toArray⟩

/-- `"rss-prss" | key`, whose hash keys the AES-128 of a stream. -/
def streamKeyInput (key : Seed) : ByteArray := ⟨(Tsig.tag "rss-prss" ++ key.bytes.toList).toArray⟩

/-! ## The hash calls from one byte hash -/

/-- The 128 bits of a digest as a bit vector, least significant first. -/
def keyOfDigest (d : Digest) : BitVec 128 := d.hi.toBitVec ++ d.lo.toBitVec

/-- The hash calls of the DKG from the hash calls of the signing and one hash function on bytes.

Each setup hash is the hash of its tagged input.
A stream is AES-128 under the first 16 bytes of the hash of its key. -/
def Hash.ofBytes (aes : Aes) (base : Tsig.Hash C m) (bytes : ByteArray → m (Vector UInt8 32)) :
    Hash C m where
  toHash := base
  commit phase i j reveal :=
    (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes ⟨(commitBytes phase i j reveal).toArray⟩
  derive phase kind parts :=
    (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes ⟨(deriveBytes phase kind parts).toArray⟩
  sharedKeys phase keys :=
    (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes ⟨(sharedKeysBytes phase keys).toArray⟩
  copy values := (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes (copyInput values)
  history values := (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes (historyInput values)
  digest salt history := (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes (digestInput salt history)
  coinKey tag label values :=
    (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes (coinKeyInput tag label values)
  expand key index := (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes (expandInput key index)
  voteSeed publicParam :=
    (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes ⟨(voteSeedBytes publicParam).toArray⟩
  voteTop leaves root :=
    (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes ⟨(voteTopBytes leaves root).toArray⟩
  voteBottom b tree :=
    (fun v => Lanes4.read ⟨v.toArray⟩ 0) <$> bytes ⟨(voteBottomBytes b tree).toArray⟩
  stream _ key ρ idx position :=
    (fun v => aes.eval (keyOfDigest (Lanes2.read ⟨v.toArray⟩ 0)) (ρ, idx, position)) <$>
      bytes (streamKeyInput key)

end ThresholdLeanXmss.Dkg

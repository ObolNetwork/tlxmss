module

public import ThresholdLeanXmss.Sign
public import Mathlib.Algebra.Field.ZMod
public import VCVio.CryptoFoundations.PRF

/-!
# The DKG: the hash calls

The hash calls of the setup beside the hash calls of the signing, and AES-128 as a PRF.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

/-- **A coalition**, the set of the corrupt operators, with at most `t - 1` operators. -/
abbrev Coalition (C : Committee) := {D : Finset C.Party // D.card ≤ C.t - 1}

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

abbrev Bit := ZMod 2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

instance : SampleableType Bit := SampleableType.ofFintype Bit

/-- A setup with commit, reveal and echo, namely the seed generation or the PRSS setup of a
ceremony. -/
inductive Phase
  | seedGen
  | prss
deriving DecidableEq

/-- The kind of a key that a setup derives. -/
inductive KeyKind
  | parameter
  | term
  | pair
deriving DecidableEq

/-- The name of a key that a setup derives.
No hash takes the name. -/
inductive KeyName (C : Committee)
  | parameter
  | term (T : C.Term)
  | pair (p : C.Pair)
deriving DecidableEq

/-- **AES-128 as a PRF** from a 128-bit key and a stream position `(rho, idx, position)` to one bit. -/
abbrev Aes := PRFScheme (BitVec 128) (ℕ × ℕ × ℕ) Bit

/-- The hash calls of the DKG in a monad.
They add the calls of the setup to the calls of the signing.

Each field is one domain of `H`, and `stream` is one bit of `PRG(key, rho, idx)`. -/
structure Hash (C : Committee) (m : Type → Type) extends Tsig.Hash C m where
  /-- `com_{i -> j}`, which names its sender and its receiver. -/
  commit : Phase → C.Party → C.Party → List Seed → m Seed
  /-- A key from its parts. -/
  derive : Phase → KeyKind → List Seed → m Seed
  /-- The hash of the keys of the terms that two operators share. -/
  sharedKeys : Phase → List Seed → m Seed
  /-- The hash of a copy in `OpenRep`. -/
  copy : List Bit → m Seed
  /-- The running hash `h_T` of the values that a term records. -/
  history : List Bit → m Seed
  /-- The salted digest `d_T = H(s_T | h_T)`. -/
  digest : List Bit → Seed → m Seed
  /-- The key of the expansion of a coin, from the batch tag, the label and the opened values. -/
  coinKey : ℕ → ℕ → List Bit → m Seed
  /-- One value of the expansion of a coin key. -/
  expand : Seed → ℕ → m Seed
  /-- The vote after the seed generation, on the public parameter. -/
  voteSeed : PublicParam → m Seed
  /-- The vote after a run of the top tree, on the leaves and the root. -/
  voteTop : Vector Digest (2 ^ LAYER_HEIGHT) → Digest → m Seed
  /-- The vote after a run of bottom tree `b`.

  It covers the rows, the commitments, the root and the top signature. -/
  voteBottom : Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → m Seed
  /-- Bit `position` of `PRG(key, rho, idx)`.
  The name marks the key and is no input of AES. -/
  stream : KeyName C → Seed → ℕ → ℕ → ℕ → m Bit

end ThresholdLeanXmss.Dkg

module

public import ThresholdLeanXmssDkg.Layouts
public import ThresholdLeanXmssDkg.Trees
public import ThresholdLeanXmss.Proofs.Correctness.Statement

/-!
# Byte and typed oracles for the DKG

The byte oracle fixes the MPC inputs of `Th`. The typed setup oracle distinguishes setup queries
by their hash domains.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (Model runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (digestEquiv lanesBytes)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec ENNReal

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The model on bytes -/

/-- The inputs of `H` that the MPC evaluates as a circuit, namely a chain step and the commitment
`c_e`. -/
def MpcInput (input : HashInput) : Prop :=
  (∃ (P : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) (mu : Fin (CHAIN_LENGTH - 1))
      (value : Digest),
    input = lanesBytes (thInput P (.chain layer e mu) #[value.lo, value.hi, i.val.toUInt64, 0])) ∨
  ∃ (P : PublicParam) (e : UInt32) (ρ : Digest),
    input = lanesBytes #[P.lo, P.hi, (Tsig.tweak 7 1 (layerHi .bottom 0) e).lo,
      (Tsig.tweak 7 1 (layerHi .bottom 0) e).hi, ρ.lo, ρ.hi, 0, 0]

/-- The tag blocks of the hash inputs that only the setup uses. -/
def setupTags : List (List UInt8) :=
  ["thlxmss-commit", "thlxmss-derive", "thlxmss-shared-keys", "thlxmss-vote", "thlxmss-copy",
    "thlxmss-history", "thlxmss-digest", "thlxmss-coin", "thlxmss-expand", "rss-prss"].map Tsig.tag

/-- The hash calls of the DKG in the model.
Each hash is one query to the byte oracle. -/
def romHash (C : Committee) (aes : Aes) : Hash C (OracleComp (unifSpec + HashSpec)) :=
  Hash.ofBytes aes (Tsig.romHash C)
    fun input => digestEquiv <$> liftM (HashSpec.query (listEquivByteArray.symm input))

/-- The hash calls of the signing with `H` as the fixed function `Th`.

No job calls the PRF or a mask. -/
def fixedHash (C : Committee) (Th : HashInput → HashOutput) : Tsig.Hash C Id :=
  Tsig.Hash.ofBytes (fun input => pure (ofOutputLanes (Th (lanesBytes input))))
    fun input => pure (digestEquiv (Th input.toList))

/-- The lazy random-oracle model of a world from a given table. -/
def lazyFrom [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (cache : hs.QueryCache) :
    Model hs where
  State := hs.QueryCache
  setup := pure cache
  handler := hs.romImpl

/-! ## The model with a typed setup oracle -/

/-- An input of a hash of the setup.
Each constructor is one domain. -/
inductive SetupQuery (C : Committee)
  | commit (phase : Phase) (sender receiver : C.Party) (reveal : List Seed)
  | derive (phase : Phase) (kind : KeyKind) (parts : List Seed)
  | sharedKeys (phase : Phase) (keys : List Seed)
  | copy (values : List Bit)
  | history (values : List Bit)
  | digest (salt : List Bit) (history : Seed)
  | streamKey (key : Seed)
  | coinKey (tag label : ℕ) (value : List Bit)
  | expand (key : Seed) (index : ℕ)
  | voteSeed (publicParam : PublicParam)
  | voteTop (leaves : Vector Digest (2 ^ LAYER_HEIGHT)) (root : Digest)
  | voteBottom (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree)

/-- The oracle of the setup hashes. -/
abbrev TypedSetupSpec (C : Committee) := SetupQuery C →ₒ HashOutput

end ThresholdLeanXmss.Dkg

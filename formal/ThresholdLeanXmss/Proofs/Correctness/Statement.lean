module

public import EthLib.Cryptography.Proofs.HashSig.Lanes
public import EthLib.Base.Proofs.Bytes.Equiv
public import EthLib.Cryptography.Proofs.Xmss.SignatureFailure
public import ThresholdLeanXmss.Proofs.Game

/-!
# Proofs: the correctness claim of threshold leanXMSS

The honest run of a quorum in a model, and the claim that its signatures verify and fail rarely.

The sources are PRAWNS, Section 3.1, and EthLib, `Proofs/Xmss/Correctness.lean` and
`Proofs/Xmss/SignatureFailure.lean`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (Model runIn)
open EthLib.Cryptography.HashSig (HashSpec queryLanes)
open EthLib.Cryptography.Hash.Keccak (digestEquiv)
open EthLib.Base (listEquivByteArray)

variable {C : Committee} {m : Type → Type} [Monad m] {SecretKey : Type}

variable (hash : Hash C m)

/-- An honest run: `KeyGen`, the run of the quorum `J` and the verification.

An error gives `false`. -/
def honestRun {ι : Type} {hs : OracleSpec ι} (scheme : Scheme hs C SecretKey) (hash : Hash C (OracleComp (unifSpec + hs)))
    (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) : OracleComp (unifSpec + hs) (Option Bool) := do
  let (out, sk) ← scheme.keyGen
  match ← quorumRun hash scheme.answer out.publicKey.publicParam sk J leafIndex message with
  | .ok none => return none
  | .error () => return some false
  | .ok (some σ) => some <$> scheme.verify out.publicKey message σ

/-! ## The claims -/

/-- For each fixed hash and each dealer, the end check of a quorum passes.

Each signature of the quorum verifies. -/
def SignsCorrectly (operators : Hash C Id → SignerState C → (request : Request C) →
    Id (OperatorSpec C request × SignerState C)) : Prop :=
  ∀ (hash : Hash C Id) (dealer : Dealer C) (J : C.Quorum)
      (leafIndex : LeafIndex) (message : Message),
    match (quorumRun hash (operators hash) dealer.publicParam
        (initialState dealer) J leafIndex message).run with
    | .ok none => True
    | .error () => False
    | .ok (some σ) =>
        (verifyWith hash.lanes ⟨dealer.top.root, dealer.publicParam⟩ message σ).run = true

/-- The bound of the two randomizer searches, `2 (1 - |C| / 2^128)^(2^32)`. -/
def signingFailureBound : ℝ≥0∞ :=
  2 * ((((2 ^ 128 - CODE_SIZE : ℕ) : ℝ≥0∞) / 2 ^ 128) ^ MAX_RANDOMIZER_TRIALS)

/-- The random-oracle model on bytes from a given cache. -/
def romFrom (cache : HashSpec.QueryCache) : Model HashSpec where
  State := HashSpec.QueryCache
  setup := pure cache
  handler := HashSpec.romImpl

/-- The hash of the random-oracle model on bytes.

Each hash is one query. -/
def romHash (C : Committee) : Hash C (OracleComp (unifSpec + HashSpec)) :=
  Hash.ofBytes (fun input => liftM (queryLanes input : OracleComp HashSpec _))
    fun input => digestEquiv <$> liftM (HashSpec.query (listEquivByteArray.symm input))


end ThresholdLeanXmss.Tsig

namespace ThresholdLeanXmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (Model runIn)
open EthLib.Cryptography.HashSig (HashSpec queryLanes)
open EthLib.Cryptography.Hash.Keccak (digestEquiv)
open EthLib.Base (listEquivByteArray)

/-- The signing correctness of threshold leanXMSS, in two models.

The sources:

* PRAWNS, Section 3.1, states correctness.
* EthLib gives the two parts for one signer.
  They are `verifyWith_keyGenWith_signWith` and `prEvent_signWith_error_le`.
* EthLib defines the two cache predicates, `IsTopTrialQuery` and `IsBottomTrialQuery`.
* The bound has two randomizer searches, for the bottom root and for the message (the note).
* The fresh threshold dealer, the quorum run and the two-search expression have no source. -/
structure SigningCorrectness (C : Committee) : Prop where
  /-- For each fixed hash and each dealer state, the end check passes and each signature
  verifies. -/
  signsCorrectly : Tsig.SignsCorrectly (C := C) fun h => Tsig.answer h
  /-- An honest quorum outputs no signature with probability at most `signingFailureBound`.

  The model is the random-oracle model on bytes, not the random-permutation model.

  It starts from any cache that holds no trial input of the two searches. -/
  failsRarely : ∀ (J : C.Quorum) (e : LeafIndex) (m : Message) (cache : HashSpec.QueryCache),
    CacheAvoids (IsTopTrialQuery e) cache →
    CacheAvoids (IsBottomTrialQuery e) cache →
    let h := Tsig.romHash C
    let run := Tsig.honestRun (Tsig.scheme C h) h J e m
    Pr{let z ← runIn (Tsig.romFrom cache) run}[z = none] ≤ Tsig.signingFailureBound

end ThresholdLeanXmss

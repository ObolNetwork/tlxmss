module

public import EthLib.Cryptography.Proofs.SufCma
public import EthLib.Cryptography.Proofs.SufCma.Permutation
public import EthLib.Cryptography.Proofs.Hash.Keccak.OneBlock
public import EthLib.Cryptography.Proofs.Hash.Keccak.Sponge
public import ThresholdLeanXmss.Sign

/-!
# Proofs: the signing game of threshold leanXMSS

The game `G^tsig` with the trusted dealer and adaptive corruption, and the claim as a proposition.

The game has the form of the strong-unforgeability game of EthLib, `Proofs/SufCma.lean`.

The source is PRAWNS, Definition 3.2 and Figure 3, as `doc/sign.md`, Section 4, adapts them.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (Model runIn)
open EthLib.Cryptography.Xmss (PublicKey Signature Message Digest LeafIndex)
open EthLib.Cryptography.Xmss.Constants (LAYER_HEIGHT V)

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {SecretKey : Type}

/-- The public outputs of `KeyGen`, namely `pk` and the top tree. -/
structure PublicOutput where
  publicKey : PublicKey
  top : TopTree

/-- A claimed forgery, namely a message and a signature. The signature has its leaf index. -/
structure Forgery where
  message : Message
  signature : Signature

/-- A threshold signature scheme with a trusted dealer.

Its algorithms make coin and hash queries. -/
structure Scheme (hs : OracleSpec ι) (C : Committee) (SecretKey : Type) where
  /-- `KeyGen` of the dealer. -/
  keyGen : OracleComp (unifSpec + hs) (PublicOutput × SecretKey)
  /-- The answer of the operators to a request, and the next state. -/
  answer : SecretKey → (request : Request C) → OracleComp (unifSpec + hs) (OperatorSpec C request × SecretKey)
  /-- Verification of a signature on a message. -/
  verify : PublicKey → Message → Signature → OracleComp (unifSpec + hs) Bool
  /-- The signature that every honest quorum outputs at a leaf index for a message. -/
  honest : SecretKey → LeafIndex → Message → OracleComp (unifSpec + hs) (Option Signature)

/-- An adaptive forger.

It gets the public outputs and queries the coins, the hash and the operators. -/
structure Adversary (hs : OracleSpec ι) (C : Committee) where
  main : PublicOutput → OracleComp ((unifSpec + hs) + OperatorSpec C) Forgery

/-- A query of the adversary that is a hash call, neither a coin nor a request. -/
def IsAdversaryHash (hs : OracleSpec ι) (C : Committee) : ((unifSpec + hs) + OperatorSpec C).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- A request of the adversary to the operators. -/
def IsAdversaryRequest (hs : OracleSpec ι) (C : Committee) : ((unifSpec + hs) + OperatorSpec C).Domain → Prop
  | .inr _ => True
  | _ => False

instance : DecidablePred (IsAdversaryHash hs C) := by
  rintro ((_ | _) | _) <;> simp only [IsAdversaryHash] <;> infer_instance

instance : DecidablePred (IsAdversaryRequest hs C) := by
  rintro ((_ | _) | _) <;> simp only [IsAdversaryRequest] <;> infer_instance

/-! ## The game -/

/-- The operator that a logged request releases at a leaf index for a message.

A successful corruption releases its operator.

So does a round-2 answer at that leaf index and message. -/
def signerOf (leafIndex : LeafIndex) (message : Message) :
    (request : Request C) → OperatorSpec C request → Option C.Party
  | .corrupt i, answer => if (answer : Option (Keys C)).isSome then some i else none
  | .round2 i _ leafIndex' message' _, answer =>
      if (answer : Option (Vector (Option Digest) V)).isSome ∧ leafIndex' = leafIndex ∧ message' = message
      then some i else none
  | _, _ => none

/-- The released operators at a leaf index for a message, over all quorums.

They take the place of `D` and `Q[m]` of PRAWNS, Figure 3, line 7. -/
def signersAt (log : QueryLog (OperatorSpec C)) (leafIndex : LeafIndex) (message : Message) : Finset C.Party :=
  (log.filterMap fun entry => signerOf leafIndex message entry.1 entry.2).toFinset

variable (scheme : Scheme hs C SecretKey)

/-- The operators on each request, with the state before the request.

It logs the request with its answer. -/
def operatorOracle : QueryImpl (OperatorSpec C)
    (StateT SecretKey (WriterT (QueryLog (OperatorSpec C)) (OracleComp (unifSpec + hs)))) :=
  fun request => StateT.mk fun sk => WriterT.mk
    ((fun result => (result, [⟨request, result.1⟩])) <$> scheme.answer sk request)

/-- A verified forgery wins if fewer than `t` operators are released.

It also wins if it differs from the honest signature of the initial secret.

It wins in that case also when no honest signature exists. -/
def checkForgery (out : PublicOutput) (sk : SecretKey) (y : Forgery × QueryLog (OperatorSpec C)) :
    OracleComp (unifSpec + hs) Bool := do
  let verified ← scheme.verify out.publicKey y.1.message y.1.signature
  let fresh ← if (signersAt y.2 y.1.signature.leafIndex y.1.message).card < C.t then pure true else do
    let honest ← scheme.honest sk y.1.signature.leafIndex y.1.message
    pure (decide (honest ≠ some y.1.signature))
  pure (verified && fresh)

/-- The game `G^tsig`: `KeyGen`, the adversary with its oracles, and the check of its forgery. -/
def game (adversary : Adversary hs C) : OracleComp (unifSpec + hs) Bool :=
  scheme.keyGen >>= fun keys =>
    ((simulateQ (QueryImpl.ofLift (unifSpec + hs)
        (StateT SecretKey (WriterT (QueryLog (OperatorSpec C)) (OracleComp (unifSpec + hs)))) +
      operatorOracle scheme) (adversary.main keys.1)).run keys.2).run >>=
    fun x => checkForgery scheme keys.1 keys.2 (x.1.1, x.2)

/-- `Adv^tsig` of PRAWNS, Definition 3.2, against a model. -/
def advantage (model : Model hs) (adversary : Adversary hs C) : ℝ≥0∞ :=
  Pr{let b ← runIn model (game scheme adversary)}[b = true]

/-- Each adversary wins with probability at most `(q + slack) / 2^bits`.

It makes at most `q` own hash calls and at most `maxRequests` requests to the operators. -/
def StronglyUnforgeable (model : Model hs) (maxRequests slack bits : ℕ) : Prop :=
  ∀ q (adversary : Adversary hs C),
    (∀ out, IsQueryBoundP (adversary.main out) (IsAdversaryHash hs C) q) →
    (∀ out, IsQueryBoundP (adversary.main out) (IsAdversaryRequest hs C) maxRequests) →
      advantage scheme model adversary ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits

end ThresholdLeanXmss.Tsig

namespace ThresholdLeanXmss.Tsig

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss (Message LeafIndex verifyWith)
open EthLib.Cryptography.Xmss.Constants (LAYER_HEIGHT)
open EthLib.Cryptography.SufCma (randomPermutationModel)
open EthLib.Cryptography.LazyPermutation (PermSpec forward)
open EthLib.Cryptography.Hash.Keccak (State keccak256With keccak256LanesWith)

variable {C : Committee} {m : Type → Type} [Monad m]

variable (hash : Hash C m)

/-- Threshold leanXMSS with the dealer of PRAWNS, over a hash in the monad of a game. -/
def scheme {ι : Type} {hs : OracleSpec ι} (C : Committee) (hash : Hash C (OracleComp (unifSpec + hs))) :
    Scheme hs C (SignerState C) where
  keyGen := do
    let dealer ← dealerKeyGen hash
    pure (⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩, ⟨dealer, ∅, fun _ => none, fun _ => none⟩)
  answer := answer hash
  verify := verifyWith hash.lanes
  honest := fun st => honestSignature hash st.dealer

/-- Threshold leanXMSS with each hash as Keccak-256 over a permutation of the Keccak state. -/
def schemeRpm (C : Committee) : Scheme (PermSpec State) C (SignerState C) :=
  scheme C (Hash.ofBytes (keccak256LanesWith forward) (keccak256With forward))

end ThresholdLeanXmss.Tsig

namespace ThresholdLeanXmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss (Message LeafIndex verifyWith)
open EthLib.Cryptography.Xmss.Constants (LAYER_HEIGHT)
open EthLib.Cryptography.SufCma (randomPermutationModel)
open EthLib.Cryptography.LazyPermutation (PermSpec forward)
open EthLib.Cryptography.Hash.Keccak (State keccak256With keccak256LanesWith)

/-! ## The end claim -/

/-- The bound `C(n, t - 1) + n^2` on the hidden keys, the seeds of the terms and the pair keys. -/
def hiddenKeys (C : Committee) : ℕ := C.n.choose (C.t - 1) + C.n ^ 2

/-- The slack of the bound, the guesses that cost the adversary no own hash call.

`2^10` pays the final verification and the forgery, as for one signer. Each request costs one unit.

The hidden keys cost `ceil(N / 4) + 1`, and the step to the random-permutation model costs one. -/
def securitySlack (C : Committee) (maxRequests : ℕ) : ℕ :=
  2 ^ 10 + maxRequests + (hiddenKeys C + 3) / 4 + 2

/-- Threshold leanXMSS is strongly unforgeable with adaptive corruption, at `bits` bits.

The default of `bits` is 127, for at most 32 operators and at most `2^64` operator requests.

The game is PRAWNS, Definition 3.2 and Figure 3, in the form of `SufCma` of EthLib.

The adaptations and their sources:

* `OSign` has two rounds with a quorum (the note, Section 2.3, and PRAWNS, Section 4).
* The first accepted round 1 fixes the message of its leaf index for all quorums.
  It replaces line 8 of Figure 3 and the refusal of a repeat, which PRAWNS, Section 1, motivates.
  The note, Section 2.3, assumes the agreement, and `doc/sign.md`, Section 3.1, implements it.
  The lock models the result of that agreement.
* Round 2 checks the commitment `c_e` of the randomizer value with the parts of the quorum.
  `doc/sign.md`, Sections 3.2 and 3.3, and `doc/dkg.md` define it, and it has no published source.
* `OCorrupt` refuses a new operator after `t - 1` distinct ones, and it returns only the keys.
  The note gives the bound of `t - 1`, and Figure 3 has no bound in that oracle.
* `Eval'` adds one mask under the common key `K_ij` of each other signer (the note, Section 2).
  PRAWNS, Section 5.1, has two masks, and `doc/sign.md`, Section 2.1, gives the tagged bytes.
* The forger gets the top tree, and on request a bottom tree with the opened value of its top key.
  The note, Sections 2.1 and 2.2, gives the public trees, and `doc/dkg.md` gives the opening.
  The tree request with its cached result has no source.
* A verified forgery that differs from the honest signature also wins.
  EthLib motivates strong unforgeability, and the threshold comparison has no source.
* The released operators come from successful corruptions and round-2 answers, over all quorums.
  They take the place of `D` and `Q[m]` of Figure 3, line 7, and this count has no source.
* The game, the two budgets and the form of the bound follow `SufCma` of EthLib.
  The check reads the log and has no rule of use, and this change has no source.
* Each hash is Keccak-256 over a random permutation with both directions (EthLib).
* The committee is a parameter, and the bound is a fixed expression of the budgets.
  PRAWNS lets the adversary choose `n` and `t`, and it bounds PPT adversaries.
* The note gives `n = 2t - 1` for its DKG configuration.
  The caps of 32 operators and `2^64` requests and the level of 127 bits have no source. -/
abbrev ThresholdLeanXmssStronglyUnforgeable (C : Committee) (bits : ℕ := 127) : Prop :=
  C.n ≤ 32 → ∀ maxRequests ≤ 2 ^ 64,
    Tsig.StronglyUnforgeable (Tsig.schemeRpm C) (randomPermutationModel State) maxRequests
      (securitySlack C maxRequests) bits

end ThresholdLeanXmss

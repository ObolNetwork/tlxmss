module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Distinguisher
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Reduction

/-!
# The statements of the chain

Each statement is a named `Prop` for the fixed programs `D` and `R`. `Composition.lean` proves that
they give `ReductionContractRom C (simulator C)` and `ReductionContract C (simulator C)`.

| Step | Statement |
| --- | --- |
| 1 | `RealIdentity`, `DistinguisherBudget` |
| 2 | `RealLeIdeal`, proved in `Composition.lean` from the simulation claim |
| 3 | `IdealLeShadow` |
| 4 | `ExposureInvariant`, `SignLogged`, `SignLeaf`, `FindThenSign`, `CanonicalInvariant` |
| 5 | `AdmissibleInvariant`, `AlternativeWins`, `ShadowIsGame`, `StagedWin` |
| 6 | `ReductionHashBudget`, `ReductionRequestBudget` |
| 7 | `SchemeIsMapped`, `GameTransfer`, `DealerCost`, `ReplyCost`, `CheckCost` |

`ShadowGame.lean` proves `ShadowIsGame`, and `Composition.lean` proves `StagedWin`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal PFunctor.FreeM
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec keccakImpl blockCost)
open EthLib.Cryptography.SufCma (randomOracleModel randomPermutationModel runIn hashCharge)
open EthLib.Cryptography.Hash.Keccak (State)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA maxRequestsA)
open ThresholdLeanXmss.Tprf
open Tsig (OperatorSpec)

variable {C : Committee}

/-! ## Step 1: the signing game is the real threshold-PRF experiment -/

/-- The chance that a distinguisher gives `true` in the real threshold-PRF experiment. -/
def realProb (distinguisher : OracleComp (DistinguisherSpec C) Bool) : ℝ≥0∞ :=
  Pr{let b ← runIn (randomOracleModel HashSpec) (realExperiment true distinguisher)}[b = true]

/-- The chance that a distinguisher gives `true` in the ideal threshold-PRF experiment with
`simulator C`. -/
def idealProb (distinguisher : OracleComp (DistinguisherSpec C) Bool) : ℝ≥0∞ :=
  Pr{let b ← runIn (randomOracleModel HashSpec) (idealExperiment true (simulator C) distinguisher)}[b = true]

/-- The real identity says that the advantage of `A` in the random-oracle model is the chance that
`D A` gives `true` in the real threshold-PRF experiment. -/
def RealIdentity (C : Committee) : Prop :=
  ∀ A : Tsig.Adversary HashSpec C,
    Tsig.advantage (schemeRom C) (randomOracleModel HashSpec) A = realProb (D A)

/-- If `A` makes at most `q` own hash calls for every public output, then `D A` makes at most `q`
tagged hash calls. -/
def DistinguisherBudget (C : Committee) : Prop :=
  ∀ (q : ℕ) (A : Tsig.Adversary HashSpec C),
    (∀ out, IsQueryBoundP (A.main out) (Tsig.IsAdversaryHash HashSpec C) q) →
      IsQueryBoundP (D A) (IsDistinguisherHash C) q

/-! ## Step 2: the simulation claim at `D A` -/

/-- The simulation claim at `D A` says that for at most 32 operators and `q` hash calls of `A`,
the real experiment gives `true` at most `simulationError C q` more often than the ideal
experiment. -/
def RealLeIdeal (C : Committee) : Prop :=
  C.n ≤ 32 → ∀ (q : ℕ) (A : Tsig.Adversary HashSpec C),
    (∀ out, IsQueryBoundP (A.main out) (Tsig.IsAdversaryHash HashSpec C) q) →
      realProb (D A) ≤ idealProb (D A) + simulationError C q

/-! ## The run of the reduction in the staged game -/

/-- A run of the staged game with `R A`, with the state of the reduction at its end. -/
structure StagedTrace (C : Committee) where
  publicKey : PublicKeyA
  /-- The forgery of the threshold adversary. -/
  forgery : Tsig.Forgery
  state : RState C
  /-- The log of the requests to the staged signer with their answers. -/
  stagedLog : QueryLog (SufCma.SigningSpec RequestA AnswerA)
  /-- The verification of the forgery of the reduction by the staged game. -/
  verified : Bool
  /-- The signature of the staged signer at the leaf index and the message of the threshold forgery,
  computed after the game. It is no request, and the game does not see it. -/
  canonical : Option Signature

/-- The forgery of the reduction. -/
def StagedTrace.output (trace : StagedTrace C) : SufCma.Forgery Message AnswerA :=
  outputR (trace.forgery, trace.state)

/-- The result of the staged game, as `SufCma.checkForgery` gives it. -/
def StagedTrace.win (trace : StagedTrace C) : Bool :=
  decide (schemeA.Admissible trace.stagedLog ∧ ¬SufCma.Returned schemeA trace.stagedLog trace.output) &&
    trace.verified

/-- The view of the threshold adversary. It has the public output, the forgery and the log of the
operators. -/
def StagedTrace.view (trace : StagedTrace C) : View C :=
  ⟨publicOutput trace.publicKey, trace.forgery, trace.state.operatorLog⟩

/-- The result of `checkD` on the staged side, with the signature of the staged signer in the place
of `honestSignature`. -/
def StagedTrace.shadow (trace : StagedTrace C) : Bool :=
  trace.verified &&
    (decide ((Tsig.signersAt trace.state.operatorLog trace.forgery.signature.leafIndex trace.forgery.message).card < C.t) ||
      decide (trace.canonical ≠ some trace.forgery.signature))

/-- The staged game with `R A`, as `SufCma.game` runs it, and then the signature of the staged
signer for the threshold forgery. -/
def stagedShadow (A : Tsig.Adversary HashSpec C) : OracleComp (unifSpec + HashSpec) (StagedTrace C) := do
  let keys ← schemeA.keyGen
  let x ← ((simulateQ (QueryImpl.ofLift (unifSpec + HashSpec)
      (StateT StateA (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA)) (OracleComp (unifSpec + HashSpec)))) +
    SufCma.signingOracle schemeA) (runR A keys.1)).run keys.2).run
  let output := outputR x.1.1
  let verified ← schemeA.verify keys.1 output.message output.signature
  let canonical ← (liftM (Internal.signWithTrials Unforgeability.H (x.1.2.key.prf Unforgeability.H) x.1.2.secretKey
    x.1.1.1.signature.leafIndex x.1.1.1.message (hashTrials Unforgeability.H)) : OracleComp (unifSpec + HashSpec) _)
  pure ⟨keys.1, x.1.1.1, x.1.1.2, x.2, verified, canonical.1.toOption⟩

/-- A run of the staged game with `R A` that has a positive chance. -/
def Reachable (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C) : Prop :=
  trace ∈ support (runIn (randomOracleModel HashSpec) (stagedShadow A))

/-- The run is the staged game. The staged game with `R A` gives `true` with the chance of `win`. -/
def ShadowIsGame (C : Committee) : Prop :=
  ∀ A : Tsig.Adversary HashSpec C,
    Pr{let trace ← runIn (randomOracleModel HashSpec) (stagedShadow A)}[trace.win = true] =
      SufCma.advantage schemeA (randomOracleModel HashSpec) (R A)

/-! ## Step 3: the ideal experiment and the staged game up to the first alternative opening -/

/-- For each event of the view of the adversary and of the result of the check, the ideal
experiment gives the event at most as often as the staged game with `R A` gives it or an
alternative opening. The view has no hash transcript. An adversary can encode a hash test in its
result. This proposition gives only this inequality. The equality of the masses of a good event on
the runs with no stop comes from `Runner.Agrees.complete`. -/
def IdealLeShadow (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (event : View C → Bool → Bool),
    idealProb (DWith A event) ≤
      Pr{let trace ← runIn (randomOracleModel HashSpec) (stagedShadow A)}[
        trace.state.alternative.isSome = true ∨ event trace.view trace.shadow = true]

/-! ## Step 4: the invariants of the reduction on each reachable run -/

/-- The exposure invariant says that a `sign` at a leaf index was made only if `t` operators can
give the parts of a signature there for the bound message, by the log of the game. They are
corrupt operators and operators with a successful round 2. -/
def ExposureInvariant (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C), Reachable A trace →
    ∀ leafIndex, (trace.state.signs leafIndex).isSome →
      ∃ message, trace.state.bound leafIndex = some message ∧
        C.t ≤ (Tsig.signersAt trace.state.operatorLog leafIndex message).card

/-- Each `sign` is the kept one. A `sign` in the log of the staged game is for the bound message
of its leaf index, and its answer is the kept answer. -/
def SignLogged (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C), Reachable A trace →
    ∀ entry ∈ trace.stagedLog, ∀ leafIndex message, entry.1 = .sign leafIndex message →
      trace.state.bound leafIndex = some message ∧
        trace.state.signs leafIndex = some (signatureOf entry.2)

/-- Only `sign` gives a signature, and the signature has the leaf index of its request. -/
def SignLeaf (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C), Reachable A trace →
    ∀ entry ∈ trace.stagedLog, ∀ signature, entry.2 = some (.signature signature) →
      ∃ message, entry.1 = .sign signature.leafIndex message

/-- The search invariant says that after a successful `find` at a leaf index, the `sign` there
does not fail, and it has the randomizer of `find`. -/
def FindThenSign (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C), Reachable A trace →
    ∀ leafIndex found kept, trace.state.finds leafIndex = some (some found) →
      trace.state.signs leafIndex = some kept →
        ∃ signature, kept = some signature ∧ signature.bottom.randomizer = found.1

/-- The canonical-output invariant says that the kept signature at the leaf index of the forgery,
for the message of the forgery, is the signature of the staged signer after the game. -/
def CanonicalInvariant (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C), Reachable A trace →
    ∀ signature, trace.state.bound trace.forgery.signature.leafIndex = some trace.forgery.message →
      trace.state.signs trace.forgery.signature.leafIndex = some (some signature) →
        trace.canonical = some signature

/-! ## Step 5: the win of the staged game -/

/-- The rule of use holds on each branch. No leaf index has two `sign` requests. -/
def AdmissibleInvariant (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C), Reachable A trace →
    schemeA.Admissible trace.stagedLog

/-- The alternative opening wins. It verifies, and no request returned it. -/
def AlternativeWins (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C), Reachable A trace →
    trace.state.alternative.isSome = true →
      trace.verified = true ∧ ¬SufCma.Returned schemeA trace.stagedLog trace.output

/-- The staged win says that `D A` gives `true` in the ideal experiment at most as often as `R A`
wins the staged game. -/
def StagedWin (C : Committee) : Prop :=
  ∀ A : Tsig.Adversary HashSpec C,
    idealProb (D A) ≤ SufCma.advantage schemeA (randomOracleModel HashSpec) (R A)

/-! ## Step 6: the budgets of the reduction -/

/-- For `q` own hash calls and `r` queries of `A`, the own hash calls of `R A` are at most `q + r`
on each reply path. They are the hash calls of `A` with no tag and at most one commitment hash
for each request of round 2. -/
def ReductionHashBudget (C : Committee) : Prop :=
  ∀ (q r : ℕ) (A : Tsig.Adversary HashSpec C),
    (∀ out, IsQueryBoundP (A.main out) (Tsig.IsAdversaryHash HashSpec C) q) →
    (∀ out, IsQueryBoundP (A.main out) (Tsig.IsAdversaryRequest HashSpec C) r) →
      ∀ pk, IsQueryBoundP ((R A).main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) (q + r)

/-- The requests of `R A` are at most `maxRequestsA` on each reply path, for each adversary. -/
def ReductionRequestBudget (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (pk : PublicKeyA),
    IsQueryBoundP ((R A).main pk) (SufCma.IsAdversaryRequest HashSpec RequestA AnswerA) maxRequestsA

/-! ## Step 7: the transfer to the random-permutation model -/

/-- A threshold scheme with each coin and hash query run by `φ`. -/
def mapOracles {ι κ : Type} {hs : OracleSpec ι} {hs' : OracleSpec κ} {SecretKey : Type}
    (scheme : Tsig.Scheme hs C SecretKey) (φ : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs'))) :
    Tsig.Scheme hs' C SecretKey where
  keyGen := simulateQ φ scheme.keyGen
  answer sk request := simulateQ φ (scheme.answer sk request)
  verify pk message signature := simulateQ φ (scheme.verify pk message signature)
  honest sk leafIndex message := simulateQ φ (scheme.honest sk leafIndex message)

/-- The scheme over the permutation is the random-oracle scheme with each hash query run as
Keccak-256, in its four fields. -/
def SchemeIsMapped (C : Committee) : Prop :=
  Tsig.schemeRpm C = mapOracles (schemeRom C) keccakImpl

/-- The transfer of the threshold game says that a random-oracle bound of `G^tsig` holds in the
random-permutation model with one more unit of slack. This holds for `bits ≤ 128` if `KeyGen`, each
answer and the whole check cost at most `K`, `S` and `V` blocks with
`K + maxRequests * S + V ≤ 2^128`. -/
def GameTransfer : Prop :=
  ∀ (C : Committee) (SecretKey : Type) (scheme : Tsig.Scheme HashSpec C SecretKey)
    (maxRequests slack bits K S V : ℕ), bits ≤ 128 →
    Tsig.StronglyUnforgeable scheme (randomOracleModel HashSpec) maxRequests slack bits →
    IsChargeBound scheme.keyGen (hashCharge (hs := HashSpec) blockCost) K →
    (∀ sk request, IsChargeBound (scheme.answer sk request) (hashCharge (hs := HashSpec) blockCost) S) →
    (∀ out sk y, IsChargeBound (Tsig.checkForgery scheme out sk y) (hashCharge (hs := HashSpec) blockCost) V) →
    K + maxRequests * S + V ≤ 2 ^ 128 →
      Tsig.StronglyUnforgeable (mapOracles scheme keccakImpl) (randomPermutationModel State) maxRequests
        (slack + 1) bits

/-- The count of the terms. -/
def termCount (C : Committee) : ℕ := C.n.choose (C.t - 1)

/-- The blocks of the dealer, namely `58 M` blocks for the chain starts and 183 blocks for the
chains, the leaf and the node of each top key. -/
def dealerBlocks (C : Committee) : ℕ := 2 ^ LAYER_HEIGHT * (58 * termCount C + 183)

/-- The blocks of one answer, and of the whole check. The first part is a bottom tree with its
paths. The second part is the top signature with the shares or the bottom signature. The last part
is two searches and the verification. -/
def replyBlocks (C : Committee) : ℕ :=
  2 ^ LAYER_HEIGHT * (175 * termCount C + 512) + 128 * (termCount C + 32) + 2 ^ 34

/-- The cost of the dealer, for at most 32 operators. -/
def DealerCost (C : Committee) : Prop :=
  C.n ≤ 32 → IsChargeBound (schemeRom C).keyGen (hashCharge (hs := HashSpec) blockCost) (dealerBlocks C)

/-- The cost of each answer of the operators, from each state, for at most 32 operators. -/
def ReplyCost (C : Committee) : Prop :=
  C.n ≤ 32 → ∀ st request,
    IsChargeBound ((schemeRom C).answer st request) (hashCharge (hs := HashSpec) blockCost) (replyBlocks C)

/-- The cost of the whole check, with the build of the canonical signature, for at most 32
operators. -/
def CheckCost (C : Committee) : Prop :=
  C.n ≤ 32 → ∀ out st y,
    IsChargeBound (Tsig.checkForgery (schemeRom C) out st y) (hashCharge (hs := HashSpec) blockCost) (replyBlocks C)

end ThresholdLeanXmss.Reduction

module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.ConcreteStatement
public import EthLib.Cryptography.Proofs.HashSig.Lanes

/-!
# Proofs: leanXMSS with a signer in steps

leanXMSS with ideal derivations, with public one-time keys, and with a signer in four steps.
Its strong unforgeability is the target of the reduction from a threshold signer of
leanXMSS. The proof here gives the single-signer side of that reduction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (ofDigestLanes ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (Lanes4)

/-! ## Ideal derivations -/

/-- The ideal derivations of one key pair.

`start` gives the two chain starts of each derivation, and `seed` the randomizer seed of each
key. -/
structure IdealKey where
  publicParam : PublicParam
  start : Layer → UInt32 → Fin (V / 2) → Lanes4
  seed : Layer → UInt32 → Digest

/-- The table of the chain starts. The first index is true for the top layer. -/
abbrev StartTable := Bool × Fin UInt32.size × Fin (V / 2) → BitVec 256

/-- The table of the randomizer seeds. The first index is true for the top layer. -/
abbrev SeedTable := Bool × Fin UInt32.size → BitVec 128

instance : SampleableType StartTable := SampleableType.ofFintype StartTable

instance : SampleableType SeedTable := SampleableType.ofFintype SeedTable

/-- The index of a layer in the tables. -/
def Layer.isTop : Layer → Bool
  | .bottom => false
  | .top => true

-- Key generation samples `P`, a table of chain starts and a table of randomizer seeds.
/-- A uniform `P`, uniform chain starts and uniform randomizer seeds. -/
def sampleIdealKey : ProbComp IdealKey := do
  let publicParam ← $ᵗ BitVec 128
  let starts ← $ᵗ StartTable
  let seeds ← $ᵗ SeedTable
  return ⟨ofDigestLanes publicParam,
    fun layer e j => ofOutputLanes (starts (Layer.isTop layer, e.toFin, j)),
    fun layer e => ofDigestLanes (seeds (Layer.isTop layer, e.toFin))⟩

variable {m : Type → Type} [Monad m] (H : Array UInt64 → m Lanes4)

/-- The derivations of an ideal key.

A chain start is a value of the table, and `R_0` is `H(P | A_rnd | seed | M)`. -/
def IdealKey.prf (key : IdealKey) : SeedPrf m
  | _, .prf layer e j, _ => pure (key.start layer e j)
  | publicParam, .rnd layer e, suffix =>
      H (thInput publicParam (.rnd layer e) ((key.seed layer e).toArray ++ suffix))
  | _, .param, _ => pure ⟨key.publicParam.lo, key.publicParam.hi, 0, 0⟩
  | _, _, _ => pure ⟨0, 0, 0, 0⟩

/-! ## Public data -/

/-- The ends of the 58 chains of a one-time key. -/
def chainEnds (publicParam : PublicParam) (prf : SeedPrf m) (layer : Layer) (e : UInt32) :
    m (Vector Digest V) := do
  let starts ← chainStarts publicParam prf layer e
  ofFnInOrder V fun i => chain H publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide) starts[i]

-- The address `A` of a commitment has the type code of `A_rnd` and `mu = 1`, which leanXMSS never
-- uses.
/-- The encoding of the address of the commitment of bottom key `e`.

It is `enc(7, 1, hi_0(0), e)`, the address `A_rnd(0, e)` with `mu = 1`. -/
def commitmentAddress (e : UInt32) : Hash.Keccak.Lanes2 :=
  ⟨e.toUInt64 ||| (UInt64.ofNat (layerHi .bottom 0).val <<< 32) |||
      (UInt64.ofNat (7 + 32 * 1) <<< 56), 0⟩

/-- The commitment `H_0(P | A | seed | 0)` to the randomizer seed of bottom key `e`. -/
def commitment (publicParam : PublicParam) (e : UInt32) (seed : Digest) : m Digest := do
  let address := commitmentAddress e
  return halfOf 0 (← H #[publicParam.lo, publicParam.hi, address.lo, address.hi, seed.lo,
      seed.hi, 0, 0])

-- The public key also holds the chain ends of each top key. It also holds one commitment
-- `H_0(P | A | seed | 0)` for each bottom key.
/-- The public key with the public data of the staged signer.

`P` is in `publicKey`. -/
structure PublicKeyA where
  publicKey : PublicKey
  topChainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)
  commitments : Vector Digest UInt32.size

/-- Key `k` of bottom tree `b`. -/
def bottomKey (b k : Fin (2 ^ LAYER_HEIGHT)) : UInt32 :=
  UInt32.ofNat (2 ^ LAYER_HEIGHT * b.val + k.val)

/-! ## The signer in steps -/

/- The signer answers four requests.

- `tree b` gives the chain ends of bottom tree `b`, its root, the top signature and its top seed.
- `opening e m` gives the randomizer seed of leaf index `e`.
- `find e m` gives the randomizer and the codeword of the first accepted trial, and no chain value.
- `sign e m` gives the signature.
-/
/-- A request to the staged signer. -/
inductive RequestA
  /-- The public data of bottom tree `b`. -/
  | tree (b : Fin (2 ^ LAYER_HEIGHT))
  /-- The randomizer seed of a leaf index. It binds the message. -/
  | opening (leafIndex : LeafIndex) (message : Message)
  /-- The randomizer and the codeword of the bound message, with no chain value. -/
  | find (leafIndex : LeafIndex) (message : Message)
  /-- The signature. It binds the message. -/
  | sign (leafIndex : LeafIndex) (message : Message)

/-- The public data of a bottom tree.

These are the chain ends of its keys, its root, the top signature of the root and the top seed. -/
structure TreeData where
  chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)
  root : Digest
  topSignature : LayerSignature
  topSeed : Digest

/-- An answer of the staged signer. A forgery is a signature or an opening. -/
inductive AnswerA
  | tree (data : TreeData)
  | opening (leafIndex : LeafIndex) (seed : Digest)
  | found (randomizer : Randomizer) (codeword : Vector (Fin CHAIN_LENGTH) V)
  | signature (signature : Signature)

instance : DecidableEq AnswerA := Classical.decEq _

/-- The state of the staged signer. -/
structure StateA where
  key : IdealKey
  secretKey : SecretKey
  /-- The bound message of each leaf index. -/
  bound : LeafIndex → Option Message

/-- Key generation after the draw of the ideal key. -/
def keyGenFromIdeal (key : IdealKey) : m (PublicKeyA × StateA) := do
  let (publicKey, secretKey) ← Internal.keyGenFrom H (key.prf H) ⟨0, 0, 0, 0⟩
  let ends ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun b =>
    chainEnds H publicKey.publicParam (key.prf H) .top (UInt32.ofNat b.val)
  let commitments ← ofFnInOrder UInt32.size fun e =>
    commitment H publicKey.publicParam (UInt32.ofNat e.val) (key.seed .bottom (UInt32.ofNat e.val))
  return (⟨publicKey, ends, commitments⟩, ⟨key, secretKey, fun _ => none⟩)

/-- A message other than the bound one, if a message is bound. -/
def StateA.refuses (st : StateA) (leafIndex : LeafIndex) (message : Message) : Bool :=
  (st.bound leafIndex).any (· != message)

/-- The state with the message of a leaf index bound. -/
def StateA.bind (st : StateA) (leafIndex : LeafIndex) (message : Message) : StateA :=
  { st with bound := Function.update st.bound leafIndex (some message) }

-- `R_0 = H(P | A_rnd | seed | M)`, with the seed of the table in the place of `S`.
/-- The search of `find`: the base `R_0` of the bound message, then the first accepted trial. -/
def search (st : StateA) (leafIndex : LeafIndex) (message : Message) :
    m (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) := do
  let base ← randomizerBase st.key.publicParam (st.key.prf H) .bottom leafIndex message.toArray
  Internal.findCodeword H st.key.publicParam .bottom leafIndex message.toArray base 0
    MAX_RANDOMIZER_TRIALS

/- The first `opening` or `sign` at a leaf index binds its message, also when `sign` fails.
A request for another message at a bound leaf index has no answer.
`find` answers only for the bound message, and it does not change the key.
-/
/-- The staged signer. -/
def answerA (st : StateA) : RequestA → m (Option AnswerA × StateA)
  | .tree b => do
      let (tree, secretKey) ← Internal.fetchTreeWith H (st.key.prf H) st.secretKey b.val
      match tree.top with
      | .error _ => pure (none, { st with secretKey })
      | .ok top => do
          let ends ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun k =>
            chainEnds H st.key.publicParam (st.key.prf H) .bottom (bottomKey b k)
          pure (some (.tree ⟨ends, tree.tree.value, top, st.key.seed .top (UInt32.ofNat b.val)⟩),
            { st with secretKey })
  | .opening leafIndex message =>
      if st.refuses leafIndex message then pure (none, st)
      else pure (some (.opening leafIndex (st.key.seed .bottom leafIndex)), st.bind
          leafIndex message)
  | .find leafIndex message =>
      if st.bound leafIndex ≠ some message then pure (none, st) else do
        let found ← search H st leafIndex message
        pure (found.map fun result => .found result.1 result.2, st)
  | .sign leafIndex message =>
      if st.refuses leafIndex message then pure (none, st) else do
        let (result, secretKey) ← Internal.signWithTrials H (st.key.prf H) st.secretKey leafIndex
          message (hashTrials H)
        pure (result.toOption.map .signature, { st.bind leafIndex message with secretKey })

/- A forgery is a signature that verifies, or an opening of a commitment. An opening verifies for
the zero message, and the answer to `opening` is an opening with that message. So a seed that no
`opening` returned is a fresh forgery, at an index that was never opened.
-/
/-- Verification. A signature verifies as in leanXMSS.

An opening verifies for the zero message if it gives the commitment of its leaf index. -/
def verifyA (publicKey : PublicKeyA) (message : Message) : AnswerA → m Bool
  | .signature signature => verifyWith H publicKey.publicKey message signature
  | .opening leafIndex seed => do
      let c ← commitment H publicKey.publicKey.publicParam leafIndex seed
      pure (decide (message = ⟨0, 0, 0, 0⟩ ∧ publicKey.commitments[leafIndex.toNat]? = some c))
  | _ => pure false

/-- The message of a request. Only a signing request has one, and each other request has zero. -/
def messageA : RequestA → Message
  | .sign _ message => message
  | _ => ⟨0, 0, 0, 0⟩

/-- The leaf index of a signing request. -/
def signedLeaf : RequestA → Option LeafIndex
  | .sign leafIndex _ => some leafIndex
  | _ => none

/- Without the binding of the message, the scheme is not unforgeable. With a public seed, one key
signs one message, and its chain values sign another. That needs two messages with one accepted
codeword, a birthday search over the accepted codewords.
-/
/-- The rule of use of leanXMSS: no leaf index in two signing requests.

It counts every signing request, answered or not. -/
def AdmissibleA (log : QueryLog (SufCma.SigningSpec RequestA AnswerA)) : Prop :=
  ((log.map (·.1)).filterMap signedLeaf).Nodup

instance : DecidablePred AdmissibleA := fun log =>
  inferInstanceAs (Decidable ((log.map (·.1)).filterMap signedLeaf).Nodup)

theorem admissibleA_singleton (entry : (_ : RequestA) × Option AnswerA) : AdmissibleA [entry] := by
  unfold AdmissibleA
  cases h : signedLeaf entry.1 <;> simp [h]

theorem admissibleA_of_append_left (log log' : QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (h : AdmissibleA (log ++ log')) : AdmissibleA log := by
  unfold AdmissibleA at h ⊢
  rw [List.map_append, List.filterMap_append] at h
  exact h.of_append_left

theorem admissibleA_congr (log log' : QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (h : log.map (·.1) = log'.map (·.1)) : AdmissibleA log ↔ AdmissibleA log' := by
  unfold AdmissibleA
  rw [h]

/-- The staged scheme, with `H` the hash oracle. -/
def schemeA :
    SufCma.Scheme XmssSecurity.HashSpec RequestA Message PublicKeyA StateA AnswerA where
  keyGen := liftM sampleIdealKey >>= fun key => liftM (keyGenFromIdeal Unforgeability.H key)
  sign st request := liftM (answerA Unforgeability.H st request)
  verify publicKey message answer := liftM (verifyA Unforgeability.H publicKey message answer)
  message := messageA
  Admissible := AdmissibleA
  decidableAdmissible := inferInstance
  admissible_singleton := admissibleA_singleton
  admissible_of_append_left := admissibleA_of_append_left
  admissible_congr := admissibleA_congr

/-! ## The claim -/

/-- The requests of a reduction that keeps its answers.

It makes at most one `tree` for each bottom tree, and at most one `opening`, `find` and `sign`
for each leaf index.

The game allows repeated requests within this total. -/
def maxRequestsA : ℕ := 2 ^ LAYER_HEIGHT + 3 * 2 ^ LOG_LIFETIME

/-- `bits` bits of strong unforgeability of the staged scheme in the random oracle model.

The budget is the own hash calls of the adversary, as in `Unforgeability.stronglyUnforgeable`. -/
def StronglyUnforgeableA (slack bits : ℕ) : Prop :=
  SufCma.StronglyUnforgeable schemeA (SufCma.randomOracleModel XmssSecurity.HashSpec) maxRequestsA
    slack bits

/-- The slack of the staged signer, `2^10`, as in the bound of leanXMSS with one signer.

The proof needs 318, for the verification calls, the probes of the forgery and one seed guess. -/
def slackTarget : ℕ := 2 ^ 10

/-- The target with the joint bound `(2q + 2 slack) / 2^128`, at 127 bits. -/
def TargetJoint : Prop := StronglyUnforgeableA slackTarget 127


end LeanXmssStaged

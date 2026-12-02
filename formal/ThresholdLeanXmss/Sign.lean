module

public import ThresholdLeanXmss.KeyGen

/-!
# Threshold leanXMSS: signing

The operators on each request, the combination of the parts, and the run of an honest quorum.

The sources are the note, Section 2.3, and `doc/sign.md`, Section 3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4)
open OracleComp

variable {C : Committee} {m : Type → Type} [Monad m]

variable (hash : Hash C m)

/-! ## Signing -/

/-- The codeword of a signature from the opened value `rho`.

It is nothing if `rho` does not open `c` or if the search fails. -/
def signCodeword (publicParam : PublicParam) (c : Digest) (e : UInt32) (message : Message) (ρ : Digest) :
    m (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) := do
  if (← commitment hash publicParam e ρ) ≠ c then return none
  let base := halfOf 0 (← hash.lanes (thInput publicParam (.rnd .bottom e) (ρ.toArray ++ message.toArray)))
  Internal.findCodeword hash.lanes publicParam .bottom e message.toArray base 0 MAX_RANDOMIZER_TRIALS

/-- Round 2 of signer `i`.

It checks `c`, finds the codeword and gives its parts of `F` for the chain values. -/
def signRound2 (keys : Keys C) (i : C.Party) (J : C.Quorum) (c : Digest) (e : UInt32) (message : Message)
    (parts : C.Party → Digest) : m (Option (Vector (Option Digest) V)) := do
  let some (_, x) ← signCodeword hash keys.publicParam c e message (combine J parts) | return none
  let values ← ofFnInOrder V fun l =>
    if x[l].val < CHAIN_LENGTH - 1 then some <$> eval hash keys i J (.chain .bottom e l x[l]) message
    else pure none
  return some values

/-- The result of every honest quorum, which can be no signature.

It is the result of the single-signer signing under `thresholdPrf`. -/
def honestSignature (dealer : Dealer C) (leafIndex : LeafIndex) (message : Message) : m (Option Signature) := do
  let some tree ← bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex) | return none
  let some (randomizer, chainValues) ← otsSign hash.lanes dealer.publicParam
      (thresholdPrf hash dealer.seeds) .bottom leafIndex message.toArray | return none
  let path ← treePath hash dealer.publicParam .bottom tree.ends leafIndex.toNat
  return some ⟨leafIndex, ⟨randomizer, chainValues, path⟩, tree.topSignature⟩

end ThresholdLeanXmss.Tsig

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {C : Committee}

/-- The chain value at position `mu` from a row of `cpk` and the opened value `F(x_mu)`. -/
def unmask (row : Digest × Digest × Digest) (mu : Fin CHAIN_LENGTH) (opened : Digest) : Digest :=
  match mu with
  | ⟨0, _⟩ => opened
  | ⟨1, _⟩ => xor row.1 opened
  | ⟨2, _⟩ => xor row.2.1 opened
  | _ => row.2.2

/-- `Combine'` of round 2. It gives the chain values of a signature from the parts of the quorum. -/
def combineChains (J : C.Quorum) (rows : Vector (Digest × Digest × Digest) V)
    (x : Vector (Fin CHAIN_LENGTH) V) (parts : C.Party → Vector (Option Digest) V) : Vector Digest V :=
  Vector.ofFn fun l => unmask rows[l] x[l] (combine J fun j => (parts j)[l].getD ⟨0, 0⟩)

end ThresholdLeanXmss.Tsig

namespace ThresholdLeanXmss.Tsig

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss (Message LeafIndex verifyWith)
open EthLib.Cryptography.Xmss.Constants (LAYER_HEIGHT)

variable {C : Committee} {m : Type → Type} [Monad m]

/-! ## The operators -/

/-- The state of the dealer and of the operators. -/
structure SignerState (C : Committee) where
  dealer : Dealer C
  corrupt : Finset C.Party
  /-- The one message that the honest operators sign at a leaf index, over all quorums and aborts.

  It models the result of the agreement of `doc/sign.md`, Section 3.1. -/
  bound : LeafIndex → Option Message
  /-- The result of the first build of each bottom tree, `none` before that build. -/
  trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option BottomTree)

variable (hash : Hash C m)

/-- Bottom tree `b`, built at the first request and reused after it, also when the build failed. -/
def bottomOnce (st : SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) : m (Option BottomTree × SignerState C) :=
  match st.trees b with
  | some tree => pure (tree, st)
  | none => do
      let tree ← bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b
      pure (tree, { st with trees := Function.update st.trees b (some tree) })

/-- The operators on a request.

Corruption stops at `t - 1` operators.

The first accepted round 1 at a leaf index fixes its message. -/
def answer (st : SignerState C) : (request : Request C) → m (OperatorSpec C request × SignerState C)
  | .corrupt i =>
      if C.t - 1 < (insert i st.corrupt).card then pure (none, st)
      else pure (some (st.dealer.keys i), { st with corrupt := insert i st.corrupt })
  | .tree b => do
      let (tree, st) ← bottomOnce hash st b
      match tree with
      | none => pure (none, st)
      | some tree => do
          let opened ← F hash st.dealer.seeds (.randomizer .top (UInt32.ofNat b.val))
          pure (some (tree, opened), st)
  | .round1 i J leafIndex message =>
      if i ∈ st.corrupt ∨ i ∉ J.1 ∨ (st.bound leafIndex).any (· ≠ message) then pure (none, st) else do
        let part ← eval hash (st.dealer.keys i) i J (.randomizer .bottom leafIndex) message
        pure (some part, { st with bound := Function.update st.bound leafIndex (some message) })
  | .round2 i J leafIndex message parts =>
      if i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message then pure (none, st) else do
        let (tree, st) ← bottomOnce hash st (treeOf leafIndex)
        match tree with
        | none => pure (none, st)
        | some tree => do
            let own ← eval hash (st.dealer.keys i) i J (.randomizer .bottom leafIndex) message
            let values ← signRound2 hash (st.dealer.keys i) i J tree.commitments[keyOf leafIndex] leafIndex
              message (Function.update parts i own)
            pure (values, st)

end ThresholdLeanXmss.Tsig

namespace ThresholdLeanXmss.Tsig

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {C : Committee} {m : Type → Type} [Monad m] {SecretKey : Type}

/-! ## The honest run of a quorum -/

/-- The answers of the operators `signers`, in this order, or nothing when one operator refuses. -/
def collect {β : Type} (zero : β) (ask : C.Party → SecretKey → m (Option β × SecretKey)) :
    List C.Party → SecretKey → m (Option (C.Party → β) × SecretKey)
  | [], sk => pure (some fun _ => zero, sk)
  | i :: signers, sk => do
      let (answer, sk) ← ask i sk
      match answer with
      | none => pure (none, sk)
      | some answer => do
          let (answers, sk) ← collect zero ask signers sk
          pure (answers.map (Function.update · i answer), sk)

variable (hash : Hash C m)

/-- The run of the quorum `J` through the operators.

It gives an error if a chain end differs from the row of `cpk`. -/
def quorumRun (answer : SecretKey → (request : Request C) → m (OperatorSpec C request × SecretKey))
    (publicParam : PublicParam) (sk : SecretKey) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) :
    m (Except Unit (Option Signature)) := do
  let signers := C.parties.filter (· ∈ J.1)
  let (tree, sk) ← answer sk (.tree (treeOf leafIndex))
  let some (tree, _) := tree | return .ok none
  let (round1, sk) ← collect ⟨0, 0⟩ (fun i sk => answer sk (.round1 i J leafIndex message)) signers sk
  let some round1 := round1 | return .ok none
  let c := tree.commitments[keyOf leafIndex]
  let some (randomizer, x) ← signCodeword hash publicParam c leafIndex message (combine J round1)
    | return .ok none
  let (round2, _) ← collect (Vector.replicate V none)
    (fun i sk => answer sk (.round2 i J leafIndex message round1)) signers sk
  let some round2 := round2 | return .ok none
  let chainValues := combineChains J tree.cpk[keyOf leafIndex] x round2
  let ends ← ofFnInOrder V fun i =>
    chain hash.lanes publicParam .bottom leafIndex i x[i] (CHAIN_LENGTH - 1 - x[i])
      (by have := x[i].isLt; omega) chainValues[i]
  if ends ≠ tree.cpk[keyOf leafIndex].map (·.2.2) then return .error ()
  let path ← treePath hash publicParam .bottom tree.ends leafIndex.toNat
  return .ok (some ⟨leafIndex, ⟨randomizer, chainValues, path⟩, tree.topSignature⟩)

/-- The state of the operators after `KeyGen`, as `scheme` sets it. -/
def initialState (dealer : Dealer C) : SignerState C := ⟨dealer, ∅, fun _ => none, fun _ => none⟩

end ThresholdLeanXmss.Tsig

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.ReductionContract
public import ThresholdLeanXmss.Proofs.Bytes.QuorumSign

/-!
# The reduction `R`

`R A` is an adversary against the staged signer `schemeA`. It runs the threshold adversary `A` one
time, and it answers as the ideal threshold-PRF experiment answers `D A`. The simulator
`simulator C` runs as code, with one state for the whole run. A read of `f` at an exposed point is
a request to the staged signer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec queryLanes)
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open LeanXmssStaged (RequestA AnswerA PublicKeyA TreeData schemeA)
open ThresholdLeanXmss.Tprf
open Tsig (Point Keys PublicOutput OperatorSpec BottomTree)

variable {C : Committee}

/-! ## The state -/

/-- The oracles of the reduction, namely coins, the hash and the staged signer. -/
abbrev StagedSpec := (unifSpec + HashSpec) + SufCma.SigningSpec RequestA AnswerA

/-- The state of the reduction. A cache entry `none` is a request that was not made, and
`some none` is a request with no answer. -/
structure RState (C : Committee) where
  /-- The state of `simulator C`. -/
  sim : SimulatorState C
  /-- The log of the threshold-PRF experiment, namely the corrupt operators and the shares of each
  point. -/
  log : Log C
  /-- The message of each leaf index, from its first accepted round 1. -/
  bound : LeafIndex → Option Message
  /-- The operators with a round 2 at a leaf index that passed the commitment check and the search. -/
  released : LeafIndex → Finset C.Party
  /-- The answer to each bottom tree, with the sampled rows and the top seed. -/
  trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option (BottomTree × Digest))
  /-- The seed of `opening` at each leaf index. -/
  openings : LeafIndex → Option (Option Digest)
  /-- The randomizer and the codeword of `find` at each leaf index. -/
  finds : LeafIndex → Option (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V))
  /-- The signature of the one `sign` at each leaf index. -/
  signs : LeafIndex → Option (Option Signature)
  /-- The first other seed that opens the commitment of its leaf index. -/
  alternative : Option (LeafIndex × Digest)
  /-- The log of the queries to the operators with their answers, as `Tsig.operatorOracle` keeps
  it. -/
  operatorLog : QueryLog (OperatorSpec C)

/-- The state at the start. -/
def RState.init (sim : SimulatorState C) : RState C :=
  ⟨sim, Log.empty, fun _ => none, fun _ => ∅, fun _ => none, fun _ => none, fun _ => none, fun _ => none, none, []⟩

/-- The monad of the reduction. -/
abbrev RM (C : Committee) := StateT (RState C) (OracleComp StagedSpec)

/-! ## The requests to the staged signer, each kept

A failed request is kept too. So a run has at most one `tree` for each bottom tree, and one
`opening`, one `find` and one `sign` for each leaf index. -/

/-- One request to the staged signer. -/
def requestA (request : RequestA) : RM C (Option AnswerA) :=
  (liftM (StagedSpec.query (.inr request)) : OracleComp StagedSpec _)

/-- The seed of `opening` at a leaf index with a bound message, asked one time. -/
def askOpening (leafIndex : LeafIndex) : RM C (Option Digest) := do
  let st ← get
  match st.openings leafIndex, st.bound leafIndex with
  | some seed, _ => pure seed
  | none, none => pure none
  | none, some message => do
      let seed := match ← requestA (.opening leafIndex message) with
        | some (.opening _ seed) => some seed
        | _ => none
      modify fun st => { st with openings := Function.update st.openings leafIndex (some seed) }
      pure seed

/-- The randomizer and the codeword of `find` at a leaf index with a bound message, asked one
time. -/
def askFind (leafIndex : LeafIndex) : RM C (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) := do
  let st ← get
  match st.finds leafIndex, st.bound leafIndex with
  | some found, _ => pure found
  | none, none => pure none
  | none, some message => do
      let found := match ← requestA (.find leafIndex message) with
        | some (.found randomizer codeword) => some (randomizer, codeword)
        | _ => none
      modify fun st => { st with finds := Function.update st.finds leafIndex (some found) }
      pure found

/-- The signature in an answer of the staged signer. Each other answer has none. -/
def signatureOf : Option AnswerA → Option Signature
  | some (.signature signature) => some signature
  | _ => none

/-- The signature of `sign` at a leaf index with a bound message, asked one time. A failed `sign`
is kept too, so no second `sign` follows it. -/
def askSign (leafIndex : LeafIndex) : RM C (Option Signature) := do
  let st ← get
  match st.signs leafIndex, st.bound leafIndex with
  | some signature, _ => pure signature
  | none, none => pure none
  | none, some message => do
      let signature := signatureOf (← requestA (.sign leafIndex message))
      modify fun st => { st with signs := Function.update st.signs leafIndex (some signature) }
      pure signature

/-- The answer to bottom tree `b`, built one time. The chain ends, the root, the top signature and
the top seed are of the staged signer, and the commitments are of the public key. The two masked
entries of each row are uniform. -/
def treeR (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) : RM C (Option (BottomTree × Digest)) := do
  match (← get).trees b with
  | some tree => pure tree
  | none => do
      let tree ← match ← requestA (.tree b) with
        | some (.tree data) => do
            let pads ← (liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V × Bool → BitVec 128) : ProbComp _) :
              OracleComp StagedSpec _)
            let cpk : Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT) :=
              Vector.ofFn fun k => Vector.ofFn fun i =>
                (Tsig.lanes2 (pads (k, i, false)), Tsig.lanes2 (pads (k, i, true)), data.chainEnds[k][i])
            let commitments : Vector Digest (2 ^ LAYER_HEIGHT) :=
              Vector.ofFn fun k => pk.commitments[(Tsig.bottomKey b k).toNat]?.getD ⟨0, 0⟩
            pure (some (⟨cpk, commitments, data.root, data.topSignature⟩, data.topSeed))
        | _ => pure none
      modify fun st => { st with trees := Function.update st.trees b (some tree) }
      pure tree

/-! ## The reads of `f` -/

/-- `f(x)` at an exposed point, from the staged signer. -/
def readF : Point → RM C Digest
  -- The randomizer point of bottom key `e` is the seed of `opening`.
  | .randomizer .bottom e => do return (← askOpening e).getD ⟨0, 0⟩
  -- A chain point of bottom key `e` at the position that the codeword of `find` selects is the
  -- chain value of `sign`. It is unmasked with the saved row at position 1 or 2.
  | .chain .bottom e l mu => do
      let st ← get
      match st.finds e, st.trees (Tsig.treeOf e) with
      | some (some (_, codeword)), some (some (tree, _)) =>
          if codeword[l] = mu ∧ mu.val < CHAIN_LENGTH - 1 then do
            match ← askSign e with
            | some signature =>
                pure (Tsig.unmask tree.cpk[Tsig.keyOf e][l] mu signature.bottom.chainValues[l])
            | none => pure ⟨0, 0⟩
          else pure ⟨0, 0⟩
      | _, _ => pure ⟨0, 0⟩
  -- Each other point is never exposed, and it has the value zero here.
  | _ => pure ⟨0, 0⟩

open Classical in
/-- The oracle of the simulator, under the log of the threshold-PRF experiment after the query. -/
def simulatorOracle (log : Log C) : QueryImpl SimulatorSpec (RM C)
  | .inl n => (liftM (StagedSpec.query (.inl (.inl n))) : OracleComp StagedSpec _)
  | .inr x => if log.Exposed x then some <$> readF x else pure none

/-- One step of the simulator under a log. The state of the simulator and the log are kept. -/
def runSim {α : Type} (log : Log C) (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) : RM C α := do
  let (a, sim) ← simulateQ (simulatorOracle log) (step.run (← get).sim)
  modify fun st => { st with sim := sim, log := log }
  pure a

/-- A share of the simulator, with the log step of the threshold-PRF experiment. -/
def evalR (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) : RM C (Option Digest) := do
  match (← get).log.step true (.eval i J x ec) with
  | none => pure none
  | some next => some <$> runSim next ((simulator C).eval i J x ec)

/-! ## The operators -/

/-- The one own hash call of a round 2, namely the commitment of the combined seed. -/
def commitmentR (publicParam : PublicParam) (leafIndex : LeafIndex) (seed : Digest) : RM C Digest :=
  LeanXmssStaged.commitment (fun input => (liftM (StagedSpec.query (.inl (.inr (Hash.Keccak.lanesBytes input)))) :
    OracleComp StagedSpec _) >>= fun output => pure (HashSig.ofOutputLanes output)) publicParam leafIndex seed

/-- The operators of the reduction on a query. No query is a `sign` by itself, and `sign` comes
only from a read of `f`. -/
def answerR (pk : PublicKeyA) : (request : Tsig.Request C) → RM C (OperatorSpec C request)
  | .corrupt i => do
      match (← get).log.step true (.corrupt i) with
      | none => pure none
      | some next => do
          let keys ← runSim next ((simulator C).corrupt i)
          pure (some (keys.withParam pk.publicKey.publicParam))
  | .tree b => treeR pk b
  | .round1 i J leafIndex message => do
      let st ← get
      if i ∈ st.log.corrupt ∨ i ∉ J.1 ∨ (st.bound leafIndex).any (· ≠ message) then pure none else do
        modify fun st => { st with bound := Function.update st.bound leafIndex (some message) }
        let _ ← askOpening leafIndex
        evalR i J (.randomizer .bottom leafIndex) message
  | .round2 i J leafIndex message parts => do
      let st ← get
      if i ∈ st.log.corrupt ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message then pure none else do
        let some (tree, _) ← treeR pk (Tsig.treeOf leafIndex) | pure none
        let some own ← evalR i J (.randomizer .bottom leafIndex) message | pure none
        let combined := Tsig.combine J (Function.update parts i own)
        let c ← commitmentR pk.publicKey.publicParam leafIndex combined
        if c ≠ tree.commitments[Tsig.keyOf leafIndex] then pure none else do
          let some seed ← askOpening leafIndex | pure none
          if combined ≠ seed then do
            modify fun st => { st with alternative := some (leafIndex, combined) }
            pure none
          else do
            let some (_, codeword) ← askFind leafIndex | pure none
            modify fun st =>
              { st with released := Function.update st.released leafIndex (insert i (st.released leafIndex)) }
            let values ← ofFnInOrder V fun l =>
              if codeword[l].val < CHAIN_LENGTH - 1 then evalR i J (.chain .bottom leafIndex l codeword[l]) message
              else pure none
            pure (some values)

/-- The answer with no content. -/
def refused : (request : Tsig.Request C) → OperatorSpec C request
  | .corrupt _ => none
  | .tree _ => none
  | .round1 .. => none
  | .round2 .. => none

/-- The operators of the reduction, with the log of the game. The alternative opening is the first
combined seed that opens the commitment and is not the seed of `opening`. After it the operators
refuse each query, with no request and no hash call. -/
def operatorR (pk : PublicKeyA) : QueryImpl (OperatorSpec C) (RM C) :=
  fun request => do
    let answer ← if (← get).alternative.isSome then pure (refused request) else answerR pk request
    modify fun st => { st with operatorLog := st.operatorLog ++ [⟨request, answer⟩] }
    pure answer

/-- A coin or a hash call of the adversary. A tagged hash call goes to the simulator, and each
other query goes to the oracle of the staged game. -/
def ownR : QueryImpl (unifSpec + HashSpec) (RM C)
  | .inl n => (liftM (StagedSpec.query (.inl (.inl n))) : OracleComp StagedSpec _)
  | .inr input =>
      if Tagged input then do runSim (← get).log ((simulator C).hash input)
      else (liftM (StagedSpec.query (.inl (.inr input))) : OracleComp StagedSpec _)

/-! ## The reduction -/

/-- The public outputs of the dealer from the staged public key. The commitments stay back until
their bottom tree is asked. -/
def publicOutput (pk : PublicKeyA) : PublicOutput :=
  ⟨pk.publicKey, ⟨pk.topChainEnds, pk.publicKey.root⟩⟩

/-- The run of the threshold adversary with the reduction, with the last state. -/
def runR (A : Tsig.Adversary HashSpec C) (pk : PublicKeyA) : OracleComp StagedSpec (Tsig.Forgery × RState C) := do
  let sim ← (liftM (simulator C).init : OracleComp StagedSpec _)
  let run : RM C Tsig.Forgery := simulateQ (ownR (C := C) + operatorR (C := C) pk) (A.main (publicOutput pk))
  run.run (RState.init sim)

/-- The forgery of the reduction, namely the alternative opening at message zero if there is one,
and the signature of the threshold forgery if not. -/
def outputR (x : Tsig.Forgery × RState C) : SufCma.Forgery Message AnswerA :=
  match x.2.alternative with
  | some (leafIndex, seed) => ⟨⟨0, 0, 0, 0⟩, .opening leafIndex seed⟩
  | none => ⟨x.1.message, .signature x.1.signature⟩

/-- The reduction `R A`, an adversary against the staged signer `schemeA`. -/
def R (A : Tsig.Adversary HashSpec C) : SufCma.Adversary HashSpec RequestA Message PublicKeyA AnswerA :=
  ⟨fun pk => outputR <$> runR A pk⟩

end ThresholdLeanXmss.Reduction

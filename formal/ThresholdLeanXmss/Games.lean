import ThresholdLeanXmss.Scheme
import LeanXmss.Statement
import VCVio.OracleComp.SimSemantics.Append.Core

/-!
# Threshold leanXMSS games

The two worlds of the random-oracle model, the real execution with a static coalition, the signing
game `tsigGame` adapted from PRAWNS, Figure 3, with the trusted dealer, and the signing game
`dkgTsigGame` with the real setup. `formal/doc/model.md` describes the model.
-/

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmss

attribute [local instance] Classical.propDecidable

section

variable {C : Committee} (prims : Primitives)

/-! ## The worlds -/

/-- The world of the claims of the setup. The adversary calls the counted copy and the honest
parties call the free copy, on one cache. `Th` on an input of the MPC is fixed and costs nothing. -/
def world : QueryImpl (WorldSpec C) (AddWriterT ℕ (StateT (HashCache C) ProbComp)) :=
  QueryImpl.withAddCost (localAnswer (C := C) prims + programAnswer (C := C) + localAnswer (C := C) prims :
      QueryImpl (WorldSpec C) (StateT (HashCache C) ProbComp))
    fun | .inl (.inl (.inl _)) => 0 | .inl (.inl (.inr (.inl (.hash input)))) => if MpcInput input then 0 else 1
        | .inl _ => 1 | .inr _ => 0

/-- Run a computation in `world` from an empty cache, with its count of counted queries. -/
def runWorld {α : Type} (oa : OracleComp (WorldSpec C) α) : ProbComp (α × ℕ) :=
  (simulateQ (world prims) oa).run.run' ∅

/-- The probability that a computation outputs `true` in `world`. -/
def accepts (oa : OracleComp (WorldSpec C) Bool) : ℝ := (Pr{let r ← runWorld prims oa}[r.1 = true]).toReal

/-- The world of the signing claim. All of `H` is a lazy random oracle, and each call of `H` and of
`PRG` costs one on both copies. -/
def signingWorld : QueryImpl (WorldSpec C) (AddWriterT ℕ (StateT (HashCache C) ProbComp)) :=
  QueryImpl.withAddCost (signingLocalAnswer (C := C) prims + programAnswer (C := C) + signingLocalAnswer (C := C) prims :
      QueryImpl (WorldSpec C) (StateT (HashCache C) ProbComp))
    fun | .inl (.inl (.inl _)) => 0 | .inr (.inl _) => 0 | _ => 1

/-- Run a computation in `signingWorld` from an empty cache, with its count of calls. -/
def runSigningWorld {α : Type} (oa : OracleComp (WorldSpec C) α) : ProbComp (α × ℕ) :=
  (simulateQ (signingWorld prims) oa).run.run' ∅

/-- The probability that a computation outputs `true` in `signingWorld`. -/
def signingAccepts (oa : OracleComp (WorldSpec C) Bool) : ℝ :=
  (Pr{let r ← runSigningWorld prims oa}[r.1 = true]).toReal

-- Ported from https://github.com/leanEthereum/leanVM/blob/f5f3672f2b72d3f89dbbaeff18a53a73c975d620/formal/Statement/RandomPermutation.lean
/-- `oa` makes queries of total cost at most `Q` on every path, whatever the oracles answer. -/
def QueryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (oa : OracleComp spec α)
    (cost : ι → ℕ) (Q : ℕ) : Prop :=
  IsQueryBound oa Q (fun t b ↦ cost t ≤ b) (fun t b ↦ b - cost t)

end

section

variable {C : Committee} {E : Type} (prims : Primitives)

/-! ## The real execution -/

/-- The real execution of a protocol in the hybrid model of `Fh` with the static coalition `D`, on
the inputs `x` and the auxiliary input `z` (GS20, Section 3.1). -/
def realExecution {I O Ih Oh Lh Rh : Type} (D : C.Coalition) (A : Adversary C E I Lh Rh)
    (Fh : Functionality C Ih Oh Lh Rh) (fuel : ℕ) (program : C.Party → I → PartyM C E (CallSpec Ih Oh) O)
    (x : C.Party → I) (z : Aux) : OracleComp (WorldSpec C) (A.State × (C.Party → Option O)) := do
  let state ← worldRoles.adversary (A.start (corruptInputs D x) z)
  executePhase worldRoles D A Fh fuel state fun i => program i (x i)

/-- The empty coalition. -/
def noCoalition : C.Coalition := ⟨∅, by simp⟩

/-- The adversary of an honest run. It controls no operator and replies `reply` to each leak. -/
def honestAdversary {I L R : Type} (reply : L → R) : Adversary C E I L R :=
  ⟨Unit, fun _ _ => pure (), fun _ _ => pure ((), fun _ _ => none), fun _ l => pure ((), reply l)⟩

end

section

variable {C : Committee} (prims : Primitives)

/-! ## The signing game with the trusted dealer -/

/-- The queries, adapted from PRAWNS, Figure 3, namely `OCorrupt`, a bottom tree with the opened
randomizer value of its top key, and the two rounds of `OSign` with a quorum. -/
inductive TsigQuery (C : Committee)
  | corrupt (i : C.Party)
  | tree (b : Fin (2 ^ layerHeight))
  | round1 (i : C.Party) (J : C.Quorum) (e : KeyIndex) (message : Message)
  | round2 (i : C.Party) (J : C.Quorum) (e : KeyIndex) (message : Message) (parts : C.Party → Digest)

/-- The answers to the queries of the signing game. -/
def TsigSpec (C : Committee) : OracleSpec (TsigQuery C)
  | .corrupt _ => Option (Keys C)
  | .tree _ => Option (BottomTree × Digest)
  | .round1 .. => Option Digest
  | .round2 .. => Option (ChainIndex → Option Digest)

/-- A forger. It gets the public key, the top tree, the hash and the oracles. -/
abbrev TsigAdversary (C : Committee) := PublicKey → TopTree → OracleComp (LocalSpec C + TsigSpec C) Forgery

/-- The state of the signing game. -/
structure TsigState (C : Committee) where
  corrupt : Finset C.Party
  /-- The one message that the honest operators sign at a key, over all quorums and aborts. -/
  bound : KeyIndex → Option Message
  /-- The honest operators that sent chain parts at a key for a message. -/
  released : List (KeyIndex × Message × C.Party)
  /-- The result of the first build of each bottom tree, `none` before that build. -/
  trees : Fin (2 ^ layerHeight) → Option (Option BottomTree)

/-- The corrupt operators and the honest operators that released a chain part at key `e` for
`message`. -/
def signersAt (st : TsigState C) (e : KeyIndex) (message : Message) : Finset C.Party :=
  st.corrupt ∪ ((st.released.filter fun r => r.1 = e ∧ r.2.1 = message).map (·.2.2)).toFinset

/-- A request breaks the one-message assumption when the honest operators sign another message at
key `e`. The game enforces the assumption in the place of PRAWNS, Figure 3, line 8. -/
abbrev breaksOneMessagePerKey (st : TsigState C) (e : KeyIndex) (message : Message) : Bool :=
  (st.bound e).any (· ≠ message)

variable {m : Type → Type} [Monad m]

/-- Bottom tree `b` of `dealt`, built at the first request and reused after it. -/
def bottomOnce (dealt : Dealt C m) (b : Fin (2 ^ layerHeight)) : StateT (TsigState C) m (Option BottomTree) := do
  match (← get).trees b with
  | some tree => pure tree
  | none => do
      let tree ← liftM (dealt.bottom b)
      modify fun st => { st with trees := Function.update st.trees b (some tree) }
      pure tree

/-- The signing oracles, adapted from PRAWNS, Figure 3. Corruption is adaptive and stops at `t - 1`
operators. -/
def tsigOracles (lift : ∀ {β : Type}, OracleComp (RoSpec C) β → m β) (dealt : Dealt C m) :
    QueryImpl (TsigSpec C) (StateT (TsigState C) m) := fun q =>
  match q with
  | .corrupt i => do
      let st ← get
      if C.t - 1 < (insert i st.corrupt).card then pure none else do
        set { st with corrupt := insert i st.corrupt }
        pure (some (dealt.keys i))
  | .tree b => do
      let some tree ← bottomOnce dealt b | pure none
      pure (some (tree, ← liftM (dealt.value (.randomizer topLayer (topKey b)))))
  | .round1 i J e message => do
      let st ← get
      if i ∈ st.corrupt ∨ i ∉ J.1 ∨ breaksOneMessagePerKey st e message then pure none else do
        set { st with bound := Function.update st.bound e (some message) }
        some <$> liftM (dealt.part i J (.randomizer bottomLayer e) message)
  | .round2 i J e message parts => do
      let st ← get
      if i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound e ≠ some message then pure none else do
        let some tree ← bottomOnce dealt (treeOf e) | pure none
        let own ← liftM (dealt.part i J (.randomizer bottomLayer e) message)
        let parts := Function.update parts i own
        let some values ← liftM (signRound2With lift (fun x => dealt.part i J x message) dealt.parameter J
            (tree.commitment e) e message parts) | pure none
        modify fun st => { st with released := st.released ++ [(e, message, i)] }
        pure (some values)

/-- The win test. A verified forgery wins if fewer than `t` operators can give its chain parts, or
if it differs from the signature of `KeyGen`, which is strong unforgeability. -/
def forgeryWins (lift : ∀ {β : Type}, OracleComp (RoSpec C) β → m β) (dealt : Dealt C m) (st : TsigState C)
    (forgery : Forgery) : m Bool := do
  let verified ← lift (tweakable (Verification.verifyWithHash ⟨dealt.top.root, dealt.parameter⟩ forgery.message forgery.signature))
  let fresh ← if (signersAt st forgery.signature.leafIndex forgery.message).card < C.t then pure true else do
    let honest ← honestSignature lift dealt forgery.signature.leafIndex forgery.message
    pure (decide (honest ≠ some forgery.signature))
  pure (verified && fresh)

/-- The game adapted from PRAWNS, Figure 3, with the roles `Ro` and the dealt keys `dealt`. -/
def tsigGameWith (Ro : Roles C m) (dealt : Dealt C m) (A : TsigAdversary C) :
    m (Bool × TsigState C × Forgery) := do
  let lift : ∀ {β : Type}, OracleComp (RoSpec C) β → m β := fun oa => Ro.honest (liftComp oa _)
  let forger : QueryImpl (LocalSpec C) (StateT (TsigState C) m) := fun t => liftM (Ro.adversary (OracleComp.lift (OracleSpec.query t)))
  let (forgery, st) ← (simulateQ (forger + tsigOracles lift dealt) (A ⟨dealt.top.root, dealt.parameter⟩ dealt.top)).run
    ⟨∅, fun _ => none, [], fun _ => none⟩
  pure (← forgeryWins lift dealt st forgery, st, forgery)

/-- The game `G^tsig`, adapted from PRAWNS, Figure 3, with the trusted dealer `dealerKeyGen`. -/
def tsigGame (A : TsigAdversary C) : OracleComp (WorldSpec C) Bool := do
  let some dealt ← dealerKeyGen | pure false
  (·.1) <$> tsigGameWith worldRoles dealt A

/-- `Adv^tsig` of PRAWNS, Definition 3.2, for the adapted game, in the signing world. -/
def tsigAdvantage (A : TsigAdversary C) : ℝ := signingAccepts prims (tsigGame A)

/-- The cost of a query of the forger. A call of `H` or `PRG` and a round-2 request cost one. -/
def adversaryCost : (LocalSpec C + TsigSpec C).Domain → ℕ
  | .inl (.inr _) => 1
  | .inr (.round2 ..) => 1
  | _ => 0

end

/-! ## The signing game with the real setup -/

section Operator

variable {C : Committee} {m : Type → Type} [Monad m]

/-- The answer `none` to each query of the signing game. -/
def noAnswer : (q : TsigQuery C) → TsigSpec C q
  | .corrupt _ => none
  | .tree _ => none
  | .round1 .. => none
  | .round2 .. => none

/-- `tsigOracles` with the bottom trees `bottoms` of one operator. -/
def ownAnswer (lift : ∀ {β : Type}, OracleComp (RoSpec C) β → m β) (dealt : Dealt C m)
    (bottoms : Fin (2 ^ layerHeight) → Option BottomTree) (q : TsigQuery C) :
    StateT (TsigState C) m (TsigSpec C q) := do
  modify fun st => { st with trees := fun b => some (bottoms b) }
  tsigOracles lift dealt q

end Operator

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

/-! ## The adversary of the real setup -/

/-- A read or a write of the state of the adversary. -/
inductive StateQuery (σ : Type)
  | read
  | write (state : σ)

/-- The state oracle of the adversary. A read gives the state, and a write sets it. -/
def StateSpec (σ : Type) : OracleSpec (StateQuery σ)
  | .read => σ
  | .write _ => Unit

/-- An adversary of the signing game with the real setup. `net` plays the static coalition on the
network, and `forge` is the forger of the signing phase. Both share one state. -/
structure DkgTsigAdversary (C : Committee) (E : Type) where
  net : Adversary C E Unit PEmpty PEmpty
  forge : PublicKey → TopTree → OracleComp (LocalSpec C + (TsigSpec C + StateSpec net.State)) Forgery

/-- The cost of a call of the adversary on the network. A call of `H` or `PRG` costs one. -/
def ownCost : (LocalSpec C).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The cost of a call of `forge`. It is `adversaryCost`, and the state costs nothing. -/
def forgeCost {σ : Type} : (LocalSpec C + (TsigSpec C + StateSpec σ)).Domain → ℕ
  | .inl t => adversaryCost (C := C) (.inl t)
  | .inr (.inl t) => adversaryCost (C := C) (.inr t)
  | .inr (.inr _) => 0

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The rounds of one run of a tree on the network. -/
def treeFuel : ℕ := setupRounds + ceremonyFuel circuits settings

/-- The most rounds of the adversary in one game, with the vote rounds. -/
def dkgTsigRounds : ℕ :=
  setupRounds + (1 + runLimit * (1 + 2 ^ layerHeight) * (treeFuel circuits settings + 1))

/-- The budget `q` of an adversary. The bounds on the counted calls of its start, of each round and
of `forge` hold on every path, and their worst-case sum is at most `q`. -/
def DkgTsigBounded (A : DkgTsigAdversary C E) (q : ℕ) : Prop :=
  ∃ start step forge : ℕ, start + dkgTsigRounds circuits settings runLimit * step + forge ≤ q ∧
    (∀ x z, QueryCostAtMost (A.net.start x z) ownCost start) ∧
    (∀ state sent, QueryCostAtMost (A.net.round state sent) ownCost step) ∧
    (∀ pk top, QueryCostAtMost (A.forge pk top) forgeCost forge)

/-! ## The state of the operators -/

/-- The outputs that one operator holds, each the first output of its own runs that a vote keeps. -/
structure OperatorState (C : Committee) where
  keys : Option (Keys C)
  top : Option TopTree
  bottom : Fin (2 ^ layerHeight) → Option BottomTree

/-- The bottom tree of a tree output. -/
def bottomOf : Option TreeOutput → Option BottomTree
  | some (.bottom tree) => some tree
  | _ => none

/-- The state of an operator after a run of `tree` with `output`. It keeps its first output. -/
def OperatorState.keep (operator : OperatorState C) (output : Option TreeOutput) : Tree → OperatorState C
  | .top => { operator with top := operator.top <|> TreeOutput.topTree output }
  | .bottom b => { operator with bottom := Function.update operator.bottom b (operator.bottom b <|> bottomOf output) }

/-- The state of the game beside the state of the signing game. -/
structure RealState (C : Committee) (σ : Type) where
  adversary : σ
  operators : C.Party → OperatorState C
  runs : Tree → ℕ
  closed : Fin (2 ^ layerHeight) → Bool
  flag : Bool

/-- The monad of the game after the seed generation. -/
abbrev RealM (C : Committee) (σ : Type) := StateT (RealState C σ) (OracleComp (WorldSpec C))

/-- A call of an honest operator on the free copy. -/
def realLift {σ β : Type} (oa : OracleComp (RoSpec C) β) : RealM C σ β := StateT.lift (free (liftComp oa _))

/-- The keys of an operator with no output. -/
def noKeys : Keys C := ⟨0, fun _ => 0, fun _ => 0⟩

/-- The seeds of the game, namely `seed_T` at the first honest holder of `T` with keys. -/
def gameSeeds (D : C.Coalition) (keys : C.Party → Option (Keys C)) (T : C.Term) : HashOutput :=
  match C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1 ∧ (keys i).isSome with
  | some i => ((keys i).map (·.seed T)).getD 0
  | none => 0

/-- The parameter `P` at the first honest operator with keys. -/
def gameParameter (D : C.Coalition) (keys : C.Party → Option (Keys C)) : PublicParameter :=
  match C.parties.find? fun i => i ∉ D.1 ∧ (keys i).isSome with
  | some i => ((keys i).map (·.parameter)).getD 0
  | none => 0

/-- Two honest operators hold different seeds of a term, different pair keys or different
parameters. -/
def seedsDiffer (D : C.Coalition) (keys : C.Party → Option (Keys C)) : Bool :=
  decide (∃ i j ki kj, i ∉ D.1 ∧ j ∉ D.1 ∧ keys i = some ki ∧ keys j = some kj ∧
    (ki.parameter ≠ kj.parameter ∨ (∃ T, i ∈ C.holders T ∧ j ∈ C.holders T ∧ ki.seed T ≠ kj.seed T) ∨
      (i ≠ j ∧ ki.pairKey j ≠ kj.pairKey i)))

/-- The state after the seed generation with the outputs `keys`. The flag holds when the seeds differ. -/
def startState {σ : Type} (D : C.Coalition) (state : σ) (keys : C.Party → Option (Keys C)) : RealState C σ :=
  ⟨state, fun i => ⟨keys i, none, fun _ => none⟩, fun _ => 0, fun _ => false, seedsDiffer D keys⟩

/-! ## The vote after a setup ceremony -/

/-- One honest operator keeps an output and another keeps none. -/
def split {α : Type} (D : C.Coalition) (kept : C.Party → Option α) : Bool :=
  decide (∃ i j, i ∉ D.1 ∧ j ∉ D.1 ∧ (kept i).isSome ∧ (kept j).isNone)

/-- The vote of each operator on the broadcast channel. A corrupt operator `j` sends `sent j j` to
all receivers. -/
def broadcast (D : C.Coalition) (honest : C.Party → Msg E) (sent : C.Party → C.Party → Option (Msg E))
    (j : C.Party) : Option (Msg E) :=
  if j ∈ D.1 then sent j j else some (honest j)

/-- The decision of the vote. All votes are one vote that is not `abort`. -/
def decision (votes : C.Party → Option (Msg E)) : Bool :=
  decide (∃ v, v ≠ Msg.abort ∧ ∀ j, votes j = some v)

/-- The outputs after the vote `ok`. -/
def committed {α : Type} (ok : Bool) (outputs : C.Party → Option α) (i : C.Party) : Option α :=
  if ok then outputs i else none

/-- The vote round after a ceremony (GL05, Section 1.5). Each honest operator sends the hash of its
public result or `abort`, and then the rushing adversary sends the votes of the coalition. -/
def voteRound {m : Type → Type} [Monad m] (Ro : Roles C m) (D : C.Coalition)
    (net : Adversary C E Unit PEmpty PEmpty) (state : net.State) (input : C.Party → Option (Query C)) :
    m (net.State × Bool) := do
  let honest ← OverPermutation.sequenceFin fun j => match input j with
    | some q => if j ∈ D.1 then pure Msg.abort else
        Ro.honest ((fun h => Msg.hashes [h]) <$> liftComp (hashQuery q) _)
    | none => pure Msg.abort
  let (state, sent) ← Ro.adversary (net.round state fun c i => if c ∈ D.1 ∧ i ∉ D.1 then some (honest i) else none)
  pure (state, decision (broadcast D honest sent))

/-- The hash input of the vote of the seed generation, namely the public parameter. -/
def seedVote (keys : Keys C) : Query C := .vote 0 0 [bitsOfDigest keys.parameter]

/-- The hash input of the vote of a tree, namely its index and the digests of its public output. -/
def treeVote : Tree → TreeOutput → Query C
  | .top, .top tree => .vote 1 0 ((topJobs.map fun job => match job.kind with
      | .chainEnd e l => bitsOfDigest (tree.chainEnd e l)
      | _ => []) ++ [bitsOfDigest tree.root])
  | .bottom b, .bottom tree => .vote 2 b.val (((bottomJobs b).map fun job => match job.kind with
      | .chainRow e l =>
          bitsOfDigest (tree.cpk e l).1 ++ bitsOfDigest (tree.cpk e l).2.1 ++ bitsOfDigest (tree.cpk e l).2.2
      | .commitment e => bitsOfDigest (tree.commitment e)
      | _ => []) ++ [bitsOfDigest tree.root, bitsOfDigest tree.topSignature.randomizer] ++
      ((List.finRange chainCount).map fun l => bitsOfDigest (tree.topSignature.chainValues l)) ++
      ((List.finRange layerHeight).map fun k => bitsOfDigest (tree.topSignature.authenticationPath k)))
  | _, _ => .vote 3 0 []

/-- The state after the seed generation and its vote `ok`. The flag holds when the seeds differ
before the vote or when the kept keys split. -/
def seedState {σ : Type} (D : C.Coalition) (state : σ) (keys : C.Party → Option (Keys C)) (ok : Bool) :
    RealState C σ :=
  { startState D state (committed ok keys) with flag := seedsDiffer D keys || split D (committed ok keys) }

/-- Bottom tree `b` at the first honest operator that holds one. -/
def heldBottom (D : C.Coalition) (operators : C.Party → OperatorState C) (b : Fin (2 ^ layerHeight)) :
    Option BottomTree :=
  (C.parties.find? fun i => i ∉ D.1 ∧ ((operators i).bottom b).isSome).bind fun i => (operators i).bottom b

/-- The keys and the top tree of the first honest operator that holds a top tree. -/
def topHolder (D : C.Coalition) (operators : C.Party → OperatorState C) : Option (Keys C × TopTree) :=
  match C.parties.find? fun i => i ∉ D.1 ∧ (operators i).top.isSome with
  | some i => match (operators i).keys, (operators i).top with
    | some keys, some top => some (keys, top)
    | _, _ => none
  | none => none

/-- `F` on the seeds of the game. -/
def gameValue {σ : Type} (D : C.Coalition) (operators : C.Party → OperatorState C) (x : Point) :
    RealM C σ Digest :=
  realLift (prfValue (gameSeeds D fun i => (operators i).keys) x)

/-! ## The runs of the trees -/

/-- A test of the honest outputs after a run of a tree. -/
abbrev TreeMonitor (C : Committee) :=
  (C.Party → Option (Keys C)) → Tree → (C.Party → Option TreeOutput) → OracleComp (WorldSpec C) Bool

/-- The test that never fails. -/
def noMonitor : TreeMonitor C := fun _ _ _ => pure false

/-- An honest operator has an output that is not `referenceTree` on the seeds and the parameter of
the game. -/
def wrongOutput (D : C.Coalition) : TreeMonitor C := fun keys tree outputs => do
  let seeds := gameSeeds D keys
  let parameter := gameParameter D keys
  let reference ← free (liftComp (do
    let top ← referenceTree (fun oa => tweakable oa) (prfValue seeds) parameter emptyTop .top
    match tree, TreeOutput.topTree top with
    | .top, _ => pure top
    | .bottom b, some topTree => referenceTree (fun oa => tweakable oa) (prfValue seeds) parameter topTree (.bottom b)
    | .bottom _, none => pure none) _)
  pure (decide (∃ i, i ∉ D.1 ∧ (outputs i).isSome ∧ outputs i ≠ reference))

/-- The program of operator `i` in a run of `tree`, namely `newTree` on its own keys and top tree.
An operator without them aborts. -/
def treeProgram (i : C.Party) (operator : OperatorState C) : Tree → PartyM C E RealSpec TreeOutput
  | .top => match operator.keys with
    | some keys => newTree K circuits settings i keys emptyTop .top
    | none => failure
  | .bottom b => match operator.keys, operator.top with
    | some keys, some top => newTree K circuits settings i keys top (.bottom b)
    | _, _ => failure

/-- One run of `tree` on the network and its vote. Each operator keeps its first output. The flag
records `monitor` on the outputs before the vote and a split after it. -/
def treeRun (monitor : TreeMonitor C) (D : C.Coalition) (net : Adversary C E Unit PEmpty PEmpty)
    (tree : Tree) : RealM C net.State Unit := do
  let s ← get
  let (state, outputs) ← StateT.lift (executePhase worldRoles D net noFunctionality (treeFuel circuits settings)
    s.adversary fun i => treeProgram K circuits settings i (s.operators i) tree)
  let bad ← StateT.lift (monitor (fun i => (s.operators i).keys) tree outputs)
  let (state, ok) ← StateT.lift (voteRound worldRoles D net state fun i => (outputs i).map (treeVote tree))
  let kept := committed ok outputs
  let operators := fun i => (s.operators i).keep (kept i) tree
  let runs := Function.update s.runs tree (s.runs tree + 1)
  set (⟨state, operators, runs, s.closed, s.flag || bad || split D kept⟩ : RealState C net.State)

/-- A run of `tree` is allowed. The tree has fewer than `runLimit` runs, an honest operator has no
output of it, and a bottom tree has no signing request. -/
def mayRun {σ : Type} (D : C.Coalition) (s : RealState C σ) : Tree → Prop
  | .top => s.runs .top < runLimit ∧ ∃ i, i ∉ D.1 ∧ (s.operators i).top = none
  | .bottom b => s.closed b = false ∧ s.runs (.bottom b) < runLimit ∧
      ∃ i, i ∉ D.1 ∧ (s.operators i).bottom b = none

/-- At most `count` runs of `tree`, each while a run is allowed. -/
def treeRuns (monitor : TreeMonitor C) (D : C.Coalition) (net : Adversary C E Unit PEmpty PEmpty)
    (tree : Tree) : ℕ → RealM C net.State Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      treeRun K circuits settings monitor D net tree
      treeRuns monitor D net tree count

/-! ## The signing oracles of the real setup -/

/-- The answer of an operator to a signing request at key `e`, by `tsigOracles` on its own keys and
trees. It answers only when it holds the trees of `e`. -/
def operatorAnswer {m : Type → Type} [Monad m] (lift : ∀ {β : Type}, OracleComp (RoSpec C) β → m β)
    (value : Point → m Digest) (operator : OperatorState C) (e : KeyIndex) (q : TsigQuery C) :
    StateT (TsigState C) m (TsigSpec C q) :=
  match operator.keys, operator.top, operator.bottom (treeOf e) with
  | some keys, some top, some _ =>
      ownAnswer lift (dealtWith lift keys.parameter (fun _ => keys) top value) operator.bottom q
  | _, _, _ => pure (noAnswer q)

/-- A signing request to operator `i` at key `e`. It ends the runs of the bottom tree of `e`. -/
def signRequest (D : C.Coalition) {σ : Type} (i : C.Party) (e : KeyIndex) (q : TsigQuery C) :
    StateT (TsigState C) (RealM C σ) (TsigSpec C q) := do
  StateT.lift (modify fun s : RealState C σ => { s with closed := Function.update s.closed (treeOf e) true })
  let s ← StateT.lift get
  operatorAnswer realLift (gameValue D s.operators) (s.operators i) e q

/-- A request of bottom tree `b`. It runs the tree once if a run is allowed, and it gives the first
held output with the opened randomizer value of its top key. -/
def treeRequest (monitor : TreeMonitor C) (D : C.Coalition) (net : Adversary C E Unit PEmpty PEmpty)
    (b : Fin (2 ^ layerHeight)) : RealM C net.State (Option (BottomTree × Digest)) := do
  treeRuns K circuits settings runLimit monitor D net (.bottom b) 1
  let s ← get
  match heldBottom D s.operators b with
  | some tree => pure (some (tree, ← gameValue D s.operators (.randomizer topLayer (topKey b))))
  | none => pure none

/-- The signing oracles of the real game. `corrupt` gives nothing, `tree b` requests a run if allowed,
and each honest operator signs with its own outputs. -/
def realOracles (monitor : TreeMonitor C) (D : C.Coalition) (A : DkgTsigAdversary C E) :
    QueryImpl (TsigSpec C) (StateT (TsigState C) (RealM C A.net.State)) := fun q =>
  match q with
  | .corrupt i => pure (noAnswer (.corrupt i))
  | .tree b => StateT.lift (treeRequest K circuits settings runLimit monitor D A.net b)
  | .round1 i J e message => signRequest D i e (.round1 i J e message)
  | .round2 i J e message parts => signRequest D i e (.round2 i J e message parts)

/-- The keys of the win test, namely the keys of each operator, `F` on the seeds of the game and the
first held output of each bottom tree. -/
def canonicalDealt {σ : Type} (D : C.Coalition) (operators : C.Party → OperatorState C)
    (parameter : PublicParameter) (top : TopTree) : Dealt C (RealM C σ) :=
  { dealtWith (m := RealM C σ) realLift parameter (fun i => ((operators i).keys).getD noKeys) top
      (gameValue D operators) with
    bottom := fun b => pure (heldBottom D operators b) }

/-- The signing phase on the key of the first honest holder of a top tree, with no win if there is
none. The win test is `forgeryWins` on `canonicalDealt`. -/
def dkgSigning (monitor : TreeMonitor C) (D : C.Coalition) (A : DkgTsigAdversary C E) :
    RealM C A.net.State Bool := do
  let s ← get
  let some (keys, top) := topHolder D s.operators | pure false
  let forger : QueryImpl (LocalSpec C) (StateT (TsigState C) (RealM C A.net.State)) :=
    fun t => StateT.lift (StateT.lift (worldRoles.adversary (OracleComp.lift (OracleSpec.query t))))
  let cell : QueryImpl (StateSpec A.net.State) (StateT (TsigState C) (RealM C A.net.State)) := fun q =>
    match q with
    | .read => StateT.lift ((·.adversary) <$> (get : RealM C A.net.State _))
    | .write state => StateT.lift (modify fun s : RealState C A.net.State => { s with adversary := state })
  let (forgery, st) ← (simulateQ (forger + (realOracles K circuits settings runLimit monitor D A + cell))
    (A.forge ⟨top.root, keys.parameter⟩ top)).run ⟨D.1, fun _ => none, [], fun _ => none⟩
  let s ← get
  forgeryWins realLift (canonicalDealt D s.operators keys.parameter top) st forgery

/-! ## The games of the real setup -/

/-- The run of the game, namely the seed generation, the runs of the top tree and the signing
phase. It gives the win and the flag of the monitor. -/
def dkgTsigRun (monitor : TreeMonitor C) (D : C.Coalition) (A : DkgTsigAdversary C E) :
    OracleComp (WorldSpec C) (Bool × Bool) := do
  let (state, keys) ← realExecution D A.net noFunctionality setupRounds
    (fun i (_ : Unit) => (seedGen i : PartyM C E RealSpec (Keys C))) (fun _ => ()) []
  let (state, ok) ← voteRound worldRoles D A.net state fun i => (keys i).map seedVote
  let (win, s) ← (do
      treeRuns K circuits settings runLimit monitor D A.net .top runLimit
      dkgSigning K circuits settings runLimit monitor D A).run (seedState D state keys ok)
  pure (win, s.flag)

/-- The adapted game `G^tsig` with the real setup in the place of the dealer. -/
def dkgTsigGame (D : C.Coalition) (A : DkgTsigAdversary C E) : OracleComp (WorldSpec C) Bool :=
  Prod.fst <$> dkgTsigRun K circuits settings runLimit noMonitor D A

/-- The game of inconsistent seeds, a wrong output or a split. The tests on the seeds and the outputs
also see the outputs that the vote discards. -/
def dkgTreeGame (D : C.Coalition) (A : DkgTsigAdversary C E) : OracleComp (WorldSpec C) Bool :=
  Prod.snd <$> dkgTsigRun K circuits settings runLimit (wrongOutput D) D A

/-! ## The honest run -/

/-- The adversary of an honest run on the network. It sends nothing. -/
def honestNet : Adversary C E Unit PEmpty PEmpty := honestAdversary fun l => l.elim

/-- The keys, the top tree and one bottom tree of each operator. -/
abbrev SetupOutputs (C : Committee) := C.Party → Option (Keys C) × Option TopTree × Option BottomTree

/-- The honest run of the setup and of bottom tree `b`, with no corrupt operator and at most
`runLimit` runs of each tree. -/
def honestDkg (b : Fin (2 ^ layerHeight)) : OracleComp (WorldSpec C) (SetupOutputs C) := do
  let (state, keys) ← realExecution noCoalition honestNet noFunctionality setupRounds
    (fun i (_ : Unit) => (seedGen i : PartyM C E RealSpec (Keys C))) (fun _ => ()) []
  let (state, ok) ← voteRound worldRoles noCoalition honestNet state fun i => (keys i).map seedVote
  let (_, s) ← (do
      treeRuns K circuits settings runLimit noMonitor noCoalition honestNet .top runLimit
      treeRuns K circuits settings runLimit noMonitor noCoalition honestNet (.bottom b) runLimit).run
    (seedState noCoalition state keys ok)
  pure fun i => ((s.operators i).keys, (s.operators i).top, (s.operators i).bottom b)

/-- `dealerKeyGen` and its bottom tree `b`, at each operator. -/
def dealerDkg (b : Fin (2 ^ layerHeight)) : OracleComp (WorldSpec C) (SetupOutputs C) := do
  let some dealt ← dealerKeyGen | pure fun _ => (none, none, none)
  let bottom ← dealt.bottom b
  pure fun i => (some (dealt.keys i), some dealt.top, bottom)

end ThresholdLeanXmss

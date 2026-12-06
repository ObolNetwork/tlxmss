module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.DealerReduction

/-!
# Top signing sessions with the dealer

A static coalition sees the top rows and commitments and can request signatures on bottom roots.
The masked top keys follow PRAWNS and differ from the unmasked top keys in the note.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The requests -/

/-- **A top request** asks a quorum operator to sign the root of its bottom tree. The second
round carries the randomizer parts. -/
inductive TopRequest (C : Committee)
  | round1 (i : C.Party) (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT))
  | round2 (i : C.Party) (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest)

/-- The answer to a request of a top session, or nothing when the operator refuses or fails. -/
def TopSessionSpec (C : Committee) : OracleSpec (TopRequest C)
  | .round1 .. => Option Digest
  | .round2 .. => Option (Vector (Option Digest) V)

/-- **The public setup output** gives the public key, top rows, commitments and coalition keys.
The top masks follow PRAWNS, Sections 3.1 and 3.4, and differ from Section 2.1 of the note. -/
structure TopPublic (C : Committee) where
  publicKey : PublicKey
  top : GenTree
  coalition : C.Party → Option (Tsig.Keys C)

/-- **A forger with top sessions.** It gets the public outputs, and it asks the coins, the hash,
the operators of the forgery claim and the operators of the top sessions. -/
structure TopForger (hs : OracleSpec ι) (C : Committee) where
  main : TopPublic C →
    OracleComp ((unifSpec + hs) + (Tsig.OperatorSpec C + TopSessionSpec C)) Tsig.Forgery

/-- A hash call of a forger with top sessions. -/
def IsTopForgerHash (hs : OracleSpec ι) (C : Committee) :
    ((unifSpec + hs) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- The query tag identifies the forger's own hash calls. -/
instance : DecidablePred (IsTopForgerHash hs C) := by
  rintro ((_ | _) | _) <;> simp only [IsTopForgerHash] <;> infer_instance

/-! ## The two rounds of one operator -/

section Rounds

variable {m : Type → Type} [Monad m] (hash : Tsig.Hash C m)

/-- The randomizer search of top key `e` on `root` from the opened value `ρ` (the search of
`Tsig.signCodeword` at the top layer). -/
def topCodeword (publicParam : PublicParam) (e : UInt32) (root : Digest) (ρ : Digest) :
    m (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) := do
  let full ← hash.lanes (thInput publicParam (.rnd .top e) (ρ.toArray ++ root.toArray))
  Internal.findCodeword hash.lanes publicParam .top e root.toArray (halfOf 0 full) 0
    MAX_RANDOMIZER_TRIALS

/-- Round 2 of operator `i` of the quorum `J` at top key `b` (`Tsig.signRound2` at the top layer).
It adds its own round-1 part to the received parts, checks the sum against the commitment of the
key in the top tree, finds the codeword, and gives its parts of `F` for the chain values.
`evalPart` gives its parts and `search` the codeword. -/
def topSignRound2 (evalPart : Tsig.Point → m Digest)
    (search : Digest → m (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) :
    m (Option (Vector (Option Digest) V)) := do
  let e := topKey b
  let own ← evalPart (.randomizer .top e)
  let ρ := Tsig.combine J (Function.update parts i own)
  if (← commitmentAt hash publicParam .top e ρ) ≠ top.commitments[b] then return none
  let some (_, x) ← search ρ | return none
  let values ← ofFnInOrder V fun l =>
    if x[l].val < CHAIN_LENGTH - 1 then some <$> evalPart (.chain .top e l x[l]) else pure none
  return some values

end Rounds

/-! ## The real operators -/

section Real

variable (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)

/-- An honest quorum operator signs only the root of its stored bottom tree. It refuses the
request if it cannot build that tree. -/
def topAnswerWith
    (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Tsig.Point → OracleComp (unifSpec + hs) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + hs) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) :
    (request : TopRequest C) → OracleComp (unifSpec + hs) (TopSessionSpec C request × Tsig.SignerState C)
  | .round1 i J b =>
      if i ∈ D.1 ∨ i ∉ J.1 then pure (none, st) else do
        let (tree, st) ← Tsig.bottomOnce hash st b
        match tree with
        | none => pure (none, st)
        | some tree => do
            let part ← evalPart st i J b tree (.randomizer .top (topKey b))
            pure (some part, st)
  | .round2 i J b parts =>
      if i ∈ D.1 ∨ i ∉ J.1 then pure (none, st) else do
        let (tree, st) ← Tsig.bottomOnce hash st b
        match tree with
        | none => pure (none, st)
        | some tree => do
            let values ← topSignRound2 hash (evalPart st i J b tree) (search st b tree)
              st.dealer.publicParam J i top b parts
            pure (values, st)

/-- An honest operator computes its part with PRAWNS `Eval'` using the bottom root as the mask
context. -/
def realTopPart (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum) (_ : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (x : Tsig.Point) : OracleComp (unifSpec + hs) Digest :=
  Tsig.eval hash (st.dealer.keys i) i J x (rootMessage tree.root)

/-- The search of an honest operator from the opened value. -/
def realTopSearch (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree)
    (ρ : Digest) : OracleComp (unifSpec + hs) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) :=
  topCodeword hash st.dealer.publicParam (topKey b) tree.root ρ

/-- The honest operators on a request of a top session, on the keys of the dealer. -/
def topAnswer (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    OracleComp (unifSpec + hs) (TopSessionSpec C request × Tsig.SignerState C) :=
  topAnswerWith hash D (realTopPart hash) (realTopSearch hash) top st request

/-- **The forgery game monad** carries the operator state and the request log. -/
abbrev GameM (hs : OracleSpec ι) (C : Committee) :=
  StateT (Tsig.SignerState C) (WriterT (QueryLog (Tsig.OperatorSpec C)) (OracleComp (unifSpec + hs)))

/-- The static signing oracle refuses corruption and forwards all other signing requests. -/
def staticOperators : QueryImpl (Tsig.OperatorSpec C) (GameM hs C) := fun request =>
  match request with
  | .corrupt _ => pure none
  | .tree b => Tsig.operatorOracle (Tsig.scheme C hash) (.tree b)
  | .round1 i J leafIndex message =>
      Tsig.operatorOracle (Tsig.scheme C hash) (.round1 i J leafIndex message)
  | .round2 i J leafIndex message parts =>
      Tsig.operatorOracle (Tsig.scheme C hash) (.round2 i J leafIndex message parts)

/-- The corruption of each operator of the coalition at the start (the static form of PRAWNS,
Definition 3.2). It logs each corruption, so the forgery test counts the coalition. -/
def corruptCoalition : GameM hs C (C.Party → Option (Tsig.Keys C)) := do
  let keys ← C.parties.mapM fun i =>
    if i ∈ D.1 then Tsig.operatorOracle (Tsig.scheme C hash) (.corrupt i) else pure none
  pure fun i => keys.getD i.val none

/-- The forgery game with top sessions, with the top tree `makeTop` from the dealer and its values,
and the operators `answer` of the top sessions on these values. -/
def topGameWith {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) (TopSessionSpec C request × Tsig.SignerState C))
    (B : TopForger hs C) : OracleComp (unifSpec + hs) Bool := do
  let (out, st) ← (Tsig.scheme C hash).keyGen
  let (top, values) ← makeTop st.dealer
  let topOperators : QueryImpl (TopSessionSpec C) (GameM hs C) := fun request =>
    StateT.mk fun st => liftM (answer values top st request)
  let run : GameM hs C Tsig.Forgery := do
    let coalition ← corruptCoalition hash D
    simulateQ (QueryImpl.ofLift (unifSpec + hs) (GameM hs C) + (staticOperators hash + topOperators))
      (B.main ⟨out.publicKey, top, coalition⟩)
  let ((forgery, _), log) ← (run.run st).run
  Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)

/-- **The forgery game with top sessions.** `KeyGen` of the dealer, the top tree of the dealer in
the generated form, the corruption of the static coalition `D`, the forger with the operators of
the forgery claim and of the top sessions on the keys of the dealer, and the forgery test of the
forgery claim. A top session logs nothing, so it releases no operator of the test. -/
def topForgeryGame (B : TopForger hs C) : OracleComp (unifSpec + hs) Bool :=
  topGameWith hash D
    (fun dealer => (·, ()) <$> dealerTree hash dealer.publicParam dealer.seeds .top)
    (fun _ => topAnswer hash D) B

end Real

/-! ## The simulator -/

section Simulator

variable {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (D : Coalition C)

/-- The honest operators of the quorum `J`, in operator order. -/
def honestSigners (J : C.Quorum) : List C.Party :=
  C.parties.filter fun j => j ∈ J.1 ∧ j ∉ D.1

/-- The parts of the operators of the coalition in the quorum `J` at the point `x`, from their keys
`corrupt`, in operator order. -/
def coalitionParts (corrupt : C.Party → Option (Tsig.Keys C)) (J : C.Quorum) (root : Digest)
    (x : Tsig.Point) : m (List Digest) :=
  (C.parties.filter fun j => j ∈ J.1 ∧ j ∈ D.1).mapM fun j =>
    match corrupt j with
    | some keys => Tsig.eval hash keys j J x (rootMessage root)
    | none => pure ⟨0, 0⟩

/-- The part of honest operator `i` of the quorum `J` at the point `x` with the value `target` of
`F(x)` (PRAWNS, Theorem 5.1, the simulator of `Eval'` for a static coalition). Each honest operator
but the last has its pad. The part of the last honest operator makes the sum of the quorum equal to
`target`, with the parts of the coalition. -/
def topSimulatedPart (corrupt : C.Party → Option (Tsig.Keys C)) (J : C.Quorum) (root : Digest)
    (pad : C.Party → Digest) (target : Digest) (i : C.Party) (x : Tsig.Point) : m Digest :=
  match (honestSigners D J).getLast? with
  | none => pure ⟨0, 0⟩
  | some last =>
      if i = last then do
        let known ← coalitionParts hash D corrupt J root x
        pure ((known ++ (honestSigners D J).dropLast.map pad).foldl Tsig.xor target)
      else pure (pad i)

/-- The evaluator of the parts of honest operator `i` in a simulated session of top key `b`. The
value of `F` at the randomizer point is the opened value of the dealer. The value at a chain
point is the value that gives the chain value of the top signature of the dealer under the row of
the forger. -/
def topSimulatedEval (data : Dealt C) (b : Fin (2 ^ LAYER_HEIGHT)) (J : C.Quorum) (root : Digest)
    (i : C.Party) : Tsig.Point → m Digest
  | .randomizer layer e => match data.bottom b with
      | some answer => topSimulatedPart hash D data.corrupt J root (fun j => data.pads (b, J, none, j))
          answer.2 i (.randomizer layer e)
      | none => pure ⟨0, 0⟩
  | .chain layer e l mu => match data.bottom b with
      | some answer => topSimulatedPart hash D data.corrupt J root
          (fun j => data.pads (b, J, some l, j))
          (Tsig.unmask data.top.cpk[b][l] mu answer.1.topSignature.chainValues[l]) i
          (.chain layer e l mu)
      | none => pure ⟨0, 0⟩

/-- The simulator recovers the codeword from the dealer's randomizer only if the received
opening equals the dealer's opening. -/
def topDealtSearch (data : Dealt C) (publicParam : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT))
    (root : Digest) (ρ : Digest) : m (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) :=
  match data.bottom b with
  | some answer =>
      if ρ = answer.2 then do
        let digest ← messageDigest hash.lanes publicParam .top (topKey b) root.toArray
          answer.1.topSignature.randomizer
        pure ((codeword? digest).map fun x => (answer.1.topSignature.randomizer, x))
      else pure none
  | none => pure none

/-- The simulated answer uses the coalition keys, saved tree answers, public top tree and pads.
Its flag records a second opening of the top commitment. -/
def simulatedTopAnswer (data : Dealt C) (publicParam : PublicParam) :
    (request : TopRequest C) → m (TopSessionSpec C request × Bool)
  | .round1 i J b =>
      if i ∈ D.1 ∨ i ∉ J.1 then pure (none, false) else
      match data.bottom b with
      | none => pure (none, false)
      | some (tree, _) => do
          let part ← topSimulatedEval hash D data b J tree.root i (.randomizer .top (topKey b))
          pure (some part, false)
  | .round2 i J b parts =>
      if i ∈ D.1 ∨ i ∉ J.1 then pure (none, false) else
      match data.bottom b with
      | none => pure (none, false)
      | some (tree, ρ) => do
          let own ← topSimulatedEval hash D data b J tree.root i (.randomizer .top (topKey b))
          let ρ' := Tsig.combine J (Function.update parts i own)
          let c ← commitmentAt hash publicParam .top (topKey b) ρ'
          let values ← topSignRound2 hash (topSimulatedEval hash D data b J tree.root i)
            (topDealtSearch hash data publicParam b tree.root) publicParam J i data.top b parts
          pure (values, decide (c = data.top.commitments[b] ∧ ρ' ≠ ρ))

end Simulator

section Forger

variable (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)

/-- The monad of the forger of the signing game. -/
abbrev ReductionM (hs : OracleSpec ι) (C : Committee) :=
  OracleComp ((unifSpec + hs) + Tsig.OperatorSpec C)

/-- A step of the game as a step of the forger. -/
def ReductionM.lift {α : Type} (oa : OracleComp (unifSpec + hs) α) : ReductionM hs C α :=
  liftComp oa ((unifSpec + hs) + Tsig.OperatorSpec C)

/-- A request of the forger to the operators of the signing game. -/
def operatorQuery (request : Tsig.Request C) : ReductionM hs C (Tsig.OperatorSpec C request) :=
  query (spec := (unifSpec + hs) + Tsig.OperatorSpec C) (.inr request)

/-- The reduction forwards signing requests, replays saved tree answers and refuses corruption.
The simulator handles top sessions and records any second opening. -/
def topReductionImpl (data : Dealt C) (publicParam : PublicParam) :
    QueryImpl ((unifSpec + hs) + (Tsig.OperatorSpec C + TopSessionSpec C))
      (StateT Bool (ReductionM hs C)) := fun t =>
  match t with
  | .inl t => StateT.lift (query (spec := (unifSpec + hs) + Tsig.OperatorSpec C) (.inl t))
  | .inr (.inl (.corrupt _)) => pure none
  | .inr (.inl (.tree b)) => pure (data.bottom b)
  | .inr (.inl (.round1 i J leafIndex message)) =>
      StateT.lift (operatorQuery (.round1 i J leafIndex message))
  | .inr (.inl (.round2 i J leafIndex message parts)) =>
      StateT.lift (operatorQuery (.round2 i J leafIndex message parts))
  | .inr (.inr request) => StateT.mk fun bad => do
      let (answer, hit) ← ReductionM.lift (simulatedTopAnswer hash D data publicParam request)
      pure (answer, bad || hit)

/-- The run of the forger `topReduction` with the binding event. It corrupts the coalition, asks
the dealer for all bottom trees, samples the rows of the top keys, a randomizer value for each
top key whose bottom tree the dealer does not give and the pads, builds its top tree
(`forgerTop`), and runs `B` with the simulated top sessions. -/
def topReductionRun (B : TopForger hs C) (out : Tsig.PublicOutput) :
    ReductionM hs C (Tsig.Forgery × Bool) := do
  let corrupt ← C.parties.mapM fun i =>
    if i ∈ D.1 then operatorQuery (.corrupt i) else pure none
  let coalition : C.Party → Option (Tsig.Keys C) := fun i => corrupt.getD i.val none
  let trees ← (List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b => operatorQuery (.tree b)
  let bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest) :=
    fun b => trees.getD b.val none
  let first ← ReductionM.lift (liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _))
  let second ← ReductionM.lift (liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _))
  let spare ← ReductionM.lift (liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) → BitVec 128) : ProbComp _))
  let pads ← ReductionM.lift (liftM ($ᵗ (PadIndex C → BitVec 128) : ProbComp _))
  let publicParam := out.publicKey.publicParam
  let top ← ReductionM.lift (forgerTop hash publicParam out.top first second fun b =>
    match bottom b with
    | some answer => answer.2
    | none => Tsig.lanes2 (spare b))
  let data : Dealt C := ⟨coalition, bottom, top, fun p => Tsig.lanes2 (pads p)⟩
  (simulateQ (topReductionImpl hash D data publicParam)
    (B.main ⟨out.publicKey, top, coalition⟩)).run false

/-- **The signing forger** `topReduction` simulates the top tree and top sessions from the
coalition keys and the dealer's tree answers. -/
def topReduction (B : TopForger hs C) : Tsig.Adversary hs C where
  main out := Prod.fst <$> topReductionRun hash D B out

/-- **The binding game** detects a second opening of a top commitment in a simulated top
session. The simulator refuses that opening even when it passes the real commitment check. -/
def topBindingGame (B : TopForger hs C) : OracleComp (unifSpec + hs) Bool := do
  let (out, st) ← (Tsig.scheme C hash).keyGen
  let x ← ((simulateQ (QueryImpl.ofLift (unifSpec + hs) (GameM hs C) +
      Tsig.operatorOracle (Tsig.scheme C hash)) (topReductionRun hash D B out)).run st).run
  pure x.1.1.2

end Forger

end ThresholdLeanXmss.Dkg.TreeGeneration

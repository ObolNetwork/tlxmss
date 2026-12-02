module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.ReductionContract

/-!
# The distinguisher `D`

`D A` is the signing game of `ThresholdLeanXmss/Proofs/Game.lean` as a distinguisher of the
threshold-PRF experiment. `F`, a share and a key handover are queries to that experiment. Each
other part is the code of the scheme, namely `topTree`, `bottomOnce`, `signCodeword`, `verifyWith`
and `honestSignature`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open ThresholdLeanXmss.Tprf
open Tsig (Point Hash Keys Dealer SignerState PublicOutput OperatorSpec BottomTree)

variable {C : Committee}

/-! ## The operators with the share and the key handover as arguments -/

section Generic

variable {m : Type → Type} [Monad m]

/-- `Tsig.signRound2` with the share as an argument. -/
def signRound2With (hash : Hash C m) (share : Point → m Digest) (publicParam : PublicParam) (J : C.Quorum)
    (c : Digest) (e : UInt32) (message : Message) (parts : C.Party → Digest) :
    m (Option (Vector (Option Digest) V)) := do
  let some (_, x) ← Tsig.signCodeword hash publicParam c e message (Tsig.combine J parts) | return none
  let values ← ofFnInOrder V fun l =>
    if x[l].val < CHAIN_LENGTH - 1 then some <$> share (.chain .bottom e l x[l]) else pure none
  return some values

/-- `Tsig.answer` with the share `Eval'` and the key handover as arguments. The scheme and `D` are
two instances of it. -/
def answerWith (hash : Hash C m) (share : C.Party → C.Quorum → Point → Message → m Digest)
    (keys : C.Party → m (Keys C)) (st : SignerState C) :
    (request : Tsig.Request C) → m (OperatorSpec C request × SignerState C)
  | .corrupt i =>
      if C.t - 1 < (insert i st.corrupt).card then pure (none, st)
      else do
        let handed ← keys i
        pure (some handed, { st with corrupt := insert i st.corrupt })
  | .tree b => do
      let (tree, st) ← Tsig.bottomOnce hash st b
      match tree with
      | none => pure (none, st)
      | some tree => do
          let opened ← Tsig.F hash st.dealer.seeds (.randomizer .top (UInt32.ofNat b.val))
          pure (some (tree, opened), st)
  | .round1 i J leafIndex message =>
      if i ∈ st.corrupt ∨ i ∉ J.1 ∨ (st.bound leafIndex).any (· ≠ message) then pure (none, st) else do
        let part ← share i J (.randomizer .bottom leafIndex) message
        pure (some part, { st with bound := Function.update st.bound leafIndex (some message) })
  | .round2 i J leafIndex message parts =>
      if i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message then pure (none, st) else do
        let (tree, st) ← Tsig.bottomOnce hash st (Tsig.treeOf leafIndex)
        match tree with
        | none => pure (none, st)
        | some tree => do
            let own ← share i J (.randomizer .bottom leafIndex) message
            let values ← signRound2With hash (fun x => share i J x message) st.dealer.publicParam J
              tree.commitments[Tsig.keyOf leafIndex] leafIndex message (Function.update parts i own)
            pure (values, st)

end Generic

/-! ## The hash calls of the distinguisher -/

/-- A query of the distinguisher to the threshold-PRF experiment. -/
def askB (request : Tprf.Request C) : OracleComp (DistinguisherSpec C) (RequestSpec C request) :=
  liftM ((DistinguisherSpec C).query (.inr request))

/-- The seeds of the distinguisher. They hold no key. The first term has the mark `1`, and it
carries the one query `value` of `F`. -/
def valueSeeds (C : Committee) : C.Term → Seed :=
  fun T => if C.terms.head? = some T then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩

/-- The hash calls of the distinguisher. `H` is the random oracle. The PRF of the marked term is
`value`, and the PRF of each other term is zero, so `F hashD (valueSeeds C) x` is `value x`. The
distinguisher never calls a mask. -/
def hashD (C : Committee) : Hash C (OracleComp (DistinguisherSpec C)) where
  lanes input := liftM (lanesRom input)
  prf seed x := if seed = ⟨1, 0, 0, 0⟩ then askB (.value x) else pure ⟨0, 0⟩
  mask _ _ _ _ := pure ⟨0, 0⟩

/-- The share `Eval'` as one query `eval`. The guards of `answerWith` come first, so the
threshold-PRF experiment never refuses the query. -/
def shareD (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) : OracleComp (DistinguisherSpec C) Digest :=
  (fun (share : Option Digest) => share.getD ⟨0, 0⟩) <$> askB (.eval i J x ec)

/-- The key handover as one query `corrupt`, with the public parameter `P` of the dealer in the
answer. The threshold-PRF experiment gives the keys with no public parameter. -/
def keysD (publicParam : PublicParam) (i : C.Party) : OracleComp (DistinguisherSpec C) (Keys C) :=
  (fun (keys : Option (OperatorKeys C)) =>
    (keys.getD ⟨fun _ => ⟨0, 0, 0, 0⟩, fun _ => ⟨0, 0, 0, 0⟩⟩).withParam publicParam) <$> askB (.corrupt i)

/-! ## The distinguisher -/

/-- The operators of the distinguisher on each query, with the log of the game. -/
def operatorD (publicParam : PublicParam) : QueryImpl (OperatorSpec C)
    (StateT (SignerState C) (WriterT (QueryLog (OperatorSpec C)) (OracleComp (DistinguisherSpec C)))) :=
  fun request => StateT.mk fun st => WriterT.mk
    ((fun result => (result, [⟨request, result.1⟩])) <$>
      answerWith (hashD C) shareD (keysD publicParam) st request)

/-- A coin or a hash call of the adversary, as the same query of the distinguisher. The
threshold-PRF experiment counts the tagged ones. -/
def ownD : QueryImpl (unifSpec + HashSpec)
    (StateT (SignerState C) (WriterT (QueryLog (OperatorSpec C)) (OracleComp (DistinguisherSpec C)))) :=
  fun t => (liftM ((DistinguisherSpec C).query (.inl t)) : OracleComp (DistinguisherSpec C) _)

/-- The view of the adversary, namely the public outputs, its forgery and the log of its queries
to the operators. -/
structure View (C : Committee) where
  out : PublicOutput
  forgery : Tsig.Forgery
  log : QueryLog (OperatorSpec C)

/-- The run of the dealer and of the adversary with the operators. -/
structure DRun (C : Committee) where
  dealer : Dealer C
  forgery : Tsig.Forgery
  log : QueryLog (OperatorSpec C)

/-- The public outputs of a dealer, as `Tsig.scheme` gives them. -/
def dealerOut (dealer : Dealer C) : PublicOutput :=
  ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩

/-- The view of the adversary in a run. -/
def DRun.view (x : DRun C) : View C := ⟨dealerOut x.dealer, x.forgery, x.log⟩

/-- The dealer and the adversary with the operators, as `Tsig.game` runs them. -/
def runD (A : Tsig.Adversary HashSpec C) : OracleComp (DistinguisherSpec C) (DRun C) := do
  let publicParam ← (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (DistinguisherSpec C) _)
  let top ← Tsig.topTree (hashD C) (Tsig.lanes2 publicParam) (valueSeeds C)
  let dealer : Dealer C := ⟨Tsig.lanes2 publicParam, valueSeeds C, fun _ => ⟨0, 0, 0, 0⟩, top⟩
  let run : StateT (SignerState C) (WriterT (QueryLog (OperatorSpec C)) (OracleComp (DistinguisherSpec C))) Tsig.Forgery :=
    simulateQ (ownD (C := C) + operatorD (C := C) dealer.publicParam) (A.main (dealerOut dealer))
  let x ← (run.run ⟨dealer, ∅, fun _ => none, fun _ => none⟩).run
  pure ⟨dealer, x.1.1, x.2⟩

/-- The verification and the check of the canonical signature on the key of the dealer, as
`Tsig.checkForgery` does them. -/
def checkD (x : DRun C) : OracleComp (DistinguisherSpec C) Bool := do
  let verified ← verifyWith (hashD C).lanes (dealerOut x.dealer).publicKey x.forgery.message x.forgery.signature
  let fresh ← if (Tsig.signersAt x.log x.forgery.signature.leafIndex x.forgery.message).card < C.t then pure true else do
    let honest ← Tsig.honestSignature (hashD C) x.dealer x.forgery.signature.leafIndex x.forgery.message
    pure (decide (honest ≠ some x.forgery.signature))
  pure (verified && fresh)

/-- The distinguisher `D A`. It runs the dealer, the adversary with the operators, the
verification and the check of the canonical signature. -/
def D (A : Tsig.Adversary HashSpec C) : OracleComp (DistinguisherSpec C) Bool :=
  runD A >>= checkD

/-- `D A` with an event of the view and of the result of `checkD` as its output. So a statement for
each event is a statement on the joint law of the view and of the result. -/
def DWith (A : Tsig.Adversary HashSpec C) (event : View C → Bool → Bool) : OracleComp (DistinguisherSpec C) Bool :=
  runD A >>= fun x => event x.view <$> checkD x

/-! ## Checks -/

/-- `D A` is `DWith A` with the result of `checkD` as the event. -/
theorem D_eq_DWith (A : Tsig.Adversary HashSpec C) : D A = DWith A fun _ b => b := by
  simp [D, DWith]

end ThresholdLeanXmss.Reduction

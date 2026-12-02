module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Handlers

/-!
# Proofs: the lane of the commitments and the seeds of the staged signer

One random oracle with full output answers the commitments, the bases and the openings of seeds.
This file states the comparison of a hash-derived base with a programmed uniform base.
It also states the event and the bound of this lane.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (Lanes4 lanesBytes)

/-! ## The hash inputs of the seeds -/

/-- The input of the commitment of bottom key `e` to a seed, as `commitment` hashes it. -/
def commitmentInput (publicParam : PublicParam) (e : UInt32) (seed : Digest) : HashInput :=
  lanesBytes #[publicParam.lo, publicParam.hi, (commitmentAddress e).lo, (commitmentAddress e).hi,
    seed.lo, seed.hi, 0, 0]

/-- The input of the base `R_0` of key `e` of a layer, with a seed and the signed lanes. -/
def baseInput (publicParam : PublicParam) (layer : Layer) (e : UInt32) (seed : Digest)
    (suffix : Array UInt64) : HashInput :=
  lanesBytes (thInput publicParam (.rnd layer e) (seed.toArray ++ suffix))

/-! ## The run with a trace of the adversary -/

/-- A step of the adversary is a hash call or a request, each with its answer. -/
inductive Event
  | hash (input : HashInput) (output : HashOutput)
  | request (request : RequestA) (answer : Option AnswerA)

/-- The requests of a trace, with their answers, in order. -/
def Event.requests : List Event → QueryLog (SufCma.SigningSpec RequestA AnswerA)
  | [] => []
  | .hash _ _ :: rest => Event.requests rest
  | .request r a :: rest => ⟨r, a⟩ :: Event.requests rest

/-- The oracles of the adversary with the eager handler, with a trace of hash calls and requests. -/
def tracedImpl : QueryImpl ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec
    RequestA AnswerA)
    (StateT StateE (WriterT (List Event) (OracleComp (unifSpec + XmssSecurity.HashSpec))))
  | .inl (.inl n) => StateT.lift (WriterT.mk
      ((fun u => (u, [])) <$> (unifSpec + XmssSecurity.HashSpec).query (.inl n)))
  | .inl (.inr input) => StateT.lift (WriterT.mk
      ((fun output => (output, [.hash input output])) <$>
        (unifSpec + XmssSecurity.HashSpec).query (.inr input)))
  | .inr request => StateT.mk fun st => WriterT.mk
      ((fun result => (result, [.request request result.1])) <$> schemeEager.sign st request)

/-! ## The guesses of a seed -/

/-- A request before this point opened leaf index `e`. -/
def Opened (before : List Event) (e : UInt32) : Prop :=
  ∃ message answer, Event.request (.opening e message) (some answer) ∈ before

/-- A request before this point gave bottom tree `b`, with its top seed. -/
def TreeGiven (before : List Event) (b : Fin (2 ^ LAYER_HEIGHT)) : Prop :=
  ∃ data, Event.request (.tree b) (some (.tree data)) ∈ before

/-- A hash call of the adversary at a point of a seed that it did not see. -/
def SeedGuess (key : IdealKey) (publicKey : PublicKeyA) (trace : List Event) : Prop :=
  ∃ before input output after, trace = before ++ Event.hash input output :: after ∧
    -- The commitment of key `e` with its seed, before `e` was opened.
    ((∃ e : UInt32, input = commitmentInput publicKey.publicKey.publicParam e (key.seed .bottom e) ∧
        ¬ Opened before e) ∨
      -- The commitment of key `e` with another seed, whose answer is the public commitment.
      (∃ (e : UInt32) (seed : Digest), seed ≠ key.seed .bottom e ∧
        input = commitmentInput publicKey.publicKey.publicParam e seed ∧
        publicKey.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes output))) ∨
      -- The base of bottom key `e` with its seed, before `e` was opened.
      (∃ (e : UInt32) (suffix : Array UInt64),
        input = baseInput key.publicParam .bottom e (key.seed .bottom e) suffix ∧ ¬
            Opened before e) ∨
      -- The base of top key `b` with its top seed, before bottom tree `b` was given.
      (∃ (b : Fin (2 ^ LAYER_HEIGHT)) (suffix : Array UInt64),
        input = baseInput publicKey.publicKey.publicParam .top (UInt32.ofNat b.val)
          (key.seed .top (UInt32.ofNat b.val)) suffix ∧ ¬ TreeGiven before b))

/-! ## The event and the bound of the lane -/

/-- The eager game with a trace and the check of the forgery. -/
def laneRun
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA) :
    ProbComp (IdealKey × PublicKeyA × List Event × SufCma.Forgery Message AnswerA × Bool) :=
  SufCma.runIn (SufCma.randomOracleModel XmssSecurity.HashSpec) do
    let (publicKey, st) ← keyGenE
    let ((forgery, _), trace) ← ((simulateQ tracedImpl (adversary.main publicKey)).run st).run
    let won ← SufCma.checkForgery schemeEager publicKey (forgery, Event.requests trace)
    pure (st.key, publicKey, trace, forgery, won)

/-! ## Facts of the definitions -/

/-- The commitment of a seed hashes its commitment input. -/
theorem commitment_eq (publicParam : PublicParam) (e : UInt32) (seed : Digest) :
    (commitment Unforgeability.H publicParam e seed : OracleComp XmssSecurity.HashSpec Digest) =
      (fun output => halfOf 0 (ofOutputLanes output)) <$>
        HashSig.oracleHash (commitmentInput publicParam e seed) := by
  simp [commitment, commitmentInput, Unforgeability.H, Unforgeability.queryH, HashSig.queryLanes]

/-- The base `R_0` of the search of `find` hashes its base input. -/
theorem randomizerBase_eq (key : IdealKey) (layer : Layer) (e : UInt32) (suffix : Array UInt64) :
    (randomizerBase key.publicParam (key.prf Unforgeability.H) layer e suffix :
        OracleComp XmssSecurity.HashSpec Randomizer) =
      (fun output => halfOf 0 (ofOutputLanes output)) <$>
        HashSig.oracleHash (baseInput key.publicParam layer e (key.seed layer e) suffix) := by
  simp [randomizerBase, IdealKey.prf, baseInput, Unforgeability.H, Unforgeability.queryH,
    HashSig.queryLanes]

end LeanXmssStaged

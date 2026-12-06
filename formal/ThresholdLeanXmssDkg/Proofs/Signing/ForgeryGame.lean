module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Claim
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.ByteGames

/-!
# Security preservation with top signing sessions

The reduction follows Gurkan and others and uses the ceremony simulator of Goyal and Song,
Theorem 2. The game counts top sessions separately from ordinary signing requests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The signing oracle -/

/-- **A signing query** requests an ordinary operator answer, a top session answer or the
forgery test. -/
inductive SignQuery (C : Committee)
  | request (r : Tsig.Request C)
  | top (r : TopRequest C)
  | test (forgery : Tsig.Forgery)

/-- The answers of the signing oracle. -/
def SignSpec (C : Committee) : OracleSpec (SignQuery C)
  | .request r => Tsig.OperatorSpec C r
  | .top r => TopSessionSpec C r
  | .test _ => Bool

section Oracle

variable (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4) (D : Coalition C)

/-- An honest quorum operator answers for a held bottom tree using its root as the mask context.
It returns a randomizer part or checks the top commitment before producing chain parts. -/
def topRequestAnswer (pub : HeldPublic C) (st : SignState C) :
    (request : TopRequest C) → KeyM hs C (TopSessionSpec C request × SignState C)
  | .round1 i J b =>
      if i ∈ D.1 ∨ i ∉ J.1 ∨ (pub.publicParam i).isNone then pure (none, st) else do
        let (tree, st) ← signBottomOnce lanes D pub st b
        match tree with
        | none => pure (none, st)
        | some (tree, _) => do
            let part ← keyedEval i J (.randomizer .top (topKey b)) (rootMessage tree.root)
            pure (some part, st)
  | .round2 i J b parts =>
      if i ∈ D.1 ∨ i ∉ J.1 then pure (none, st) else
      match pub.publicParam i, heldTree D pub .top with
      | some publicParam, some top => do
          let (tree, st) ← signBottomOnce lanes D pub st b
          match tree with
          | none => pure (none, st)
          | some (tree, _) => do
              let values ← topSignRound2 (publicStepHash lanes)
                (fun x => keyedEval i J x (rootMessage tree.root))
                (topCodeword (publicStepHash lanes) publicParam (topKey b) tree.root) publicParam J i
                top b parts
              pure (values, st)
      | _, _ => pure (none, st)

/-- **The signing oracle** answers ordinary and top requests. Top requests release no operator
in the forgery test because the oracle omits them from its log. -/
def signAux : KeyedAux hs C where
  Query := SignQuery C
  spec := SignSpec C
  State := SignState C
  init := SignState.init
  answer pub st q := match q with
    | .request r => do
        let (answer, st) ← signRequestAnswer lanes D pub st r
        pure (answer, { st with log := st.log ++ [⟨r, answer⟩] })
    | .top r => topRequestAnswer lanes D pub st r
    | .test forgery => do
        let win ← signTest lanes D pub st forgery
        pure (win, st)

end Oracle

/-! ## The forger and its game -/

/-- **A forger against the system with the DKG.** `net` plays the static coalition on the network.
`main` starts the ceremonies, sends the requests of the forgery claim and of the top sessions to
the honest operators and gives a forgery. Both share one state. -/
structure DkgForger (hs : OracleSpec ι) (C : Committee) (E : Type) where
  net : NetAdversary hs C E
  main : OracleComp ((unifSpec + hs) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
    StateSpec net.State)) Tsig.Forgery

/-- A hash call of `main`. -/
def IsForgerHash (hs : OracleSpec ι) (C : Committee) (σ : Type) :
    ((unifSpec + hs) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
      StateSpec σ)).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- An ordinary operator request asks for corruption, a tree or a signing round. -/
def IsForgerRequest (hs : OracleSpec ι) (C : Committee) (σ : Type) :
    ((unifSpec + hs) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
      StateSpec σ)).Domain → Prop
  | .inr (.inl (.inr (.inl _))) => True
  | _ => False

/-- A request of `main` to the honest operators of a top session. -/
def IsForgerTop (hs : OracleSpec ι) (C : Committee) (σ : Type) :
    ((unifSpec + hs) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
      StateSpec σ)).Domain → Prop
  | .inr (.inl (.inr (.inr _))) => True
  | _ => False

/-- **The forger's hash budget** covers its network initialization, its network rounds and its
own signing-game queries. -/
def DkgForgerHashBounded (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
    (A : DkgForger hs C E) (q : ℕ) : Prop :=
  ∃ start step main : ℕ,
    start + ceremonyRounds C circuits settings ceremonies * step + main ≤ q ∧
    IsQueryBoundP A.net.start (IsNetHash hs) start ∧
    (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash hs) step) ∧
    IsQueryBoundP A.main (IsForgerHash hs C A.net.State) main

/-- The request budget `r` of a forger for the requests of the forgery claim, on every path. -/
def DkgForgerRequestBounded (A : DkgForger hs C E) (r : ℕ) : Prop :=
  IsQueryBoundP A.main (IsForgerRequest hs C A.net.State) r

/-- The budget `s` of a forger for the requests of the top sessions, on every path. -/
def DkgForgerTopBounded (A : DkgForger hs C E) (s : ℕ) : Prop :=
  IsQueryBoundP A.main (IsForgerTop hs C A.net.State) s

section Wrap

variable (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)

/-- The oracle `Aux` of the signing with top sessions on the hash calls `hash`. -/
abbrev signOracle : AuxOracle hs C := (signAux hash.lanes D).toAux hash

/-- The forger as an adversary of the ceremony game with `signAux`. -/
def DkgForger.toCeremony (A : DkgForger hs C E) : CeremonyAdversary hs C E (signOracle hash D) where
  net := A.net
  main := do
    let forgery ← simulateQ (fun t => match t with
      | .inl t => query
          (spec := (unifSpec + hs) + ((CeremonySpec C + (signOracle hash D).spec) + StateSpec A.net.State))
          (.inl t)
      | .inr (.inl (.inl tree)) => query
          (spec := (unifSpec + hs) + ((CeremonySpec C + (signOracle hash D).spec) + StateSpec A.net.State))
          (.inr (.inl (.inl tree)))
      | .inr (.inl (.inr (.inl r))) => query
          (spec := (unifSpec + hs) + ((CeremonySpec C + (signOracle hash D).spec) + StateSpec A.net.State))
          (.inr (.inl (.inr (.request r))))
      | .inr (.inl (.inr (.inr r))) => query
          (spec := (unifSpec + hs) + ((CeremonySpec C + (signOracle hash D).spec) + StateSpec A.net.State))
          (.inr (.inl (.inr (.top r))))
      | .inr (.inr t) => query
          (spec := (unifSpec + hs) + ((CeremonySpec C + (signOracle hash D).spec) + StateSpec A.net.State))
          (.inr (.inr t))) A.main
    query (spec := (unifSpec + hs) + ((CeremonySpec C + (signOracle hash D).spec) + StateSpec A.net.State))
      (.inr (.inl (.inr (.test forgery))))

end Wrap

/-- **The DKG forgery game** runs the ceremonies with the static coalition and gives the forger
access to ordinary and top signing requests through the auxiliary oracle. -/
def dkgForgeryGame (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
    (K : Constants C E) (circuits : RowCircuits) (settings : Settings) (D : Coalition C)
    (ceremonies : ℕ) (A : DkgForger hs C E) : OracleComp (unifSpec + hs) Bool :=
  ceremonyGame hash K circuits settings D ceremonies (A.toCeremony hash.toHash D)

/-! ## The forger `dkgReduction` -/

/-- The oracles of a forger with top sessions on bytes. -/
abbrev TopForgerSpec (C : Committee) := SetupSpec + (Tsig.OperatorSpec C + TopSessionSpec C)

/-- The monad of the forger `dkgReductionTop`. -/
abbrev TopTableM (C : Committee) := StateT (TableState C) (OracleComp (TopForgerSpec C))

/-- A step of the forger of the signing game as a step of a forger with top sessions. -/
def toTopForger : QueryImpl (ForgerSpec C) (OracleComp (TopForgerSpec C)) := fun t =>
  match t with
  | .inl t => liftM ((TopForgerSpec C).query (.inl t))
  | .inr r => liftM ((TopForgerSpec C).query (.inr (.inl r)))

/-- A computation of the forger of the signing game in the monad of `dkgReductionTop`. -/
def liftTable {α : Type} (x : TableM C α) : TopTableM C α :=
  StateT.mk fun s => simulateQ toTopForger (x.run s)

/-- A request of a top session to the operators of the top sessions. -/
def topCall (request : TopRequest C) : TopTableM C (TopSessionSpec C request) :=
  StateT.lift (liftM ((TopForgerSpec C).query (.inr (.inr request))))

section Forger

variable (w : ForgerWorld HashSpec C) (D : Coalition C) [Field E] [Algebra Bit E]
  (K : Constants C E) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- A request of a top session of the forger. It goes to the operators of the top sessions if the
emulated operator holds its keys, the top tree and bottom tree `b` (as `forgerSignRequest`). -/
def forgerTopRequest {σ : Type} (s : CeremonyState C σ Unit) :
    (request : TopRequest C) → TopTableM C (TopSessionSpec C request)
  | .round1 i J b =>
      if (s.held.public.publicParam i).isSome ∧ (heldParam D s.held.public).isSome ∧
        (heldTree D s.held.public .top).isSome ∧ (heldTree D s.held.public (.bottom b)).isSome then
        topCall (.round1 i J b)
      else pure none
  | .round2 i J b parts =>
      if (s.held.public.publicParam i).isSome ∧ (heldParam D s.held.public).isSome ∧
        (heldTree D s.held.public .top).isSome ∧ (heldTree D s.held.public (.bottom b)).isSome then
        topCall (.round2 i J b parts)
      else pure none

/-- The forger uses the signing game oracles and sends top requests to the top session
operators. -/
def forgerTopImpl (data : Dealt C) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (A : DkgForger HashSpec C E) :
    QueryImpl ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
        StateSpec A.net.State))
      (StateT (CeremonyState C A.net.State Unit) (TopTableM C)) := fun t =>
  match t with
  | .inl t => StateT.lift (liftTable (liftSetup (w.call true t)))
  | .inr (.inl (.inl tree)) => StateT.mk fun s =>
      liftTable (liftSetup ((forgerCeremonyRequest w D K circuits settings ceremonies data seeds keys
        (liftNet A.net) tree).run s))
  | .inr (.inl (.inr (.inl request))) => do
      let s ← get
      StateT.lift (liftTable (forgerSignRequest D data s request))
  | .inr (.inl (.inr (.inr request))) => do
      let s ← get
      StateT.lift (forgerTopRequest D s request)
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

/-- The emulated setup uses coalition keys for seed generation and its vote. Every simulated top
ceremony uses the given public top tree. -/
def forgerSetupTop (A : NetAdversary (StreamWorld HashSpec C) C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    SetupM C (Dealt C × (C.Term → Seed) × (C.Party → Option (Tsig.Keys C)) ×
      CeremonyState C A.State Unit) := do
  let data : Dealt C := ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩
  let state ← w.roles.adversary A.start
  let (state, keys) ← seedGenEmulation w D pub.publicKey.publicParam pub.coalition A state
  let (state, ok) ← voteRound w.roles D A state fun i =>
    (keys i).map fun _ => (w.emulatedHash D).voteSeed pub.publicKey.publicParam
  let held := committed ok keys
  pure (data, gameSeeds D held, held, ceremonySeedState D state keys ok ())

/-- The forger with top sessions for the static coalition `D` in world `w` (the reduction of Gurkan
and others, Lemma 4, with the simulator of Goyal and Song, Theorem 2, for each ceremony). It asks
`tree b` for each bottom tree, runs the emulated setup on the public top data, and runs the forger
of the adversary with the simulated ceremonies, the operators of the dealer and the operators of the
top sessions. -/
def dkgReductionTopIn (A : DkgForger HashSpec C E) : TopForger HashSpec C where
  main pub := (do
    let bottom ← liftTable (treePhase (C := C))
    let (data, seeds, keys, s) ← liftTable (liftSetup (forgerSetupTop w D (liftNet A.net) pub bottom))
    (simulateQ (forgerTopImpl w D K circuits settings ceremonies data seeds keys A) A.main).run' s).run'
      ⟨∅, ∅, ∅, [], []⟩

/-- The forger with top sessions in the world on bytes. -/
def dkgReductionTop (aes : Aes) (A : DkgForger HashSpec C E) : TopForger HashSpec C :=
  dkgReductionTopIn (byteWorld aes) D K circuits settings ceremonies A

/-- **The signing reduction** applies `topReduction` to the forger that simulates the DKG
ceremonies. -/
def dkgReduction (aes : Aes) (A : DkgForger HashSpec C E) : Tsig.Adversary HashSpec C :=
  topReduction (Tsig.romHash C) D (dkgReductionTop D K circuits settings ceremonies aes A)

end Forger

/-! ## The cost and the fixed errors -/

section Errors

variable (C) (E) [Field E] [Fintype E] (circuits : RowCircuits) (settings : Settings)
  (ceremonies : ℕ)

/-- An upper bound on the hash calls of `topReduction` on one top request. It computes the parts
of the coalition at most two times at the randomizer point and one time at each of the `V` chain
points (at most `termCount C` PRF calls and `n^2` masks at each point), two commitments and one
message digest. The cost clause of `DkgSecurityPreservation` charges it for each top request only. -/
def topRequestCalls : ℕ := (V + 2) * (termCount C + C.n ^ 2) + 3

/-- **The ideal seed error** accounts for commitment collisions, late openings, hidden seed
queries on either side of the seed change, collisions of honest seed parts and failed bottom
tree searches. -/
def idealSeedError (C : Committee) (q : ℕ) : ℝ :=
  ((q ^ 2 + 4 * (q + C.n ^ 2) * (1 + termCount C + 2 * C.n ^ 2) + 2 * seedGenSecrets C ^ 2 : ℕ) :
      ℝ) / 2 ^ 257 +
    2 ^ LAYER_HEIGHT * searchFailure

/-- The ceremony and real stream key bounds include the honest signing calls.
The seed coupling counts the forger's own hash calls, and the top session uses
the hash budget of `dkgReductionTop`. -/
def dkgPreservationError (q r s : ℕ) : ℝ :=
  ceremonyIdealError C E circuits settings ceremonies (signBudget C q (r + s)) +
    keyHitError C (signBudget C q (r + s)) +
    idealSeedError C q +
    topSessionError C (q + ceremonies * genReductionCalls C)

end Errors

/-- A signing request of a forger with top sessions to the operators of the forgery claim (round 1
or round 2). Its tree requests and corruptions give no request of `topReduction`. -/
def IsTopForgerSignRequest (hs : OracleSpec ι) (C : Committee) :
    ((unifSpec + hs) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain → Prop
  | .inr (.inl (.round1 ..)) => True
  | .inr (.inl (.round2 ..)) => True
  | _ => False

/-- A request of a forger with top sessions to the operators of the top sessions. -/
def IsTopForgerTop (hs : OracleSpec ι) (C : Committee) :
    ((unifSpec + hs) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

/-! ## The claim -/

section Claim

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The stream advantage of the real ceremony game. -/
def streamTerms (D : Coalition C) (A : DkgForger HashSpec C E) : ℝ :=
  streamAdvantage aes (romHash C aes) (baseCache Th) D
    (fun h => ceremonyGame h K circuits settings D ceremonies
      (A.toCeremony (romHash C aes).toHash D).liftStreams)

end Claim

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

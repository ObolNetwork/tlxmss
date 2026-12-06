module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Statements

/-!
# Game hops for ceremony emulation

Replace the runs and then their hidden seeds. The auxiliary oracle can use the keys through PRF
and mask queries as in PRAWNS.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The game with the emulated sessions on shadow seeds -/

section Shadow

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)

/-- After real seed generation, operators retain their keys. Each ceremony runs on shadow keys
with fresh hidden term seeds and honest pair keys. The dealer uses the held seeds. -/
def shadowGameRun {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → F.Request →
      OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) := do
  let (state, keys, ok) ← seedPhase hash D A.net
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let shadow : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (hiddenKeys D fresh pairs i)
  (simulateQ (mpcImpl publicRoles hash mode D sessions
    (program (gameSeeds D (committed ok keys)) (gameSeeds D (committed ok shadow))
      (committed ok shadow))
    noMonitor A) A.main).run (seedGenState D state keys ok X.init)

/-- **Game on shadow seeds.** Each emulated ceremony opens the tree on the held seeds. The
auxiliary oracle reads the held keys as in the real game. -/
def mpcShadowGame {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    OracleComp (unifSpec + hs) Bool :=
  (·.1) <$> shadowGameRun hash F mode D sessions A
    (emulatedSessionParties F hash K mode D)

end Shadow

section Hops

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

/-! ## The claims on the byte oracle -/

omit [DecidableEq E] in
/-- `ceremonyCorrectness` on the byte oracle, with the stream gap of the game. -/
theorem MpcCorrectnessHidden.byte
    (correct : MpcCorrectnessHidden F aes Th K mode sessions) (sep : F.Separated)
    (operators : C.n ≤ 32) (D : Coalition C)
    (X : MpcAux HashSpec F) (A : MpcAdversary HashSpec F E X) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q) :
    accepts (baseCache Th) (mpcFaultGame F (romHash C aes) K mode D sessions A) ≤
      mpcCorrectnessError F E sessions q +
        streamGap (baseCache Th)
          (mpcFaultGame F (romHash C aes) K mode D sessions A)
          (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode D sessions
            A.liftStreams) := by
  have h := correct sep operators D X A q budget
  have h' := le_abs_self
    (accepts (baseCache Th) (mpcFaultGame F (romHash C aes) K mode D sessions A) -
      streamAccepts (baseCache Th)
        (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode D sessions
          A.liftStreams))
  unfold streamGap
  linarith

end Hops

/-! ## An oracle `Aux` that reads the keys as keys only -/

/-- An auxiliary query reads a term PRF value or a mask under a pair key, as in the key access of
`Eval'` in PRAWNS, Section 5.1. -/
inductive KeyCall (C : Committee)
  | prf (i : C.Party) (T : C.Term) (x : Tsig.Point)
  | mask (i j : C.Party) (x : Tsig.Point) (message : Message) (J : C.Quorum)

/-- The answers of the key calls. -/
abbrev KeySpec (C : Committee) : OracleSpec (KeyCall C) := fun _ => Digest

/-- Without a key query the auxiliary oracle sees the public parameters and the kept session
outputs. -/
structure SessionHeldPublic (F : MpcFamily C) where
  publicParam : C.Party → Option PublicParam
  kept : List (F.Request × (C.Party → Option F.Out))

/-- The public part of the held state. -/
def SessionHeld.public {F : MpcFamily C} (held : SessionHeld F) : SessionHeldPublic F :=
  ⟨fun i => (held.keys i).map (·.publicParam), held.kept⟩

/-- **Keyed auxiliary oracle.** The oracle reads term seeds and pair keys only through key
queries. -/
structure KeyedAux (hs : OracleSpec ι) (F : MpcFamily C) where
  Query : Type
  spec : OracleSpec Query
  State : Type
  init : State
  answer : SessionHeldPublic F → State → (x : Query) →
    OracleComp ((unifSpec + hs) + KeySpec C) (spec x × State)

/-- The key calls on the held keys, with the hash calls `hash`. An operator with no keys answers
zero. -/
def keyImpl {F : MpcFamily C} (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : SessionHeld F) :
    QueryImpl ((unifSpec + hs) + KeySpec C) (OracleComp (unifSpec + hs)) := fun t =>
  match t with
  | .inl t => liftM ((unifSpec + hs).query t)
  | .inr (.prf i T x) =>
      match held.keys i with
      | some keys => hash.prf (keys.seed T) x
      | none => pure ⟨0, 0⟩
  | .inr (.mask i j x message J) =>
      match held.keys i with
      | some keys => hash.mask (keys.pairKey j) x message J
      | none => pure ⟨0, 0⟩

/-- The oracle `Aux` of a keyed oracle, with the hash calls `hash`. -/
@[reducible] def KeyedAux.toAux {F : MpcFamily C} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (X : KeyedAux hs F) : MpcAux hs F where
  Query := X.Query
  spec := X.spec
  State := X.State
  init := X.init
  answer held state x := simulateQ (keyImpl hash held) (X.answer held.public state x)

end ThresholdLeanXmss.Mpc

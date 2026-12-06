module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Statements

/-!
# Key queries in the ceremony game

The auxiliary oracle implements the PRF and mask calls of PRAWNS `Eval'` on the keys held by the
operators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## An oracle `Aux` that reads the keys as keys only -/

/-- **A key query** asks an operator for a PRF value under its term seed or a mask under its
pair key, as in PRAWNS `Eval'`. -/
inductive KeyCall (C : Committee)
  | prf (i : C.Party) (T : C.Term) (x : Tsig.Point)
  | mask (i j : C.Party) (x : Tsig.Point) (message : Message) (J : C.Quorum)

/-- The answers of the key calls. -/
abbrev KeySpec (C : Committee) : OracleSpec (KeyCall C) := fun _ => Digest

/-- **The public held state** contains the operators' parameters and their kept ceremony
outputs. -/
structure HeldPublic (C : Committee) where
  publicParam : C.Party → Option PublicParam
  kept : List (Tree × (C.Party → Option GenTree))

/-- The public part of the held state. -/
def Held.public (held : Held C) : HeldPublic C :=
  ⟨fun i => (held.keys i).map (·.publicParam), held.kept⟩

/-- An oracle `Aux` that reads the seeds and the pair keys only by key calls. -/
structure KeyedAux (hs : OracleSpec ι) (C : Committee) where
  Query : Type
  spec : OracleSpec Query
  State : Type
  init : State
  answer : HeldPublic C → State → (x : Query) →
    OracleComp ((unifSpec + hs) + KeySpec C) (spec x × State)

/-- The key calls on the held keys, with the hash calls `hash`. An operator with no keys answers
zero. -/
def keyImpl (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C) :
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
@[reducible] def KeyedAux.toAux (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (X : KeyedAux hs C) : AuxOracle hs C where
  Query := X.Query
  spec := X.spec
  State := X.State
  init := X.init
  answer held state x := simulateQ (keyImpl hash held) (X.answer held.public state x)

section

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-- PRAWNS `Eval'` computes a quorum operator's part through key queries, with the message as
the mask context. -/
def keyedEval (i : C.Party) (J : C.Quorum) (x : Tsig.Point) (message : Message) :
    OracleComp ((unifSpec + hs) + KeySpec C) Digest := do
  let terms ← (C.terms.filter (· ∈ Tsig.L J i)).mapM fun T =>
    (liftM (((unifSpec + hs) + KeySpec C).query (.inr (.prf i T x))) :
      OracleComp ((unifSpec + hs) + KeySpec C) Digest)
  let masks ← (C.parties.filter fun j => j ∈ J.1 ∧ j ≠ i).mapM fun j =>
    (liftM (((unifSpec + hs) + KeySpec C).query (.inr (.mask i j x message J))) :
      OracleComp ((unifSpec + hs) + KeySpec C) Digest)
  return (terms ++ masks).foldl Tsig.xor ⟨0, 0⟩

/-- The key calls of `keyedEval` on the held keys give `Eval'` of the signing library on the keys
of the operator. -/
theorem simulateQ_keyedEval (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C)
    (i : C.Party) (keys : Tsig.Keys C) (h : held.keys i = some keys) (J : C.Quorum)
    (x : Tsig.Point) (message : Message) :
    simulateQ (keyImpl hash held) (keyedEval i J x message) =
      Tsig.eval hash keys i J x message := by
  unfold keyedEval Tsig.eval
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_list_mapM, simulateQ_spec_query, keyImpl, h]

end

end ThresholdLeanXmss.Dkg.TreeGeneration

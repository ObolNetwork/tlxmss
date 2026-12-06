module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Ideal

/-!
# The signing as an oracle `Aux`

The honest operators of the signing of the forgery claim as a keyed oracle `Aux` for a static
coalition.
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

/-- **The keyed oracle monad** supports coins, hash queries and key queries. -/
abbrev KeyM (hs : OracleSpec ι) (C : Committee) := OracleComp ((unifSpec + hs) + KeySpec C)

/-- A step of the game in the monad of a keyed oracle. -/
def KeyM.lift {α : Type} (oa : OracleComp (unifSpec + hs) α) : KeyM hs C α :=
  liftComp oa ((unifSpec + hs) + KeySpec C)

/-- The PRF value of term `T` at `x` under the seed of operator `i`. -/
def keyPrf (i : C.Party) (T : C.Term) (x : Tsig.Point) : KeyM hs C Digest :=
  query (spec := (unifSpec + hs) + KeySpec C) (.inr (.prf i T x))

/-- The first honest holder of term `T` with keys. -/
def honestHolder (D : Coalition C) (pub : HeldPublic C) (T : C.Term) : Option C.Party :=
  C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1 ∧ (pub.publicParam i).isSome

/-- For each term, the first honest holder supplies its PRF value to the sum. A term without an
honest holder contributes zero. -/
def keyF (D : Coalition C) (pub : HeldPublic C) (x : Tsig.Point) : KeyM hs C Digest := do
  let terms ← C.terms.mapM fun T => match honestHolder D pub T with
    | some i => keyPrf i T x
    | none => pure ⟨0, 0⟩
  return terms.foldl Tsig.xor ⟨0, 0⟩

/-- The key derivation of leanXMSS from a PRF `F` given as a function (as `Tsig.thresholdPrf`). -/
def prfFrom {m : Type → Type} [Monad m] (lanes : Array UInt64 → m Lanes4)
    (F : Tsig.Point → m Digest) : SeedPrf m
  | _, .prf layer e j, _ => do
      let first ← F (.chain layer e ⟨2 * j.val, by have := j.isLt; simp only [V] at *; omega⟩
        ⟨0, by decide⟩)
      let second ← F (.chain layer e ⟨2 * j.val + 1, by have := j.isLt; simp only [V] at *; omega⟩
        ⟨0, by decide⟩)
      return ⟨first.lo, first.hi, second.lo, second.hi⟩
  | publicParam, .rnd layer e, suffix => do
      let opened ← F (.randomizer layer e)
      lanes (thInput publicParam (.rnd layer e) (opened.toArray ++ suffix))
  | _, _, _ => pure ⟨0, 0, 0, 0⟩

/-- `Tsig.thresholdPrf` is `prfFrom` with `F` of the seeds. -/
theorem thresholdPrf_eq_prfFrom {m : Type → Type} [Monad m] (hash : Tsig.Hash C m)
    (seeds : C.Term → Seed) :
    Tsig.thresholdPrf hash seeds = prfFrom hash.lanes (Tsig.F hash seeds) := by
  funext publicParam address suffix
  cases address <;> rfl

/-- The threshold signature at the top layer from a PRF `F` given as a function (as
`topLayerSign`). -/
def topSignFrom {m : Type → Type} [Monad m] (lanes : Array UInt64 → m Lanes4)
    (F : Tsig.Point → m Digest) (publicParam : PublicParam) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (root : Digest) : m (Option (Randomizer × Vector Digest V)) := do
  let e := topKey b
  let ρ ← F (.randomizer .top e)
  let address := Tsig.tweak 7 1 (layerHi .top 0) e
  let c := halfOf 0 (← lanes #[publicParam.lo, publicParam.hi, address.lo, address.hi, ρ.lo, ρ.hi,
    0, 0])
  if c ≠ top.commitments[b] then return none
  let base := halfOf 0 (← lanes (thInput publicParam (.rnd .top e) (ρ.toArray ++ root.toArray)))
  let some (randomizer, x) ← Internal.findCodeword lanes publicParam .top e root.toArray base 0
      MAX_RANDOMIZER_TRIALS | return none
  let opened ← ofFnInOrder V fun l => F (.chain .top e l x[l])
  return some (randomizer, Vector.ofFn fun l => Tsig.unmask top.cpk[b][l] x[l] opened[l])

/-! ## The held trees -/

/-- For each tree, the operators keep the first honest output across ceremonies. This fixes the
bottom root that its top key can sign. -/
def heldTree (D : Coalition C) (pub : HeldPublic C) (tree : Tree) : Option GenTree :=
  (pub.kept.reverse.findSome? fun r =>
    if r.1 = tree then
      (C.parties.find? fun i => i ∉ D.1 ∧ (r.2 i).isSome).bind r.2
    else none)

/-- The parameter `P` of the first honest operator with keys. -/
def heldParam (D : Coalition C) (pub : HeldPublic C) : Option PublicParam :=
  (C.parties.find? fun i => i ∉ D.1 ∧ (pub.publicParam i).isSome).bind pub.publicParam

/-! ## The oracle -/

/-- **The signing state** holds the message lock per leaf, the first bottom tree result with its
top signature, and the request log. -/
structure SignState (C : Committee) where
  bound : LeafIndex → Option Message
  trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option (Tsig.BottomTree × Digest))
  log : QueryLog (Tsig.OperatorSpec C)

/-- The state before the first request. -/
def SignState.init : SignState C := ⟨fun _ => none, fun _ => none, []⟩

/-- Public signing steps use the lane hash. Secret PRF and mask evaluations go through the keyed
oracle. -/
def publicStepHash (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4) :
    Tsig.Hash C (KeyM hs C) :=
  ⟨fun x => KeyM.lift (lanes x), fun _ _ => pure ⟨0, 0⟩, fun _ _ _ _ => pure ⟨0, 0⟩⟩

/-- The operator combines its own randomizer part with the received parts, checks the codeword
and returns its chain parts. -/
def keyedRound2 (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4) (i : C.Party)
    (J : C.Quorum) (publicParam : PublicParam) (c : Digest) (leafIndex : LeafIndex)
    (message : Message) (parts : C.Party → Digest) :
    KeyM hs C (Option (Vector (Option Digest) V)) := do
  let own ← keyedEval i J (.randomizer .bottom leafIndex) message
  let some (_, x) ← Tsig.signCodeword (publicStepHash lanes) publicParam c leafIndex message
      (Tsig.combine J (Function.update parts i own)) | return none
  let values ← ofFnInOrder V fun l =>
    if x[l].val < CHAIN_LENGTH - 1 then
      some <$> keyedEval i J (.chain .bottom leafIndex l x[l]) message
    else pure none
  return some values

section Oracle

variable (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4) (D : Coalition C)

/-- Bottom tree `b` with its top signature and the opened randomizer value `ρ` of its top key,
built at the first request after a held top tree and a held bottom tree `b`, and reused after it.
The honest operators sign the root of the held bottom tree under top key `b` at the top layer,
one time, also when the search fails. -/
def signBottomOnce (pub : HeldPublic C) (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    KeyM hs C (Option (Tsig.BottomTree × Digest) × SignState C) :=
  match st.trees b with
  | some tree => pure (tree, st)
  | none => match heldParam D pub, heldTree D pub .top, heldTree D pub (.bottom b) with
    | some publicParam, some top, some gen => do
        let signature ← topSignFrom (fun x => KeyM.lift (lanes x)) (keyF D pub) publicParam
          top b gen.root
        let tree ← match signature with
          | some (randomizer, chainValues) => do
              let ρ ← keyF D pub (.randomizer .top (topKey b))
              let path ← Tsig.treePath (publicStepHash lanes) publicParam .top top.ends b.val
              pure (some (gen.toBottom ⟨randomizer, chainValues, path⟩, ρ))
          | none => pure none
        pure (tree, { st with trees := Function.update st.trees b (some tree) })
    | _, _, _ => pure (none, st)

/-- The static signing oracle refuses corruption because the forgery test already counts the
coalition as released. -/
def signRequestAnswer (pub : HeldPublic C) (st : SignState C) :
    (request : Tsig.Request C) → KeyM hs C (Tsig.OperatorSpec C request × SignState C)
  | .corrupt _ => pure (none, st)
  | .tree b => signBottomOnce lanes D pub st b
  | .round1 i J leafIndex message =>
      if i ∈ D.1 ∨ i ∉ J.1 ∨ (pub.publicParam i).isNone ∨ (st.bound leafIndex).any (· ≠ message)
      then pure (none, st) else do
        let part ← keyedEval i J (.randomizer .bottom leafIndex) message
        pure (some part, { st with bound := Function.update st.bound leafIndex (some message) })
  | .round2 i J leafIndex message parts =>
      if i ∈ D.1 ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message then pure (none, st) else
      match pub.publicParam i with
      | none => pure (none, st)
      | some publicParam => do
        let (tree, st) ← signBottomOnce lanes D pub st (Tsig.treeOf leafIndex)
        match tree with
        | none => pure (none, st)
        | some (tree, _) => do
            let values ← keyedRound2 lanes i J publicParam tree.commitments[Tsig.keyOf leafIndex]
              leafIndex message parts
            pure (values, st)

/-- The released operators are the coalition and each operator whose second-round answer appears
in the log for that leaf and message. -/
def releasedAt (st : SignState C) (leafIndex : LeafIndex) (message : Message) : Finset C.Party :=
  D.1 ∪ Tsig.signersAt st.log leafIndex message

/-- The test requires a held top tree, keys and a verified forgery. It accepts if fewer than the
threshold are released or if the forgery differs from the honest signature. -/
def signTest (pub : HeldPublic C) (st : SignState C) (forgery : Tsig.Forgery) : KeyM hs C Bool :=
  match heldParam D pub, heldTree D pub .top with
  | some publicParam, some top => do
      let verified ← KeyM.lift (verifyWith lanes ⟨top.root, publicParam⟩ forgery.message
        forgery.signature)
      let leafIndex := forgery.signature.leafIndex
      if (releasedAt D st leafIndex forgery.message).card < C.t then pure verified else do
        let (tree, _) ← signBottomOnce lanes D pub st (Tsig.treeOf leafIndex)
        match tree with
        | none => pure verified
        | some (tree, _) => do
            let ots ← otsSign (fun x => KeyM.lift (lanes x)) publicParam
              (prfFrom (fun x => KeyM.lift (lanes x)) (keyF D pub)) .bottom leafIndex
              forgery.message.toArray
            match ots with
            | none => pure verified
            | some (randomizer, chainValues) => do
                let path ← Tsig.treePath (publicStepHash lanes) publicParam .bottom tree.ends
                  leafIndex.toNat
                let honest : Signature :=
                  ⟨leafIndex, ⟨randomizer, chainValues, path⟩, tree.topSignature⟩
                pure (verified && decide (honest ≠ forgery.signature))
  | _, _ => pure false

end Oracle

end ThresholdLeanXmss.Dkg.TreeGeneration

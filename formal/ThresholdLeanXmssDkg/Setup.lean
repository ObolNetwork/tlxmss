module

public import ThresholdLeanXmssDkg.Network

/-!
# The DKG: the setups with commit, reveal and echo

The seed generation gives each operator `P`, its seeds and its pair keys.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-- The parts that one operator samples in a setup, namely its part of `P`, one part for each term
and one part for each other operator. -/
structure Parts (C : Committee) where
  parameter : Seed
  term : C.Term → Seed
  pair : C.Party → Seed

def sampleParts : ProbComp (Parts C) := do
  let parameter ← $ᵗ BitVec 256
  let term ← $ᵗ (C.Term → BitVec 256)
  let pair ← $ᵗ (C.Party → BitVec 256)
  pure ⟨Tsig.lanes4 parameter, fun T => Tsig.lanes4 (term T), fun j => Tsig.lanes4 (pair j)⟩

/-- The terms that operators `i` and `j` both hold. -/
def sharedTerms (i j : C.Party) : List C.Term := C.terms.filter fun T => i ∈ C.holders T ∧ j ∈
    C.holders T

/-- The reveal from `i` to `j`, namely the part of `P` in the seed generation, the parts of the
shared terms and the part for `j`. -/
def revealTo (phase : Phase) (c : Parts C) (i j : C.Party) : List Seed :=
  (if phase = .seedGen then [c.parameter] else []) ++ (sharedTerms i j).map c.term ++ [c.pair j]

/-- The parts that `j` revealed to `i`. -/
def readReveal (phase : Phase) (reveal : List Seed) (i j : C.Party) : Parts C :=
  let offset := if phase = .seedGen then 1 else 0
  { parameter := reveal.getD 0 zeroSeed
    term := fun T => reveal.getD (offset + (sharedTerms j i).idxOf T) zeroSeed
    pair := fun _ => reveal.getD (offset + (sharedTerms j i).length) zeroSeed }

variable (hash : Hash C (OracleComp (unifSpec + hs)))

/-- The keys that operator `i` derives from the parts `view j` of each operator `j`.
Only the seed generation derives `P`. -/
def deriveKeys (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    OracleComp (unifSpec + hs) (Seed × (C.Term → Seed) × (C.Party → Seed)) := do
  let parameter ← if phase = .seedGen then
    hash.derive phase .parameter (C.parties.map fun j => (view j).parameter) else pure zeroSeed
  let term ← C.terms.mapM fun T => if i ∈ C.holders T then
    hash.derive phase .term ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T)
    else pure zeroSeed
  let pair ← C.parties.mapM fun j => if h : j = i then pure zeroSeed else
    let p := C.pairOf i j (Ne.symm h)
    hash.derive phase .pair [(view p.1.1).pair p.1.2, (view p.1.2).pair p.1.1]
  pure (parameter, fun T => term.getD (C.terms.idxOf T) zeroSeed, fun j => pair.getD j.val zeroSeed)

/-- A setup with commit, reveal and echo (the note, Section 2.1).
Each commitment names its sender and its receiver (CF01, Section 2.2.1).
An operator aborts unless each reveal and each echo matches. -/
def commitRevealEcho (phase : Phase) (i : C.Party) (own : Parts C) :
    PartyM hs C E G (Seed × (C.Term → Seed) × (C.Party → Seed)) := do
  let commitments ← localStep (C.parties.mapM fun j => hash.commit phase i j
      (revealTo phase own i j))
  let committed ← exchange fun j => if j = i then none else some
      (.hashes [commitments.getD j.val zeroSeed])
  let revealed ← exchange fun j => if j = i then none else some (.hashes (revealTo phase own i j))
  let opens ← localStep (C.parties.mapM fun j => hash.commit phase j i (Msg.hashesOf (revealed j)))
  require (∀ j, j ≠ i → (Msg.hashesOf (revealed j)).length = (revealTo phase own j i).length ∧
    [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j))
  let view := fun j => if j = i then own else readReveal phase (Msg.hashesOf (revealed j)) i j
  let keys ← localStep (deriveKeys hash phase i view)
  let shared ← localStep (C.parties.mapM fun j => hash.sharedKeys phase
      ((sharedTerms i j).map keys.2.1))
  let echo := fun j => (if phase = .seedGen then [keys.1] else []) ++ [shared.getD j.val zeroSeed]
  let received ← exchange fun j => if j = i then none else some (.hashes (echo j))
  require (∀ j, j ≠ i → Msg.hashesOf (received j) = echo j)
  pure keys

/-- The seed generation of operator `i` gives `P`, its seeds and its pair keys. -/
def seedGenWith (i : C.Party) (own : Parts C) : PartyM hs C E G (Tsig.Keys C) := do
  let (parameter, seed, pairKey) ← commitRevealEcho hash .seedGen i own
  pure ⟨halfOf 0 parameter, seed, pairKey⟩

def seedGen (i : C.Party) : PartyM hs C E G (Tsig.Keys C) := do
  seedGenWith hash i (← localStep (liftComp sampleParts _))

end ThresholdLeanXmss.Dkg

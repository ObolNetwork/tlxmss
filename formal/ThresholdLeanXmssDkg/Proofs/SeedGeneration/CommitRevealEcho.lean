module

public import ThresholdLeanXmssDkg.Proofs.NetworkExecution

/-!
# Commit, reveal and echo in seed generation

Each honest operator checks the openings, derives its keys and checks the echoes.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmss.Dkg

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

section Setup

variable (hash : Hash C (OracleComp (unifSpec + hs)))

/-- The commitments of operator `i`. -/
def commitQueries (phase : Phase) (i : C.Party) (own : Parts C) :
    OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => hash.commit phase i j (revealTo phase own i j)

/-- The commit message of operator `i`. -/
def commitOutbox (i : C.Party) (commitments : List Seed) : Mail C E :=
  fun j => if j = i then none else some (.hashes [commitments.getD j.val zeroSeed])

/-- The reveal message of operator `i`. -/
def revealOutbox (phase : Phase) (i : C.Party) (own : Parts C) : Mail C E :=
  fun j => if j = i then none else some (.hashes (revealTo phase own i j))

/-- The commitments that operator `i` opens. -/
def openQueries (phase : Phase) (i : C.Party) (revealed : Mail C E) :
    OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => hash.commit phase j i (Msg.hashesOf (revealed j))

/-- An opening passes if its length matches the expected reveal and its hash matches the
commitment. -/
def openCheck (phase : Phase) (i : C.Party) (own : Parts C) (committed revealed : Mail C E)
    (opens : List Seed) : Prop :=
  ∀ j, j ≠ i → (Msg.hashesOf (revealed j)).length = (revealTo phase own j i).length ∧
    [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j)

/-- The view of operator `i`. -/
def setupView (phase : Phase) (i : C.Party) (own : Parts C) (revealed : Mail C E) :
    C.Party → Parts C :=
  fun j => if j = i then own else readReveal phase (Msg.hashesOf (revealed j)) i j

/-- The hashes of the shared keys of operator `i`. -/
def sharedQueries (phase : Phase) (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => hash.sharedKeys phase ((sharedTerms i j).map keys.2.1)

/-- The echo of operator `i` to `j`. -/
def echoOf (phase : Phase) (keys : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) (j : C.Party) : List Seed :=
  (if phase = .seedGen then [keys.1] else []) ++ [shared.getD j.val zeroSeed]

/-- The echo message of operator `i`. -/
def echoOutbox (phase : Phase) (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) : Mail C E :=
  fun j => if j = i then none else some (.hashes (echoOf phase keys shared j))

/-- Each received echo must match the expected shared-key hash and, in seed generation, the
expected parameter. -/
def echoCheck (phase : Phase) (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) (received : Mail C E) : Prop :=
  ∀ j, j ≠ i → Msg.hashesOf (received j) = echoOf phase keys shared j

private theorem commitRevealEcho_eq (phase : Phase) (i : C.Party) (own : Parts C) :
    (commitRevealEcho hash phase i own : PartyM hs C E G _) = (do
      let commitments ← localStep (commitQueries hash phase i own)
      let committed ← exchange (commitOutbox i commitments)
      let revealed ← exchange (revealOutbox phase i own)
      let opens ← localStep (openQueries hash phase i revealed)
      require (openCheck phase i own committed revealed opens)
      let keys ← localStep (deriveKeys hash phase i (setupView phase i own revealed))
      let shared ← localStep (sharedQueries hash phase i keys)
      let received ← exchange (echoOutbox phase i keys shared)
      require (echoCheck phase i keys shared received)
      pure keys) := rfl

/-- A setup after the reveal round. -/
def setupRest (phase : Phase) (i : C.Party) (own : Parts C) (committed revealed : Mail C E) :
    PartyM hs C E G (Seed × (C.Term → Seed) × (C.Party → Seed)) := do
  let opens ← localStep (openQueries hash phase i revealed)
  require (openCheck phase i own committed revealed opens)
  let keys ← localStep (deriveKeys hash phase i (setupView phase i own revealed))
  let shared ← localStep (sharedQueries hash phase i keys)
  let received ← exchange (echoOutbox phase i keys shared)
  require (echoCheck phase i keys shared received)
  pure keys

/-- The operator hashes its reveals and waits for the commit messages. -/
theorem advance_setup_start {α : Type} (phase : Phase) (i : C.Party) (own : Parts C)
    (f : Seed × (C.Term → Seed) × (C.Party → Seed) → PartyM hs C E G α) :
    advance (commitRevealEcho hash phase i own >>= f).run =
      commitQueries hash phase i own >>= fun commitments =>
        pure (.wait (commitOutbox i commitments) (exchangeResume fun committed =>
          exchange (revealOutbox phase i own) >>= fun revealed =>
            setupRest hash phase i own committed revealed >>= f)) := by
  rw [commitRevealEcho_eq]
  simp only [bind_assoc]
  rw [advance_localStep_bind]
  refine bind_congr fun commitments => ?_
  rw [advance_exchange_bind]
  simp only [setupRest, bind_assoc]

/-- The operator sends its reveal and waits for the reveal messages. -/
theorem advance_setup_reveal {α : Type} (phase : Phase) (i : C.Party) (own : Parts C)
    (g : Mail C E → PartyM hs C E G α) :
    advance (exchange (revealOutbox phase i own) >>= g).run =
      pure (.wait (revealOutbox phase i own) (exchangeResume g)) :=
  advance_exchange_bind _ g

/-- After a valid opening check, the operator derives its keys and exchanges echoes. -/
theorem advance_setupRest {α : Type} (phase : Phase) (i : C.Party) (own : Parts C)
    (committed revealed : Mail C E)
    (f : Seed × (C.Term → Seed) × (C.Party → Seed) → PartyM hs C E G α) :
    advance (setupRest hash phase i own committed revealed >>= f).run =
      openQueries hash phase i revealed >>= fun opens =>
        if openCheck phase i own committed revealed opens then
          deriveKeys hash phase i (setupView phase i own revealed) >>= fun keys =>
            sharedQueries hash phase i keys >>= fun shared =>
              pure (.wait (echoOutbox phase i keys shared) (exchangeResume fun received =>
                require (echoCheck phase i keys shared received) >>= fun _ => f keys))
        else pure (.done none) := by
  simp only [setupRest, bind_assoc]
  rw [advance_localStep_bind]
  refine bind_congr fun opens => ?_
  rw [advance_require_bind]
  split_ifs
  · rw [advance_localStep_bind]
    refine bind_congr fun keys => ?_
    rw [advance_localStep_bind]
    refine bind_congr fun shared => ?_
    rw [advance_exchange_bind]
    simp only [pure_bind]
  · rfl

end Setup

end ThresholdLeanXmss.Dkg

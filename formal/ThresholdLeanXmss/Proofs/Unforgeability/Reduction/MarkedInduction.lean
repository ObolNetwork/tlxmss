module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MarkedRun

/-!
# The pending-query induction

`ReadFDefined C` and `ExposureInvariant C` have one induction over the run of the adversary. The
adversary can cut its run between two queries. It cannot cut inside `runSim next`, between two
reads of a corruption sweep, or between the insertion into `released` and the first chain share.
So the invariant holds at each read of `f`, with the log in force `next` and the query in work
`pending`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA)
open ThresholdLeanXmss.Tprf
open Tsig (Point OperatorSpec Keys)

variable {C : Committee}

/-! ## The joint state and a step from it -/

/-- The state of the marked run in the staged game at a point of the run. It has the bit, the state
of the reduction, the key of the staged signer, the log of the staged game and the cache of the
oracle. -/
structure Joint (C : Committee) where
  usedReadDefault : Bool
  state : RState C
  signer : StateA
  stagedLog : QueryLog (SufCma.SigningSpec RequestA AnswerA)
  cache : HashSpec.QueryCache

/-- The monad of the staged game, with the key of the staged signer and the log of its requests. -/
abbrev GameM := StateT StateA (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA)) (OracleComp (unifSpec + HashSpec)))

/-- The oracles of the staged game for the run of the reduction, with the staged signer
`schemeA`. -/
abbrev gameOracle : QueryImpl StagedSpec GameM :=
  QueryImpl.ofLift (unifSpec + HashSpec) GameM + SufCma.signingOracle schemeA

/-- A computation of the staged game on the random oracle from a cache. Each statement on the joint
state uses this one definition, so two statements never differ in a hidden instance term. -/
def romRun {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) (cache : HashSpec.QueryCache) :
    ProbComp (α × HashSpec.QueryCache) :=
  (simulateQ HashSpec.romImpl oa).run cache

/-- A step of the marked run from a joint state, with the staged signer `schemeA` and the random
oracle. -/
def runFrom {α : Type} (action : MarkedM C α) (J : Joint C) : ProbComp (α × Joint C) :=
  (fun z => (z.1.1.1.1.1, ⟨z.1.1.1.1.2, z.1.1.1.2, z.1.1.2, J.stagedLog ++ z.1.2, z.2⟩)) <$>
    romRun ((simulateQ gameOracle ((action.run J.usedReadDefault).run J.state)).run J.signer).run J.cache

/-- The staged game before the adversary starts, namely the key generation of `schemeA` and the
start of the simulator through the oracles of the game. -/
def startRun (C : Committee) : OracleComp (unifSpec + HashSpec) (PublicKeyA ×
    (SimulatorState C × StateA) × QueryLog (SufCma.SigningSpec RequestA AnswerA)) := do
  let keys ← schemeA.keyGen
  let x ← ((simulateQ gameOracle (liftM (simulator C).init : OracleComp StagedSpec _)).run keys.2).run
  pure (keys.1, x)

/-- The joint states at the start of the run of the adversary, on the random oracle from the empty
cache. -/
def Start (pk : PublicKeyA) (J : Joint C) : Prop :=
  ∃ z ∈ support (romRun (startRun C) ∅), z.1.1 = pk ∧ J = ⟨false, RState.init z.1.2.1.1, z.1.2.1.2, z.1.2.2, z.2⟩

/-! ## The query in work -/

/-- The query that is in work at a point of the run. -/
inductive Pending (C : Committee)
  /-- No query is in work, or the query in work adds no operator to `signersAt`. -/
  | idle
  /-- The sweep of an accepted corruption of operator `i`. -/
  | corrupt (i : C.Party)
  /-- A round 2 of operator `i` after the insertion into `released`. -/
  | release (i : C.Party) (leafIndex : LeafIndex) (message : Message)

/-- The operators that the query in work adds to `signersAt` when it ends. -/
def Pending.signers : Pending C → LeafIndex → Message → Finset C.Party
  | .idle, _, _ => ∅
  | .corrupt i, _, _ => {i}
  | .release i leafIndex message, leafIndex', message' =>
      if leafIndex' = leafIndex ∧ message' = message then {i} else ∅

/-- An accepted corruption ends with keys, and the log of the game then has its operator. -/
theorem signersAt_append_corrupt (log : QueryLog (OperatorSpec C)) (i : C.Party) (keys : Keys C)
    (leafIndex : LeafIndex) (message : Message) :
    Tsig.signersAt (log ++ [⟨.corrupt i, some keys⟩]) leafIndex message =
      Tsig.signersAt log leafIndex message ∪ (Pending.corrupt i).signers leafIndex message := by
  simp [Tsig.signersAt, Tsig.signerOf, Pending.signers, List.filterMap_append]

/-- A round 2 after the insertion into `released` ends with values, and the log of the game then
has its operator at its leaf index and its message. -/
theorem signersAt_append_release (log : QueryLog (OperatorSpec C)) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) (values : Vector (Option Digest) V)
    (leafIndex' : LeafIndex) (message' : Message) :
    Tsig.signersAt (log ++ [⟨.round2 i J leafIndex message parts, some values⟩]) leafIndex' message' =
      Tsig.signersAt log leafIndex' message' ∪ (Pending.release i leafIndex message).signers leafIndex' message' := by
  by_cases h : leafIndex = leafIndex' ∧ message = message'
  · obtain ⟨rfl, rfl⟩ := h
    simp [Tsig.signersAt, Tsig.signerOf, Pending.signers, List.filterMap_append]
  · have h' : ¬(leafIndex' = leafIndex ∧ message' = message) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
    simp [Tsig.signersAt, Tsig.signerOf, Pending.signers, List.filterMap_append, h, h']

/-! ## The least content of the invariant -/

/-- A chain point of a leaf index at the position that the codeword of `find` selects, with a
successful bottom tree. -/
def Selected (st : RState C) (leafIndex : LeafIndex) (l : Fin V) (mu : Fin CHAIN_LENGTH) : Prop :=
  ∃ found tree, st.finds leafIndex = some (some found) ∧ found.2[l] = mu ∧ mu.val < CHAIN_LENGTH - 1 ∧
    st.trees (Tsig.treeOf leafIndex) = some (some tree)

/-- A `sign` at a leaf index for its bound message gives a signature, from the key of the staged
signer and the cache of the random oracle of the joint state, on each path of the random oracle. -/
def SignSucceeds (J : Joint C) (leafIndex : LeafIndex) : Prop :=
  ∃ message, J.state.bound leafIndex = some message ∧
    ∀ z ∈ support (romRun (schemeA.sign J.signer (.sign leafIndex message)) J.cache),
      ∃ signature, z.1.1 = some (.signature signature)

/-- The least content of the invariant of the pending-query induction, at a point of the run where
`next` is the log in force and `pending` is the query in work. Between two queries, `next` is the
kept log and `pending` is `idle`. -/
structure ReadInvariant (pending : Pending C) (next : Log C) (J : Joint C) : Prop where
  /-- The corruption stops at `t - 1` operators. -/
  cap : next.corrupt.card ≤ C.t - 1
  /-- Each corrupt operator is in the log of the game with its keys, or its corruption is in work. -/
  corrupt : ∀ i ∈ next.corrupt, ∀ leafIndex message,
    i ∈ Tsig.signersAt J.state.operatorLog leafIndex message ∪ pending.signers leafIndex message
  /-- A point with a share is the randomizer point or a selected chain point of a bottom key, and
  the context of the share is the bound message. -/
  shares : ∀ x ec, (next.queried x ec).Nonempty → ∃ leafIndex, J.state.bound leafIndex = some ec ∧
    (x = .randomizer .bottom leafIndex ∨ ∃ l mu, x = .chain .bottom leafIndex l mu ∧ Selected J.state leafIndex l mu)
  /-- An operator with a share at a chain point has a round 2 with values in the log of the game,
  or its round 2 is in work. -/
  chainSigners : ∀ leafIndex l mu ec, ∀ i ∈ next.queried (.chain .bottom leafIndex l mu) ec,
    i ∈ Tsig.signersAt J.state.operatorLog leafIndex ec ∪ pending.signers leafIndex ec
  /-- The exposure invariant with the query in work. -/
  exposure : ∀ leafIndex, (J.state.signs leafIndex).isSome → ∃ message, J.state.bound leafIndex = some message ∧
    C.t ≤ (Tsig.signersAt J.state.operatorLog leafIndex message ∪ pending.signers leafIndex message).card
  /-- A bound leaf index has the seed of `opening`. -/
  opening : ∀ leafIndex message, J.state.bound leafIndex = some message →
    ∃ seed, J.state.openings leafIndex = some (some seed)
  /-- A leaf index with no bound message has no request `opening`. -/
  unopened : ∀ leafIndex, J.state.bound leafIndex = none → J.state.openings leafIndex = none
  /-- The staged signer binds only the bound message of the reduction. -/
  signerBound : ∀ leafIndex message, J.signer.bound leafIndex = some message →
    J.state.bound leafIndex = some message
  /-- After a successful `find` with a successful tree, the kept `sign` has a signature, or no
  `sign` was made and the staged signer gives a signature. The field is on `schemeA` and on the
  random oracle, because a signer with other answers can reach an arm with no value. -/
  signReady : ∀ leafIndex found tree, J.state.finds leafIndex = some (some found) →
    J.state.trees (Tsig.treeOf leafIndex) = some (some tree) →
      (∃ signature, J.state.signs leafIndex = some (some signature)) ∨
        (J.state.signs leafIndex = none ∧ SignSucceeds J leafIndex)

/-- Between two queries, the content of the invariant has the conclusion of `ExposureInvariant`. -/
theorem ReadInvariant.exposure_idle {next : Log C} {J : Joint C} (h : ReadInvariant .idle next J)
    (leafIndex : LeafIndex) (hsign : (J.state.signs leafIndex).isSome) :
    ∃ message, J.state.bound leafIndex = some message ∧
      C.t ≤ (Tsig.signersAt J.state.operatorLog leafIndex message).card := by
  simpa [Pending.signers] using h.exposure leafIndex hsign

/-- An exposed point has a share, because the corrupt operators alone are fewer than `t`. -/
theorem ReadInvariant.queried_nonempty {pending : Pending C} {next : Log C} {J : Joint C}
    (h : ReadInvariant pending next J) {x : Point} {ec : Message}
    (hec : C.t ≤ (next.corrupt ∪ next.queried x ec).card) : (next.queried x ec).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  rw [hempty, Finset.union_empty] at hec
  have hcap := h.cap
  have ht := C.one_le_t
  omega

/-- At the first `sign` at an exposed chain point, `t` operators are in the log of the game or in
the query in work, for the bound message. This is the step of `exposure` at the read that makes
the `sign`. -/
theorem ReadInvariant.exposed_chain {pending : Pending C} {next : Log C} {J : Joint C}
    (h : ReadInvariant pending next J) {leafIndex : LeafIndex} {l : Fin V} {mu : Fin CHAIN_LENGTH}
    (hx : next.Exposed (.chain .bottom leafIndex l mu)) :
    ∃ message, J.state.bound leafIndex = some message ∧
      C.t ≤ (Tsig.signersAt J.state.operatorLog leafIndex message ∪ pending.signers leafIndex message).card := by
  obtain ⟨ec, hec⟩ := hx
  obtain ⟨leafIndex', hbound, hshape⟩ := h.shares _ _ (h.queried_nonempty hec)
  have hleaf : leafIndex' = leafIndex := by
    rcases hshape with hpoint | ⟨l', mu', hpoint, _⟩
    · cases hpoint
    · cases hpoint
      rfl
  subst hleaf
  refine ⟨ec, hbound, hec.trans (Finset.card_le_card fun i hi => ?_)⟩
  rcases Finset.mem_union.1 hi with hi | hi
  · exact h.corrupt i hi leafIndex' ec
  · exact h.chainSigners leafIndex' l mu ec i hi

/-! ## The contract -/

/-- The pending-query induction. The proof gives an invariant `Inv pk pending next J` with the
content `ReadInvariant`. -/
structure PendingInduction (C : Committee) where
  Inv : PublicKeyA → Pending C → Log C → Joint C → Prop
  content : ∀ pk pending next J, Inv pk pending next J → ReadInvariant pending next J
  /-- The base of the induction. -/
  start : ∀ pk J, Start pk J → Inv pk .idle Log.empty J
  /-- The step at the points that the adversary cannot cut, namely each read of `f` under the log in
  force and the query in work. -/
  read : ∀ pk pending next J x, Inv pk pending next J → J.usedReadDefault = false → next.Exposed x →
    ∀ z ∈ support (runFrom (readFMarked x) J), z.2.usedReadDefault = false ∧ Inv pk pending next z.2
  /-- The step between two queries of the adversary. -/
  query : ∀ pk J (t : ((unifSpec + HashSpec) + OperatorSpec C).Domain),
    Inv pk .idle J.state.log J → J.usedReadDefault = false →
      ∀ z ∈ support (runFrom ((ownRMarked (C := C) + operatorRMarked (C := C) pk) t) J),
        z.2.usedReadDefault = false ∧ Inv pk .idle z.2.state.log z.2

/-- The induction gives `ReadFDefined C` and `ExposureInvariant C`. -/
def PendingInductionLift (C : Committee) : Prop :=
  Nonempty (PendingInduction C) → ReadFDefined C ∧ ExposureInvariant C

end ThresholdLeanXmss.Reduction

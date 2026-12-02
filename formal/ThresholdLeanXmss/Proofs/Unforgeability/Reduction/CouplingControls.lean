module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.CouplingRelation

/-!
# The flag `alternative` and the controls at the level of the game

After the alternative opening, `operatorR` refuses and logs each query, and `ownR` goes on.

- After the flag, one query makes no staged request and keeps the alternative opening.
- The flag does not keep the forgery of the threshold adversary, the log of the operators, the
  coins, the hash calls, the table of the simulator and the cache of the random oracle.

Each control is a statement on the fixed programs, for one adversary or for each adversary.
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
open Tsig (PublicOutput OperatorSpec Keys)

variable {C : Committee}

/-! ## What the flag keeps -/

/-- After the alternative opening, a query to the operators is refused and logged, with no other
step. This is `FlagKeepsWin C` for the queries to the operators. -/
theorem operatorR_after_stop (pk : PublicKeyA) (request : Tsig.Request C) (st : RState C)
    (h : st.alternative.isSome = true) :
    (operatorR pk request).run st =
      pure (refused request, { st with operatorLog := st.operatorLog ++ [⟨request, refused request⟩] }) := by
  simp [operatorR, h]

/-- After the alternative opening, one query of the adversary makes no request to the staged signer
and does not change the alternative opening. The win at a reachable stop is `shadowWins`, with
`alternativeWins` and `admissibleInvariant`. -/
def FlagKeepsWin (C : Committee) : Prop :=
  ∀ (pk : PublicKeyA) (t : (AdversarySpec C).Domain) (st : RState C), st.alternative.isSome = true →
    IsQueryBoundP (((ownR (C := C) + operatorR (C := C) pk) t).run st)
      (SufCma.IsAdversaryRequest HashSpec RequestA AnswerA) 0 ∧
    (fun z => z.2.alternative) <$> ((ownR (C := C) + operatorR (C := C) pk) t).run st =
      (fun _ => st.alternative) <$> ((ownR (C := C) + operatorR (C := C) pk) t).run st

/-- A query to the operators as a query of a threshold adversary. -/
def askOperator (request : Tsig.Request C) : OracleComp (AdversarySpec C) (OperatorSpec C request) :=
  liftM ((AdversarySpec C).query (.inr request))

/-! ## Control 2: two `sign` requests at one leaf index -/

/-- The staged adversary with two `sign` requests at one leaf index and a fixed forgery. -/
def doubleSign (leafIndex : LeafIndex) (message : Message) (forgery : SufCma.Forgery Message AnswerA) :
    SufCma.Adversary HashSpec RequestA Message PublicKeyA AnswerA :=
  ⟨fun _ => do
    let _ ← (liftM (StagedSpec.query (.inr (.sign leafIndex message))) : OracleComp StagedSpec _)
    let _ ← (liftM (StagedSpec.query (.inr (.sign leafIndex message))) : OracleComp StagedSpec _)
    pure forgery⟩

/-- As a control of the rule of use, two `sign` requests at one leaf index never win, for each
forgery and for each pair of answers. So a reduction with a second `sign` loses the staged game,
and only `AdmissibleInvariant C` sees it. -/
def DoubleSignLoses : Prop :=
  ∀ (leafIndex : LeafIndex) (message : Message) (forgery : SufCma.Forgery Message AnswerA),
    SufCma.advantage schemeA (randomOracleModel HashSpec) (doubleSign leafIndex message forgery) = 0

/-! ## Control 3: two leaves, then a corruption -/

/-- A round 2 with values that have a share at a selected position. -/
def HasShare : (request : Tsig.Request C) → OperatorSpec C request → Prop
  | .round2 .., answer => ∃ values, (answer : Option (Vector (Option Digest) V)) = some values ∧
      ∃ l : Fin V, values[l].isSome
  | _, _ => False

/-- The log has a round 2 of operator `i` at a leaf index for a message with a share. -/
def ReleasedIn (log : QueryLog (OperatorSpec C)) (i : C.Party) (leafIndex : LeafIndex) (message : Message) : Prop :=
  ∃ entry ∈ log, Tsig.signerOf leafIndex message entry.1 entry.2 = some i ∧ HasShare entry.1 entry.2

/-- One signing by the quorum of `i` and `j` at a leaf index, up to the round 2 of `i`. -/
def releaseAt (i j : C.Party) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) :
    OracleComp (AdversarySpec C) (Option (Vector (Option Digest) V)) := do
  let _ ← askOperator (.round1 i J leafIndex message)
  let part : Option Digest ← askOperator (.round1 j J leafIndex message)
  askOperator (.round2 i J leafIndex message fun _ => part.getD ⟨0, 0⟩)

/-- The adversary of the control. It gets one release of operator `i` at each of two leaf indices,
and then it corrupts operator `k` two times. -/
def twoLeafAdversary (i j k : C.Party) (J : C.Quorum) (e₁ e₂ : LeafIndex) (m₁ m₂ : Message) (forgery : Tsig.Forgery) :
    Tsig.Adversary HashSpec C :=
  ⟨fun _ => do
    let _ ← releaseAt i j J e₁ m₁
    let _ ← releaseAt i j J e₂ m₂
    let _ ← askOperator (.corrupt k)
    let _ ← askOperator (.corrupt k)
    pure forgery⟩

/-- As a control of the sweep, take `t = 2` and one release at each of two leaf indices. Then the
corruption of another operator makes one `sign` at each of the two. The second corruption makes
none. -/
def TwoLeafControl (C : Committee) : Prop :=
  C.t = 2 → ∀ (i j k : C.Party) (J : C.Quorum) (e₁ e₂ : LeafIndex) (m₁ m₂ : Message) (forgery : Tsig.Forgery),
    k ≠ i → e₁ ≠ e₂ →
    ∀ trace : StagedTrace C, Reachable (twoLeafAdversary i j k J e₁ e₂ m₁ m₂ forgery) trace →
      ReleasedIn trace.state.operatorLog i e₁ m₁ → ReleasedIn trace.state.operatorLog i e₂ m₂ →
      k ∈ trace.state.log.corrupt →
        (∃ signature, trace.state.signs e₁ = some (some signature)) ∧
        (∃ signature, trace.state.signs e₂ = some (some signature)) ∧
        ((trace.stagedLog.map (·.1)).filterMap LeanXmssStaged.signedLeaf).Perm [e₁, e₂] ∧
        C.t ≤ (Tsig.signersAt trace.state.operatorLog e₁ m₁).card ∧
        C.t ≤ (Tsig.signersAt trace.state.operatorLog e₂ m₂).card

/-! ## Control 4: no `sign` with no release -/

/-- A `sign` needs a release. A kept `sign` at a leaf index has a successful `find` and an
operator in `released` there. So a round 1, a failed round 2 and a corruption alone leave `signs`
empty, also if they expose the randomizer point. -/
def SignNeedsRelease (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C), Reachable A trace →
    ∀ leafIndex, (trace.state.signs leafIndex).isSome →
      (trace.state.released leafIndex).Nonempty ∧ ∃ found, trace.state.finds leafIndex = some (some found)

end ThresholdLeanXmss.Reduction

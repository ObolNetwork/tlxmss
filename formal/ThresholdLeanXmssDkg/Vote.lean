module

public import ThresholdLeanXmssDkg.Network
public import ThresholdLeanXmssDkg.Trees

/-!
# The DKG: the vote after a setup ceremony

One vote on the broadcast channel after the seed generation and after each run of a tree (GL05,
Section 1.5).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {m : Type → Type} [Monad m]

attribute [local instance] Classical.propDecidable

/-- One honest operator keeps an output and another keeps none. -/
def split {α : Type} (D : Coalition C) (kept : C.Party → Option α) : Bool :=
  decide (∃ i j, i ∉ D.1 ∧ j ∉ D.1 ∧ (kept i).isSome ∧ (kept j).isNone)

/-- The vote of each operator on the broadcast channel.
A corrupt operator `j` sends `sent j j` to all receivers. -/
def broadcast (D : Coalition C) (honest : C.Party → Msg E) (sent : C.Party → C.Party → Option
    (Msg E))
    (j : C.Party) : Option (Msg E) :=
  if j ∈ D.1 then sent j j else some (honest j)

/-- The decision of the vote.
All votes are one vote that is not `abort`. -/
def decision (votes : C.Party → Option (Msg E)) : Bool :=
  decide (∃ v, v ≠ Msg.abort ∧ ∀ j, votes j = some v)

/-- The outputs after the vote `ok`. -/
def committed {α : Type} (ok : Bool) (outputs : C.Party → Option α) (i : C.Party) : Option α :=
  if ok then outputs i else none

/-- The vote round after a ceremony (GL05, Section 1.5).
Each honest operator with a result sends the hash `vote i` of its public result, each other
honest operator sends `abort`, and then the rushing adversary sends the votes of the coalition. -/
def voteRound (Ro : Roles hs m) (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) : m (A.State × Bool) := do
  let honest ← OverPermutation.sequenceFin fun j => match vote j with
    | some hashed => if j ∈ D.1 then pure Msg.abort else Ro.honest ((fun h =>
        Msg.hashes [h]) <$> hashed)
    | none => pure Msg.abort
  let (state, sent) ← Ro.adversary (A.round state fun c i => if c ∈ D.1 ∧ i ∉ D.1 then some
      (honest i) else none)
  pure (state, decision (broadcast D honest sent))

/-- The vote of an operator after a run of a tree, on its public result.
A top output votes on the leaves and the root.
A bottom output votes on the rows, the commitments, the root and the top signature.
An output of the other kind of tree is no result. -/
def treeVote (hash : Hash C (OracleComp (unifSpec + hs))) : Tree → TreeOutput → Option (OracleComp
    (unifSpec + hs) Seed)
  | .top, .top tree leaves => some (hash.voteTop leaves tree.root)
  | .bottom b, .bottom tree => some (hash.voteBottom b tree)
  | _, _ => none

end ThresholdLeanXmss.Dkg

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.MainOracleRelation

/-!
# The fault bound for a ceremony game

The correctness error charges inconsistent seeds, a failed soundness check and copy hash
collisions. A broadcast vote rules out disagreement among honest operators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The fixed error -/

section Errors

variable (C) (E) [Field E] [Fintype E] (F : MpcFamily C) (mode : ReshareMode)
  (sessions : ℕ)

/-- **Ceremony correctness error.** Charge a counted seed generation query at an honest point, the
emulation error of each ceremony and a copy hash collision in the game. Each check contributes its
error once. -/
def sessionCorrectTightError (q : ℕ) : ℝ :=
  seedGenHashError C q + (sessions * MpcFamily.emulationError F E).toReal +
    mpcCopyError F sessions q

end Errors

/-! ## The vote never splits -/

section Vote

variable {m : Type → Type}

/-- After a passed vote each honest operator had a vote. An honest operator with no vote sends
`abort` (`voteRound`), and a passed vote has no `abort` of an honest operator. -/
private theorem voteRound_ok_honest (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    ∀ z ∈ support (voteRound publicRoles D A state vote), z.2 = true →
      ∀ j, j ∉ D.1 → (vote j).isSome := by
  intro z hz hok j hj
  unfold voteRound at hz
  simp only [publicRoles, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨honest, hhonest, r, -, rfl⟩ := hz
  have hnone := mem_support_sequenceFin
    (fun j (b : Msg E) => vote j = none → b = Msg.abort) _ (fun j b hb hv => by
      simp only [hv] at hb
      simpa using hb) honest hhonest j
  by_contra hv
  exact decision_broadcast_honest hok hj (hnone (Option.not_isSome_iff_eq_none.1 hv))

/-- The kept outputs after a vote do not split when a passed vote gives each honest operator an
output. -/
private theorem split_committed_false {α : Type} (D : Coalition C) (ok : Bool)
    (outputs : C.Party → Option α) (h : ok = true → ∀ j, j ∉ D.1 → (outputs j).isSome) :
    split D (committed ok outputs) = false := by
  unfold split committed
  cases ok with
  | false => simp
  | true =>
    simp only [ite_true, decide_eq_false_iff_not, not_exists, not_and]
    intro i j _ hj _ hnone
    have hsome := h rfl j hj
    cases hoj : outputs j with
    | none => simp [hoj] at hsome
    | some _ => simp [hoj] at hnone

/-- The vote of the seed generation never splits the honest operators. -/
theorem voteRound_seed_split (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (hash : Hash C (OracleComp (unifSpec + hs))) (keys : C.Party → Option (Tsig.Keys C)) :
    ∀ z ∈ support (voteRound publicRoles D A state fun i => (keys i).map fun k =>
        hash.voteSeed k.publicParam), split D (committed z.2 keys) = false := by
  intro z hz
  refine split_committed_false D z.2 keys fun hok j hj => ?_
  simpa using voteRound_ok_honest D A state _ z hz hok j hj

variable {F : MpcFamily C} in
/-- The vote of a ceremony never splits the honest operators. -/
theorem voteRound_tree_split (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (hash : Hash C (OracleComp (unifSpec + hs))) (keys : C.Party → Option (Tsig.Keys C))
    (tree : F.Request) (outputs : C.Party → Option F.Out) :
    ∀ z ∈ support (voteRound publicRoles D A state fun i =>
        (outputs i).bind fun t => (keys i).map fun k => F.runVote hash k.publicParam tree t),
      split D (committed z.2 outputs) = false := by
  intro z hz
  refine split_committed_false D z.2 outputs fun hok j hj => ?_
  have h := voteRound_ok_honest D A state _ z hz hok j hj
  cases ho : outputs j with
  | none => simp [ho] at h
  | some _ => rfl

end Vote

end ThresholdLeanXmss.Mpc

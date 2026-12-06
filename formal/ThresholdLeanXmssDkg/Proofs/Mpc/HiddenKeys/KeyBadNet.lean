module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadWalk

/-!
# Allowed queries in network phases

If the honest operators and the adversary's rounds respect a local query restriction, so do the
network phase and the vote.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open EthLib.Base (listEquivByteArray)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E P : Type}

section Phase

variable {ι : Type} {hs : OracleSpec ι}

variable (Pl : (unifSpec + hs).Domain → Prop)

/-- The rest of a stopped program makes only local calls with `Pl`. -/
def StepOk {β : Type} : Step hs C E RealSpec β → Prop
  | .done _ => True
  | .wait _ resume => ∀ inbox, Reach (PartyQuery C E Pl) (fun _ => True) (resume inbox)
  | .call _ resume => ∀ u, Reach (PartyQuery C E Pl) (fun _ => True) (resume u)

variable {Pl}

/-- Advancing an operator to its next interaction preserves the query restriction for its local
calls and remaining program. -/
theorem advance_reach {β : Type} :
    ∀ (op : OracleComp (PartySpec hs C E RealSpec) (Option β)),
      Reach (PartyQuery C E Pl) (fun _ => True) op → Reach Pl (StepOk Pl) (advance op)
  | .pure out, _ => by
      simp only [advance]
      exact reach_pure trivial
  | .liftBind (Sum.inl (Sum.inl q)) k, h =>
      ⟨h.1 q rfl, fun u => reach_bind _ _ (advance_reach (k u) (h.2 u)) fun _ h' => h'⟩
  | .liftBind (Sum.inl (Sum.inr outbox)) k, h => by
      simp only [advance]
      exact reach_pure fun u => h.2 u
  | .liftBind (Sum.inr input) k, h => by
      simp only [advance]
      exact reach_pure fun u => h.2 u

/-- Sequencing finitely many computations preserves their query restriction and each result
predicate. -/
theorem sequenceFin_reach {α : Type} :
    ∀ {n : ℕ} (Q : Fin n → α → Prop) (X : Fin n → OracleComp (unifSpec + hs) α),
      (∀ i, Reach Pl (Q i) (X i)) → Reach Pl (fun z => ∀ i, Q i (z i)) (OverPermutation.sequenceFin X)
  | 0, Q, X, _ => reach_pure fun i => i.elim0
  | n + 1, Q, X, h => by
      unfold OverPermutation.sequenceFin
      refine reach_bind _ _ (h 0) fun a ha => reach_bind _ _
        (sequenceFin_reach (fun i : Fin n => Q i.succ) (fun i => X i.succ) fun i => h i.succ)
        fun t ht => reach_pure fun i => ?_
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact ht i

variable (D : Coalition C) (net : NetAdversary hs C E)
  (hnet : ∀ state sent, Reach Pl (fun _ => True) (net.round state sent))

include hnet

private theorem stepRound_reach {β : Type} (state : net.State)
    (steps : C.Party → Step hs C E RealSpec β) (h : ∀ j, StepOk Pl (steps j)) :
    Reach Pl (fun z => ∀ j, StepOk Pl (z.2.1 j)) (stepRound publicRoles D net state steps) := by
  unfold stepRound
  simp only [publicRoles]
  refine reach_bind _ _ (hnet _ _) fun out _ => ?_
  refine reach_bind _ _ (sequenceFin_reach (fun _ => StepOk Pl) _ fun j => ?_) fun steps' h' =>
    reach_pure h'
  rcases hj : steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · exact reach_pure trivial
  · by_cases hD : j ∈ D.1
    · simp only [hD, ite_true]
      exact reach_pure trivial
    · simp only [hD, ite_false]
      have hr := h j
      rw [hj] at hr
      exact advance_reach _ (hr _)
  · exact reach_pure trivial

private theorem executeRounds_reach {β : Type} :
    ∀ (fuel : ℕ) (state : net.State) (steps : C.Party → Step hs C E RealSpec β),
      (∀ j, StepOk Pl (steps j)) →
        Reach Pl (fun _ => True) (executeRounds publicRoles D net fuel state steps)
  | 0, state, steps, _ => reach_pure trivial
  | fuel + 1, state, steps, h => by
      simp only [executeRounds]
      split_ifs
      · exact reach_pure trivial
      · exact reach_bind _ _ (stepRound_reach D net hnet state steps h) fun z hz =>
          executeRounds_reach fuel z.1 z.2.1 hz

/-- A phase respects the local query predicate if the honest programs and the adversary's rounds
respect it. -/
theorem executePhase_reach {β : Type} (fuel : ℕ) (state : net.State)
    (program : C.Party → PartyM hs C E RealSpec β)
    (hp : ∀ i, i ∉ D.1 → POk Pl (program i)) :
    Reach Pl (fun _ => True) (executePhase publicRoles D net fuel state program) := by
  unfold executePhase startSteps
  simp only [publicRoles]
  refine reach_bind _ _ (sequenceFin_reach (fun _ => StepOk Pl) _ fun i => ?_) fun steps hs =>
    executeRounds_reach D net hnet fuel state steps hs
  by_cases hD : i ∈ D.1
  · simp only [hD, ite_true]
    exact reach_pure trivial
  · simp only [hD, ite_false]
    exact advance_reach _ (hp i hD)

/-- A vote makes only calls with `Pl`, when each honest vote and each round of the adversary
does. -/
theorem voteRound_reach (state : net.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed))
    (hv : ∀ j x, vote j = some x → Reach Pl (fun _ => True) x) :
    Reach Pl (fun _ => True) (voteRound publicRoles D net state vote) := by
  unfold voteRound
  simp only [publicRoles]
  refine reach_bind _ _ (sequenceFin_reach (fun _ _ => True) _ fun j => ?_) fun _ _ =>
    reach_bind _ _ (hnet _ _) fun _ _ => reach_pure trivial
  rcases hj : vote j with _ | x
  · exact reach_pure trivial
  · dsimp only
    split_ifs
    · exact reach_pure trivial
    · exact reach_map _ (hv j x hj) fun _ _ => trivial

end Phase

/-- The honest programs of a ceremony make only local calls with `Pl`. -/
def ProgramOk {ι : Type} {hs : OracleSpec ι} {F : MpcFamily C} (D : Coalition C)
    (Pl : (unifSpec + hs).Domain → Prop)
    (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    Prop :=
  ∀ session tree, Reach Pl (fun ps => ∀ i, i ∉ D.1 → POk Pl (ps i)) (program session tree)

/-- The network adversary of the honest run makes no call. -/
theorem honestNet_reach (Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop)
    (state : (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State) sent :
    Reach Pl (fun _ => True)
      ((honestNet : NetAdversary (StreamWorld HashSpec C) C E).round state sent) :=
  reach_pure trivial

end ThresholdLeanXmss.Mpc

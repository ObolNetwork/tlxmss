module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Program
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Roles
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.IdealCount

/-!
# The forwarded calls of one simulated ceremony

An admitted request runs the simulator, the operators and the vote.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E]
  (K : Constants C E) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
  (data : Dealt C) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
/-- Stream-world queries of a ceremony that reach the byte oracle. -/
abbrev RunQueries.Fwd := WorldCounted (hs := HashSpec) (C := C) (Forwarded C)

open RunQueries (Fwd)
private abbrev RunQueries.evalCalls (C : Committee) := genPoints * C.terms.length + (2 * 2 ^ LAYER_HEIGHT - 1)

open RunQueries (evalCalls)
private abbrev RunQueries.program := forgerParties (byteWorld aes) D K circuits settings data seeds keys

open RunQueries (program)

private theorem makeBound (session : ℕ) (tree : Tree) :
    IsQueryBoundP (program aes D K circuits settings data seeds keys session tree) Fwd (evalCalls C) := by
  unfold program forgerParties
  split
  · exact simulatedParties_bound aes D K circuits settings _ _ _ _ _
  · exact isQueryBoundP_pure _ _ _

private theorem partiesBound (session : ℕ) (tree : Tree) :
    ∀ ps ∈ support (program aes D K circuits settings data seeds keys session tree), ∀ j,
      IsQueryBoundP (ps j).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (Forwarded C))
        (evalCalls C) := by
  intro ps hp j
  unfold program at hp
  rcases hd : data.tree tree with _ | publicTree
  · rw [forgerParties, hd, mem_support_pure_iff] at hp
    subst hp
    exact isQueryBoundP_pure _ _ _
  · rw [forgerParties_of_some aes D K circuits settings data seeds keys session tree hd] at hp
    obtain ⟨shifts, rfl⟩ := exists_shifts_of_mem_support_clear aes D K circuits settings publicTree
      keys session tree _ hp
    exact emulatedParty_bound aes D K circuits settings shifts session j _ tree

variable (net : NetAdversary (StreamWorld HashSpec C) C E) (step : ℕ)
  (hr : ∀ state sent, IsQueryBoundP (net.round state sent) Fwd step)

omit [Field E] [Algebra Bit E] in
include hr in
private theorem voteRoundBound (state : net.State)
    (votes : C.Party → Option (OracleComp (unifSpec + StreamWorld HashSpec C) Seed))
    (hv : ∀ j v, votes j = some v → IsQueryBoundP v Fwd (2 ^ LAYER_HEIGHT)) :
    IsQueryBoundP (voteRound publicRoles D net state votes) Fwd (C.n * 2 ^ LAYER_HEIGHT + step) := by
  unfold voteRound
  simp only [publicRoles]
  refine isQueryBoundP_bind (isQueryBoundP_sequenceFin_le _ fun j => ?_) fun _ _ =>
    (isQueryBoundP_bind (m := 0) (hr _ _) fun _ _ => isQueryBoundP_pure _ _ _).mono (Nat.add_zero _).le
  split
  · rename_i v h
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_map_of _ (hv _ _ h)
  · exact isQueryBoundP_pure _ _ _

include hr in
private theorem publicRequest (tree : Tree) (s : CeremonyState C net.State Unit) :
    IsQueryBoundP ((ceremonyRequest publicRoles ((byteWorld (C := C) aes).emulatedHash D) circuits settings D ceremonies
      (program aes D K circuits settings data seeds keys) noBaseMonitor.tree net tree).run s) Fwd
      (if s.held.kept.length < ceremonies then
        (baseTreeFuel C circuits settings + 1) * step + ceremonyCalls C else 0) := by
  unfold ceremonyRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    let run := baseTreeFuel C circuits settings * step + C.n * evalCalls C
    let vote := C.n * 2 ^ LAYER_HEIGHT + step
    refine (isQueryBoundP_bind (n := evalCalls C) (m := run + vote)
      (makeBound aes D K circuits settings data seeds keys _ _) fun ps hp => ?_).mono ?_
    · refine isQueryBoundP_bind (n := run) (m := vote) ?_ fun out _ => ?_
      · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, run] using
          AnySpec.executePhase_bound_steps (WorldCounted (Forwarded C)) D net step hr _ _ ps (fun _ => evalCalls C)
            fun j _ => partiesBound aes D K circuits settings data seeds keys _ _ ps hp j
      · refine (isQueryBoundP_bind (p := Fwd) (n := 0) (m := vote) (isQueryBoundP_pure _ _ _)
          fun _ _ => ?_).mono (Nat.zero_add _).le
        refine (isQueryBoundP_bind (n := vote) (m := 0)
          (voteRoundBound D net step hr _ _ ?_) fun _ _ => ?_).mono (Nat.add_zero _).le
        · intro j v hj
          obtain ⟨t, _, hk⟩ := Option.bind_eq_some_iff.mp hj
          obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp hk
          exact vote_bound aes D _ _ _
        · simp only [StateT.run_set, StateT.run_pure, pure_bind]
          exact isQueryBoundP_pure _ _ _
    · change evalCalls C + ((baseTreeFuel C circuits settings * step + C.n * evalCalls C) +
          (C.n * 2 ^ LAYER_HEIGHT + step)) ≤
          (baseTreeFuel C circuits settings + 1) * step + ((C.n + 1) * evalCalls C + C.n * 2 ^ LAYER_HEIGHT)
      exact le_of_eq (by ring)
  · exact isQueryBoundP_pure _ _ _

include hr in
private theorem publicWith (tree : Tree) (s : CeremonyState C net.State Unit) :
    IsQueryBoundP ((forgerCeremonyWith circuits settings D ceremonies publicRoles ((byteWorld (C := C) aes).emulatedHash D)
      (program aes D K circuits settings data seeds keys) data net tree).run s) Fwd
      (if s.held.kept.length < ceremonies then
        (baseTreeFuel C circuits settings + 1) * step + ceremonyCalls C else 0) := by
  unfold forgerCeremonyWith
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine (isQueryBoundP_bind (m := 0) (publicRequest aes D K circuits settings ceremonies
    data seeds keys net step hr tree s) fun p _ => ?_).mono (Nat.add_zero _).le
  split
  · split_ifs
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

include hr in
/-- One request through the real table spends the full ceremony allowance only below the limit.
Each admitted request consumes one slot, including an aborted attempt. -/
theorem ceremony_bound (tree : Tree) (s : CeremonyState C net.State Unit) (table : TableState C) :
    let run := ((forgerCeremonyRequest (byteWorld aes) D K circuits settings ceremonies data seeds
      keys net tree).run s).run table
    IsQueryBoundP run (IsNetHash HashSpec)
        (if s.held.kept.length < ceremonies then
          (baseTreeFuel C circuits settings + 1) * step + ceremonyCalls C else 0) ∧
      ∀ p ∈ support run, p.1.2.held.kept.length =
        if s.held.kept.length < ceremonies then s.held.kept.length + 1 else s.held.kept.length := by
  dsimp only
  rw [forgerCeremonyRequest_eq_with, ← univRoles_through_roles, ← simulateQ_forgerCeremonyWith]
  constructor
  · apply roles_bound
    rw [simulateQ_forgerCeremonyWith, univRoles_through_public]
    exact publicWith aes D K circuits settings ceremonies data seeds keys net step hr tree s
  · intro p hp
    have hu := roles_support aes _ table hp
    rw [simulateQ_forgerCeremonyWith, univRoles_through_public] at hu
    exact forgerCeremonyWith_kept aes D K circuits settings ceremonies data seeds keys net tree s p.1 hu

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

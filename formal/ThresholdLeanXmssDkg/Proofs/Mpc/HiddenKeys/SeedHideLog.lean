module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.SeedHide

/-!
# The network adversary with the log of its byte calls

`logNet net` is the network adversary `net` that keeps the list of its byte calls in its state.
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

variable {C : Committee} {E : Type}

/-- **Byte query log**. Each byte query adds its input to the log. -/
def logImpl : QueryImpl (unifSpec + HashSpec)
    (StateT (List HashInput) (OracleComp (unifSpec + HashSpec))) := fun t =>
  match t with
  | .inl n => StateT.lift (query (spec := unifSpec + HashSpec) (.inl n))
  | .inr x => StateT.mk fun l => (fun r => (r, x :: l)) <$>
      query (spec := unifSpec + HashSpec) (.inr x)

private theorem fst_run_logImpl {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) (l : List HashInput) :
    Prod.fst <$> (simulateQ logImpl oa).run l = oa := by
  induction oa using OracleComp.inductionOn generalizing l with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with m | x
    · simp only [logImpl, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u l
    · simp only [logImpl, StateT.run_mk, bind_map_left]
      exact bind_congr fun u => ih u _

/-- The log keeps each bound on the calls. -/
private theorem isQueryBoundP_run_logImpl {α : Type} {P : (unifSpec + HashSpec).Domain → Prop}
    [DecidablePred P] (oa : OracleComp (unifSpec + HashSpec) α) (n : ℕ)
    (h : IsQueryBoundP oa P n) (l : List HashInput) :
    IsQueryBoundP ((simulateQ logImpl oa).run l) P n := by
  induction oa using OracleComp.inductionOn generalizing n l with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind]
    rcases t with m | x
    · simp only [logImpl, StateT.run_lift, bind_assoc, pure_bind]
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨h.1, fun u => ih u _ (h.2 u) l⟩
    · simp only [logImpl, StateT.run_mk, bind_map_left]
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨h.1, fun u => ih u _ (h.2 u) _⟩

/-- **Logging adversary**. The network adversary keeps the inputs of its byte queries in its
state. -/
def logNet (net : NetAdversary HashSpec C E) : NetAdversary HashSpec C E where
  State := net.State × List HashInput
  start := (simulateQ logImpl net.start).run []
  round state sent := (fun r => ((r.1.1, r.2), r.1.2)) <$>
    (simulateQ logImpl (net.round state.1 sent)).run state.2

/-- Logging preserves the hash query budget of the adversary's start. -/
theorem logNet_start_bound (net : NetAdversary HashSpec C E) (start : ℕ)
    (h : IsQueryBoundP net.start (IsNetHash HashSpec) start) :
    IsQueryBoundP (logNet net).start (IsNetHash HashSpec) start :=
  isQueryBoundP_run_logImpl _ _ h _

/-- Logging preserves the adversary's hash query budget in each round. -/
theorem logNet_round_bound (net : NetAdversary HashSpec C E) (step : ℕ)
    (h : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) :
    ∀ state sent, IsQueryBoundP ((logNet net).round state sent) (IsNetHash HashSpec) step :=
  fun state sent => by
    simp only [logNet]
    rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_run_logImpl _ _ (h _ _) _

section StateMap

variable {ι : Type} {hs : OracleSpec ι} {κ : Type} {G : OracleSpec κ}

/-- **A map of the state of the network adversary** commutes with the rounds of the honest
programs, when it commutes with each round of the adversary. -/
private theorem executeRounds_stateMap (D : Coalition C) (A' A : NetAdversary hs C E)
    (π : A'.State → A.State)
    (hround : ∀ s sent, Prod.map π id <$> A'.round s sent = A.round (π s) sent) {α : Type} :
    ∀ (fuel : ℕ) (s : A'.State) (steps : C.Party → Step hs C E G α),
      Prod.map π id <$> executeRounds publicRoles D A' fuel s steps =
        executeRounds publicRoles D A fuel (π s) steps
  | 0, s, steps => by simp [executeRounds]
  | fuel + 1, s, steps => by
    unfold executeRounds
    split_ifs with h
    · simp
    · simp only [stepRound, publicRoles, map_bind, bind_assoc, pure_bind]
      rw [← hround s, bind_map_left]
      refine bind_congr fun r => bind_congr fun steps' => ?_
      exact executeRounds_stateMap D A' A π hround fuel r.1 steps'

private theorem executePhase_stateMap (D : Coalition C) (A' A : NetAdversary hs C E)
    (π : A'.State → A.State)
    (hround : ∀ s sent, Prod.map π id <$> A'.round s sent = A.round (π s) sent) {α : Type}
    (fuel : ℕ) (s : A'.State) (program : C.Party → PartyM hs C E G α) :
    Prod.map π id <$> executePhase publicRoles D A' fuel s program =
      executePhase publicRoles D A fuel (π s) program := by
  simp only [executePhase, map_bind]
  exact bind_congr fun steps => executeRounds_stateMap D A' A π hround fuel s steps

private theorem voteRound_stateMap (D : Coalition C) (A' A : NetAdversary hs C E)
    (π : A'.State → A.State)
    (hround : ∀ s sent, Prod.map π id <$> A'.round s sent = A.round (π s) sent) (s : A'.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    Prod.map π id <$> voteRound publicRoles D A' s vote = voteRound publicRoles D A (π s) vote := by
  simp only [voteRound, publicRoles, map_bind]
  refine bind_congr fun honest => ?_
  rw [← hround s, bind_map_left]
  rfl

/-- **The seed phase under a map of the state of the network adversary**. -/
private theorem seedPhase_stateMap (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (A' A : NetAdversary hs C E) (π : A'.State → A.State) (hstart : π <$> A'.start = A.start)
    (hround : ∀ s sent, Prod.map π id <$> A'.round s sent = A.round (π s) sent) :
    Prod.map π id <$> seedPhase hash D A' = seedPhase hash D A := by
  simp only [seedPhase, map_bind]
  rw [← hstart, bind_map_left]
  refine bind_congr fun s => ?_
  rw [← executePhase_stateMap D A' A π hround, bind_map_left]
  refine bind_congr fun r => ?_
  simp only [Prod.map_fst, Prod.map_snd, id_eq]
  rw [← voteRound_stateMap D A' A π hround, bind_map_left]
  simp

end StateMap

/-- **The seed phase with the log** is the seed phase after the removal of the log. -/
theorem seedPhase_logNet (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (D : Coalition C) (net : NetAdversary HashSpec C E) :
    Prod.map Prod.fst id <$> seedPhase hash D (liftNet (logNet net)) = seedPhase hash D (liftNet net) := by
  refine seedPhase_stateMap hash D (liftNet (logNet net)) (liftNet net)
    (Prod.fst : net.State × List HashInput → net.State) ?_ fun s sent => ?_
  · simp only [liftNet, logNet, Dkg.liftStreams, ← simulateQ_map]
    rw [fst_run_logImpl]
  · simp only [liftNet, logNet, Dkg.liftStreams, ← simulateQ_map, Functor.map_map]
    congr 1
    have e : (fun a : (net.State × (C.Party → C.Party → Option (Msg E))) × List HashInput =>
        Prod.map Prod.fst id ((a.1.1, a.2), a.1.2)) = Prod.fst := funext fun a => rfl
    rw [e, fst_run_logImpl]

end ThresholdLeanXmss.Mpc

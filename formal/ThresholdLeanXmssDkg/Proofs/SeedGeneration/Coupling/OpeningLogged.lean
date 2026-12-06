module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningSchedule

/-!
# Logged commitment cells after the commit round

When operator indices fit in a byte, each filled commitment cell from a corrupt sender to an
honest receiver appears with its answer in the log.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

/-- A commit input of a corrupt sender to an honest receiver. -/
def CoupleOpenCorruptCommit (x : HashInput) : Prop :=
  ∃ j ∈ D.1, ∃ i, i ∉ D.1 ∧ ∃ r, decodeCommit .seedGen j i x = some r

/-- **The corrupt commit cells are logged**. Each cell of the own table at a commit input of a
corrupt sender to an honest receiver is an entry of the log with its value. -/
def CoupleOpenCommitLogged (s : TableState C) : Prop :=
  ∀ x y, s.table x = some y → CoupleOpenCorruptCommit D x → (x, y) ∈ s.log

/-- A byte call at a setup input sets its cell to its answer, keeps each other cell, and logs the
answer when the adversary makes it. -/
theorem coupleOpen_byteCall_support (logged : Bool) (x : HashInput)
    (hset : ∃ q : SetupQuery C, setupBytes q = x) (s : TableState C) :
    ∀ z : HashOutput × TableState C, z ∈ support ((byteCall logged (.inr x) : SetupM C HashOutput).run s) →
      z.2.table x = some z.1 ∧ (∀ x', x' ≠ x → z.2.table x' = s.table x') ∧
        z.2.log = if logged then s.log ++ [(x, z.1)] else s.log := by
  intro z hz
  cases logged <;>
  simp only [byteCall, hset, ite_true, tableCall, StateT.run_bind, StateT.run_mk,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff, bind_assoc,
    pure_bind, StateT.run_pure, StateT.run_modify, Bool.false_eq_true, ite_false] at hz
  all_goals obtain ⟨w, hw, rfl⟩ := hz
  all_goals have hw' : w ∈ support ((randomOracle x).run s.table) :=
    (mem_support_liftComp_iff (superSpec := SetupSpec) _ w).1 hw
  all_goals rw [randomOracle.run_eq] at hw'
  all_goals cases hx : s.table x with
  | some u =>
    rw [hx] at hw'
    simp only [support_pure, Set.mem_singleton_iff] at hw'
    subst hw'
    simp [hx]
  | none =>
    rw [hx] at hw'
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw'
    obtain ⟨u, -, rfl⟩ := hw'
    refine ⟨QueryCache.cacheQuery_self _ _ _, fun x' hx' => QueryCache.cacheQuery_of_ne _ _ hx', ?_⟩
    simp

/-- A call of the world on bytes keeps the corrupt commit cells logged when the adversary makes it
or when it is no call at a corrupt commit input. -/
private theorem coupleOpen_streamCall_commitLogged (logged : Bool)
    (t : (unifSpec + StreamWorld HashSpec C).Domain)
    (ht : logged = true ∨ ¬ CoupleOpenTargetQuery (CoupleOpenCorruptCommit D) t) :
    StateT.PreservesInv ((byteWorld (C := C) aes).streamCall logged t) (CoupleOpenCommitLogged D) := by
  rcases t with n | x | x
  · exact StateT.PreservesInv.lift' _ _
  · change StateT.PreservesInv (byteCall logged (.inr x)) (CoupleOpenCommitLogged D)
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · intro s hs z hz
      obtain ⟨hzx, hother, hlog⟩ := coupleOpen_byteCall_support logged x hset s z hz
      intro x' y' hx' hc
      by_cases hxx : x' = x
      · subst hxx
        rw [hzx] at hx'
        cases hx'
        cases logged
        · exact absurd hc (by simpa [CoupleOpenTargetQuery] using ht)
        · rw [hlog]
          simp
      · rw [hother x' hxx] at hx'
        have h := hs x' y' hx' hc
        rw [hlog]
        split_ifs
        · exact List.mem_append_left _ h
        · exact h
    · simp only [byteCall, hset, ite_false]
      exact StateT.PreservesInv.lift' _ _
  · intro s hs z hz
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hs

/-- The commit calls of an honest sender are no calls at a corrupt commit input. -/
private theorem coupleOpen_isQueryBoundP_commitQueries (hn : C.n ≤ 256) (i : C.Party) (hi : i ∉ D.1)
    (own : Parts C) :
    IsQueryBoundP (commitQueries ((byteWorld (C := C) aes).emulatedHash D) .seedGen i own)
      (CoupleOpenTargetQuery (CoupleOpenCorruptCommit D)) 0 := by
  refine isQueryBoundP_mapM_zero _ (fun j => ?_) _
  refine IsQueryBoundP.of_imp (p' := CoupleOpenTargetQuery (CoupleOpenLateTarget D ∅))
    (fun t ht => ?_) (coupleOpen_isQueryBoundP_commit_honest aes D ∅ hn i j hi _)
  rcases t with n | x | x
  · exact ht.elim
  · exact ⟨ht, rfl⟩
  · exact ht.elim

private theorem coupleOpen_adversary_commitLogged {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    StateT.PreservesInv ((byteWorld (C := C) aes).roles.adversary oa) (CoupleOpenCommitLogged D) :=
  OracleComp.simulateQ_run_preservesInv _ _
    (fun t => coupleOpen_streamCall_commitLogged aes D true t (.inl rfl)) oa

/-- The commit round keeps the corrupt commit cells logged when the next local steps of the honest
operators make no call. -/
private theorem coupleOpen_stepRound_commitLogged (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (hq : ∀ j, QuietStep (steps j)) :
    StateT.PreservesInv (stepRound (byteWorld (C := C) aes).roles D A state steps)
      (CoupleOpenCommitLogged D) := by
  unfold stepRound
  refine StateT.PreservesInv.bind' (coupleOpen_adversary_commitLogged aes D _) fun r => ?_
  obtain ⟨state', sent⟩ := r
  refine StateT.PreservesInv.bind' (sequenceFin_preservesInv _ fun j => ?_) fun _ =>
    StateT.PreservesInv.pure' _ _
  have hj := hq j
  split
  · exact StateT.PreservesInv.pure' _ _
  · next outbox resume heq =>
    rw [heq] at hj
    split_ifs
    · exact StateT.PreservesInv.pure' _ _
    · obtain ⟨st, hst⟩ := hj fun k => if k ∈ D.1 then sent k j else (steps k).delivered j
      rw [hst]
      simp only [ForgerWorld.roles, simulateQ_pure]
      exact StateT.PreservesInv.pure' _ _
  · exact StateT.PreservesInv.pure' _ _

/-- From an empty table, each cell at a commit input of a corrupt sender to an honest receiver
at the end of `setupPrefix` is logged with its value. -/
theorem coupleOpenCommitLogged_setupPrefix (hn : C.n ≤ 256)
    (A : NetAdversary (StreamWorld HashSpec C) C E) :
    ∀ z ∈ support ((setupPrefix aes D A).run ⟨∅, ∅, ∅, [], []⟩), CoupleOpenCommitLogged D z.2 := by
  intro z hz
  have h0 : CoupleOpenCommitLogged (C := C) D ⟨∅, ∅, ∅, [], []⟩ := fun x y hx => by simp at hx
  unfold setupPrefix at hz
  simp only [byteWorld_honest_liftComp, StateT.run_bind, mem_support_bind_iff, StateT.run_lift,
    StateT.run_get, StateT.run_pure, support_pure, Set.mem_singleton_iff, bind_assoc, pure_bind]
    at hz
  obtain ⟨x, hx, x1, -, x2, hx2, x3, hx3, rfl⟩ := hz
  have h1 := coupleOpen_adversary_commitLogged aes D A.start _ h0 x hx
  have h2 : CoupleOpenCommitLogged D x2.2 := by
    refine sequenceFin_preservesInv _ (fun i => ?_) _ h1 x2 hx2
    split_ifs with hi
    · exact StateT.PreservesInv.pure' _ _
    · have hsg : (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (x1 i) :
          PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) =
          commitRevealEcho ((byteWorld (C := C) aes).emulatedHash D) .seedGen i (x1 i) >>=
            coupleOpenKeys := rfl
      simp only []
      rw [hsg, advance_setup_start]
      exact preservesInv_simulateQ_of_bound _ _ (CoupleOpenTargetQuery (CoupleOpenCorruptCommit D))
        (fun t ht => coupleOpen_streamCall_commitLogged aes D false t (.inr ht)) _
        (isQueryBoundP_bind_zero _ _ (coupleOpen_isQueryBoundP_commitQueries aes D hn i hi _)
          fun _ => isQueryBoundP_pure _ _ _)
  obtain ⟨-, hq⟩ := startSteps_post aes D x1 x.2
    (roles_adversary_preservesInv aes A.start _ (fun x hx => by simp at hx) x hx) x2 hx2
  exact coupleOpen_stepRound_commitLogged aes D A x.1 x2.1 hq x2.2 h2 x3 hx3

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

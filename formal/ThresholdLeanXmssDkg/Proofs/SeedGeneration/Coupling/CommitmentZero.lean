module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentRead

/-!
# A seed run with no hash calls in network rounds

Only the start contributes to the observed log, so its ordinary birthday bound suffices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)
variable (P : Log → Prop)
private abbrev onLog (s : TableState C) := P s.log

private theorem stream_quiet (logged : Bool) (t : (unifSpec + StreamWorld HashSpec C).Domain)
    (h : logged = false ∨ ¬ CoupleOpenTargetQuery (fun _ => True) t) :
    StateT.PreservesInv ((byteWorld (C := C) aes).streamCall logged t) (onLog P) := by
  rcases t with n | x | x
  · exact StateT.PreservesInv.lift' _ _
  · change StateT.PreservesInv (byteCall logged (.inr x)) (onLog P)
    have hl : logged = false := h.resolve_right (fun hn => hn trivial)
    subst logged
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · intro s hs z hz
      change P z.2.log
      rw [(coupleOpen_byteCall_support false x hset s z hz).2.2]
      exact hs
    · simp only [byteCall, hset, ite_false]
      exact StateT.PreservesInv.lift' _ _
  · intro s hs z hz
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs

private theorem honest_quiet {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    StateT.PreservesInv ((byteWorld (C := C) aes).roles.honest oa) (onLog P) :=
  OracleComp.simulateQ_run_preservesInv _ _ (fun t => stream_quiet aes P false t (.inl rfl)) oa

private theorem round_quiet (A : NetAdversary HashSpec C E)
    (ha : ∀ st msg, IsQueryBoundP (A.round st msg) (IsNetHash HashSpec) 0)
    (state : A.State) (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) :
    StateT.PreservesInv (stepRound (byteWorld (C := C) aes).roles D (liftNet A) state steps) (onLog P) := by
  unfold stepRound
  refine StateT.PreservesInv.bind' (preservesInv_simulateQ_of_bound _ _
    (CoupleOpenTargetQuery (fun _ => True)) (fun t ht => stream_quiet aes P true t (.inr ht)) _
    (coupleOpen_isQueryBoundP_liftStreams_target _ _ 0 (ha _ _))) fun r => ?_
  refine StateT.PreservesInv.bind' (sequenceFin_preservesInv _ fun j => ?_) fun _ =>
    StateT.PreservesInv.pure' _ _
  split
  · exact StateT.PreservesInv.pure' _ _
  · split_ifs
    · exact StateT.PreservesInv.pure' _ _
    · exact honest_quiet aes P _
  · exact StateT.PreservesInv.pure' _ _

private theorem execute_quiet (A : NetAdversary HashSpec C E)
    (ha : ∀ st msg, IsQueryBoundP (A.round st msg) (IsNetHash HashSpec) 0) :
    ∀ (fuel : ℕ) (state : A.State)
      (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)),
    StateT.PreservesInv (executeRounds (byteWorld (C := C) aes).roles D (liftNet A) fuel state steps)
      (onLog P)
  | 0, _, _ => StateT.PreservesInv.pure' _ _
  | k + 1, st, steps => by
    simp only [executeRounds]
    split_ifs
    · exact StateT.PreservesInv.pure' _ _
    · exact StateT.PreservesInv.bind' (round_quiet aes D P A ha st steps) fun z =>
        execute_quiet A ha k z.1 z.2.1

private theorem program_log (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (high : Seed) (view : C.Party → C.Party → Parts C) (s : TableState C) (hs : (onLog P) s) :
    (onLog P) (programKeys (byteWorld aes) D param coalition high view s) := by
  apply coupleOpen_programKeys_inv aes D (onLog P) _ param coalition high view s hs
  intro t kind ps val ht
  unfold writeTable
  dsimp only
  split_ifs <;> exact ht

private theorem seed_quiet (A : NetAdversary HashSpec C E)
    (ha : ∀ st msg, IsQueryBoundP (A.round st msg) (IsNetHash HashSpec) 0)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) (state : A.State)
    (parts : C.Party → Parts C) :
    StateT.PreservesInv (rounds aes D (liftNet A) param coalition state parts) (onLog P) := by
  unfold rounds startSteps
  refine StateT.PreservesInv.bind' (sequenceFin_preservesInv _ fun i => ?_) fun steps =>
    StateT.PreservesInv.bind' (round_quiet aes D P A ha state steps) fun z =>
    StateT.preservesInv_get_bind _ fun s _ => ?_
  · split_ifs
    · exact StateT.PreservesInv.pure' _ _
    · exact honest_quiet aes P _
  · refine StateT.PreservesInv.bind' (honest_quiet aes P _) fun high =>
      StateT.PreservesInv.bind' ?_ fun _ =>
      StateT.PreservesInv.bind' (execute_quiet aes D P A ha _ z.1 z.2.1) fun _ =>
        StateT.PreservesInv.pure' _ _
    intro u hu w hw
    simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hw
    subst w
    exact program_log aes D P param coalition (Tsig.lanes4 high) (fun i j => if j ∈ D.1 then
      readReveal .seedGen ((byteWorld (C := C) aes).extract s .seedGen (Msg.hashesOf
        (z.2.2 j i)) j i) i j else parts j) u hu

/-- When every round has hash budget zero, the final log has exactly the law of the start log. -/
private theorem start_log_law (A : NetAdversary HashSpec C E)
    (ha : ∀ st msg, IsQueryBoundP (A.round st msg) (IsNetHash HashSpec) 0)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (s : TableState C) (c : HashSpec.QueryCache) :
    after (run aes D (liftNet A) param coalition) (fun _ u _ => pure u.log) s c =ᵈ
      after ((byteWorld (C := C) aes).roles.adversary (liftNet A).start)
        (fun _ u _ => pure u.log) s c := by
  unfold run
  rw [after_bind]
  apply after_congr
  intro st u cache
  let m := (byteWorld (C := C) aes).roles.honest (liftComp (OverPermutation.sequenceFin
    fun (_ : C.Party) => (sampleParts : ProbComp (Parts C))) _) >>= fun parts =>
      rounds aes D (liftNet A) param coalition st parts
  have hpres : StateT.PreservesInv m (onLog (· = u.log)) :=
    StateT.PreservesInv.bind' (honest_quiet aes _ _) (seed_quiet aes D _ A ha param coalition st)
  change ((simulateQ HashSpec.romImpl (m.run u)).run cache >>= _) =ᵈ _
  refine (EvalDistEq.bind_congr_of_support _ (g := fun _ => pure u.log) fun z hz => ?_).trans
    (EvalDistEq.bind_const _ _)
  change pure z.1.2.log =ᵈ pure u.log
  rw [show z.1.2.log = u.log from hpres u rfl z.1 (mem_support_of_mem_support_simulateQ_run _ _
    cache hz)]

/-- A zero round budget gives the birthday bound of the start alone, for every committee. -/
theorem start_only (A : NetAdversary HashSpec C E) (start : ℕ)
    (hb : IsQueryBoundP A.start (IsNetHash HashSpec) start)
    (ha : ∀ st msg, IsQueryBoundP (A.round st msg) (IsNetHash HashSpec) 0)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) (cache : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl ((run aes D (liftNet A) param coalition).run
      ⟨∅, ∅, ∅, [], []⟩)).run' cache}[TwoOpenings C z.2.log] ≤
      ((start * (start - 1) / 2 : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let init : TableState C := ⟨∅, ∅, ∅, [], []⟩
  have h0 : CoupleOpenLogInTable init := fun e he => by simp [init] at he
  have htable := coupleOpenTableTwo_simulateQ_empty aes true (liftStreams (C := C) A.start) start
    (coupleOpen_isQueryBoundP_liftStreams_target _ _ _ hb) init rfl cache
  have hlog := (start_log_law aes D A ha param coalition init cache).prEvent_eq (TwoOpenings C)
  simp only [after, bind_pure_comp, prEvent_map] at hlog
  rw [StateT.run'_eq, prEvent_map]
  refine (le_of_eq hlog).trans ((prEvent_mono_of_support _ _ (fun w => CoupleOpenTableTwo (C := C)
    w.1.2.table) fun w hw he => ?_).trans ?_)
  · exact coupleOpenTableTwo_of_twoOpenings _ (coupleOpen_simulateQ_logInTable aes true _
      init h0 w.1 (mem_support_of_mem_support_simulateQ_run _ _ cache hw)) he
  · simp only [StateT.run'_eq, prEvent_map] at htable
    exact htable

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

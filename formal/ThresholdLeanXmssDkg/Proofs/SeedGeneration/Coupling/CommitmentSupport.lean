module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentStages

/-!
# Coverage at the end of the pre-vote log

The single allowed input of each header is chosen at the commit or reveal round.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys
variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

private theorem round_cover (A : NetAdversary (StreamWorld HashSpec C) C E) (st : A.State)
    (steps : C.Party → LocalStep C E) (a : Allowed C) (b : (C.Party → Mail C E) → Allowed C)
    (inc : ∀ sent p x, a p = some x → b sent p = some x)
    (local_ok : ∀ i, i ∉ D.1 → ∀ outbox resume, steps i = .wait outbox resume →
      ∀ sent, StateT.PreservesInv ((byteWorld (C := C) aes).roles.honest
        (advance (resume (inbox D steps sent i)))) (Covered (b sent)))
    (s : TableState C) (hs : Covered a s) :
    ∀ z ∈ support ((stepRound (byteWorld (C := C) aes).roles D A st steps).run s),
      Covered (b z.1.2.2) z.2 := by
  intro z hz
  simp only [stepRound, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w,hw,v,hv,rfl⟩ := hz
  have h := cover_mono (inc w.1.2) (cover_adv aes a _ s hs w hw)
  refine sequenceFin_preservesInv _ (fun i => ?_) w.2 h v hv
  split
  · exact StateT.PreservesInv.pure' _ _
  · next outbox resume he =>
    split_ifs with hi
    · exact StateT.PreservesInv.pure' _ _
    · exact local_ok i hi outbox resume he w.1.2
  · exact StateT.PreservesInv.pure' _ _

private theorem quiet_echo {i : C.Party} {own : Parts C} {cm rv : Mail C E} {st : LocalStep C E}
    (h : CoupleOpenEchoStage aes D i own cm rv st) : QuietStep st := by
  rcases h with rfl | ⟨_,_,_,_,keys,_,_,box,rfl⟩
  · trivial
  · intro msg
    unfold exchangeResume
    split_ifs
    · exact ⟨_,coupleOpen_advance_pure _⟩
    · rw [advance_require_bind]
      split_ifs <;> exact ⟨_,coupleOpen_advance_pure _⟩

private theorem last_round (A : NetAdversary (StreamWorld HashSpec C) C E) (st : A.State)
    (steps : C.Party → LocalStep C E) (a : Allowed C) (hq : ∀ i, i ∉ D.1 → QuietStep (steps i)) :
    StateT.PreservesInv (executeRounds (byteWorld (C := C) aes).roles D A 1 st steps) (Covered a) := by
  simp only [executeRounds]
  split_ifs
  · exact StateT.PreservesInv.pure' _ _
  · refine StateT.PreservesInv.bind' (round_cover aes D A st steps a (fun _ => a)
      (fun _ _ _ h => h) ?_) fun _ => StateT.PreservesInv.pure' _ _
    intro i hi box resume he sent
    have h := hq i hi
    rw [he] at h
    obtain ⟨v,hv⟩ := h (inbox D steps sent i)
    rw [hv]
    exact StateT.PreservesInv.pure' _ _

private theorem two_rounds (hn : C.n ≤ 256) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (st : A.State) (steps : C.Party → LocalStep C E) (parts : C.Party → Parts C)
    (hr : Reveal aes D parts steps) (s : TableState C) (hc : Covered (first D parts) s) :
    ∀ z ∈ support ((executeRounds (byteWorld (C := C) aes).roles D A 2 st steps).run s),
      ∃ a : Allowed C, Covered a z.2 := by
  intro z hz
  rw [executeRounds] at hz
  split at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨_,hc⟩
  · rw [StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w,hw,hz⟩ := hz
    let b := opened D parts steps
    have hcover : Covered (b w.1.2.2) w.2 := by
      refine round_cover aes D A st steps (first D parts) b (fun sent p x h => ?_) ?_ s hc w hw
      · simp only [b, opened, h, Option.orElse_some]
      · intro i hi box resume he sent
        obtain ⟨cm,hd | hwait⟩ := hr i hi
        · rw [hd] at he
          cases he
        · rw [he] at hwait
          cases hwait
          exact cover_hon aes _ _ (reveal_resume aes D hn parts steps sent hr i cm)
    have hquiet : ∀ i, i ∉ D.1 → QuietStep (w.1.2.1 i) := by
      intro i hi
      obtain ⟨cm,hstage⟩ := hr i hi
      exact quiet_echo aes D (coupleOpenEchoStage_stepRound aes D A st steps s i hi (parts i)
        cm hstage w hw)
    exact ⟨_,last_round aes D A w.1.1 w.1.2.1 _ hquiet w.2 hcover z hz⟩

private theorem covered_tail (hn : C.n ≤ 256) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) (st : A.State)
    (parts : C.Party → Parts C) (steps : C.Party → LocalStep C E)
    (hi : ∀ i, i ∉ D.1 → ∃ cs, steps i = commitStep aes D i (parts i) cs)
    (s : TableState C) (hs : Covered (first D parts) s) :
    ∀ z ∈ support ((tail aes D A param coalition st parts steps).run s),
      ∃ a : Allowed C, Covered a z.2 := by
  intro z hz
  have high_eq : (liftM ($ᵗ BitVec 256 : ProbComp _) :
      OracleComp (unifSpec + StreamWorld HashSpec C) _) = liftComp ($ᵗ BitVec 256 : ProbComp _) _ := rfl
  simp only [tail, high_eq, readLog, StateT.run_map, StateT.run_get, map_pure, byteWorld_honest_liftComp,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w,hw,high,_,v,hv,rfl⟩ := hz
  obtain ⟨hbefore,hr⟩ := commit_round aes D A st parts steps hi s hs w hw
  exact two_rounds aes D hn A w.1.1 w.1.2.1 parts hr _ (cover_program aes D _ param coalition
    (Tsig.lanes4 high) (fun i j => if j ∈ D.1 then logView w.2.log w.1.2.2 i j else parts j) w.2
    hbefore) v hv

/-- From an empty table, the run that skips self-commitments ends with at most one unlogged
input per header when headers are unique. -/
theorem experiment_covered (hn : C.n ≤ 256) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) :
    ∀ z ∈ support ((experiment aes D true A param coalition).run ⟨∅, ∅, ∅, [], []⟩),
      ∃ a : Allowed C, Covered a z.2 := by
  intro z hz
  simp only [experiment, StateT.run_bind, byteWorld_honest_liftComp, StateT.run_lift,
    mem_support_bind_iff, bind_assoc, pure_bind] at hz
  obtain ⟨w,hw,parts,_,v,hv,hz⟩ := hz
  have h0 : Covered (first D parts) (⟨∅, ∅, ∅, [], []⟩ : TableState C) := by
    intro p x hx
    simpa [row] using hx.2
  have h1 := cover_adv aes (first D parts) A.start _ h0 w hw
  exact covered_tail aes D hn A param coalition w.1 parts v.1
    (initial_steps aes D parts w.2 v hv) v.2 (initial_cover aes D hn parts w.2 h1 v hv) z hz

/-- The experiment keeps every logged answer in the setup table. -/
theorem experiment_logged (erase : Bool) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) :
    StateT.PreservesInv (experiment aes D erase A param coalition) CoupleOpenLogInTable := by
  have h : Consistent aes D (fun m => StateT.PreservesInv m CoupleOpenLogInTable) := {
    pure := fun a => StateT.PreservesInv.pure' a _
    bind := fun _ _ => StateT.PreservesInv.bind'
    network := fun l oa => coupleOpen_simulateQ_logInTable aes l oa
    read := by intro s hs z hz; simp [readLog] at hz; simpa [hz] using hs
    program := by
      intro param coal high view s hs z hz
      simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact coupleOpen_programKeys_logInTable aes D param coal high view s hs }
  exact h.experiment_ok _ _ _ _

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

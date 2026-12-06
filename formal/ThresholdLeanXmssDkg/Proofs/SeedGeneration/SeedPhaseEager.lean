module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.SeedHideGhost
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.Guess

/-!
# Sampling operator parts before seed generation

Coin draws commute with the computation in the stream world. All operators can draw their parts
before the first network step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open OracleComp OracleSpec ENNReal

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- A run of a bind in the proof world with a first part equal in law. -/
theorem run_bind_congr_left {α β : Type} {ma mb : OracleComp (unifSpec + StreamWorld hs C) α}
    (h : ∀ w, (simulateQ worldImpl ma).run w =ᵈ (simulateQ worldImpl mb).run w)
    (k : α → OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C) :
    (simulateQ worldImpl (ma >>= k)).run w =ᵈ (simulateQ worldImpl (mb >>= k)).run w := by
  simp only [simulateQ_bind, StateT.run_bind]
  exact EvalDistEq.bind_left (h w) _

/-- A run of a bind in the proof world with continuations equal in law. -/
theorem run_bind_congr_right {α β : Type} (m : OracleComp (unifSpec + StreamWorld hs C) α)
    {k k' : α → OracleComp (unifSpec + StreamWorld hs C) β}
    (h : ∀ a w, (simulateQ worldImpl (k a)).run w =ᵈ (simulateQ worldImpl (k' a)).run w)
    (w : World hs C) :
    (simulateQ worldImpl (m >>= k)).run w =ᵈ (simulateQ worldImpl (m >>= k')).run w := by
  simp only [simulateQ_bind, StateT.run_bind]
  exact EvalDistEq.bind_right _ fun p => h p.1 p.2

/-- A draw of coins commutes with a computation of the world. -/
private theorem run_coins_comm {α β γ : Type} (x : ProbComp β)
    (m : OracleComp (unifSpec + StreamWorld hs C) α)
    (k : α → β → OracleComp (unifSpec + StreamWorld hs C) γ) (w : World hs C) :
    (simulateQ worldImpl (m >>= fun a => liftComp x _ >>= fun b => k a b)).run w =ᵈ
      (simulateQ worldImpl (liftComp x _ >>= fun b => m >>= fun a => k a b)).run w := by
  simp only [simulateQ_bind, StateT.run_bind, run_liftComp_coins, bind_map_left]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- A draw of coins that nothing reads leaves the law of a run. -/
private theorem run_coins_unused {α β : Type} (x : ProbComp β)
    (m : OracleComp (unifSpec + StreamWorld hs C) α) (w : World hs C) :
    (simulateQ worldImpl (liftComp x _ >>= fun _ => m)).run w =ᵈ (simulateQ worldImpl m).run w := by
  simp only [simulateQ_bind, StateT.run_bind, run_liftComp_coins, bind_map_left]
  exact OracleComp.EvalDistEq.bind_const _ _

/-- The coin draws for the tail can precede the computation at the head. -/
private theorem run_cons_coins {n : ℕ} {α β : Type} (m : OracleComp (unifSpec + StreamWorld hs C) α)
    (tailL : OracleComp (unifSpec + StreamWorld hs C) (Fin n → α)) (coins : ProbComp (Fin n → β))
    (tailR : (Fin n → β) → OracleComp (unifSpec + StreamWorld hs C) (Fin n → α))
    (tail : ∀ w, (simulateQ worldImpl tailL).run w =ᵈ
      (simulateQ worldImpl (liftComp coins _ >>= tailR)).run w) (w : World hs C) :
    (simulateQ worldImpl (m >>= fun head => tailL >>= fun rest =>
        pure (Fin.cases head rest : Fin (n + 1) → α))).run w =ᵈ
      (simulateQ worldImpl (liftComp coins _ >>= fun bs => m >>= fun head => tailR bs >>= fun rest =>
        pure (Fin.cases head rest : Fin (n + 1) → α))).run w := by
  refine (run_bind_congr_right m (k' := fun head => liftComp coins _ >>= fun bs =>
    tailR bs >>= fun rest => pure (Fin.cases head rest : Fin (n + 1) → α)) (fun head w => ?_) w).trans ?_
  · have := run_bind_congr_left tail (fun rest => pure (Fin.cases head rest : Fin (n + 1) → α)) w
    simpa only [bind_assoc] using this
  · exact run_coins_comm coins m (fun head bs => tailR bs >>= fun rest =>
      pure (Fin.cases head rest : Fin (n + 1) → α)) w

/-- If each position outside `P` starts with a coin draw, all these draws can precede the
sequence. -/
theorem run_sequenceFin_coins {n : ℕ} {α β : Type} (P : Fin n → Prop) [DecidablePred P]
    (x : Fin n → ProbComp β) (m0 : Fin n → OracleComp (unifSpec + StreamWorld hs C) α)
    (h : Fin n → β → OracleComp (unifSpec + StreamWorld hs C) α) (w : World hs C) :
    (simulateQ worldImpl (OverPermutation.sequenceFin fun i =>
        if P i then m0 i else liftComp (x i) _ >>= h i)).run w =ᵈ
      (simulateQ worldImpl (liftComp (OverPermutation.sequenceFin x) _ >>= fun xs =>
        OverPermutation.sequenceFin fun i => if P i then m0 i else h i (xs i))).run w := by
  induction n generalizing w with
  | zero =>
    simp only [OverPermutation.sequenceFin, liftComp_pure, pure_bind]
    exact EvalDistEq.rfl
  | succ n ih =>
    have tail := ih (fun i => P i.succ) (fun i => x i.succ) (fun i => m0 i.succ) (fun i => h i.succ)
    simp only [OverPermutation.sequenceFin, liftComp_bind, liftComp_pure, bind_assoc, pure_bind,
      Fin.cases_zero, Fin.cases_succ]
    by_cases h0 : P 0
    · simp only [h0, ↓reduceIte]
      refine (run_cons_coins (m0 0) _ _ _ tail w).trans ?_
      exact (run_coins_unused (x 0) _ w).symm
    · simp only [h0, ↓reduceIte, bind_assoc]
      exact run_bind_congr_right _ (fun b0 w => run_cons_coins (h 0 b0) _ _ _ tail w) w

end ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (D : Coalition C)

/-- The parts of every operator, one draw of `sampleParts` for each. -/
def allParts : ProbComp (C.Party → Parts C) := OverPermutation.sequenceFin fun _ => sampleParts

/-- `seedGenGhost` with the parts `own` of the operator. -/
def seedGenGhostWith (i : C.Party) (own : Parts C) :
    PartyM (StreamWorld hs C) C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) := do
  let (k, view) ← commitRevealEchoGhost hash .seedGen i own
  pure (⟨halfOf 0 k.1, k.2.1, k.2.2⟩, view)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem seedGenGhost_eq (i : C.Party) :
    (seedGenGhost hash i : PartyM (StreamWorld hs C) C E RealSpec _) =
      localStep (liftComp sampleParts _) >>= seedGenGhostWith hash i := rfl

/-- The first steps of the seed generation with the parts drawn first. -/
private theorem run_startSteps_seedGenGhost (w : World hs C) :
    (simulateQ worldImpl (startSteps publicRoles D fun i =>
        (seedGenGhost hash i : PartyM (StreamWorld hs C) C E RealSpec _))).run w =ᵈ
      (simulateQ worldImpl (liftComp allParts _ >>= fun own => startSteps publicRoles D fun i =>
        seedGenGhostWith (E := E) hash i (own i))).run w := by
  simp only [startSteps, publicRoles, seedGenGhost_eq, advance_localStep_bind]
  exact run_sequenceFin_coins (fun i => i ∈ D.1) (fun _ => sampleParts) (fun _ => pure (.done none))
    (fun i own => advance (seedGenGhostWith (E := E) hash i own).run) w

/-- `seedPhaseGhost` with the parts `own` of the operators. -/
def seedPhaseGhostWith (A : NetAdversary (StreamWorld hs C) C E) (own : C.Party → Parts C) :
    OracleComp (unifSpec + StreamWorld hs C) ((A.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
      (C.Party → Option (C.Party → Parts C))) := do
  let state ← A.start
  let (state, out) ← executePhase publicRoles D A setupRounds state fun i =>
    seedGenGhostWith (E := E) hash i (own i)
  let keys := fun i => (out i).map Prod.fst
  let (state, ok) ← voteRound publicRoles D A state fun i => (keys i).map fun k =>
    hash.voteSeed k.publicParam
  pure ((state, keys, ok), fun i => (out i).map Prod.snd)

/-- In the proof world, the ghost seed phase is equal in law to the draw of all parts followed
by the ghost seed phase on these parts. -/
theorem run_seedPhaseGhost_eager (A : NetAdversary (StreamWorld hs C) C E) (w : World hs C) :
    (simulateQ worldImpl (seedPhaseGhost hash D A)).run w =ᵈ
      (simulateQ worldImpl (liftComp allParts _ >>= seedPhaseGhostWith hash D A)).run w := by
  unfold seedPhaseGhost seedPhaseGhostWith executePhase
  refine EvalDistEq.trans ?_ (run_coins_comm allParts A.start _ w)
  refine run_bind_congr_right A.start (fun state w => ?_) w
  have first := fun w => run_bind_congr_left
    (fun w => run_startSteps_seedGenGhost (E := E) hash D w)
    (fun steps => executeRounds publicRoles D A setupRounds state steps) w
  refine EvalDistEq.trans (run_bind_congr_left first _ w) ?_
  simp only [bind_assoc]
  exact EvalDistEq.rfl

end ThresholdLeanXmss.Dkg.SeedGeneration

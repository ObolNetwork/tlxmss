module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Assembly
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerComplete
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.HitTransfer

/-!
# The first coupling with the trace of the adversary

The right-hand program runs the adversary with a trace, so a guess of a seed is visible on it.

The instrumented run couples with it by the step family of the first lane.

On the good branch the traces, the public keys and the seeds of the two runs are equal.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec Digest SigningCacheTrace relTriple_simulateQ_bind_bounded_firstLane)
open XmssSecurity.FirstLaneOracleSimulation
open XmssSecurity.RevealProbeOracleSimulation (emitObservedTrace advanceObserved_eq_none_append
  advanceObserved_eq_none_iff_runObserved_eq_true)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The right-hand program with a trace -/

/-- The end of the eager game with the instrumented signer, for an output with a forgery. -/
noncomputable def leftFinishOf {α : Type} (pk : PublicKeyA)
    (forgeryOf : α → SufCma.Forgery Xmss.Message AnswerA) (y : α) (s : CountState) :
    ProbComp ((((SufCma.Forgery Xmss.Message AnswerA × SLog) × Bool) × α) × CountState) :=
  (fun x => ((x.1, y), x.2)) <$> leftFinishLedger pk (forgeryOf y) s

/-- The end of the right-hand program, for an output with a forgery. -/
noncomputable def rightFinishOf {α : Type} (r : RightStart) (pk : PublicKeyA)
    (forgeryOf : α → SufCma.Forgery Xmss.Message AnswerA) (y : α) (s : RightState) :
    OracleComp GlobalFirstLaneWorld ((RightResult × α) × RightState) :=
  (fun x => ((x.1, y), x.2)) <$> rightFinish r pk (forgeryOf y) s

/-- The result of the right-hand program with a trace.

It is the start, the public key, the result with the output of the adversary, and the state. -/
abbrev RightTraced :=
  RightStart × PublicKeyA × ((RightResult × (SufCma.Forgery Xmss.Message AnswerA × List Event)) ×
    RightState)

/-- The result of the right-hand program in a result with a trace. -/
def RightTraced.plain (y : RightTraced) : RightStart × (RightResult × RightState) :=
  (y.1, (y.2.2.1.1, y.2.2.2))

/-- The trace of the adversary in a result with a trace. -/
def RightTraced.trace (y : RightTraced) : List Event := y.2.2.1.2.2

/-- A result of the right-hand experiment with a trace, without the trace. -/
def plainOf (y : (GlobalChainValueIndex → Digest) ×
    (RightTraced × ActionTrace GlobalChainValueIndex)) :
    (GlobalChainValueIndex → Digest) ×
      ((RightStart × (RightResult × RightState)) × ActionTrace GlobalChainValueIndex) :=
  (y.1, (y.2.1.plain, y.2.2))

/-- The right-hand program with the trace of the adversary.

It runs the adversary with a trace, and it also returns the public key. -/
noncomputable def rightProgramTraced (a : AdvD) : OracleComp GlobalFirstLaneWorld RightTraced := do
  let r ← liftProbComp rightStartLaw
  let s ← rightInitial r
  let x ← (simulateQ (rightImpl r) (withTrace a.main (rightPublicKey r s))).run s
  let w ← rightFinishOf r (rightPublicKey r s) Prod.fst x.1 x.2
  let _ ← globalFirstLaneLiftRevealProbe
    (emitObservedTrace (rightResultProbes r (w.1.1, w.2)))
  pure (r, rightPublicKey r s, w)

/-! ## The run with an output that has a forgery -/

/-- The check of the forgery couples for an output with a forgery, from the check with the ledger.
-/
theorem rightTerminalOf {countLimit hitLimit : ℕ}
    (hterminal : RightTerminalCouplingLedger countLimit hitLimit) {α : Type}
    (forgeryOf : α → SufCma.Forgery Xmss.Message AnswerA) (v : View)
    (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA) (initial : StateE) (r : RightStart)
    (y : α) (used fuel : ℕ) (left : CountState) (right : RightState)
    (trace : ActionTrace GlobalChainValueIndex) (hfuel : 172 ≤ fuel)
    (hrel : RightRelLedger v table pk initial r left right trace)
    (hcount : hazardCount trace ≤ used) (htotal : used + fuel ≤ countLimit) :
    RelTriple (leftFinishOf pk forgeryOf y left)
      ((simulateQ (eagerTraceImpl table) (rightFinishOf r pk forgeryOf y right)).run)
      (fun x z =>
        (x.1 = z.1.1 ∧ RightRelLedger v table pk initial r x.2 z.1.2 (trace ++ z.2) ∧
          hazardCount (trace ++ z.2) ≤ countLimit) ∨
        CombinedHit table (enforceHazardTrace hitLimit (trace ++ z.2))) := by
  unfold leftFinishOf rightFinishOf
  rw [simulateQ_map, WriterT.run_map]
  refine relTriple_map (relTriple_post_mono
    (hterminal v table pk initial r (forgeryOf y) used fuel left right trace hfuel hrel hcount
      htotal) ?_)
  rintro x z (⟨h1, h2, h3⟩ | h4)
  · exact Or.inl ⟨by simp [h1], h2, h3⟩
  · exact Or.inr h4

/-- The run of the adversary and the check couples, for an output with a forgery.

The result holds the output of the adversary. -/
theorem relTriple_rightRunOf (hstep : RightStepCouplingLedger) (countLimit hitLimit : ℕ)
    (hterminal : RightTerminalCouplingLedger countLimit hitLimit) (hlimits : countLimit ≤ hitLimit)
    (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA) (initial : StateE)
    (r : RightStart) (q : ℕ) {α : Type} (forgeryOf : α → SufCma.Forgery Xmss.Message AnswerA)
    (main : OracleComp AdversarySpec α)
    (hmain : IsQueryBoundP main (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q)
    (left : CountState) (right : RightState) (trace : ActionTrace GlobalChainValueIndex)
    (hrel : RightRelLedger v table pk initial r left right trace)
    (hused : hazardCount trace + (q + 172) ≤ countLimit) :
    RelTriple
      ((simulateQ (countImpl v) main).run left >>= fun x => leftFinishOf pk forgeryOf x.1 x.2)
      ((simulateQ (eagerTraceImpl table) (do
        let x ← (simulateQ (rightImpl r) main).run right
        rightFinishOf r pk forgeryOf x.1 x.2)).run)
      (fun x z =>
        (x.1 = z.1.1 ∧ RightRelLedger v table pk initial r x.2 z.1.2 (trace ++ z.2) ∧
          hazardCount (trace ++ z.2) ≤ countLimit) ∨
        CombinedHit table (enforceHazardTrace hitLimit (trace ++ z.2))) := by
  refine relTriple_simulateQ_bind_bounded_firstLane table (countImpl v) (rightImpl r)
    (leftFinishOf pk forgeryOf) (rightFinishOf r pk forgeryOf) stepCost
    (RightRelLedger v table pk initial r) (fun _ _ => True) RightBudgetLedger ?_ ?_ countLimit
    hitLimit ?_ (hazardCount trace) (q + 172) main left right ⟨by simpa using hmain, by omega⟩
    trace hrel le_rfl trivial hused hlimits
  · rintro input next fuel leftState result ⟨hbound, hfuel⟩ -
    rw [isQueryBoundP_query_bind_iff] at hbound
    rcases input with (n | x) | request
    · exact ⟨by simp [stepCost], by
        simpa [stepCost, RightBudgetLedger] using ⟨hbound.2 result.1, hfuel⟩⟩
    · have hhash : SufCma.IsAdversaryHash HashSpec RequestA AnswerA (Sum.inl (Sum.inr x)) := by
        simp [SignatureAlg.IsHashQuery]
      have hpos : 0 < fuel - 172 := hbound.1.resolve_left (not_not_intro hhash)
      refine ⟨by simp only [stepCost]; omega, ?_, by simp only [stepCost]; omega⟩
      have h := hbound.2 result.1
      rw [ite_eq_left_of_eq_true _ _ (eq_true hhash)] at h
      simp only [stepCost]
      rw [Nat.sub_right_comm]
      exact h
    · exact ⟨by simp [stepCost], by
        simpa [stepCost, RightBudgetLedger] using ⟨hbound.2 result.1, hfuel⟩⟩
  · intro used input leftState rightState trace' hrel' hcount _
    refine relTriple_post_mono (hstep v table pk initial r used input leftState rightState trace'
      hrel' hcount) ?_
    rintro x y (⟨h1, h2, h3⟩ | h)
    · exact Or.inl ⟨h1, h2, h3, trivial⟩
    · exact Or.inr h
  · intro value used fuel leftState rightState trace' hbudget hrel' hcount _ htotal
    exact rightTerminalOf hterminal forgeryOf v table pk initial r value used fuel leftState
      rightState trace' hbudget.2 hrel' hcount htotal

/-! ## The two runs in the form of the composition -/

/-- The instrumented run is the run of `countImpl` on the adversary with a trace, then the check. -/
theorem instrumentedRun_eq_count (j : StartLaw) (a : AdvD) :
    instrumentedRun j a = (do
      let z ← j
      let x ← (simulateQ (countImpl z.2) (withTrace a.main z.1.1.1)).run (countStart z) >>=
        fun x => leftFinishOf z.1.1.1 Prod.fst x.1 x.2
      pure ((((z.1.1, x.1.1), x.2.2), z.2), x.2.1.2.2, x.1.2.2)) := by
  unfold instrumentedRun ledgerPreparedRun
  simp only [map_bind]
  refine bind_congr fun z => ?_
  simp only [countStart, countImpl_run, leftFinishOf, leftFinishLedger, checkTraced, bind_assoc,
    bind_map_left, map_pure, Functor.map_map]

/-- The right-hand program with a trace on one table is the start, the first state and the run.

Then come the probes. -/
theorem simulate_rightProgramTraced (a : AdvD) (table : GlobalChainValueIndex → Digest) :
    (simulateQ (eagerTraceImpl table) (rightProgramTraced a)).run = (do
      let r ← rightStartLaw
      let y ← (simulateQ (eagerTraceImpl table) (rightInitial r)).run
      let w ← (simulateQ (eagerTraceImpl table) (do
        let x ← (simulateQ (rightImpl r) (withTrace a.main (rightPublicKey r y.1))).run y.1
        rightFinishOf r (rightPublicKey r y.1) Prod.fst x.1 x.2)).run
      pure ((r, rightPublicKey r y.1, w.1),
        y.2 ++ (w.2 ++ liftGlobalChainTrace (rightResultProbes r (w.1.1.1, w.1.2))))) := by
  have hsplit : ∀ (r : RightStart) (s : RightState), (do
      let x ← (simulateQ (rightImpl r) (withTrace a.main (rightPublicKey r s))).run s
      let w ← rightFinishOf r (rightPublicKey r s) Prod.fst x.1 x.2
      globalFirstLaneLiftRevealProbe
        (emitObservedTrace (rightResultProbes r (w.1.1, w.2)))
      pure (r, rightPublicKey r s, w)) = (fun w => (r, rightPublicKey r s, w)) <$> (do
      let w ← (do
        let x ← (simulateQ (rightImpl r) (withTrace a.main (rightPublicKey r s))).run s
        rightFinishOf r (rightPublicKey r s) Prod.fst x.1 x.2)
      let _ ← globalFirstLaneLiftRevealProbe
        (emitObservedTrace (rightResultProbes r (w.1.1, w.2)))
      pure w) := by
    intro r s
    simp only [bind_assoc, map_bind, map_pure]
  rw [rightProgramTraced, simulateQ_bind, WriterT.run_bind',
    simulate_eagerTrace_liftProbComp, bind_map_left]
  refine bind_congr fun r => ?_
  dsimp only [Function.comp_def]
  rw [simulateQ_bind, WriterT.run_bind', map_bind]
  refine bind_congr fun y => ?_
  rcases y with ⟨s, t⟩
  dsimp only
  rw [hsplit, simulateQ_map, WriterT.run_map,
    simulate_eagerTrace_bind_lift_emitObservedTrace_keep table _
      (fun w : (RightResult × (SufCma.Forgery Xmss.Message AnswerA × List Event)) × RightState =>
        rightResultProbes r (w.1.1, w.2)) (fun w => rightProbes_agrees table r _)]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

/-- The right-hand experiment with a trace draws the public start before the table, in law. -/
theorem eagerExperiment_rightProgramTraced (a : AdvD) :
    (do
      let p ← (do
        let r ← rightStartLaw
        let table ← independentGlobalChainValueTable
        pure (r, table))
      let y ← (simulateQ (eagerTraceImpl p.2) (rightInitial p.1)).run
      let w ← (simulateQ (eagerTraceImpl p.2) (do
        let x ← (simulateQ (rightImpl p.1) (withTrace a.main (rightPublicKey p.1 y.1))).run y.1
        rightFinishOf p.1 (rightPublicKey p.1 y.1) Prod.fst x.1 x.2)).run
      pure (p.2, ((p.1, rightPublicKey p.1 y.1, w.1),
        y.2 ++ (w.2 ++ liftGlobalChainTrace (rightResultProbes p.1 (w.1.1.1, w.1.2)))))) =ᵈ
      eagerExperiment (rightProgramTraced a) := by
  unfold eagerExperiment
  simp only [simulate_rightProgramTraced, bind_assoc, pure_bind]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-! ## The coupling with the trace -/

/-- The good branch of the coupling with the ledger.

It holds the finish relation, the monitored trace, the hazard budget and the encoding clause. -/
def RightGood (q : ℕ) (z : (Outcome × View) × SigningCacheTrace)
    (y : (GlobalChainValueIndex → Digest) ×
      ((RightStart × (RightResult × RightState)) × ActionTrace GlobalChainValueIndex)) : Prop :=
  FinishMatches z.1.1 z.1.2 ((y.2.1.1.view, y.1), y.2.1.1.edgeHigh) y.2.1.2.1.1 y.2.1.2.1.2
      (rightMonitored y) (rightResultProbes y.2.1.1 y.2.1.2) ∧
    y.2.2.chainActions = (rightMonitored y).trace ++ rightResultProbes y.2.1.1 y.2.1.2 ∧
    hazardCount y.2.2 ≤ q + 172 + forgeryProbeCount ∧
    EncodingLinked z.1.2.secretKey z.2 z.1.1.2 y.2.2.encodingActions

/-- The coupling of the instrumented run with the right-hand experiment with a trace.

Each pair has a hit of the enforced trace, or the good branch with three equalities. -/
def RightCouplingTraced (j : StartLaw) : Prop :=
  ∀ (q : ℕ) (a : AdvD),
    (∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q) →
    RelTriple (instrumentedRun j a) (eagerExperiment (rightProgramTraced a)) fun x y =>
      CombinedHit y.1 (enforceHazardTrace (q + 172 + forgeryProbeCount) y.2.2) ∨
      -- The traces of the adversary, the public keys and the seeds are equal.
      (RightGood q (x.1, x.2.1) (plainOf y) ∧ x.2.2 = y.2.1.trace ∧ x.1.1.1.1.1 = y.2.1.2.1 ∧
        x.1.1.1.1.2.key.publicParam = y.2.1.1.key.publicParam ∧
        x.1.1.1.1.2.key.seed = y.2.1.1.key.seed)

/-- The traced coupling follows from the joint start, the first state, the step and the check.

The check has ordered limits. -/
theorem rightCouplingTraced_of_steps (j : StartLaw) (hj : Starts j) (hfree : EncodingFreeStart j)
    (hjoint : JointStart j) (hstart : RightStartRelLedger j) (hstep : RightStepCouplingLedger)
    (hterminal : RightTerminalOrderedLedger) : RightCouplingTraced j := by
  intro q a hadv
  rw [instrumentedRun_eq_count]
  refine relTriple_of_evalDistEq_right (eagerExperiment_rightProgramTraced a) ?_
  refine relTriple_bind (relTriple_with_support hjoint) ?_
  rintro z ⟨r, table⟩ ⟨hmatch, hz, -⟩
  obtain ⟨hpk, hrel, hzero⟩ := hstart hj hfree z hz r table hmatch
    (rightInitialState r table, liftGlobalChainTrace (globalIndicesRevealTrace table topEndIndices))
    (by rw [simulate_eagerTrace_rightInitial]; exact (mem_support_pure_iff _ _).2 rfl)
  dsimp only
  rw [simulate_eagerTrace_rightInitial, pure_bind]
  dsimp only at hpk hrel hzero ⊢
  rw [hpk]
  refine relTriple_bind (relTriple_with_support (relTriple_rightRunOf hstep (q + 172)
    (q + 172 + forgeryProbeCount) (hterminal _ _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    z.2 table z.1.1.1 z.1.1.2 r q Prod.fst (withTrace a.main z.1.1.1)
    (isQueryBoundP_withTrace a.main z.1.1.1 _ q (hadv _)) (countStart z) _ _ hrel
    (by omega))) ?_
  rintro x w ⟨hpost, hx, -⟩
  apply relTriple_pure_pure
  rcases hpost with ⟨hres, hrel', hcount⟩ | hhit
  swap
  · left
    rw [← List.append_assoc]
    exact CombinedHit.enforce_append_of_prefix _ _ _ _ hhit
  right
  have hlog : x.1.1.1.2 = x.2.1.2.1 := by
    rw [mem_support_bind_iff] at hx
    obtain ⟨u, -, hu⟩ := hx
    rw [leftFinishOf, leftFinishLedger, Functor.map_map, support_map] at hu
    obtain ⟨b, -, rfl⟩ := hu
    rfl
  have hres1 : x.1.1 = w.1.1.1 := congrArg Prod.fst hres
  have hres2 : x.1.2 = w.1.1.2 := congrArg Prod.snd hres
  have hss := hrel'.1.1
  have hmon : rightMonitored (table, ((r, (w.1.1.1, w.1.2)),
      liftGlobalChainTrace (globalIndicesRevealTrace table topEndIndices) ++
        (w.2 ++ liftGlobalChainTrace (rightResultProbes r (w.1.1.1, w.1.2))))) =
      ⟨w.1.2.causal, (liftGlobalChainTrace (globalIndicesRevealTrace table topEndIndices) ++
        w.2).chainActions⟩ := by
    simp only [rightMonitored, ActionTrace.chainActions_append,
      liftGlobalChainTrace_chainActions, ← List.append_assoc, List.length_append,
      Nat.add_sub_cancel, List.take_left']
  refine ⟨?_, ?_, rfl, hmatch.2.2.1, hmatch.2.2.2.1⟩
  · simp only [RightGood, plainOf, RightTraced.plain]
    rw [hmon]
    dsimp only
    have hlogs : w.1.1.1.1.2 = x.2.1.2.1 := by rw [← hres1]; exact hlog
    refine ⟨⟨hss.2.1, Or.inr ⟨by rw [hres1], hss.2.2.2.2.1, hlogs ▸ hss.2.2.2.2.2, ?_⟩⟩, ?_, ?_,
      ?_⟩
    · intro s e hwon hsig _ hdec
      obtain ⟨-, -, -, -, hfiltered, -⟩ := hss.2.2.2.2.1
      have hparam : r.view.secretKey.parameter = z.2.secretKey.parameter := by
        rw [← hss.1.2.2.2.2.1, hmatch.2.2.1]
        exact (toDigest_ofDigest _).symm
      exact rightResultProbes_of_decode r (w.1.1.1, w.1.2) x.2.2 z.2.secretKey.parameter hparam
        hfiltered.1 s e hwon hsig hdec
    · simp
    · have hle := observedProbeCount_le_length (rightResultProbes r (w.1.1.1, w.1.2))
      have hlen := rightResultProbes_length_le r (w.1.1.1, w.1.2)
      rw [← List.append_assoc, hazardCount_append, liftGlobalChainTrace_hazardCount]
      omega
    · rw [← List.append_assoc, ActionTrace.encodingActions_append,
        encodingActions_liftGlobalChainTrace, List.append_nil]
      exact hrel'.2.2
  · simp only [RightTraced.trace]
    rw [← hres2]

/-- The coupling with the trace at the canonical start law. -/
theorem rightCouplingTraced_startLaw : RightCouplingTraced startLaw :=
  rightCouplingTraced_of_steps startLaw starts encodingFreeStart_startLaw jointStart_startLaw
    (rightStartRelLedger startLaw) rightStepCouplingLedger rightTerminalOrderedLedger

/-! ## A win of the instrumented run on the middle run -/

/-- A hidden guess reads only the parameter and the seeds of the key. -/
theorem hiddenGuess_of_key_eq {key key' : IdealKey} {publicKey : PublicKeyA} {trace : List Event}
    (hparam : key.publicParam = key'.publicParam) (hseed : key.seed = key'.seed)
    (h : HiddenGuess key publicKey trace) : HiddenGuess key' publicKey trace := by
  unfold HiddenGuess at h ⊢
  rw [← hparam, ← hseed]
  exact h

/-- On the good branch, a hidden value or an uncached returned-encoding collision is a hit. -/
theorem hit_of_rightGood {j : StartLaw} (hj : Starts j) (a : AdvD) (q : ℕ)
    (z : (Outcome × View) × SigningCacheTrace)
    (hz : z ∈ support (ledgerPreparedRun j a.main (SufCma.checkForgery schemeEager)))
    (y : (GlobalChainValueIndex → Digest) ×
      ((RightStart × (RightResult × RightState)) × ActionTrace GlobalChainValueIndex))
    (hgood : RightGood q z y) (hevent : HiddenWin z.1 ∨ uncachedWin z) :
    CombinedHit y.1 (enforceHazardTrace (q + 172 + forgeryProbeCount) y.2.2) := by
  obtain ⟨hfinish, htrace, hcount, hlinked⟩ := hgood
  rw [enforceHazardTrace_eq_self_of_count_le _ _ hcount]
  rcases hevent with ⟨hwon, s, x, index, hsignature, hdecode, hindex, hhidden⟩ | huncached
  · refine Or.inr ?_
    rw [htrace]
    rcases hfinish.2 with hbad | ⟨heq, -⟩
    · apply (advanceObserved_eq_none_iff_runObserved_eq_true _ _ _).1
      exact advanceObserved_eq_none_append _ _ _ _ hbad
    · have hy : z.1.1.1.2.1 = y.2.1.2.1.1 := congrArg Prod.fst heq
      have hw : z.1.1.1.2.2 = y.2.1.2.1.2 := congrArg Prod.snd heq
      rw [hy] at hsignature hdecode hhidden
      exact finishMatches_hidden_hit z.1.1 z.1.2 _ _ _ _ _ (hw ▸ hwon) hfinish s hsignature x
        hdecode index hindex hhidden
  · exact Or.inl (uncachedHit z _ (ledgerPrefix_ledgerPreparedRun hj _ _ z hz)
      (ledgerSelectionFacts j hj a z hz) hlinked huncached)

/-- On the good branch, the enforced trace has a hit, or the two runs have one outcome. -/
theorem hit_or_outcome_of_rightGood (q : ℕ) (z : (Outcome × View) × SigningCacheTrace)
    (y : (GlobalChainValueIndex → Digest) ×
      ((RightStart × (RightResult × RightState)) × ActionTrace GlobalChainValueIndex))
    (hgood : RightGood q z y) :
    CombinedHit y.1 (enforceHazardTrace (q + 172 + forgeryProbeCount) y.2.2) ∨
      z.1.1.1.2 = y.2.1.2.1 := by
  obtain ⟨hfinish, htrace, hcount, -⟩ := hgood
  rcases hfinish.2 with hbad | ⟨heq, -⟩
  · refine Or.inl ?_
    rw [enforceHazardTrace_eq_self_of_count_le _ _ hcount]
    refine Or.inr ?_
    rw [htrace]
    apply (advanceObserved_eq_none_iff_runObserved_eq_true _ _ _).1
    exact advanceObserved_eq_none_append _ _ _ _ hbad
  · exact Or.inr heq

/-- A winning opening of a key with its true seed.

The check of the forgery calls the commitment at the seed. -/
def OpeningAtSeed (key : IdealKey) (forgery : SufCma.Forgery Xmss.Message AnswerA) (won : Bool) :
    Prop :=
  -- No request opened the key, or the forgery is in the log.
  won = true ∧ ∃ e, forgery.signature = .opening e (key.seed .bottom e)

/-- The forgery of a result of the right-hand program with a trace. -/
def RightTraced.forgery (y : RightTraced) : SufCma.Forgery Xmss.Message AnswerA := y.2.2.1.1.1.1

/-- The win of a result of the right-hand program with a trace. -/
def RightTraced.won (y : RightTraced) : Bool := y.2.2.1.1.2

/-- The guess of a seed on the middle run.

It is a hidden guess of a seed of the right start, or a winning opening with the true seed. -/
def MiddleSeedGuess (y : RightTraced) : Prop :=
  -- The hidden guess is in the trace of the adversary.
  HiddenGuess y.1.key y.2.1 y.trace ∨ OpeningAtSeed y.1.key y.forgery y.won

/-- The guess of the middle run.

It is a hit of the enforced trace of the first lane, or a guess of a seed. -/
def MiddleGuess (q : ℕ)
    (y : (GlobalChainValueIndex → Digest) × (RightTraced × ActionTrace GlobalChainValueIndex)) :
    Prop :=
  CombinedHit y.1 (enforceHazardTrace (q + 172 + forgeryProbeCount) y.2.2) ∨ MiddleSeedGuess y.2.1

/-- A win of the instrumented run splits into four cases.

They are the first lane, a hidden seed guess, a winning opening at the true seed, or a fresh event.
-/
def WinSplits (fresh : Instrumented → Prop) : Prop :=
  ∀ (a : AdvD), ∀ x ∈ support (instrumentedRun startLaw a), x.1.1.1.2.2 = true →
    firstLane x ∨ HiddenGuess x.1.1.1.1.2.key x.1.1.1.1.1 x.2.2 ∨
      OpeningAtSeed x.1.1.1.1.2.key x.1.1.1.2.1.1 x.1.1.1.2.2 ∨ fresh x

/-- The first coupling of the chain holds.

A win of the instrumented run is a guess of the middle run or a fresh event of the instrumented run.
-/
theorem relTriple_instrumentedRun_middleGuess (fresh : Instrumented → Prop)
    (hsplit : WinSplits fresh) (q : ℕ) (a : AdvD)
    (hadv : ∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q) :
    RelTriple (instrumentedRun startLaw a) (eagerExperiment (rightProgramTraced a))
      (fun x y => x.1.1.1.2.2 = true → MiddleGuess q y ∨ fresh x) := by
  refine relTriple_post_mono (relTriple_with_support (rightCouplingTraced_startLaw q a hadv)) ?_
  rintro x y ⟨hpost, hx, -⟩ hwin
  rcases hpost with hhit | ⟨hgood, htrace, hpk, hparam, hseed⟩
  · exact Or.inl (Or.inl hhit)
  rcases hsplit a x hx hwin with hfirst | hguess | hopening | hfresh
  · have hz : (x.1, x.2.1) ∈
        support (ledgerPreparedRun startLaw a.main (SufCma.checkForgery schemeEager)) := by
      rw [← instrumentedRun_ledger, support_map]
      exact ⟨x, hx, rfl⟩
    exact Or.inl (Or.inl (hit_of_rightGood starts a q _ hz _ hgood hfirst))
  · refine Or.inl (Or.inr (Or.inl ?_))
    rw [← htrace, ← hpk]
    exact hiddenGuess_of_key_eq hparam hseed hguess
  · rcases hit_or_outcome_of_rightGood q _ _ hgood with hhit | houtcome
    · exact Or.inl (Or.inl hhit)
    · refine Or.inl (Or.inr (Or.inr ?_))
      obtain ⟨hwon, e, hsignature⟩ := hopening
      have hforgery : x.1.1.1.2.1.1 = y.2.1.forgery := congrArg (fun r => r.1.1) houtcome
      have hwon' : x.1.1.1.2.2 = y.2.1.won := congrArg Prod.snd houtcome
      refine ⟨hwon' ▸ hwon, e, ?_⟩
      rw [← hforgery, hsignature, hseed]
  · exact Or.inr hfresh

/-- The joint target from the second coupling, the split of a win and the fresh lane. -/
theorem targetJoint_of_relTriple_middleGuess {γ : Type} (program : AdvD → OracleComp JointWorld γ)
    (fresh : Instrumented → Prop) (hsplit : WinSplits fresh)
    (hsecond : ∀ q (adversary : AdvD), Bounded q adversary →
      RelTriple (eagerExperiment (rightProgramTraced adversary))
        (eagerExperiment (program adversary))
        (fun y w => MiddleGuess q y →
          CombinedHit w.1 (enforceHazardTrace (q + 172 + 290 + 1) w.2.2)))
    (hfresh : FreshBoundInstrumented fresh) : TargetJoint :=
  targetJoint_of_instrumentedCouplings (fun a => eagerExperiment (rightProgramTraced a)) program
    MiddleGuess fresh (fun q a h => relTriple_instrumentedRun_middleGuess fresh hsplit q a h.1)
    hsecond hfresh

/-! ## The second coupling from an aligned coupling -/

/-- The second coupling follows from an aligned coupling and the fuel of the joint program.

A hit of the middle trace is then a hit of the joint trace. -/
theorem relTriple_middleGuess_of_embeds {γ : Type} (program : AdvD → OracleComp JointWorld γ)
    (q : ℕ) (a : AdvD)
    (hfuel : ∀ w ∈ support (eagerExperiment (program a)), hazardCount w.2.2 ≤ q + 172 + 290 + 1)
    (haligned : RelTriple (eagerExperiment (rightProgramTraced a)) (eagerExperiment (program a))
      (fun y w => CombinedHit w.1 (enforceHazardTrace (q + 172 + 290 + 1) w.2.2) ∨
        -- On the good branch, the middle table is the left part of the joint table.
        --
        -- The middle trace then embeds in the joint trace.
        (y.1 = w.1 ∘ Sum.inl ∧ Embeds y.2.2 w.2.2 ∧
          (MiddleSeedGuess y.2.1 →
            CombinedHit w.1 (enforceHazardTrace (q + 172 + 290 + 1) w.2.2))))) :
    RelTriple (eagerExperiment (rightProgramTraced a)) (eagerExperiment (program a))
      (fun y w => MiddleGuess q y →
        CombinedHit w.1 (enforceHazardTrace (q + 172 + 290 + 1) w.2.2)) := by
  refine relTriple_post_mono (relTriple_with_support haligned) ?_
  rintro y w ⟨hpost, -, hw⟩ hguess
  rcases hpost with hhit | ⟨htable, htrace, hseed⟩
  · exact hhit
  rcases hguess with hfirst | hseedGuess
  · rw [htable] at hfirst
    exact combinedHit_enforce_of_embeds w.1 htrace _ _ (hfuel w hw) hfirst
  · exact hseed hseedGuess

/-- The joint target from an aligned second coupling, the split of a win and the fresh lane. -/
theorem targetJoint_of_alignedCoupling {γ : Type} (program : AdvD → OracleComp JointWorld γ)
    (fresh : Instrumented → Prop) (hsplit : WinSplits fresh)
    (hfuel : ∀ q (adversary : AdvD), Bounded q adversary →
      ∀ w ∈ support (eagerExperiment (program adversary)), hazardCount w.2.2 ≤ q + 172 + 290 + 1)
    (haligned : ∀ q (adversary : AdvD), Bounded q adversary →
      RelTriple (eagerExperiment (rightProgramTraced adversary))
        (eagerExperiment (program adversary))
        (fun y w => CombinedHit w.1 (enforceHazardTrace (q + 172 + 290 + 1) w.2.2) ∨
          (y.1 = w.1 ∘ Sum.inl ∧ Embeds y.2.2 w.2.2 ∧
            (MiddleSeedGuess y.2.1 →
              CombinedHit w.1 (enforceHazardTrace (q + 172 + 290 + 1) w.2.2)))))
    (hfresh : FreshBoundInstrumented fresh) : TargetJoint :=
  targetJoint_of_relTriple_middleGuess program fresh hsplit (fun q a h =>
    relTriple_middleGuess_of_embeds program q a (hfuel q a h) (haligned q a h)) hfresh

end LeanXmssStaged.CappedChain

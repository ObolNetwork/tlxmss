import ThresholdLeanXmssSecurity.Proof.SigningReleasedTransfer
import ThresholdLeanXmssSecurity.Proof.SigningLane2Flat

/-!
# The uncharged lane as one union on one run

`LaneInputLogged` and `Lane2TraceLink` are links of the lanes. The released partner row and the uncharged row move as one
event to `traceRun`, which is `splitRunAt` with a write-only leanVM trace and a stale bit
(`traceRun_forget`). There, one cap bounds the input-side hit, the stale base and the lane 2 event
together by `q / 2^128`, on runs where the hidden-key flag is down (`NoFlag`) and no charged event holds
(`NotChargedLogged`). Every row of the win cover has both: `Win` holds the flag `false`, and each
row excludes `Charged`.
-/

set_option pp.deepTerms false
set_option pp.maxSteps 2000

open OracleComp OracleSpec ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

namespace SigningLaneUnionProof

open HashSig LeanXmss ThresholdLeanXmss SigningFlatProof SigningFlatEagerProof SigningJointEagerProof
  SigningOneRunProof SigningPartnerBoundProof SigningLane2BridgeProof SigningLane2FlatProof
  SigningOpeningProof SigningUnchargedLoggedProof SigningAssemblyProof SigningTopRowsProof
  SigningCacheLogProof SigningLinkPaidProof SigningLane2Proof

attribute [local instance] Classical.propDecidable

variable {C : Committee} (prims : Primitives)
attribute [local irreducible] MonadAttach.support

/-! ## The input-side hit from the log -/

/-- The input-side hit of the uncharged lane, with each target read from the cache of the call log. -/
def LoggedInputHit (x : SigningSecurityProof.Keys3 C) (r : JointResult C × ℕ × QueryLog (WorldSpec C)) : Prop :=
  HiddenInputHit x (SigningGuardedFlagProof.partialChainTarget prims x (r.1, (logCache r.2.2, r.2.1)))
      (r.1, (logCache r.2.2, r.2.1)) ∨
    HiddenInputHit x (unopenedTopTarget prims x (r.1, (logCache r.2.2, r.2.1))) (r.1, (logCache r.2.2, r.2.1))

/-- The input-side row of the joint run is a hit that the log gives. -/
def LaneInputLogged : Prop :=
  ∀ (A : TsigAdversary C) (x : SigningSecurityProof.Keys3 C) (w : JointOutcome C),
    w ∈ support (jointRun prims A x) → LaneInputRow prims x w →
    LoggedInputHit prims x (w.1, w.2.1.2, w.2.2)

/-! ## The split one run with the leanVM trace -/

/-- The state of the trace run. It adds the leanVM trace and the stale bit to the split one run. -/
abbrev TraceState (C : Committee) :=
  (((SigningHitLaneProof.LoggedState C × Monitor) × (XmssSecurity.LeafIndex → Bool)) ×
    (XmssSecurity.SigningCacheTrace × Bool)) × OpeningState C

/-- The trace step of a world call of the split one run. At a base call that runs the grind of
`cachedExtra`, a fresh base input appends the entry of the leanVM sign step. A cached base input at
a key with no entry sets the stale bit. Every other call keeps both. -/
def traceStepAt (seeds : C.Term → HashOutput) (P : PublicParameter) (cache : HashCache C) (st : TsigState C)
    (t : (WorldSpec C).Domain) (cache' : HashCache C) (aux : XmssSecurity.SigningCacheTrace × Bool) :
    XmssSecurity.SigningCacheTrace × Bool :=
  if h : ∃ e, SigningGuessProof.RandomizerCached seeds cache e ∧
      BaseCall P e (SigningGuessProof.cachedRandomizer seeds cache e) st t then
    match st.bound h.choose with
    | some message =>
      if cache (.hash (randomizerInput P bottomLayer h.choose
          (SigningGuessProof.cachedRandomizer seeds cache h.choose) (littleEndianBytes 32 message))) = none then
        (aux.1 ++ [⟨⟨h.choose, message⟩,
          signOf (laneKey P) h.choose (cachedFound cache' P h.choose
            (SigningGuessProof.cachedRandomizer seeds cache h.choose) message),
          keptView IsMsg cache, keptView IsMsg cache'⟩], aux.2)
      else (aux.1, aux.2 || decide (h.choose ∉ aux.1.leafIndices))
    | none => aux
  else aux

/-- The world calls of the split one run with the trace and the stale bit. Both are write-only. -/
def traceWorld (x : SigningSecurityProof.Keys3 C) :
    QueryImpl (WorldSpec C) (StateT (TraceState C) ProbComp) :=
  fun t => StateT.mk fun p => (fun z => (z.1, ((z.2.1,
      traceStepAt x.2.1 x.1 p.1.1.1.1.1.1 p.2.1.1 t z.2.1.1.1.1.1 p.1.2), z.2.2))) <$>
    (keyedSplitWorld prims (XmssSecurity.encodingInputLeafIndex? x.1) (jointCachedExtra x.2.1 x.1) t).run
      (p.1.1, p.2)

theorem traceWorld_forgets (x : SigningSecurityProof.Keys3 C) (t : (WorldSpec C).Domain) :
    Forgets (traceWorld prims x t)
      (keyedSplitWorld prims (XmssSecurity.encodingInputLeafIndex? x.1) (jointCachedExtra x.2.1 x.1) t) := by
  intro a b s
  simp only [traceWorld, StateT.run_mk, Functor.map_map]
  exact id_map _

/-- The split one run with the trace and the stale bit. -/
def traceGame (A : TsigAdversary C) (x : SigningSecurityProof.Keys3 C) :
    StateT (TraceState C) ProbComp (JointResult C) :=
  jointGameWith A x (traceWorld prims x)
    (fun dealt => flatWith (SigningOpeningProof.openingOracles x dealt) (traceWorld prims x)) getCarried

theorem traceGame_forgets (A : TsigAdversary C) (x : SigningSecurityProof.Keys3 C) :
    Forgets (traceGame prims A x)
      (SigningOneRunProof.splitGame prims (XmssSecurity.encodingInputLeafIndex? x.1) (jointCachedExtra x.2.1 x.1) A x) := by
  unfold traceGame SigningOneRunProof.splitGame jointGameWith
  dsimp only
  have hW := traceWorld_forgets (C := C) prims x
  refine forgets_bind (forgets_simulateQ _ _ hW _) fun r => ?_
  rcases r with _ | (top | tree)
  · exact forgets_pure _
  · refine forgets_bind (forgets_simulateQ _ _ (forgets_flatWith _ _ _ hW) _) fun a => ?_
    refine forgets_bind forgets_getCarried fun s => ?_
    refine forgets_bind (forgets_simulateQ _ _ hW _) fun w => ?_
    exact forgets_pure _
  · exact forgets_pure _

/-- An outcome of the trace run. -/
abbrev TraceOutcome (C : Committee) := JointResult C × TraceState C

/-- The trace run, from the empty trace and a false stale bit. -/
def traceRun (A : TsigAdversary C) (x : SigningSecurityProof.Keys3 C) : ProbComp (TraceOutcome C) :=
  (traceGame prims A x).run (((SigningOneRunProof.monitoredInit.1, fun _ => false), ([], false)), SigningOneRunProof.monitoredInit.2)

/-- The split outcome of a trace outcome. -/
def splitOf (z : TraceOutcome C) : SigningOneRunProof.SplitOutcome C := (z.1, (z.2.1.1, z.2.2))

/-- Without the trace and the stale bit, the trace run is the split one run. -/
theorem traceRun_forget (A : TsigAdversary C) (x : SigningSecurityProof.Keys3 C) :
    splitOf <$> traceRun prims A x = SigningOneRunProof.splitRunAt prims A x :=
  traceGame_forgets prims A x _ _ _

/-- The observable part of a trace outcome, the result, the count and the call log. -/
def observed (z : TraceOutcome C) : JointResult C × ℕ × QueryLog (WorldSpec C) :=
  (z.1, z.2.1.1.1.1.1.2, z.2.1.1.1.1.2)

/-- The leanVM cache and trace of a state of the trace run. -/
def traceView (s : TraceState C) : XmssSecurity.HashSpec.QueryCache × XmssSecurity.SigningCacheTrace :=
  (keptView IsMsg s.1.1.1.1.1.1, s.1.2.1)

/-- A base call ran its grind on a cached base input at a key with no trace entry. -/
def StaleBaseAt (z : TraceOutcome C) : Prop := z.2.1.2.2 = true

/-- The lane 2 event of leanVM on the trace run. -/
def GhostAt (x : SigningSecurityProof.Keys3 C) (z : TraceOutcome C) : Prop :=
  ghostEvent (laneKey x.1) traceView (z.2, z.2.1.1.1.1.1.2)

/-- The lane 2 row is a stale base or the lane 2 event of leanVM. -/
def Lane2TraceLink : Prop :=
  ∀ (A : TsigAdversary C) (x : SigningSecurityProof.Keys3 C) (z : TraceOutcome C),
    z ∈ support (traceRun prims A x) → Lane2Row prims x (splitOf z) →
    StaleBaseAt z ∨ GhostAt x z

/-- The hidden-key flag of the result is down: no call read a hidden key. -/
def NoFlag (r : JointResult C × ℕ × QueryLog (WorldSpec C)) : Prop := r.1.1.1.2 = false

/-- No charged output event holds on the cache of the call log. The charged lane already pays
those events, for example a commitment collision (`AlternativeCommitment`). -/
def NotChargedLogged (x : SigningSecurityProof.Keys3 C) (r : JointResult C × ℕ × QueryLog (WorldSpec C)) :
    Prop :=
  ¬SigningGuessProof.ChargedOutput prims x (r.1.1, logCache r.2.2, r.2.1)

/-! ## The assembly -/

set_option maxRecDepth 100000 in
/-- The count of the trace run is within the budget. -/
theorem traceRun_count_le (A : TsigAdversary C) (q : ℕ) (x : SigningSecurityProof.Keys3 C)
    (hq : ∀ r ∈ support (runSigningWorld prims (SigningSecurityProof.gameAfter A x)), r.2 ≤ q)
    (z : TraceOutcome C) (hz : z ∈ support (traceRun prims A x)) : (observed z).2.1 ≤ q := by
  have hs : splitOf z ∈ support (SigningOneRunProof.splitRunAt prims A x) := by
    rw [← traceRun_forget, support_map]
    exact ⟨z, hz, rfl⟩
  obtain ⟨w, hw, -, hcount, -⟩ := SigningReleasedTransferProof.splitRun_source prims A x (splitOf z) hs
  have hl : (w.1.1, w.2) ∈ support (SigningCostProof.loggedRun prims A x) := by
    rw [← jointRun_logged, support_map]
    exact ⟨w, hw, rfl⟩
  exact (le_of_eq hcount.symm).trans (SigningGuessLaneProof.loggedRun_count_le prims A x q hq _ hl)

end SigningLaneUnionProof

end ThresholdLeanXmssSecurity

/-- info: 'ThresholdLeanXmssSecurity.SigningLaneUnionProof.traceRun_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.SigningLaneUnionProof.traceRun_forget

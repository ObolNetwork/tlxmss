module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Start
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerCoupling
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerCount
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.FirstLaneHazardEnforcement

/-!
# The joint program

The joint program runs the adversary with its trace from the joint start.

It reads no seed, and it gets a seed only by a reveal in the replies to `opening` and `tree`.

Each own hash call and each hash call of the check costs at most one hazard of the shared fuel.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec ENNReal OracleComp.ProgramLogic.Relational
open XmssSecurity (Digest Encoding HashSpec OracleWorld topKeyOf)
open XmssSecurity.RevealProbeOracleSimulation (emitObservedTrace IsProbeQuery
  probeQuery_isProbeQueryBoundP revealQuery_isProbeQueryBoundP)
open XmssSecurity.FirstLaneOracleSimulation (CombinedHit IsHazardQuery eagerExperiment
  eagerTraceImpl enforceHazardTrace liftProbComp_isHazardQueryBoundP)
open XmssSecurity.CappedChain
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-! ## The handlers

The check of the forgery uses the own hash call, so the check of an opening names a seed. -/

/-- The oracle of the joint program. A coin is the coin of the first lane.

A hash call is the own hash call of the joint program. -/
def jointOracle (r : RightStart) :
    QueryImpl OracleWorld (StateT JointState (OracleComp JointWorld))
  | .inl n => fun s => (fun z => (z.1, { s with right := { s.right with causal := z.2 } })) <$>
      liftChain (globalFirstLaneOracleExecution r.view r.edgeHigh (.inl n) s.right.causal)
  | .inr x => fun s => jointOwnHash r x s

/-- The binding of `opening` or `sign` in the joint program.

The search reads the private table, and no seed. -/
def jointBinding (r : RightStart) (q : RequestA) (s : JointState) :
    OracleComp JointWorld JointState :=
  (fun d => { s with
      right := { s.right with bound := d.1.1, found := d.1.2, causal := d.2.1 }
      derived := d.2.2 }) <$>
    (simulateQ (jointSignerImpl r) (rightBindingDraws r s.right q)).run (s.right.causal, s.derived)

/-- The answer of the joint program to `tree`. The chain values are reveals of the first lane.

The top seed is a reveal of the joint world. -/
def jointTree (r : RightStart) (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT)) (s : JointState) :
    OracleComp JointWorld (Option AnswerA × JointState) :=
  match r.view.secretKey.topSigned b with
  | none => pure (none, s)
  | some signed => do
      let causal ← liftChain (revealNew (treeReleaseIndices r.view.secretKey b) s.right.causal)
      let v ← XmssSecurity.FirstLaneOracleSimulation.revealQuery
        (Sum.inr (seedIndex .top (ofTopIndex b)) : JointIndex)
      pure (some (.tree { rightTreeData r causal.revealed b signed.2 with
          topSeed := HashSig.ofDigestLanes v }),
        { s with
          right := { s.right with causal }
          opened := Function.update s.opened (seedIndex .top (ofTopIndex b)) (some v) })

/-- The answer of the joint program to `sign`. The search reads the private table.

The chain values are reveals of the first lane, and the reply has no seed. -/
def jointSign (r : RightStart) (e : Xmss.LeafIndex) (m : Xmss.Message) (s : JointState) :
    OracleComp JointWorld (Option AnswerA × JointState) := do
  let next ← jointBinding r (.sign e m) s
  let i := toLeafIndex e
  if (s.right.bound e).any (· != m) ∨ (r.view.secretKey.topSigned (topKeyOf i)).isNone then
    pure (none, next)
  else
    match next.right.found e with
    | none => pure (none, next)
    | some f => do
        let encoding : Encoding := fun k => f.2[k.val]
        let causal ← liftChain (revealNew (rightSignIndices r i encoding) next.right.causal)
        pure (some (.signature (ofSignature i
          (rightSignature r causal.revealed i (toRandomness f.1) encoding))),
          { next with right := { next.right with causal } })

/-- The answer of the joint program to one request. -/
def jointAnswer (r : RightStart) (s : JointState) :
    RequestA → OracleComp JointWorld (Option AnswerA × JointState)
  | .tree b => jointTree r b s
  | .opening e m => jointOpening r e m s
  | .find e m => pure
      (if s.right.bound e = some m then (s.right.found e).map fun f => .found f.1 f.2 else none, s)
  | .sign e m => jointSign r e m s

/-- The oracles of the adversary in the joint program. A request appends its entry to the log.
-/
def jointImpl (r : RightStart) :
    QueryImpl AdversarySpec (StateT JointState (OracleComp JointWorld))
  | .inl t => jointOracle r t
  | .inr q => fun s => (fun x => (x.1, { x.2 with right := { x.2.right with
      log := s.right.log ++ [⟨q, x.1⟩] } })) <$> jointAnswer r s q

/-! ## The finish and the whole program -/

/-- The result of the joint program.

It is the forgery with the trace of the adversary, the log, and the win bit. -/
abbrev JointResult := ((SufCma.Forgery Xmss.Message AnswerA × List Event) × SLog) × Bool

/-- The finish of the joint program. It checks the forgery with the oracle of the joint program.

So the check of an opening is an own hash call that names a seed. -/
def jointFinish (r : RightStart) (pk : PublicKeyA)
    (y : SufCma.Forgery Xmss.Message AnswerA × List Event) (s : JointState) :
    OracleComp JointWorld (JointResult × JointState) :=
  (fun checked => (((y, s.right.log), checked.1), checked.2)) <$>
    (simulateQ (jointOracle r) (checkTraced pk (y, s.right.log))).run s

/-- The final probes of a result of the joint program, as in the first lane. -/
def jointResultProbes (r : RightStart) (z : JointResult × JointState) :
    XmssSecurity.RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  rightResultProbes r ((((z.1.1.1.1, z.1.1.2), z.1.2)), z.2.right)

/-- The joint program. It draws the joint start and runs the adversary with its trace.

Then it runs the check and makes the final probes. -/
def jointProgram (a : AdvD) :
    OracleComp JointWorld (RightStart × (JointResult × JointState)) := do
  let r ← XmssSecurity.FirstLaneOracleSimulation.liftProbComp jointStartLaw
  let s ← jointInitial r
  let x ← (simulateQ (jointImpl r) (withTrace a.main (rightPublicKey r s.right))).run s
  let z ← jointFinish r (rightPublicKey r s.right) x.1 x.2
  let _ ← liftChain (globalFirstLaneLiftRevealProbe (emitObservedTrace (jointResultProbes r z)))
  pure (r, z)

/-! ## No hazard outside the own hash calls -/

theorem revealQuery_hazardFree (i : JointIndex) :
    IsQueryBoundP (XmssSecurity.FirstLaneOracleSimulation.revealQuery i) IsHazardQuery 0 := by
  rw [XmssSecurity.FirstLaneOracleSimulation.revealQuery, OracleComp.isQueryBoundP_query_iff]
  simp [IsHazardQuery]

theorem revealNew_hazardFree (indices : List GlobalChainValueIndex)
    (state : GlobalCausalHashState) : IsQueryBoundP (revealNew indices state) IsHazardQuery 0 := by
  unfold revealNew
  rw [isQueryBoundP_map_iff]
  exact globalFirstLaneLiftRevealProbe_hazardBound _ 0
    (revealGlobalIndices_run_isProbeQueryBoundP _ _)

theorem jointInitial_hazardFree (r : RightStart) :
    IsQueryBoundP (jointInitial r) IsHazardQuery 0 := by
  unfold jointInitial
  rw [isQueryBoundP_map_iff]
  exact isQueryBoundP_reindex _ _ _ (revealNew_hazardFree _ _)

/-- The signer of the first lane makes no hazard: a new trial is a sign attempt. -/
theorem rightSignerImpl_hazardFree (r : RightStart) (t : OracleWorld.Domain)
    (state : GlobalCausalHashState) :
    IsQueryBoundP ((rightSignerImpl r t).run state) IsHazardQuery 0 := by
  rcases t with n | x
  · exact globalFirstLaneUniformImpl_hazardBound n state
  · rcases hcache : state.cache x with _ | output
    · rcases hleaf : XmssSecurity.encodingInputLeafIndex? r.view.secretKey.parameter x with
        _ | leafIndex
      · rw [rightSignerImpl_fresh r x state hcache hleaf, isQueryBoundP_map_iff]
        exact liftProbComp_isHazardQueryBoundP _
      · rw [rightSignerImpl_encoding r x state leafIndex hcache hleaf]
        simpa using globalFirstLaneFreshEncodingQuery_hazardBound .sign leafIndex x state
    · rw [rightSignerImpl_cached r x state output hcache]
      exact isQueryBoundP_pure _ _ _

/-- The signer of the joint program makes no hazard. -/
theorem jointSignerImpl_hazardFree (r : RightStart) (t : OracleWorld.Domain)
    (st : GlobalCausalHashState × (BaseKey → Option HashSig.HashOutput)) :
    IsQueryBoundP ((jointSignerImpl r t).run st) IsHazardQuery 0 := by
  rcases t with n | x
  · show IsQueryBoundP ((fun z => (z.1, (z.2, st.2))) <$>
      liftChain ((rightSignerImpl r (.inl n)).run st.1)) IsHazardQuery 0
    rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_reindex _ _ _ (rightSignerImpl_hazardFree _ _ _)
  · simp only [jointSignerImpl, StateT.run]
    split
    · rw [isQueryBoundP_map_iff]
      exact isQueryBoundP_reindex _ _ _ (noGuess_derivedHash _ _)
    · rw [isQueryBoundP_map_iff]
      exact isQueryBoundP_reindex _ _ _ (rightSignerImpl_hazardFree _ _ _)

theorem jointSigner_run_hazardFree {β : Type} (r : RightStart) (oa : OracleComp OracleWorld β)
    (st : GlobalCausalHashState × (BaseKey → Option HashSig.HashOutput)) :
    IsQueryBoundP ((simulateQ (jointSignerImpl r) oa).run st) IsHazardQuery 0 :=
  IsQueryBoundP.simulateQ_run_of_step (isQueryBoundP_false oa 0) (fun _ h => h.elim)
    (fun t _ s => jointSignerImpl_hazardFree r t s) st

theorem jointBinding_hazardFree (r : RightStart) (q : RequestA) (s : JointState) :
    IsQueryBoundP (jointBinding r q s) IsHazardQuery 0 := by
  unfold jointBinding
  rw [isQueryBoundP_map_iff]
  exact jointSigner_run_hazardFree _ _ _

/-- A request of the joint program makes no hazard. -/
theorem jointAnswer_hazardFree (r : RightStart) (s : JointState) (q : RequestA) :
    IsQueryBoundP (jointAnswer r s q) IsHazardQuery 0 := by
  rcases q with b | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · simp only [jointAnswer, jointTree]
    split
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_reindex _ _ _ (revealNew_hazardFree _ _))
        fun _ => isQueryBoundP_bind_zero _ _ (revealQuery_hazardFree _) fun _ =>
          isQueryBoundP_pure _ _ _
  · simp only [jointAnswer, jointOpening]
    refine isQueryBoundP_bind_zero _ _ (jointSigner_run_hazardFree _ _ _) fun _ => ?_
    split
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind_zero _ _ (revealQuery_hazardFree _) fun _ =>
        isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _
  · simp only [jointAnswer, jointSign]
    refine isQueryBoundP_bind_zero _ _ (jointBinding_hazardFree _ _ _) fun next => ?_
    split
    · exact isQueryBoundP_pure _ _ _
    · split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_reindex _ _ _ (revealNew_hazardFree _ _))
          fun _ => isQueryBoundP_pure _ _ _

/-! ## The fuel of the whole program -/

/-- A coin of the joint program makes no hazard. -/
theorem jointOracle_coin_hazardFree (r : RightStart) (n : ℕ) (s : JointState) :
    IsQueryBoundP ((jointOracle r (.inl n)).run s) IsHazardQuery 0 := by
  show IsQueryBoundP ((fun z => (z.1, { s with right := { s.right with causal := z.2 } })) <$>
    liftChain (globalFirstLaneOracleExecution r.view r.edgeHigh (.inl n) s.right.causal))
    IsHazardQuery 0
  rw [isQueryBoundP_map_iff]
  exact isQueryBoundP_reindex _ _ _ (globalFirstLaneUniformImpl_hazardBound n _)

/-- The adversary with its trace makes the own hash calls of the adversary. -/
theorem withTrace_isQueryBoundP {α : Type} (main : PublicKeyA → OracleComp AdversarySpec α)
    (P : AdversarySpec.Domain → Prop) [DecidablePred P] (q : ℕ)
    (hq : ∀ pk, IsQueryBoundP (main pk) P q) (pk : PublicKeyA) :
    IsQueryBoundP (withTrace main pk) P q := by
  unfold withTrace traceImpl
  rw [isQueryBoundP_run_simulateQ_withTraceAppend_iff, simulateQ_id']
  exact hq pk

/-- The run of the adversary costs at most one hazard for each own hash call. -/
theorem jointRun_fuel {α : Type} (r : RightStart) (main : OracleComp AdversarySpec α) (q : ℕ)
    (hq : IsQueryBoundP main (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q)
    (s : JointState) :
    IsQueryBoundP ((simulateQ (jointImpl r) main).run s) IsHazardQuery q := by
  refine IsQueryBoundP.simulateQ_run_of_step hq (fun t ht s => ?_) (fun t ht s => ?_) s
  · rcases t with (n | x) | request
    · exact False.elim ht
    · exact jointOwnHash_fuel r x s
    · exact False.elim ht
  · rcases t with (n | x) | request
    · exact jointOracle_coin_hazardFree r n s
    · exact (ht trivial).elim
    · simp only [jointImpl, StateT.run]
      rw [isQueryBoundP_map_iff]
      exact jointAnswer_hazardFree r s request

/-- The check costs at most 172 hazards, one for each of its hash calls. -/
theorem jointFinish_fuel (r : RightStart) (pk : PublicKeyA)
    (y : SufCma.Forgery Xmss.Message AnswerA × List Event) (s : JointState) :
    IsQueryBoundP (jointFinish r pk y s) IsHazardQuery 172 := by
  unfold jointFinish checkTraced
  rw [isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_of_step
    (checkQueryBound (fun t : OracleWorld.Domain => t.isRight = true) pk (y.1, s.right.log))
    (fun t ht s => ?_) (fun t ht s => ?_) s
  · rcases t with n | x
    · simp at ht
    · exact jointOwnHash_fuel r x s
  · rcases t with n | x
    · exact jointOracle_coin_hazardFree r n s
    · simp at ht

/-- A trace emits at most one probe for each action. -/
theorem emitObservedTrace_isProbeQueryBoundP
    (trace : XmssSecurity.RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    IsQueryBoundP (emitObservedTrace trace) IsProbeQuery trace.length := by
  induction trace with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons action rest ih =>
      cases action with
      | probe index target =>
          exact (isQueryBoundP_bind (probeQuery_isProbeQueryBoundP index target)
            fun _ _ => ih).mono (by simp [Nat.add_comm])
      | reveal index value =>
          exact (isQueryBoundP_bind (revealQuery_isProbeQueryBoundP index 0)
            fun _ _ => ih).mono (by simp)

/-- The final probes cost at most 290 hazards. -/
theorem jointProbes_fuel (r : RightStart) (z : JointResult × JointState) :
    IsQueryBoundP (liftChain (globalFirstLaneLiftRevealProbe
      (emitObservedTrace (jointResultProbes r z)))) IsHazardQuery 290 := by
  have hcount : forgeryProbeCount = 290 := by
    simp only [forgeryProbeCount, XmssSecurity.numChains, XmssSecurity.chainLength,
      XmssSecurity.winternitzBits]
    norm_num
  refine isQueryBoundP_reindex _ _ _ (globalFirstLaneLiftRevealProbe_hazardBound _ _ ?_)
  refine (emitObservedTrace_isProbeQueryBoundP _).mono ?_
  rw [← hcount]
  exact rightResultProbes_length_le _ _

/-- The joint program costs at most `q + 172 + 290` hazards.

The start, the reveals, the search and the sign attempts cost none. -/
theorem jointProgram_fuel (q : ℕ) (a : AdvD)
    (hq : ∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q) :
    IsQueryBoundP (jointProgram a) IsHazardQuery (q + 172 + 290) := by
  unfold jointProgram
  refine (isQueryBoundP_bind (n := 0) (m := q + 172 + 290) (liftProbComp_isHazardQueryBoundP _)
    fun r _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := 0) (m := q + 172 + 290) (jointInitial_hazardFree r)
    fun s _ => ?_).mono (by omega)
  -- Each of the `q` own hash calls costs at most one hazard.
  refine (isQueryBoundP_bind (n := q) (m := 172 + 290)
    (jointRun_fuel r _ q (withTrace_isQueryBoundP a.main _ q hq _) s) fun x _ => ?_).mono
      (by omega)
  -- Each of the 172 hash calls of the check costs at most one hazard.
  refine isQueryBoundP_bind (n := 172) (m := 290) (jointFinish_fuel r _ x.1 x.2) fun z _ => ?_
  -- Each of the 290 final probes costs one hazard.
  exact (isQueryBoundP_bind (n := 290) (m := 0) (jointProbes_fuel r z)
    fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)

/-- The joint program is a program of the joint world with at most `q + 463` hazards. -/
theorem jointProgram_fuel_le (q : ℕ) (a : AdvD)
    (hq : ∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q) :
    IsQueryBoundP (jointProgram a) IsHazardQuery (q + 172 + 290 + 1) :=
  (jointProgram_fuel q a hq).mono (by omega)

/-- Each run of the joint program has at most `q + 463` hazards.

This is the form of the fuel premise of the aligned coupling. -/
theorem jointProgram_hazardCount_le (q : ℕ) (a : AdvD) (hbounded : Bounded q a) :
    ∀ w ∈ support (eagerExperiment (jointProgram a)),
      XmssSecurity.FirstLaneOracleSimulation.hazardCount w.2.2 ≤ q + 172 + 290 + 1 := by
  intro w hw
  unfold eagerExperiment at hw
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hw
  obtain ⟨table, -, result, hresult, rfl⟩ := hw
  exact XmssSecurity.FirstLaneOracleSimulation.simulate_eagerTrace_support_hazardCount_le table _ _
    (jointProgram_fuel_le q a hbounded.1) result hresult

/-! ## The joint program on one table -/

/-- The final probes on a joint table are the moved probes of the first lane. -/
theorem simulate_eagerTrace_bind_liftChain_probes {α : Type}
    (chain : GlobalChainValueIndex → Digest) (seeds : SeedTable)
    (computation : OracleComp JointWorld α)
    (suffix : α → XmssSecurity.RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hagrees : ∀ result, XmssSecurity.RevealProbeOracleSimulation.TraceAgrees chain
      (suffix result)) :
    (simulateQ (eagerTraceImpl (jointTable chain seeds)) (do
      let result ← computation
      let _ ← liftChain (globalFirstLaneLiftRevealProbe (emitObservedTrace (suffix result)))
      pure result)).run =
    (fun result => (result.1, result.2 ++ (liftGlobalChainTrace (suffix result.1)).map
        (LeanXmssStaged.ObservedAction.reindex Sum.inl))) <$>
      (simulateQ (eagerTraceImpl (jointTable chain seeds)) computation).run := by
  rw [simulateQ_bind, WriterT.run_bind', map_eq_bind_pure_comp]
  refine bind_congr fun result => ?_
  rcases result with ⟨result, trace⟩
  dsimp only [Function.comp_apply]
  rw [simulateQ_bind, WriterT.run_bind', run_liftChain,
    simulate_eagerTrace_lift_emitObservedTrace chain (suffix result) (hagrees result)]
  simp

/-- The joint program on one table is the joint start, the first state, the run and the check.

Then come the moved final probes. -/
theorem simulate_jointProgram (a : AdvD) (chain : GlobalChainValueIndex → Digest)
    (seeds : SeedTable) :
    (simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointProgram a)).run = (do
      let r ← jointStartLaw
      let y ← (simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointInitial r)).run
      let w ← (simulateQ (eagerTraceImpl (jointTable chain seeds)) (do
        let x ← (simulateQ (jointImpl r) (withTrace a.main (rightPublicKey r y.1.right))).run y.1
        jointFinish r (rightPublicKey r y.1.right) x.1 x.2)).run
      pure ((r, w.1), y.2 ++ (w.2 ++ (liftGlobalChainTrace (jointResultProbes r w.1)).map
        (LeanXmssStaged.ObservedAction.reindex Sum.inl)))) := by
  have hsplit : ∀ (r : RightStart) (s : JointState), (do
      let x ← (simulateQ (jointImpl r) (withTrace a.main (rightPublicKey r s.right))).run s
      let z ← jointFinish r (rightPublicKey r s.right) x.1 x.2
      let _ ← liftChain (globalFirstLaneLiftRevealProbe
        (emitObservedTrace (jointResultProbes r z)))
      pure (r, z)) = (fun z => (r, z)) <$> (do
      let z ← (do
        let x ← (simulateQ (jointImpl r) (withTrace a.main (rightPublicKey r s.right))).run s
        jointFinish r (rightPublicKey r s.right) x.1 x.2)
      let _ ← liftChain (globalFirstLaneLiftRevealProbe
        (emitObservedTrace (jointResultProbes r z)))
      pure z) := by
    intro r s
    simp only [bind_assoc, map_bind, map_pure]
  rw [jointProgram, simulateQ_bind, WriterT.run_bind',
    XmssSecurity.FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp, bind_map_left]
  refine bind_congr fun r => ?_
  dsimp only [Function.comp_def]
  rw [simulateQ_bind, WriterT.run_bind', map_bind]
  refine bind_congr fun y => ?_
  rcases y with ⟨s, t⟩
  dsimp only
  rw [hsplit, simulateQ_map, WriterT.run_map,
    simulate_eagerTrace_bind_liftChain_probes chain seeds _ (jointResultProbes r)
      (fun z => rightProbes_agrees chain r _)]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

end LeanXmssStaged.CappedChain

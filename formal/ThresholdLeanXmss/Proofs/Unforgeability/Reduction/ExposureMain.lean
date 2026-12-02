module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MarkedCutsRound2
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.CouplingControls

/-!
# The pending-query induction and its two statements

`pendingInduction` is the value of `PendingInduction C`. The lift gives `ReadFDefined C` and
`ExposureInvariant C` from it. `Inv` at the end of each reachable run gives `SignNeedsRelease C`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ExposureProof

open OracleComp OracleSpec ENNReal DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA answerA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.ReplayFacts
open Tsig (Point OperatorSpec)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## One query of the adversary -/

theorem answer_core {pk : PublicKeyA} {J : Joint C} (hJ : Inv pk .idle J.state.log J) (hbit : J.usedReadDefault = false)
    (request : Tsig.Request C) {z : _ × Joint C} (hz : z ∈ support (runFrom (answerRMarked pk request) J)) :
    z.2.usedReadDefault = false ∧ Core (fun e m => Tsig.signersAt [⟨request, z.1⟩] e m) z.2.state.log z.2.state := by
  cases request with
  | corrupt i => exact corrupt_core hJ hbit i hz
  | tree b => exact tree_core hJ hbit b hz
  | round1 i Q e m => exact round1_core hJ hbit i Q e m hz
  | round2 i Q e m parts => exact round2_core hJ hbit i Q e m parts hz

/-- The append of the answer discharges the operators of the query. -/
theorem operator_tail {request : Tsig.Request C} {answer : OperatorSpec C request} {J : Joint C}
    (hbit : J.usedReadDefault = false)
    (h : Core (fun e m => Tsig.signersAt [⟨request, answer⟩] e m) J.state.log J.state) {z : _ × Joint C}
    (hz : z ∈ support (runFrom (keep (modify fun st => { st with operatorLog := st.operatorLog ++ [⟨request, answer⟩] } :
      RM C Unit) >>= fun _ => (pure answer : MarkedM C _)) J)) :
    z.2.usedReadDefault = false ∧ Core (Pending.idle (C := C)).signers z.2.state.log z.2.state := by
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
  rw [mem_support_runW_modify] at hy'
  subst hy'
  obtain rfl := mem_support_runFrom_pure hz
  exact ⟨hbit, h.append⟩

/-- A query to the operators keeps the bit and `Core`. -/
theorem operator_core {pk : PublicKeyA} {J : Joint C} (hJ : Inv pk .idle J.state.log J)
    (hbit : J.usedReadDefault = false) (request : Tsig.Request C) {z : _ × Joint C}
    (hz : z ∈ support (runFrom (operatorRMarked pk request) J)) :
    z.2.usedReadDefault = false ∧ Core (Pending.idle (C := C)).signers z.2.state.log z.2.state := by
  unfold operatorRMarked at hz
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  obtain ⟨y', hy', rfl⟩ := mem_support_runFrom_keep hy
  rw [mem_support_runW_get] at hy'
  subst hy'
  rcases halt : J.state.alternative.isSome
  · simp only [dropBit, withBit, halt, Bool.false_eq_true, ↓reduceIte] at hz
    obtain ⟨⟨answer, J₁⟩, hy, hz⟩ := mem_support_runFrom_bind hz
    obtain ⟨h₁, h₂⟩ := answer_core hJ hbit request hy
    exact operator_tail h₁ h₂ hz
  · simp only [dropBit, withBit, halt, ↓reduceIte] at hz
    obtain ⟨⟨answer, J₁⟩, hy, hz⟩ := mem_support_runFrom_bind hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_runFrom_pure hy)
    exact operator_tail hbit (hJ.2.more (idle_sub _)) hz

/-- The marked handler erases to the handler of `R`. -/
theorem erases_handler (pk : PublicKeyA) (t : ((unifSpec + HashSpec) + OperatorSpec C).Domain) :
    Erases ((ownRMarked (C := C) + operatorRMarked (C := C) pk) t) ((ownR (C := C) + operatorR (C := C) pk) t) := by
  rcases t with t | request
  · exact erases_ownR t
  · exact erases_operatorR pk request

/-- The invariant holds again after one query of the adversary. The replay part comes from
`keeps_handler` through the bridge, and the part `Core` and the bit come from the walks. -/
theorem query_inv (pk : PublicKeyA) (J : Joint C) (t : ((unifSpec + HashSpec) + OperatorSpec C).Domain)
    (hJ : Inv pk .idle J.state.log J) (hbit : J.usedReadDefault = false) (z : _ × Joint C)
    (hz : z ∈ support (runFrom ((ownRMarked (C := C) + operatorRMarked (C := C) pk) t) J)) :
    z.2.usedReadDefault = false ∧ Inv pk .idle z.2.state.log z.2 := by
  have hR := Triple.marked (erases_handler pk t) (keeps_handler (replayObligations pk) t) J hJ.1 z hz
  rcases t with t | request
  · obtain ⟨h₁, h₂⟩ := own_core hJ hbit t hz
    exact ⟨h₁, hR, h₂⟩
  · obtain ⟨h₁, h₂⟩ := operator_core hJ hbit request hz
    exact ⟨h₁, hR, h₂⟩

/-! ## The start -/

/-- The start of the simulator through the oracles of the game is coins only. -/
theorem runW_liftM_probComp {α : Type} (oa : ProbComp α) (w : StagedRun.World C) :
    runW (liftM (liftM oa : OracleComp StagedSpec α) : RM C α) w =
      (fun y => (y.1.1.1, (⟨w.r, y.1.1.2, w.log ++ y.1.2, y.2⟩ : StagedRun.World C))) <$>
        romRun ((simulateQ gameOracle (liftM oa : OracleComp StagedSpec α)).run w.signer).run w.cache := by
  simp [runW, romRun, StateT.run_monadLift, Functor.map_map]
  rfl

theorem start_inv {pk : PublicKeyA} {J : Joint C} (h : Start pk J) : Inv pk .idle Log.empty J := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  unfold startRun at hz
  obtain ⟨keys, hkeys, hz⟩ := mem_romRun_bind _ _ _ _ hz
  obtain ⟨x, hx, hz⟩ := mem_romRun_bind _ _ _ _ hz
  rw [romRun_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have hx' : (x.1.1.1, (⟨RState.init x.1.1.1, x.1.1.2, [] ++ x.1.2, x.2⟩ : StagedRun.World C)) ∈
      support (runW (liftM (liftM (simulator C).init : OracleComp StagedSpec _) : RM C _)
        ⟨RState.init x.1.1.1, keys.1.2, [], keys.2⟩) := by
    rw [runW_liftM_probComp, support_map]
    exact ⟨x, hx, rfl⟩
  have hw := runW_probComp _ _ _ hx'
  simp only [StagedRun.World.mk.injEq, List.nil_append] at hw
  obtain ⟨-, hsigner, hlog, hcache⟩ := hw
  refine ⟨?_, ⟨by simp [Log.empty], by simp [Log.empty], fun x ec hne => by simp [Log.empty] at hne,
    fun e l mu ec i hi => by simp [Log.empty] at hi, fun e hs => by simp [RState.init] at hs,
    fun e m hb => by simp [RState.init] at hb, fun e _ => rfl, fun e l mu ec i hi => by simp [Log.empty] at hi,
    fun e hs => by simp [RState.init] at hs⟩⟩
  show ReplayInv keys.1.1 ⟨RState.init x.1.1.1, x.1.1.2, x.1.2, x.2⟩
  rw [hsigner, hlog, hcache]
  exact replayInv_start keys.1 keys.2 x.1.1.1 hkeys

/-! ## The induction and the two statements -/

/-- The value of the pending-query induction. -/
def pendingInduction : PendingInduction C where
  Inv := Inv
  content _ _ _ _ h := h.content
  start _ _ h := start_inv h
  read _ _ _ _ _ h hbit hx _ hz := ⟨(read_inv h hbit hx hz).1, (read_inv h hbit hx hz).2.1⟩
  query pk J t h hbit z hz := query_inv pk J t h hbit z hz

/-- The coverage of the three cuts that the adversary cannot make. Each
field is the entry of `Inv` at a cut, or its step over a fragment of the marked handler. `query_inv`
uses each of them through the walks `round1_core`, `round2_core`, `corrupt_core` and `own_core`. -/
structure InnerCuts (d : PendingInduction C) : Prop where
  /-- The entry inside `runSim next` of a share (round 1, the own share of round 2, a chain share). -/
  shareEntry : ∀ pk pending (log next : Log C) J i Q x ec, d.Inv pk pending log J → ShareOk pending J.state i x ec →
    log.step true (.eval i Q x ec) = some next → d.Inv pk pending next J
  /-- The entry inside the sweep of an accepted corruption of `i`. -/
  sweepEntry : ∀ pk (log next : Log C) J i, d.Inv pk .idle log J → log.step true (.corrupt i) = some next →
    d.Inv pk (.corrupt i) next J
  /-- The entry inside a round 2 of `i` after the insertion into `released`. -/
  releaseEntry : ∀ pk (log : Log C) (J : Joint C) i e m released, d.Inv pk .idle log J →
    (∀ e', J.state.released e' ⊆ released e') → d.Inv pk (.release i e m) log { J with state := { J.state with released } }
  /-- The step over a run of the simulator under the log in force, for each query in work. -/
  runSim : ∀ pk pending (next : Log C) {α : Type} (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) J,
    d.Inv pk pending next J → J.usedReadDefault = false →
      ∀ z ∈ support (runFrom (runSimMarked next step) J), z.2.usedReadDefault = false ∧ d.Inv pk pending next z.2
  /-- The step over a share, for each query in work. -/
  share : ∀ pk pending J i Q x ec, d.Inv pk pending J.state.log J → J.usedReadDefault = false →
    ShareOk pending J.state i x ec → ∀ z ∈ support (runFrom (evalRMarked i Q x ec) J),
      z.2.usedReadDefault = false ∧ d.Inv pk pending z.2.state.log z.2

theorem innerCuts : InnerCuts (pendingInduction (C := C)) where
  shareEntry _ _ _ _ _ _ _ _ _ h hshare hstep := ⟨h.1, entry_eval h.2 hshare hstep⟩
  sweepEntry _ _ _ _ _ h hstep := ⟨h.1, entry_corrupt h.2 hstep⟩
  releaseEntry pk _ _ _ _ _ released h hrel :=
    ⟨(replayObligations pk).frame _ _ h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      entry_release h.2 _ _ _ released hrel⟩
  runSim _ _ _ _ step _ h hbit _ hz := ⟨(runSim_inv step h hbit hz).1, (runSim_inv step h hbit hz).2.1⟩
  share _ _ _ _ _ _ _ h hbit hshare _ hz := ⟨(evalR_inv h hbit hshare hz).1, (evalR_inv h hbit hshare hz).2.1⟩

/-- Each read of `f` has a value of the staged signer. -/
theorem readFDefined : ReadFDefined C := (pendingInductionLift ⟨pendingInduction⟩).1

/-- The exposure invariant holds. -/
theorem exposureInvariant : ExposureInvariant C := (pendingInductionLift ⟨pendingInduction⟩).2

/-! ## The control `SignNeedsRelease` -/

/-- The invariant holds at the end of each reachable run. -/
theorem inv_reachable (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C) (h : Reachable A trace) :
    ∃ J : Joint C, J.state = trace.state ∧ Inv trace.publicKey .idle J.state.log J := by
  obtain ⟨bit, hbit⟩ := (reachable_iff_marked A trace).1 h
  obtain ⟨J₀, hstart, z, hz, -, hstate⟩ := decomposes A ⟨trace, bit⟩ hbit
  have h₀ := start_inv hstart
  obtain ⟨y, -, -, rfl⟩ := hstart
  have hend := runFrom_simulateQ_inv _ (fun J => J.usedReadDefault = false ∧ Inv trace.publicKey .idle J.state.log J)
    (fun t J hJ z hz => query_inv _ J t hJ.2 hJ.1 z hz) _ _ ⟨rfl, h₀⟩ z hz
  exact ⟨z.2, hstate.symm, hend.2⟩

/-- A `sign` needs a release. -/
theorem signNeedsRelease : SignNeedsRelease C := by
  intro A trace h e hs
  obtain ⟨J, hstate, hJ⟩ := inv_reachable A trace h
  rw [← hstate] at hs ⊢
  refine ⟨hJ.2.signReleased e hs, hJ.1.2.signFind e fun h' => ?_⟩
  rw [show J.state.signs e = none from h'] at hs
  cases hs

end ThresholdLeanXmss.Reduction.ExposureProof

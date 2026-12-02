module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MonitorErasureInv

/-!
# The erasure of the monitor

`monitorErasure` proves `MonitorErasure C`. The plain code of `D` and the code with the monitor run
as one handler on a joint state (`MonitorErasureStep.lean`). VCVio
`DominatedUntilBad.prEvent_simulateQ_run_le_map_or_bad` gives the bound with the stop as the bad
event.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.MonitorErasureProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open ThresholdLeanXmss.Tprf
open Tsig (Point PublicOutput OperatorSpec SignerState Dealer)

-- Unfolding the tree height would build the whole tree.
attribute [local irreducible] LAYER_HEIGHT

variable {C : Committee}

/-- The log of `D` in the writer is the log in the state. -/
theorem writer_run {α : Type} (publicParam : PublicParam) (prog : OracleComp (AdversarySpec C) α)
    (signer : SignerState C) (log : QueryLog (OperatorSpec C)) (stop : Option (LeafIndex × Digest)) :
    (fun z => (z.1.1, z.1.2, log ++ z.2)) <$>
        ((simulateQ (ownD (C := C) + operatorD (C := C) publicParam) prog : StateT (SignerState C)
          (WriterT (QueryLog (OperatorSpec C)) (OracleComp (DistinguisherSpec C))) α).run signer).run =
      (fun z => (z.1, z.2.signer, z.2.log)) <$>
        (simulateQ (ownMonitored (C := C) + plainOperator (C := C) publicParam) prog : MonitorM C α).run ⟨signer, log, stop⟩ := by
  induction prog using OracleComp.inductionOn generalizing signer log with
  | pure a => simp
  | query_bind t k ih =>
      rcases t with q | request
      · simp [ownD, ownMonitored, map_bind, ← ih]
      · simp [operatorD, plainOperator, answerPlain, map_bind, ← ih]

theorem pr_bind_mono {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp γ) (p : β → Prop)
    (q : γ → Prop) (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y]) :
    Pr{let a ← mx; let y ← f a}[p y] ≤ Pr{let a ← mx; let y ← g a}[q y] := by
  have := prEvent_bind_mono_of_forall_le_of_support mx f g p q h
  simpa only [map_bind] using this

theorem runIn_rom {α : Type} (oa : RomComp α) :
    runIn (randomOracleModel HashSpec) oa = (simulateQ HashSpec.romImpl oa).run' ∅ :=
  pure_bind _ _

/-- This bounds the joint run from the start of the operators. The plain run of `D` with the check
gives an event at most as often as the run with the monitor gives the event or a stop. -/
theorem core_bound (publicParam : PublicParam) (dealer : Dealer C) (hseeds : dealer.seeds = valueSeeds C)
    {α : Type} (prog : OracleComp (ExtSpec C) α) (s : FullState C) (p : α × JointState C → Prop) :
    Pr{let z ← ((simulateQ (flat (plainImpl publicParam dealer)) prog).run
        (⟨⟨dealer, ∅, fun _ => none, fun _ => none⟩, [], none⟩, s))}[p z] ≤
      Pr{let z ← ((simulateQ (flat (monImpl publicParam dealer)) prog).run
        (⟨⟨dealer, ∅, fun _ => none, fun _ => none⟩, [], none⟩, s))}[p z ∨ Bad z.2] :=
  (dominated publicParam dealer).prEvent_simulateQ_run_le_map_or_bad (preserves_inv _ _) (preserves_bad _ _) prog _
    ⟨hseeds, fun _ _ h => by cases h⟩ p

/-- The event-or-stop inequality for one start of the simulator. `core_bound` gives it, and
`monitorErasure_of_glue` averages it over the start to give `MonitorErasure C`. -/
def MonitorGlue (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (event : View C → Bool → Bool) (state : SimulatorState C),
    Pr{let b ← (fun x => x.1) <$> (simulateQ HashSpec.romImpl
        ((simulateQ idealOracle (DWith A event)).run' (Log.empty, fun _ => none, state))).run ∅}[b = true] ≤
      Pr{let a ← ($ᵗ BitVec 128 >>= fun a => pure ((Tsig.lanes2 a, fun _ => none), ∅))
         let z ← ((fun x => x.1) <$> (simulateQ HashSpec.romImpl
          ((simulateQ idealOracle (completeMonitored a.1.1 A)).run' (Log.empty, a.1.2, state))).run a.2)}[
        z.stop.isSome = true ∨ event z.view z.result = true]

theorem monitorErasure_of_glue (hglue : MonitorGlue C) : MonitorErasure C := by
  intro A event
  have hor : idealOracle (C := C) = fun t => StateT.mk fun st => idealStepOver lazySource st t := by
    funext t; exact congrArg StateT.mk (funext fun st => (idealStepOver_lazy st t).symm)
  simp only [idealProb, idealExperiment, monitorRunner, idealOver, ← hor]
  rw [runIn_rom, runIn_rom, StateT.run'_eq, StateT.run'_eq, simulateQ_bind, simulateQ_bind, StateT.run_bind,
    StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, bind_map_left]
  simp only [map_bind]
  refine pr_bind_mono _ _ _ _ _ fun state _ => ?_
  simp only [lazySource, simulateQ_bind, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  exact hglue A event state

theorem rom_full {α : Type} (d : OracleComp (DistinguisherSpec C) α) (st : IdealState C) (c : HashSpec.QueryCache) :
    (fun x => x.1) <$> (simulateQ HashSpec.romImpl ((simulateQ idealOracle d).run' st)).run c =
      (fun z => z.1) <$> (simulateQ full d).run (st, c) := by
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, run_full]
  simp [Functor.map_map]

theorem flat_run {α : Type} (impl : QueryImpl (ExtSpec C) (MonitorM C)) (prog : OracleComp (ExtSpec C) α)
    (ms : MonitorState C) (s : FullState C) :
    (simulateQ full ((simulateQ impl prog).run ms)).run s =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (flat impl) prog).run (ms, s) :=
  simulateQ_mapStateTBase_run_eq_map_flattenStateT _ _ _ _ _

/-- The run of an adversary and then the query of the check. -/
def extProg (prog : OracleComp (AdversarySpec C) Tsig.Forgery) : OracleComp (ExtSpec C) (Tsig.Forgery × Bool) := do
  let forgery ← simulateQ (fun t => (liftM ((ExtSpec C).query (.inl t)) : OracleComp (ExtSpec C) _)) prog
  let b ← (liftM ((ExtSpec C).query (.inr forgery)) : OracleComp (ExtSpec C) Bool)
  pure (forgery, b)

theorem ext_run (impl : QueryImpl (AdversarySpec C) (MonitorM C)) (dealer : Dealer C)
    (prog : OracleComp (AdversarySpec C) Tsig.Forgery) (ms : MonitorState C) :
    (simulateQ (impl + checkOracle dealer) (extProg prog)).run ms =
      (simulateQ impl prog).run ms >>= fun x =>
        checkD ⟨dealer, x.1, x.2.log⟩ >>= fun b => pure ((x.1, b), x.2) := by
  have h : simulateQ (impl + checkOracle dealer)
      (simulateQ (fun t => (liftM ((ExtSpec C).query (.inl t)) : OracleComp (ExtSpec C) _)) prog) =
      simulateQ impl prog := by
    rw [← QueryImpl.simulateQ_compose]
    congr 1
    funext t
    rw [QueryImpl.apply_compose, simulateQ_spec_query, QueryImpl.add_apply_inl]
  rw [extProg, simulateQ_bind, h]
  simp [checkOracle, checkStep_eq]

theorem ext_bind {γ : Type} (impl : QueryImpl (AdversarySpec C) (MonitorM C)) (dealer : Dealer C)
    (prog : OracleComp (AdversarySpec C) Tsig.Forgery) (ms : MonitorState C)
    (φ : Tsig.Forgery → Bool → MonitorState C → γ) :
    ((simulateQ (impl + checkOracle dealer) (extProg prog)).run ms >>= fun y => pure (φ y.1.1 y.1.2 y.2)) =
      (simulateQ impl prog).run ms >>= fun x => checkD ⟨dealer, x.1, x.2.log⟩ >>= fun b => pure (φ x.1 b x.2) := by
  rw [ext_run]
  simp only [bind_assoc, pure_bind]

theorem bind_of_map_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ δ : Type} {W : m α} {M : m β}
    (g : α → γ) (h : β → γ) (hw : g <$> W = h <$> M) (F : γ → m δ) :
    W >>= (fun x => F (g x)) = M >>= (fun x => F (h x)) := by
  have := congrArg (· >>= F) hw
  simpa only [bind_map_left] using this

theorem final_step (dealer : Dealer C) (hseeds : dealer.seeds = valueSeeds C)
    (prog : OracleComp (AdversarySpec C) Tsig.Forgery) (s : FullState C) (event : View C → Bool → Bool) :
    Pr{let b ← ((fun z => z.1) <$> (simulateQ full (do
        let x ← ((simulateQ (ownD (C := C) + operatorD (C := C) dealer.publicParam) prog).run
          ⟨dealer, ∅, fun _ => none, fun _ => none⟩).run
        event (DRun.view ⟨dealer, x.1.1, x.2⟩) <$> checkD ⟨dealer, x.1.1, x.2⟩)).run s)}[b = true] ≤
    Pr{let z ← ((fun z => z.1) <$> (simulateQ full (do
        let x ← (simulateQ (ownMonitored (C := C) + operatorMonitored (C := C) dealer.publicParam) prog).run
          ⟨⟨dealer, ∅, fun _ => none, fun _ => none⟩, [], none⟩
        let result ← checkD ⟨dealer, x.1, x.2.log⟩
        pure (⟨DRun.view ⟨dealer, x.1, x.2.log⟩, result, x.2.stop⟩ : Completion C))).run s)}[
      z.stop.isSome = true ∨ event z.view z.result = true] := by
  have hw := bind_of_map_eq _ _ (writer_run dealer.publicParam prog ⟨dealer, ∅, fun _ => none, fun _ => none⟩ [] none)
    (fun y => event (DRun.view ⟨dealer, y.1, y.2.2⟩) <$> checkD ⟨dealer, y.1, y.2.2⟩)
  simp only [List.nil_append] at hw
  rw [hw]
  have key := core_bound dealer.publicParam dealer hseeds (extProg prog) s
    (fun z => event (DRun.view ⟨dealer, z.1.1, z.2.1.log⟩) z.1.2 = true)
  have hL := ext_bind (ownMonitored (C := C) + plainOperator (C := C) dealer.publicParam) dealer prog
    ⟨⟨dealer, ∅, fun _ => none, fun _ => none⟩, [], none⟩ fun f b ms => event (DRun.view ⟨dealer, f, ms.log⟩) b
  have hR := ext_bind (ownMonitored (C := C) + operatorMonitored (C := C) dealer.publicParam) dealer prog
    ⟨⟨dealer, ∅, fun _ => none, fun _ => none⟩, [], none⟩
    fun f b ms => (⟨DRun.view ⟨dealer, f, ms.log⟩, b, ms.stop⟩ : Completion C)
  simp only [map_eq_bind_pure_comp, Function.comp_def] at hL hR ⊢
  rw [← hL, ← hR]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind, flat_run,
    bind_map_left]
  simp only [plainImpl, monImpl, map_eq_bind_pure_comp, Function.comp_def, Bad] at key
  exact key.trans (le_of_eq (by simp only [or_comm]))

theorem monitorGlue : MonitorGlue C := by
  intro A event state
  simp only [rom_full, bind_assoc, pure_bind]
  rw [DWith, runD, bind_assoc, simulateQ_bind, StateT.run_bind, full_liftM_prob, bind_map_left, map_bind, map_bind]
  refine pr_bind_mono _ _ _ _ _ fun P _ => ?_
  dsimp only
  rw [completeMonitored, runMonitored]
  simp only [bind_assoc, pure_bind]
  rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind, map_bind, map_bind, map_bind, map_bind]
  refine pr_bind_mono _ _ _ _ _ fun w _ => ?_
  exact final_step ⟨Tsig.lanes2 P, valueSeeds C, fun _ => ⟨0, 0, 0, 0⟩, w.1⟩ rfl _ w.2 event

/-- The erasure of the monitor. -/
theorem monitorErasure : MonitorErasure C :=
  monitorErasure_of_glue monitorGlue

end ThresholdLeanXmss.Reduction.MonitorErasureProof

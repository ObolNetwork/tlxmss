module

public import ThresholdLeanXmssDkg.Proofs.Bounds
public import ThresholdLeanXmssDkg.Proofs.Reduction

/-!
# Network execution under oracle simulation

Simulating each operator's local queries and the adversary's queries commutes with running the
phase and its vote.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

section

variable {ι κ : Type} {hs : OracleSpec ι} {sp : OracleSpec κ} {C : Committee} {E : Type}
  {n : Type → Type} [Monad n] [LawfulMonad n]

/-- The roles after an implementation of their oracles. -/
def Roles.through (Ro : Roles hs (OracleComp sp)) (impl : QueryImpl sp n) : Roles hs n :=
  ⟨fun oa => simulateQ impl (Ro.adversary oa), fun oa => simulateQ impl (Ro.honest oa)⟩

/-- Simulation commutes with collecting a finite indexed family of oracle computations. -/
theorem simulateQ_sequenceFin {κ' : Type} {spec : OracleSpec κ'} (impl : QueryImpl spec n)
    {α : Type} : ∀ {k : ℕ} (f : Fin k → OracleComp spec α),
    simulateQ impl (OverPermutation.sequenceFin f) =
      OverPermutation.sequenceFin fun i => simulateQ impl (f i)
  | 0, f => by simp [OverPermutation.sequenceFin]
  | k + 1, f => by
    simp only [OverPermutation.sequenceFin, simulateQ_bind, simulateQ_pure]
    refine bind_congr fun a => ?_
    rw [simulateQ_sequenceFin impl (fun i : Fin k => f i.succ)]

variable (impl : QueryImpl sp n) (Ro : Roles hs (OracleComp sp))

/-! ## The executor -/

section Execution

variable {γ : Type} {G : OracleSpec γ} {α : Type} (D : Coalition C) (A : NetAdversary hs C E)

/-- Simulating one round is equivalent to running it with the simulated role handlers. -/
theorem simulateQ_stepRound (state : A.State) (steps : C.Party → Step hs C E G α) :
    simulateQ impl (stepRound Ro D A state steps) =
      stepRound (Ro.through impl) D A state steps := by
  simp only [stepRound, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin]
  refine bind_congr fun x => ?_
  congr 2
  funext j
  cases steps j with
  | done out => rfl
  | wait outbox resume => split_ifs <;> rfl
  | call input resume => rfl

/-- Simulating the sequence of rounds runs the same network with the simulated role handlers. -/
theorem simulateQ_executeRounds (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E G α) :
    simulateQ impl (executeRounds Ro D A fuel state steps) =
      executeRounds (Ro.through impl) D A fuel state steps := by
  induction fuel generalizing state steps with
  | zero => rfl
  | succ fuel ih =>
      simp only [executeRounds]
      split_ifs
      · rfl
      · simp only [simulateQ_bind, simulateQ_stepRound, ih]

/-- Simulating initialization gives the operators' starting steps under the simulated roles. -/
theorem simulateQ_startSteps (program : C.Party → PartyM hs C E G α) :
    simulateQ impl (startSteps Ro D program) = startSteps (Ro.through impl) D program := by
  simp only [startSteps, simulateQ_sequenceFin]
  congr 1
  funext i
  split_ifs <;> rfl

/-- Simulating a complete phase runs that phase with the simulated role handlers. -/
theorem simulateQ_executePhase (fuel : ℕ) (state : A.State)
    (program : C.Party → PartyM hs C E G α) :
    simulateQ impl (executePhase Ro D A fuel state program) =
      executePhase (Ro.through impl) D A fuel state program := by
  simp only [executePhase, simulateQ_bind, simulateQ_startSteps, simulateQ_executeRounds]

/-- Simulating a vote runs the vote with the simulated role handlers. -/
theorem simulateQ_voteRound (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    simulateQ impl (voteRound Ro D A state vote) = voteRound (Ro.through impl) D A state vote := by
  simp only [voteRound, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin]
  congr 2
  funext j
  cases vote j with
  | none => rfl
  | some hashed => split_ifs <;> rfl

end Execution

end

section

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}
  {κ : Type} {G : OracleSpec κ}

/-! ## The programs -/

section Programs

variable (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs)))

/-- The oracles of a program after `φ`.
A local query gets its answer from `φ`, and a round and a call stay. -/
def partyImpl : QueryImpl (PartySpec hs' C E G) (OracleComp (PartySpec hs C E G)) :=
  fun t => match t with
    | .inl (.inl q) => liftComp (φ q) (PartySpec hs C E G)
    | .inl (.inr outbox) =>
        OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (.inl (.inr outbox)))
    | .inr input => OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (.inr input))

/-- A program after `φ`. -/
def mapParty {α : Type} (p : PartyM hs' C E G α) : PartyM hs C E G α :=
  OptionT.mk (simulateQ (partyImpl φ) p.run)

/-- A stopped program after `φ`. -/
def Step.mapImpl {α : Type} : Step hs' C E G α → Step hs C E G α
  | .done out => .done out
  | .wait outbox resume => .wait outbox fun inbox => simulateQ (partyImpl φ) (resume inbox)
  | .call input resume => .call input fun r => simulateQ (partyImpl φ) (resume r)

/-- Lifting a local query places it in the local branch of the operator oracle. -/
theorem liftM_query_party (t : (unifSpec + hs).Domain) :
    (liftM (OracleSpec.query t) : OracleComp (PartySpec hs C E G) _) =
      OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl (Sum.inl t))) := by
  rcases t with n | x <;> rfl

/-- A lifted local computation runs before the operator advances its continuation. -/
theorem advance_liftComp_bind {α β : Type} (oa : OracleComp (unifSpec + hs) β)
    (f : β → OracleComp (PartySpec hs C E G) (Option α)) :
    advance (liftComp oa (PartySpec hs C E G) >>= f) = oa >>= fun b => advance (f b) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simp
  | query_bind t k ih =>
    simp only [liftComp_bind, liftComp_liftM_query, bind_assoc, liftM_query_party]
    refine (advance_local_bind t _).trans ?_
    simp only [ih]

/-- The local steps of a program after `φ` are the local steps of the program, after `φ`. -/
private theorem advance_simulateQ_partyImpl {α : Type} (p : OracleComp (PartySpec hs' C E G) (Option α)) :
    advance (simulateQ (partyImpl φ) p) = Step.mapImpl φ <$> simulateQ φ (advance p) := by
  induction p using OracleComp.inductionOn with
  | pure out =>
    change pure (Step.done out) = Step.mapImpl φ <$> simulateQ φ (pure (Step.done out))
    simp [Step.mapImpl]
  | query_bind t k ih =>
    rcases t with (q | outbox) | input
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map]
      change advance (liftComp (φ q) (PartySpec hs C E G) >>= _) = _
      rw [advance_liftComp_bind]
      change _ = Step.mapImpl φ <$> simulateQ φ
        (OracleComp.lift (OracleSpec.query (spec := unifSpec + hs') q) >>= fun r => advance (k r))
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, map_bind, ih]
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map]
      rfl
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map]
      rfl

private theorem simulateQ_lift_query {κ₀ : Type} {spec : OracleSpec κ₀} {n : Type → Type} [Monad n]
    [LawfulMonad n] (impl : QueryImpl spec n) (t : spec.Domain) :
    simulateQ impl (OracleComp.lift (OracleSpec.query t)) = impl t :=
  (simulateQ_query impl (OracleSpec.query t)).trans (id_map _)

private theorem simulateQ_partyImpl_liftComp {β : Type} (oa : OracleComp (unifSpec + hs') β) :
    simulateQ (partyImpl (C := C) (E := E) (G := G) φ) (liftComp oa (PartySpec hs' C E G)) =
      liftComp (simulateQ φ oa) (PartySpec hs C E G) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simp
  | query_bind t k ih =>
    simp only [liftComp_bind, liftComp_query, simulateQ_bind, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, ih]
    rw [liftM_query_party, simulateQ_lift_query]
    rfl

/-- Changing the local oracle preserves a fixed operator result. -/
@[simp] theorem mapParty_pure {α : Type} (a : α) :
    mapParty (C := C) (E := E) (G := G) φ (pure a) = pure a := by
  simp [mapParty]; rfl

/-- Changing the local oracle preserves an operator abort. -/
@[simp] theorem mapParty_failure {α : Type} :
    mapParty (C := C) (E := E) (G := G) φ (failure : PartyM hs' C E G α) = failure := by
  simp [mapParty]; rfl

/-- Changing the local oracle commutes with sequencing operator computations. -/
theorem mapParty_bind {α β : Type} (x : PartyM hs' C E G α) (f : α → PartyM hs' C E G β) :
    mapParty φ (x >>= f) = mapParty φ x >>= fun a => mapParty φ (f a) := by
  apply OptionT.ext
  simp only [mapParty, OptionT.run_bind, OptionT.run_mk, simulateQ_bind, Option.elimM]
  refine bind_congr fun o => ?_
  cases o <;> simp

/-- Mapping an operator program preserves its monad operations. -/
theorem isMonadHom_mapParty :
    Cslib.IsMonadHom (PartyM hs' C E G) (PartyM hs C E G) (mapParty φ) :=
  Cslib.IsMonadHom.mk' (mapParty_pure φ) (mapParty_bind φ)

/-- Changing the oracle of a local step simulates its oracle computation. -/
theorem mapParty_localStep {β : Type} (oa : OracleComp (unifSpec + hs') β) :
    mapParty (C := C) (E := E) (G := G) φ (localStep oa) = localStep (simulateQ φ oa) := by
  apply OptionT.ext
  simp [mapParty, localStep, OptionT.lift, simulateQ_partyImpl_liftComp]

/-- Changing the local oracle preserves the exchange and its outbox. -/
theorem mapParty_exchange (outbox : Mail C E) :
    mapParty (G := G) φ (exchange (hs := hs') outbox) = exchange outbox := by
  apply OptionT.ext
  simp only [mapParty, exchange, OptionT.run_bind, OptionT.run_mk, OptionT.lift, simulateQ_bind,
    Option.elimM, simulateQ_lift_query, bind_assoc, pure_bind]
  refine bind_congr fun inbox => ?_
  simp only [Option.elim]
  split_ifs <;> simp

/-- Changing the local oracle preserves the operator's requirement. -/
theorem mapParty_require (c : Prop) :
    mapParty (C := C) (E := E) (G := G) φ (require (hs := hs') c) = require c := by
  unfold require
  split_ifs <;> simp

end Programs

/-! ## The executor -/

section Execution

variable (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs))) {α : Type}

/-- The adversary on the network after `φ`. -/
abbrev NetAdversary.mapImpl (A : NetAdversary hs' C E) : NetAdversary hs C E :=
  ⟨A.State, simulateQ φ A.start, fun state sent => simulateQ φ (A.round state sent)⟩

/-- Simulating a step's local queries preserves its outbox. -/
@[simp] theorem outbox_mapImpl (s : Step hs' C E G α) : (Step.mapImpl φ s).outbox = s.outbox := by
  cases s <;> rfl

/-- Simulating a step's local queries preserves the messages it delivers. -/
@[simp] theorem delivered_mapImpl (s : Step hs' C E G α) :
    (Step.mapImpl φ s).delivered = s.delivered := by
  rcases s with (_ | _) | _ <;> rfl

/-- Simulating a step's local queries preserves its available output. -/
@[simp] theorem output_mapImpl (s : Step hs' C E G α) : (Step.mapImpl φ s).output = s.output := by
  cases s <;> rfl

/-- Simulating a step's local queries preserves and reflects termination. -/
@[simp] theorem isDone_mapImpl (s : Step hs' C E G α) : (Step.mapImpl φ s).isDone ↔ s.isDone := by
  cases s <;> rfl

private theorem sequenceFin_map {m : Type → Type} [Monad m] [LawfulMonad m] {β γ : Type} (f : β → γ) :
    ∀ {k : ℕ} (c : Fin k → m β),
    OverPermutation.sequenceFin (fun j => f <$> c j) =
      (fun v => f ∘ v) <$> OverPermutation.sequenceFin c
  | 0, c => by
    simp only [OverPermutation.sequenceFin, map_pure]
    congr 1
    funext j
    exact j.elim0
  | k + 1, c => by
    simp only [OverPermutation.sequenceFin, map_bind, bind_map_left, map_pure]
    refine bind_congr fun a => ?_
    rw [sequenceFin_map f (fun i : Fin k => c i.succ), bind_map_left]
    refine bind_congr fun v => ?_
    congr 1
    funext j
    cases j using Fin.cases <;> rfl

variable (D : Coalition C) (A : NetAdversary hs' C E)

private theorem map_simulateQ_stepRound (state : A.State) (steps : C.Party → Step hs' C E G α) :
    (fun r => (r.1, Step.mapImpl φ ∘ r.2.1, r.2.2)) <$>
        simulateQ φ (stepRound publicRoles D A state steps) =
      stepRound publicRoles D (A.mapImpl φ) state (Step.mapImpl φ ∘ steps) := by
  simp only [stepRound, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin, map_bind,
    map_pure, Function.comp_apply, outbox_mapImpl]
  refine bind_congr fun x => ?_
  rw [← bind_map_left (fun a => Step.mapImpl φ ∘ a) _ (fun b => pure (x.1, b, x.2)),
    ← sequenceFin_map]
  congr 2
  funext j
  rcases steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · simp [Step.mapImpl]
  · simp only [Step.mapImpl]
    split_ifs
    · simp [Step.mapImpl]
    · simp only [publicRoles, advance_simulateQ_partyImpl]
      congr 4
      funext k
      split_ifs
      · rfl
      · exact congrFun (delivered_mapImpl φ (steps k)).symm j
  · simp [Step.mapImpl]

private theorem simulateQ_executeRounds_mapImpl (fuel : ℕ) (state : A.State)
    (steps : C.Party → Step hs' C E G α) :
    simulateQ φ (executeRounds publicRoles D A fuel state steps) =
      executeRounds publicRoles D (A.mapImpl φ) fuel state (Step.mapImpl φ ∘ steps) := by
  induction fuel generalizing state steps with
  | zero => simp [executeRounds]
  | succ fuel ih =>
    simp only [executeRounds, Function.comp_apply, isDone_mapImpl]
    split_ifs
    · simp
    · rw [← map_simulateQ_stepRound, simulateQ_bind, bind_map_left]
      refine bind_congr fun r => ?_
      exact ih _ _

private theorem map_simulateQ_startSteps (program : C.Party → PartyM hs' C E G α) :
    (fun v => Step.mapImpl φ ∘ v) <$> simulateQ φ (startSteps publicRoles D program) =
      startSteps publicRoles D fun i => mapParty φ (program i) := by
  rw [startSteps, startSteps, simulateQ_sequenceFin, ← sequenceFin_map]
  congr 1
  funext i
  split_ifs
  · simp [Step.mapImpl]
  · simp only [publicRoles, mapParty, OptionT.run_mk, advance_simulateQ_partyImpl]

/-- Simulating a phase maps the local oracles of the adversary and honest operator programs. -/
theorem simulateQ_executePhase_mapImpl (fuel : ℕ) (state : A.State)
    (program : C.Party → PartyM hs' C E G α) :
    simulateQ φ (executePhase publicRoles D A fuel state program) =
      executePhase publicRoles D (A.mapImpl φ) fuel state fun i => mapParty φ (program i) := by
  unfold executePhase
  rw [← map_simulateQ_startSteps, simulateQ_bind, bind_map_left]
  exact bind_congr fun steps => simulateQ_executeRounds_mapImpl φ D A fuel state steps

/-- Simulating a vote maps the adversary's local oracle and each operator's vote computation. -/
theorem simulateQ_voteRound_mapImpl (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs') Seed)) :
    simulateQ φ (voteRound publicRoles D A state vote) =
      voteRound publicRoles D (A.mapImpl φ) state fun j => (vote j).map (simulateQ φ) := by
  simp only [voteRound, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin]
  congr 1
  · congr 1
    funext j
    cases vote j with
    | none => rfl
    | some hashed => simp only [Option.map_some, publicRoles]; split_ifs <;> simp

end Execution

end

end ThresholdLeanXmss.Dkg

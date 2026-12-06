module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Contracts
public import ThresholdLeanXmssDkg.Proofs.NetworkExecution

/-!
# The local instructions

A phase of an instruction with no round and no oracle call gives the cut again with the new states.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

/-- Two results that `R` relates transport each event with no error. -/
theorem transports_pure {α β : Type} (R : α → β → Prop) (a : α) (b : β) (h : R a b) :
    Transports 0 R (pure a : ProbComp α) (pure b) := by
  intro p q hpq
  by_cases hp : p a
  · have hq : q b := hpq a b h hp
    simp [hp, hq]
  · simp [hp]

/-- A cut with the state of each honest operator changed by `g`. A corrupt operator has no
state. -/
def mapCut {W σ : Type} (D : Coalition C) (g : ExecState C P → ExecState C P)
    (c : Cut C P W σ) : Cut C P W σ :=
  ((c.1.1, fun i => if i ∈ D.1 then none else (c.1.2 i).map g), c.2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The views after a step that appends `add T` bits to the view of each honest holder of `T`. -/
theorem Views.step {s s' : Sym} {stL stR stL' stR' : C.Party → Option (ExecState C P)}
    (add : C.Term → ℕ) (h : Views s stL stR)
    (bound : ∀ T n, n ≤ s.historyBound → n + add T ≤ s'.historyBound)
    (hL : ∀ i a', stL' i = some a' → ∃ a, stL i = some a ∧
      ∀ T, i ∈ C.holders T → (a'.run.history T).length = (a.run.history T).length + add T)
    (hR : ∀ i a', stR' i = some a' → ∃ a, stR i = some a ∧
      ∀ T, i ∈ C.holders T → (a'.run.history T).length = (a.run.history T).length + add T) :
    Views s' stL' stR' := by
  obtain ⟨len, hb, eL, eR⟩ := h
  refine ⟨fun T => len T + add T, fun T => bound T _ (hb T), fun i a' h' T hT => ?_,
    fun i a' h' T hT => ?_⟩
  · obtain ⟨a, ha, e⟩ := hL i a' h'
    rw [e T hT, eL i a ha T hT]
  · obtain ⟨a, ha, e⟩ := hR i a' h'
    rw [e T hT, eR i a ha T hT]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The views after a local step `g` that keeps the views. -/
theorem Views.map {s s' : Sym} {W σ : Type} {D : Coalition C}
    {g : ExecState C P → ExecState C P} {cL cR : Cut C P W σ} (h : Views s cL.1.2 cR.1.2)
    (hg : ∀ a, (g a).run.history = a.run.history) (bound : s.historyBound ≤ s'.historyBound) :
    Views s' (mapCut D g cL).1.2 (mapCut D g cR).1.2 := by
  refine Views.step (fun _ => 0) h (fun _ n hn => by omega) (fun i a' h' => ?_)
    (fun i a' h' => ?_)
  all_goals
    by_cases hi : i ∈ D.1
    · simp [mapCut, hi] at h'
    · simp only [mapCut, hi, ite_false, Option.map_eq_some_iff] at h'
      obtain ⟨a, ha, rfl⟩ := h'
      exact ⟨a, ha, fun T _ => by simp [hg]⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A recorded value of a bit reshare is one bit. -/
theorem length_flatMap_bitCodec [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + hs))) (l : List ℕ) (f : ℕ → Bit) :
    (l.flatMap ((bitCodec (E := E) hash).toBits ∘ f)).length = l.length := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [List.flatMap_cons, bitCodec]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The views when each view is empty. -/
theorem views_empty (s : Sym) {stL stR : C.Party → Option (ExecState C P)}
    (hL : ∀ i a, stL i = some a → a.run.history = fun _ => [])
    (hR : ∀ i a, stR i = some a → a.run.history = fun _ => []) : Views s stL stR :=
  ⟨fun _ => 0, fun _ => Nat.zero_le _, fun i a ha T _ => by simp [hL i a ha],
    fun i a ha T _ => by simp [hR i a ha]⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rounds end at once when each program is done. -/
theorem executeRounds_done {m : Type → Type} [Monad m] {α : Type} (Ro : Roles hs m)
    (D : Coalition C) (A : NetAdversary hs C E) (fuel : ℕ) (state : A.State)
    (steps : C.Party → Step hs C E RealSpec α) (h : ∀ i, (steps i).isDone) :
    executeRounds Ro D A fuel state steps = pure (state, fun i => (steps i).output) := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [executeRounds, ite_eq_left fun i _ => h i]

/-- The first steps of programs that end at once with the values `out`. -/
theorem startSteps_done {α : Type} (D : Coalition C)
    (program : C.Party → PartyM (StreamWorld hs C) C E RealSpec α) (out : C.Party → Option α)
    (h : ∀ i, i ∉ D.1 → (program i).run = pure (out i)) :
    startSteps worldRoles D program =
      pure fun i => if i ∈ D.1 then Step.done none else Step.done (out i) := by
  unfold startSteps
  rw [← ThresholdLeanXmss.Dkg.sequenceFin_pure]
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp [hi]
  · simp only [hi, ite_false, h i hi, worldRoles]
    show simulateQ worldImpl (pure (Step.done (out i))) = _
    simp

/-- A phase with a step that only changes the state gives the changed cut. -/
theorem phase_local (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (x : ExecM (StreamWorld hs C) C E P Unit) (g : ExecState C P → ExecState C P)
    (hx : ∀ s, x.runFrom s = pure (g s)) (c : Cut C P (World hs C) net.State) :
    phase worldRoles D net fuel x c = pure (mapCut D g c) := by
  unfold phase executePhase
  rw [startSteps_done D _ (fun i => (c.1.2 i).map g), pure_bind, executeRounds_done]
  · have out : (fun i => (if i ∈ D.1 then Step.done none else Step.done ((c.1.2 i).map g) :
          Step (StreamWorld hs C) C E RealSpec (ExecState C P)).output) =
        fun i => if i ∈ D.1 then none else (c.1.2 i).map g := by
      funext i
      by_cases hi : i ∈ D.1 <;> simp [hi, Step.output]
    simp only [mapCut, StateT.run_pure, out]
  · intro i
    by_cases hi : i ∈ D.1 <;> simp [hi, Step.isDone]
  · intro i _
    cases h : c.1.2 i with
    | none => simp
    | some s => simp [hx]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The identity keeps a cut with no state of a corrupt operator. -/
theorem mapCut_id {W σ : Type} (D : Coalition C) (c : Cut C P W σ)
    (h : ∀ i ∈ D.1, c.1.2 i = none) : mapCut D id c = c := by
  rcases c with ⟨⟨a, st⟩, w⟩
  have same : (fun i => if i ∈ D.1 then none else (st i).map id) = st := by
    funext i
    by_cases hi : i ∈ D.1
    · simpa [hi] using (h i hi).symm
    · simp [hi]
  simp only [mapCut, same]

section Rules

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

/-- The rule of the empty program for the frame of a run. -/
theorem Run.nilRule (R : Run C P) :
    (R.frame real (E := E)).NilRule (hiddenHash real R.D) K mode := by
  intro s pre _ _ net _ (cL : Cut C P (World hs C) net.State)
    (cR : Cut C P (World hs C) net.State) h fuel _
  have run : ∀ (em : Option (Emulation C)) (a : ExecState C P),
      (Program.exec (hiddenHash real R.D) K mode em ([] : Program P)).runFrom a = pure a := by
    intro em a
    simp [Program.exec, ExecM.runFrom]
  show Transports 0 (R.Rel real net.State (pre ++ []))
    (phase worldRoles R.D net fuel (Program.exec (hiddenHash real R.D) K mode none []) cL)
    (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) []) cR)
  rw [phase_local R.D net fuel _ id (run none) cL, phase_local R.D net fuel _ id (run _) cR]
  obtain ⟨s₀, hs₀, rel⟩ := h
  rw [mapCut_id R.D cL fun i hi => (rel.corrupt i hi).1,
    mapCut_id R.D cR fun i hi => (rel.corrupt i hi).2, List.append_nil]
  exact transports_pure _ _ _ ⟨s₀, hs₀, rel⟩

end Rules

end ThresholdLeanXmss.Mpc

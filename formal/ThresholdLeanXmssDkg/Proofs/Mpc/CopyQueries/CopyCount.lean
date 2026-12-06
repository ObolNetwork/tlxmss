module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyBirthday

/-!
# The count of the copy calls of a run

The walk of a count of calls through a phase of the network and through a program.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

section Budget

variable {κ : Type} {spec : OracleSpec κ} (p : κ → Prop)

/-- **Query budget with a remainder**. The computation and a continuation that respects the
result's remaining budget stay within the total budget for every subpredicate. -/
def CountsTo {α : Type} (oa : OracleComp spec α) (n : ℕ) (rest : α → ℕ) : Prop :=
  ∀ p' : κ → Prop, (∀ t, p' t → p t) → ∀ (β : Type) (ob : α → OracleComp spec β) (L : ℕ),
    (∀ a, IsQueryBoundP (ob a) p' (rest a + L)) → IsQueryBoundP (oa >>= ob) p' (n + L)

variable {p}

/-- A computation with a fixed query bound leaves any additional budget for its continuation. -/
theorem countsTo_of_isQueryBoundP {α : Type} {oa : OracleComp spec α} {n m : ℕ}
    (h : IsQueryBoundP oa p n) : CountsTo p oa (n + m) fun _ => m := fun _ hp _ ob L hob => by
  rw [Nat.add_assoc]
  exact isQueryBoundP_bind (h.of_imp hp) fun a _ => hob a

end Budget

namespace AnySpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (Pd : (unifSpec + hs).Domain → Prop)

/-- The calls of an operator program that can add a call of `Pd`. -/
def PartyCounted : (PartySpec hs C E RealSpec).Domain → Prop
  | .inl (.inl t) => Pd t
  | _ => False

/-- The bound `n` of the counted calls of a stopped program from its next round on. -/
private def StepBound {α : Type} (st : Step hs C E RealSpec α) (n : ℕ) : Prop :=
  match st with
  | .done _ => True
  | .wait _ k => ∀ inbox, IsQueryBoundP (k inbox) (PartyCounted (hs := hs) (C := C) (E := E) Pd) n
  | .call _ k => ∀ out, IsQueryBoundP (k out) (PartyCounted (hs := hs) (C := C) (E := E) Pd) n

/-- The local steps of a program spend only its own budget, and leave the rest for the stopped
program. -/
private theorem advance_bind_bound {α β : Type}
    (oa : OracleComp (PartySpec hs C E RealSpec) (Option α))
    (k : Step hs C E RealSpec α → OracleComp (unifSpec + hs) β)
    (extra : ℕ) :
    ∀ n, IsQueryBoundP oa (PartyCounted (hs := hs) (C := C) (E := E) Pd) n →
      (∀ st b, b ≤ n → StepBound Pd st b →
        IsQueryBoundP (k st) Pd (extra + b)) →
      IsQueryBoundP (advance oa >>= k) Pd (extra + n) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ hk
    rw [show advance (pure a : OracleComp (PartySpec hs C E RealSpec) _) =
      pure (.done a) from rfl, pure_bind]
    exact hk (.done a) n le_rfl trivial
  | query_bind t f ih =>
    intro n h hk
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with (q | outbox) | input
    · rw [advance_local_bind, bind_assoc, isQueryBoundP_query_bind_iff]
      have same : PartyCounted (hs := hs) (C := C) (E := E) Pd (.inl (.inl q)) = Pd q := rfl
      refine ⟨?_, fun u => ?_⟩
      · by_cases hc : Pd q
        · right
          have hn := h.1.resolve_left (not_not.mpr (same ▸ hc))
          omega
        · exact Or.inl hc
      · have hb : (if PartyCounted (hs := hs) (C := C) (E := E) Pd (.inl (.inl q)) then n - 1 else n) ≤ n := by
          split_ifs <;> omega
        have hi := ih u _ (h.2 u) (fun st b hb' hs => hk st b (hb'.trans hb) hs)
        refine hi.mono ?_
        rw [same]
        split_ifs with hc
        · have hn := h.1.resolve_left (not_not.mpr (same ▸ hc))
          omega
        · exact le_rfl
    · change IsQueryBoundP (k (.wait outbox f)) Pd (extra + n)
      exact hk _ n le_rfl fun inbox => by simpa [PartyCounted] using h.2 inbox
    · change IsQueryBoundP (k (.call input f)) Pd (extra + n)
      exact hk _ n le_rfl fun out => by simpa [PartyCounted] using h.2 out

/-- The local steps of the operators in order spend the sum of their budgets. -/
private theorem sequenceFin_advance_bind_bound {α β : Type} : ∀ {N : ℕ}
    (oa : Fin N → OracleComp (PartySpec hs C E RealSpec) (Option α))
    (budget : Fin N → ℕ)
    (_h : ∀ i, IsQueryBoundP (oa i) (PartyCounted (hs := hs) (C := C) (E := E) Pd) (budget i))
    (k : (Fin N → Step hs C E RealSpec α) →
      OracleComp (unifSpec + hs) β) (extra : ℕ),
    (∀ st (b : Fin N → ℕ), (∀ i, b i ≤ budget i) → (∀ i, StepBound Pd (st i) (b i)) →
      IsQueryBoundP (k st) Pd (extra + ∑ i, b i)) →
    IsQueryBoundP ((OverPermutation.sequenceFin fun i => advance (oa i)) >>= k) Pd
      (extra + ∑ i, budget i)
  | 0, oa, budget, h, k, extra, hk => by
    simp only [OverPermutation.sequenceFin, pure_bind, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.add_zero]
    simpa using hk Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | N + 1, oa, budget, h, k, extra, hk => by
    simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
    rw [Fin.sum_univ_succ]
    have he : extra + (budget 0 + ∑ i : Fin N, budget i.succ) =
        (extra + ∑ i : Fin N, budget i.succ) + budget 0 := by omega
    rw [he]
    refine advance_bind_bound Pd (oa 0) _ _ (budget 0) (h 0) (fun st0 b0 hb0 hs0 => ?_)
    have he' : (extra + ∑ i : Fin N, budget i.succ) + b0 =
        (extra + b0) + ∑ i : Fin N, budget i.succ := by omega
    rw [he']
    refine sequenceFin_advance_bind_bound (fun i : Fin N => oa i.succ) (fun i => budget i.succ)
      (fun i => h i.succ) (fun st => k (Fin.cases st0 st)) (extra + b0) (fun st b hb hs => ?_)
    have hp := hk (Fin.cases st0 st) (Fin.cases b0 b)
      (fun i => Fin.cases hb0 hb i) (fun i => Fin.cases hs0 hs i)
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using hp

/-- The program of operator `j` after a round with the messages `sent` of the coalition. -/
private def roundResume {α : Type} (D : Coalition C) (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step hs C E RealSpec α) (j : C.Party) :
    OracleComp (PartySpec hs C E RealSpec) (Option α) :=
  match steps j with
  | .done out => pure out
  | .wait _ resume => if j ∈ D.1 then pure none else
      resume fun k => if k ∈ D.1 then sent k j else (steps k).delivered j
  | .call _ _ => pure none

private theorem roundResume_bound {α : Type} (D : Coalition C) (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step hs C E RealSpec α) (budget : C.Party → ℕ)
    (h : ∀ j, StepBound Pd (steps j) (budget j)) (j : C.Party) :
    IsQueryBoundP (roundResume D sent steps j) (PartyCounted (hs := hs) (C := C) (E := E) Pd) (budget j) := by
  have hj := h j
  unfold roundResume
  cases hs : steps j with
  | done out => exact isQueryBoundP_pure _ _ _
  | call input k => exact isQueryBoundP_pure _ _ _
  | wait out k =>
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · simp only [StepBound, hs] at hj
      exact hj _

private theorem stepRound_bind_bound {α β : Type} (D : Coalition C)
    (net : NetAdversary hs C E) (state : net.State) (n : ℕ) (rest : net.State → ℕ)
    (hr : ∀ sent, CountsTo Pd (net.round state sent) n
      fun r => rest r.1)
    (steps : C.Party → Step hs C E RealSpec α)
    (b : C.Party → ℕ) (h : ∀ j, StepBound Pd (steps j) (b j))
    (k : (net.State × (C.Party → Step hs C E RealSpec α) ×
        (C.Party → C.Party → Option (Msg E))) → OracleComp (unifSpec + hs) β)
    (extra : ℕ)
    (hk : ∀ st (b' : C.Party → ℕ), (∀ j, b' j ≤ b j) → (∀ j, StepBound Pd (st.2.1 j) (b' j)) →
      IsQueryBoundP (k st) Pd (rest st.1 + extra + ∑ j, b' j)) :
    IsQueryBoundP (stepRound publicRoles D net state steps >>= k) Pd
      (n + (extra + ∑ j, b j)) := by
  unfold stepRound
  simp only [publicRoles, bind_assoc, pure_bind]
  refine hr _ _ (fun _ => id) _ _ (extra + ∑ j, b j) fun result => ?_
  have he : (fun j => match steps j with
      | .done out => pure (Step.done out)
      | .wait _ resume => if j ∈ D.1 then pure (Step.done none) else
          advance (resume fun k => if k ∈ D.1 then result.2 k j else (steps k).delivered j)
      | .call _ _ => pure (Step.done none)) = fun j =>
          advance (roundResume D result.2 steps j) := by
    funext j
    cases hs : steps j with
    | done out => simp only [roundResume, hs]; rfl
    | call input k => simp only [roundResume, hs]; rfl
    | wait out k => simp only [roundResume, hs]; split_ifs <;> rfl
  have hseq := sequenceFin_advance_bind_bound Pd (fun j => roundResume D result.2 steps j) b
    (roundResume_bound Pd D result.2 steps b h) (fun st => k (result.1, st, result.2))
    (rest result.1 + extra) (fun st b' hb hs => hk (result.1, st, result.2) b' hb hs)
  rw [← Nat.add_assoc]
  convert (congrArg (fun f : C.Party → OracleComp (unifSpec + hs) (Step
      hs C E RealSpec α) =>
    IsQueryBoundP (OverPermutation.sequenceFin f >>= fun st => k (result.1, st, result.2))
      Pd (rest result.1 + extra + ∑ j, b j)) he).mpr hseq using 1
  congr 2
  funext j
  cases steps j <;> rfl

/-- At most `step` counted adversary calls per round give at most `fuel * step` calls over the
rounds. -/
private theorem executeRounds_bound_steps {α : Type} (D : Coalition C)
    (net : NetAdversary hs C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent) Pd
      step) :
    ∀ fuel state (steps : C.Party → Step hs C E RealSpec α) (b : C.Party → ℕ),
      (∀ j, StepBound Pd (steps j) (b j)) →
      IsQueryBoundP (executeRounds publicRoles D net fuel state steps)
        Pd (fuel * step + ∑ j, b j)
  | 0, state, steps, b, h => isQueryBoundP_pure _ _ _
  | fuel + 1, state, steps, b, h => by
    unfold executeRounds
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · have := stepRound_bind_bound Pd D net state _ (fun _ => fuel * step)
        (fun sent => countsTo_of_isQueryBoundP (hr state sent)) steps b h _ 0 fun st b' _ hs => by
          rw [Nat.add_zero]
          exact executeRounds_bound_steps D net step hr fuel st.1 st.2.1 b' hs
      rw [Nat.zero_add] at this
      exact this.mono (by rw [Nat.add_one_mul]; omega)

/-- The count of a phase with a bound for each round of the adversary. -/
theorem executePhase_bound_steps {α : Type} (D : Coalition C)
    (net : NetAdversary hs C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent) Pd
      step)
    (fuel : ℕ) (state : net.State)
    (program : C.Party → PartyM hs C E RealSpec α) (b : C.Party → ℕ)
    (hp : ∀ j, j ∉ D.1 → IsQueryBoundP (program j).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) (b j)) :
    IsQueryBoundP (executePhase publicRoles D net fuel state program) Pd
      (fuel * step + ∑ j, b j) := by
  unfold executePhase startSteps
  simp only [publicRoles]
  have he : (fun i => if i ∈ D.1 then pure (Step.done none) else advance (program i).run) =
      fun i => advance (if i ∈ D.1 then pure none else (program i).run) := by
    funext i
    split_ifs <;> rfl
  change IsQueryBoundP ((OverPermutation.sequenceFin _) >>= _) _ _
  rw [he]
  refine sequenceFin_advance_bind_bound Pd _ b (fun j => ?_) _ (fuel * step) fun st b' _ hs => ?_
  · split_ifs with hj
    · exact isQueryBoundP_pure _ _ _
    · exact hp j hj
  · exact executeRounds_bound_steps Pd D net step hr fuel state st b' hs

end AnySpec

section Walk

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (Pd : ι → Prop)

/-- The calls of an operator program that can add a cell of `Pd`. -/
abbrev PartyCounted : (PartySpec (StreamWorld hs C) C E RealSpec).Domain → Prop :=
  AnySpec.PartyCounted (WorldCounted (hs := hs) (C := C) Pd)

end Walk

section Program

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E P : Type} {Pd : ι → Prop}

/-- The query budgets of an operator program and its successful continuation add. -/
theorem optionT_bind_bound {α β : Type}
    {x : PartyM (StreamWorld hs C) C E RealSpec α} {f : α → PartyM (StreamWorld hs C) C E RealSpec β}
    {n m N : ℕ} (hx : IsQueryBoundP x.run (PartyCounted (hs := hs) (C := C) (E := E) Pd) n)
    (hf : ∀ a, IsQueryBoundP (f a).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) m)
    (h : n + m ≤ N) :
    IsQueryBoundP (x >>= f).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) N := by
  rw [OptionT.run_bind]
  refine (isQueryBoundP_bind hx fun o _ => ?_).mono h
  cases o with
  | none => exact isQueryBoundP_pure _ _ _
  | some a => exact hf a

/-- Turning a computation into a local operator step preserves its query budget. -/
theorem localStep_bound {α : Type} {oa : OracleComp (unifSpec + StreamWorld hs C) α} {n : ℕ}
    (h : IsQueryBoundP oa (WorldCounted (hs := hs) (C := C) Pd) n) :
    IsQueryBoundP (localStep (C := C) (E := E) (G := RealSpec) oa).run
      (PartyCounted (hs := hs) (C := C) (E := E) Pd) n := by
  unfold localStep
  rw [OptionT.run_lift]
  simp only [bind_pure_comp]
  rw [isQueryBoundP_map_iff]
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [liftComp_bind, liftComp_query]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rcases t with m | q | x
    · change IsQueryBoundP (liftM (OracleSpec.query (spec := PartySpec (StreamWorld hs C) C E
        RealSpec) (.inl (.inl (.inl m)))) >>= _) (PartyCounted (hs := hs) (C := C) (E := E) Pd) n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩
    · change IsQueryBoundP (liftM (OracleSpec.query (spec := PartySpec (StreamWorld hs C) C E
        RealSpec) (.inl (.inl (.inr (.inl q))))) >>= _) (PartyCounted (hs := hs) (C := C) (E := E) Pd) n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩
    · change IsQueryBoundP (liftM (OracleSpec.query (spec := PartySpec (StreamWorld hs C) C E
        RealSpec) (.inl (.inl (.inr (.inr x))))) >>= _) (PartyCounted (hs := hs) (C := C) (E := E) Pd) n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

/-- A network exchange spends no hash queries. -/
theorem exchange_bound (outbox : Mail C E) :
    IsQueryBoundP (exchange (hs := StreamWorld hs C) (G := RealSpec) outbox).run
      (PartyCounted (hs := hs) (C := C) (E := E) Pd) 0 := by
  unfold exchange
  refine optionT_bind_bound (n := 0) (m := 0) ?_ (fun inbox => ?_) le_rfl
  · simp only [OptionT.run_lift]
    refine (isQueryBoundP_bind ?_ fun _ _ => isQueryBoundP_pure _ _ 0).mono le_rfl
    exact (isQueryBoundP_query_iff _ _ 0).2 fun h => (show False from h).elim
  · split_ifs
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

/-- A conditional abort spends no hash queries. -/
theorem require_bound (condition : Prop) :
    IsQueryBoundP (require (hs := StreamWorld hs C) (C := C) (E := E) (G := RealSpec) condition).run
      (PartyCounted (hs := hs) (C := C) (E := E) Pd) 0 := by
  unfold require
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- **Executor query bound**. The stateful step respects the given budget from every initial
state. -/
def ExecBound {σ α : Type} (Pd : ι → Prop) (x : StateT σ (PartyM (StreamWorld hs C) C E RealSpec) α)
    (n : ℕ) : Prop :=
  ∀ s, IsQueryBoundP (x.run s).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) n

variable {σ : Type}

/-- An executor step also satisfies every larger query budget. -/
theorem ExecBound.mono {α : Type} {x : StateT σ (PartyM (StreamWorld hs C) C E RealSpec) α}
    {n n' : ℕ} (h : ExecBound Pd x n) (hn : n ≤ n') : ExecBound Pd x n' := fun s => (h s).mono hn

/-- The budgets of consecutive executor steps add. -/
theorem execBound_bind {α β : Type} {x : StateT σ (PartyM (StreamWorld hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (StreamWorld hs C) C E RealSpec) β} {n m : ℕ} (hx : ExecBound Pd x n)
    (hf : ∀ a, ExecBound Pd (f a) m) : ExecBound Pd (x >>= f) (n + m) := fun s => by
  rw [StateT.run_bind]
  exact optionT_bind_bound (hx s) (fun p => hf p.1 p.2) le_rfl

/-- Returning a value spends no queries. -/
theorem execBound_pure {α : Type} (a : α) :
    ExecBound Pd (pure a : StateT σ (PartyM (StreamWorld hs C) C E RealSpec) α) 0 := fun _ =>
  isQueryBoundP_pure _ _ _

/-- Reading the executor state spends no queries. -/
theorem execBound_get : ExecBound Pd (get : StateT σ (PartyM (StreamWorld hs C) C E RealSpec) σ) 0 :=
  fun _ => isQueryBoundP_pure _ _ _

/-- Writing the executor state spends no queries. -/
theorem execBound_set (s : σ) :
    ExecBound Pd (set s : StateT σ (PartyM (StreamWorld hs C) C E RealSpec) Unit) 0 :=
  fun _ => isQueryBoundP_pure _ _ _

/-- An immediate abort spends no queries. -/
theorem execBound_failure {α : Type} :
    ExecBound Pd (failure : StateT σ (PartyM (StreamWorld hs C) C E RealSpec) α) 0 := by
  intro s
  rw [StateT.run_failure, OptionT.run_failure]
  exact isQueryBoundP_pure _ _ _

/-- Lifting an operator computation into a stateful program preserves its query budget. -/
theorem execBound_lift {α : Type} {p : PartyM (StreamWorld hs C) C E RealSpec α} {n : ℕ}
    (h : IsQueryBoundP p.run (PartyCounted (hs := hs) (C := C) (E := E) Pd) n) :
    ExecBound Pd (StateT.lift p : StateT σ (PartyM (StreamWorld hs C) C E RealSpec) α) n :=
  fun s => by
  simp only [StateT.run_lift]
  exact optionT_bind_bound (m := 0) h (fun _ => isQueryBoundP_pure _ _ 0) (by omega)

/-- Running an operator computation as an executor step preserves its query budget. -/
theorem execBound_party {α : Type} {p : PartyM (StreamWorld hs C) C E RealSpec α} {n : ℕ}
    (h : IsQueryBoundP p.run (PartyCounted (hs := hs) (C := C) (E := E) Pd) n) :
    ExecBound Pd (party (P := P) p) n := fun s => by
  simp only [party, StateT.run_lift]
  exact optionT_bind_bound (m := 0) h (fun _ => isQueryBoundP_pure _ _ 0) (by omega)

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

/-- Only openings spend the per-opening copy query budget. -/
private def openCost (perOpen : ℕ) : Instr P → ℕ
  | .open _ => perOpen
  | _ => 0

private theorem sum_openCost (perOpen : ℕ) :
    ∀ program : Program P, (program.map (openCost perOpen)).sum = program.batches * perOpen
  | [] => by simp [Program.batches]
  | i :: program => by
    have ih := sum_openCost perOpen program
    simp only [Program.batches] at ih ⊢
    (cases i <;> simp [openCost, ih]); ring

/-- The total query budget of a program is the sum of its instruction budgets. -/
theorem program_execBound (em : Option (Emulation C)) (cost : Instr P → ℕ) :
    ∀ program : Program P, (∀ i ∈ program, ExecBound Pd (i.exec hash K mode em) (cost i)) →
      ExecBound Pd (program.exec hash K mode em) (program.map cost).sum
  | [], _ => execBound_pure ()
  | i :: program, h => by
    simp only [Program.exec, List.map_cons, List.sum_cons]
    exact execBound_bind (h i List.mem_cons_self) fun _ =>
      program_execBound em cost program fun j hj => h j (List.mem_cons_of_mem i hj)

omit [Field E] [Algebra Bit E] in
/-- An executor query bound holds when the step runs from a specified state. -/
theorem runFrom_bound {x : ExecM (StreamWorld hs C) C E P Unit} {n : ℕ} (h : ExecBound Pd x n)
    (s : ExecState C P) :
    IsQueryBoundP (x.runFrom s).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) n := by
  simp only [ExecM.runFrom, OptionT.run_map]
  exact isQueryBoundP_map_of _ (h s)

/-- The output instruction spends no counted queries. -/
theorem out_execBound (em : Option (Emulation C)) :
    ExecBound Pd ((Instr.out : Instr P).exec hash K mode em) 0 := by
  simp only [Instr.exec]
  exact execBound_bind execBound_get fun _ => execBound_set _

end Program

section Rom

open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4 lanesBytes)
open EthLib.Base (listEquivByteArray)

variable {C : Committee} {E P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode)

private theorem copy_bound (aes : Aes) (D : Coalition C) (x : List Bit) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).copy x)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) 1 := by
  change IsQueryBoundP (Dkg.liftStreams (C := C) ((romHash C aes).copy x)) _ 1
  rw [liftStreams_copy, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩

/-- Replicated opening hashes the held and received copies, which costs at most two calls per
term. -/
private theorem openRepHeld_bound (aes : Aes) (D : Coalition C) (ctx : Context C) (v : Shares C Bit)
    (count : ℕ) :
    IsQueryBoundP (openRepHeld (hiddenHash (romHash C aes) D) K ctx v count).run
      (PartyCounted (hs := HashSpec) (C := C) (E := E) CopyCell) (2 * C.terms.length) := by
  have digests : ∀ (c : C.Term → Prop) [DecidablePred c] (y : C.Term → List Bit),
      IsQueryBoundP (C.terms.mapM fun T => if c T then (hiddenHash (romHash C aes) D).copy (y T)
        else pure zeroSeed) (WorldCounted (hs := HashSpec) (C := C) CopyCell) C.terms.length :=
    fun c _ y => isQueryBoundP_mapM_one _ (fun T => by
      split_ifs
      · exact copy_bound aes D _
      · exact isQueryBoundP_pure _ _ _) _
  have digests' : ∀ (c : C.Term → Prop) [DecidablePred c] (y : C.Term → List Bit),
      IsQueryBoundP (C.terms.mapM fun T => if c T then pure zeroSeed
        else (hiddenHash (romHash C aes) D).copy (y T))
        (WorldCounted (hs := HashSpec) (C := C) CopyCell) C.terms.length :=
    fun c _ y => isQueryBoundP_mapM_one _ (fun T => by
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact copy_bound aes D _) _
  unfold openRepHeld
  refine optionT_bind_bound (n := C.terms.length) (m := C.terms.length)
    (localStep_bound (digests _ _)) (fun _ => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := C.terms.length) (exchange_bound _) (fun _ => ?_)
    (by omega)
  dsimp only
  refine optionT_bind_bound (n := C.terms.length) (m := 0) (localStep_bound (digests' _ _))
    (fun _ => ?_) (by omega)
  exact optionT_bind_bound (require_bound _) (fun _ => isQueryBoundP_pure _ _ 0) le_rfl

private theorem open_execBound (aes : Aes) (D : Coalition C) (store : List (List Bit) → P → P) :
    ExecBound CopyCell ((Instr.open store : Instr P).exec (hiddenHash (romHash C aes) D) K mode
      none) (2 * C.terms.length) := by
  simp only [Instr.exec]
  exact (execBound_bind execBound_get fun s => execBound_bind (execBound_party
    (openRepHeld_bound K aes D _ _ _)) fun _ => execBound_set _).mono (by omega)

/-- A lifted lane hash reads the byte oracle at the encoding of the lanes. -/
theorem liftStreams_lanes (aes : Aes) (x : Array UInt64) :
    Dkg.liftStreams (C := C) ((romHash C aes).lanes x) =
      liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl (lanesBytes x))))
        >>= fun v => pure (ofOutputLanes v) := by
  rw [romHash_lanes_eq]
  rfl

private theorem length_flatMap_u64Bytes {α : Type} (l : List α) (g : α → ℕ) :
    (l.flatMap fun a => u64Bytes (g a)).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [u64Bytes, List.length_map, List.length_range]
    omega

omit [Field E] [Algebra Bit E] in
/-- Lane inputs contain whole lanes. The length of a copy input has a different remainder modulo
the lane width. -/
theorem lanesBytes_not_copyCell (x : Array UInt64) : ¬ CopyCell (lanesBytes x) := by
  rintro ⟨v, hv⟩
  have hlen := congrArg List.length hv
  have htag : (Tsig.tag "thlxmss-copy").length = 32 := by decide +kernel
  change (lanesBytes x).length = (Tsig.tag "thlxmss-copy" ++ bitsBytes v).length at hlen
  rw [EthLib.Cryptography.Hash.Keccak.length_lanesBytes, List.length_append, htag, bitsBytes,
    List.length_append, length_flatMap_u64Bytes] at hlen
  simp only [u32Bytes, List.length_map, List.length_range] at hlen
  omega

/-- A public step calls no copy hash. -/
private theorem publicImpl_bound (aes : Aes) (D : Coalition C) {α : Type} :
    ∀ oa : OracleComp PublicSpec α,
      IsQueryBoundP (simulateQ (publicImpl (hiddenHash (romHash C aes) D).toHash) oa)
        (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t f ih =>
    rw [simulateQ_query_bind]
    change IsQueryBoundP (Dkg.liftStreams (C := C) ((romHash C aes).lanes t) >>= _) _ 0
    rw [liftStreams_lanes, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (lanesBytes_not_copyCell t), fun u => ?_⟩
    rw [pure_bind]
    exact (ih _).mono (by split_ifs <;> omega)

private theorem public_execBound (aes : Aes) (D : Coalition C) (step : P → OracleComp PublicSpec (Option P)) :
    ExecBound CopyCell ((Instr.public step : Instr P).exec (hiddenHash (romHash C aes) D) K mode
      none) 0 := by
  simp only [Instr.exec]
  refine execBound_bind (n := 0) (m := 0) execBound_get fun s => ?_
  refine execBound_bind (n := 0) (m := 0) (execBound_party (localStep_bound
    (publicImpl_bound aes D _))) fun o => ?_
  rcases o with _ | pub
  · exact execBound_failure
  · exact execBound_set _

/-- The instructions `input`, `and`, `rerand` and `check` of the real run call no copy hash. -/
def CopyFreeSteps (aes : Aes) : Prop :=
  ∀ D : Coalition C,
    (∀ (block : Block) (select : P → ℕ), ExecBound CopyCell
      ((Instr.input block select : Instr P).exec (hiddenHash (romHash C aes) D) K mode none) 0) ∧
    ExecBound CopyCell ((Instr.and : Instr P).exec (hiddenHash (romHash C aes) D) K mode none) 0 ∧
    ExecBound CopyCell ((Instr.rerand : Instr P).exec (hiddenHash (romHash C aes) D) K mode none)
      0 ∧
    ExecBound CopyCell ((Instr.check : Instr P).exec (hiddenHash (romHash C aes) D) K mode none) 0

private theorem instr_execBound (aes : Aes) (D : Coalition C) (free : CopyFreeSteps K mode (P := P) aes)
    (i : Instr P) :
    ExecBound CopyCell (i.exec (hiddenHash (romHash C aes) D) K mode none)
      (openCost (2 * C.terms.length) i) := by
  cases i with
  | input block select => exact (free D).1 block select
  | and => exact (free D).2.1
  | out => exact out_execBound _ K mode none
  | rerand => exact (free D).2.2.1
  | check => exact (free D).2.2.2
  | «open» store => exact open_execBound K mode aes D store
  | «public» step => exact public_execBound K mode aes D step

omit [Field E] [Algebra Bit E] in
/-- Equal budgets at all operators sum to the committee size times the per-operator budget. -/
theorem sum_const_party (B : ℕ) : ∑ _j : C.Party, B = C.n * B := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The honest query budget sums the held-copy and received-copy hashes for each term and
opening across operators. -/
theorem terms_length_mul : C.terms.length * (2 * C.n) = termHashes C := by
  rw [terms_length_eq, termHashes]
  ring

/-- At each opening, an operator hashes at most one held and one received copy per term. -/
theorem program_copyBound (aes : Aes) (free : CopyFreeSteps K mode (P := P) aes)
    (D : Coalition C) (program : Program P) :
    ExecBound CopyCell (program.run (hiddenHash (romHash C aes) D) K mode)
      (program.batches * (2 * C.terms.length)) := by
  rw [← sum_openCost]
  exact program_execBound _ K mode none _ program fun i _ => instr_execBound K mode aes D free i

end Rom

end ThresholdLeanXmss.Mpc

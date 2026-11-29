import ThresholdLeanXmssSecurity.Proof.Main

/-!
# The rounds of a batch that end

`liftComp_mapM_local` moves `liftComp` through `List.mapM`, and `main_honest_exists` gives an honest
operator. A run of rounds in which every honest step is done stays as it is
(`stages_executeRounds_done`, `executeRounds_allDone`).
-/

noncomputable section

open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss ENNReal

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E]

theorem liftComp_mapM_local {α β : Type} (f : α → OracleComp (RoSpec C) β) :
    ∀ L : List α, liftComp (L.mapM f) (LocalSpec C) = L.mapM fun a => liftComp (f a) (LocalSpec C)
  | [] => by simp
  | a :: L => by
    simp only [List.mapM_cons, liftComp_bind, liftComp_pure]
    refine bind_congr fun b => ?_
    rw [← liftComp_mapM_local f L]

theorem main_honest_exists (D : C.Coalition) : ∃ i : C.Party, i ∉ D.1 := by
  obtain ⟨T, -⟩ := main_lacked_exists D
  obtain ⟨i, -, hi⟩ := main_exists_honest_holder D T
  exact ⟨i, hi⟩

end ThresholdLeanXmssSecurity

end

noncomputable section

open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E]

theorem stages_sequenceFin_eq_pure {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} {n : ℕ}
    (f : Fin n → m β) (g : Fin n → β) (h : ∀ i, f i = pure (g i)) : OverPermutation.sequenceFin f = pure g := by
  rw [show f = fun i => pure (g i) from funext h]
  exact sequenceFin_pure g

section Abort

variable {E' Ia I O L R α : Type} (D : C.Coalition) (A : Adversary C E' Ia L R) (F : Functionality C I O L R)

theorem stages_executeRounds_done (fuel : ℕ) (st : A.State) (steps : C.Party → Step C E' (CallSpec I O) α)
    (h : ∀ i, steps i = .done none) :
    executeRounds localRoles D A F fuel st steps = pure (st, fun _ => none) := by
  cases fuel with
  | zero => simp [executeRounds, h, Step.output]
  | succ fuel =>
    rw [executeRounds, ite_eq_left (fun i _ => by simp [h, Step.isDone])]
    simp [h, Step.output]

/-- Rounds from steps that are all done return their outputs, for each pair of roles. -/
theorem executeRounds_allDone {m : Type → Type} [Monad m] (Ro : Roles C m) (fuel : ℕ) (st : A.State)
    (steps : C.Party → Step C E' (CallSpec I O) α) (h : ∀ i, (steps i).isDone) :
    executeRounds Ro D A F fuel st steps = pure (st, fun i => (steps i).output) := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [executeRounds, ite_eq_left (fun i _ => h i)]

theorem stages_executeRounds_allDone (fuel : ℕ) (st : A.State) (steps : C.Party → Step C E' (CallSpec I O) α)
    (h : ∀ i, (steps i).isDone) :
    executeRounds localRoles D A F fuel st steps = pure (st, fun i => (steps i).output) :=
  executeRounds_allDone D A F localRoles fuel st steps h

end Abort

end ThresholdLeanXmssSecurity

end

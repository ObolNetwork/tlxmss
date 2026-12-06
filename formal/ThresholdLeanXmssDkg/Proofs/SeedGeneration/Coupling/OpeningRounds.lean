module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningHit
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableSupport

/-!
# Query budgets across network rounds

The bounds for honest steps and adversary queries add across the rounds to bound a change in the
forger's table.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- A call of the adversary at a target input is a hash call. -/
theorem coupleOpen_isQueryBoundP_liftStreams_target (target : HashInput → Prop) {α : Type}
    (oa : OracleComp (unifSpec + HashSpec) α) (k : ℕ) (h : IsQueryBoundP oa (IsNetHash HashSpec) k) :
    IsQueryBoundP (liftStreams (C := C) oa) (CoupleOpenTargetQuery target) k := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure a => simp [liftStreams]
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold liftStreams at ih ⊢
    rw [simulateQ_query_bind]
    rcases t with n | x
    · simp only [IsNetHash, ite_false] at h
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨.inl id, fun u => by
        simpa [CoupleOpenTargetQuery] using ih u k (h.2 u)⟩
    · simp only [IsNetHash, ite_true] at h
      by_cases hx : target x
      · exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨.inr (h.1.resolve_left (not_not.2 trivial)),
          fun u => by simpa [CoupleOpenTargetQuery, hx] using ih u (k - 1) (h.2 u)⟩
      · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨.inl hx, fun u => ?_⟩
        simp only [CoupleOpenTargetQuery, hx, ite_false]
        exact IsQueryBoundP.mono (ih u (k - 1) (h.2 u)) (Nat.sub_le k 1)

/-- The bound adds up along a bind whose continuation has the bound on the support of the first
computation. -/
theorem coupleOpenTableRare_bind_of_support {α β : Type} {P : HashSpec.QueryCache → Prop}
    {x : SetupM C α} {g : α → SetupM C β} {ε₁ ε₂ : ℝ≥0∞} (Q : α → Prop)
    (hx : CoupleOpenTableRare P x ε₁) (hQ : ∀ s, ∀ z ∈ support (x.run s), Q z.1)
    (hg : ∀ a, Q a → CoupleOpenTableRare P (g a) ε₂) :
    CoupleOpenTableRare P (x >>= g) (ε₁ + ε₂) := by
  intro s cache hs
  rw [StateT.run_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => P w.1.2.table) _
    fun w hmem hw => ?_).trans (add_le_add ?_ le_rfl)
  · have h := hg w.1.1 (hQ s w.1 (mem_support_of_mem_support_simulateQ_run _ _ cache hmem))
      w.1.2 w.2 hw
    rwa [StateT.run'_eq] at h
  · have h := hx s cache hs
    rwa [StateT.run'_eq, prEvent_map] at h

/-- The bound adds up along a vector of computations. -/
private theorem coupleOpenTableRare_sequenceFin {α : Type} {P : HashSpec.QueryCache → Prop} {ε : ℝ≥0∞} :
    ∀ {n : ℕ} (f : Fin n → SetupM C α), (∀ j, CoupleOpenTableRare P (f j) ε) →
      CoupleOpenTableRare P (OverPermutation.sequenceFin f) (n * ε)
  | 0, _, _ => by
    simp only [OverPermutation.sequenceFin]
    exact coupleOpenTableRare_mono (coupleOpenTableRare_pure P _) zero_le
  | n + 1, f, hf => by
    simp only [OverPermutation.sequenceFin]
    refine coupleOpenTableRare_mono (coupleOpenTableRare_bind (hf 0) fun _ =>
      coupleOpenTableRare_bind (coupleOpenTableRare_sequenceFin _ fun j => hf j.succ) fun _ =>
        coupleOpenTableRare_pure P _) (le_of_eq ?_)
    push_cast
    ring

/-- **The budget of an honest step**. For each round of the list, each resume of the step makes
at most that many calls at a target input, and each step after it has the budget of the
rest of the list. -/
def CoupleOpenBudget (target : HashInput → Prop) :
    List ℕ → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C) → Prop
  | [], _ => True
  | k :: ks, step => match step with
    | .wait _ resume => ∀ inbox, IsQueryBoundP (advance (resume inbox))
        (CoupleOpenTargetQuery target) k ∧
        ∀ st ∈ support (advance (resume inbox)), CoupleOpenBudget target ks st
    | _ => True

/-- A finished step meets any remaining target query budget. -/
theorem coupleOpenBudget_done (target : HashInput → Prop) (ks : List ℕ)
    (out : Option (Tsig.Keys C)) : CoupleOpenBudget (E := E) target ks (.done out) := by
  cases ks <;> trivial

section World

variable (aes : Aes) (D : Coalition C) (P : HashSpec.QueryCache → Prop) (target : HashInput → Prop)
  (ε : ℝ≥0∞)

/-- The adversary with at most `step` hash calls and each honest step with at most `k` target
calls make `P` true with probability at most `(step + n k) ε`, and each step after the
round has the budget of the rest of the list. -/
theorem coupleOpenTableRare_stepRound
    (hkeep : ∀ (table : HashSpec.QueryCache) (x : HashInput) (y : HashOutput), ¬ P table →
      table x = none → ¬ target x → ¬ P (table.cacheQuery x y))
    (hfresh : ∀ (table : HashSpec.QueryCache) (x : HashInput), ¬ P table → table x = none →
      target x → Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[P (table.cacheQuery x y)] ≤ ε)
    (A : NetAdversary HashSpec C E) (step k : ℕ) (ks : List ℕ)
    (hA : ∀ state sent, IsQueryBoundP (A.round state sent) (IsNetHash HashSpec) step)
    (state : A.State) (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (hsteps : ∀ j, CoupleOpenBudget target (k :: ks) (steps j)) :
    CoupleOpenTableRare P (stepRound (byteWorld (C := C) aes).roles D (liftNet A) state steps)
      ((step + C.n * k) * ε) := by
  unfold stepRound
  have hadv : ∀ msgs, CoupleOpenTableRare P
      ((byteWorld (C := C) aes).roles.adversary ((liftNet A).round state msgs)) (step * ε) :=
    fun msgs => coupleOpenTableRare_simulateQ aes true P target ε hkeep hfresh _ step
      (coupleOpen_isQueryBoundP_liftStreams_target target _ step (hA state msgs))
  refine coupleOpenTableRare_mono (coupleOpenTableRare_bind (hadv _) fun r =>
    coupleOpenTableRare_bind (ε₂ := 0 + 0) (coupleOpenTableRare_sequenceFin (ε := k * ε) _ fun j => ?_)
      fun _ => coupleOpenTableRare_mono (coupleOpenTableRare_pure P _) zero_le) (le_of_eq ?_)
  · have hj := hsteps j
    cases hs : steps j with
    | done out =>
      simp only
      exact coupleOpenTableRare_mono (coupleOpenTableRare_pure P _) zero_le
    | wait outbox resume =>
      rw [hs] at hj
      simp only
      split_ifs
      · exact coupleOpenTableRare_mono (coupleOpenTableRare_pure P _) zero_le
      · exact coupleOpenTableRare_simulateQ aes false P target ε hkeep hfresh _ k (hj _).1
    | call input resume =>
      simp only
      exact coupleOpenTableRare_mono (coupleOpenTableRare_pure P _) zero_le
  · ring

/-- Each step after a round has the budget of the rest of the list. -/
theorem coupleOpenBudget_stepRound (A : NetAdversary (StreamWorld HashSpec C) C E) (k : ℕ)
    (ks : List ℕ) (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (hsteps : ∀ j, CoupleOpenBudget target (k :: ks) (steps j)) (s : TableState C) :
    ∀ z ∈ support ((stepRound (byteWorld (C := C) aes).roles D A state steps).run s),
      ∀ j, CoupleOpenBudget target ks (z.1.2.1 j) := by
  intro z hz
  unfold stepRound at hz
  simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨r, -, w, hw, rfl⟩ := hz
  refine (sequenceFin_post (Inv := fun _ => True) _ (fun j s _ z hz => ⟨trivial, ?_⟩) r.2 trivial
    w hw).2
  have hj := hsteps j
  cases hs : steps j with
  | done out =>
    simp only [hs, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact coupleOpenBudget_done target ks out
  | wait outbox resume =>
    rw [hs] at hj
    simp only [hs] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact coupleOpenBudget_done target ks none
    · exact (hj _).2 _ (mem_support_of_mem_support_simulateQ_run _ _ s hz)
  | call input resume =>
    simp only [hs, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact coupleOpenBudget_done target ks none

/-- Along `executeRounds` with one budget for each round, the bound is the sum of the bounds of
the rounds. -/
theorem coupleOpenTableRare_executeRounds
    (hkeep : ∀ (table : HashSpec.QueryCache) (x : HashInput) (y : HashOutput), ¬ P table →
      table x = none → ¬ target x → ¬ P (table.cacheQuery x y))
    (hfresh : ∀ (table : HashSpec.QueryCache) (x : HashInput), ¬ P table → table x = none →
      target x → Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[P (table.cacheQuery x y)] ≤ ε)
    (A : NetAdversary HashSpec C E) (step : ℕ)
    (hA : ∀ state sent, IsQueryBoundP (A.round state sent) (IsNetHash HashSpec) step) :
    ∀ (ks : List ℕ) (state : A.State)
      (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)),
      (∀ j, CoupleOpenBudget target ks (steps j)) →
        CoupleOpenTableRare P
          (executeRounds (byteWorld (C := C) aes).roles D (liftNet A) ks.length state steps)
          ((ks.length * step + C.n * ks.sum) * ε)
  | [], state, steps, _ => by
    simp only [List.length_nil, executeRounds]
    exact coupleOpenTableRare_mono (coupleOpenTableRare_pure P _) zero_le
  | k :: ks, state, steps, hsteps => by
    simp only [List.length_cons, executeRounds]
    split_ifs
    · exact coupleOpenTableRare_mono (coupleOpenTableRare_pure P _) zero_le
    · refine coupleOpenTableRare_mono (coupleOpenTableRare_bind_of_support
        (fun z => ∀ j, CoupleOpenBudget target ks (z.2.1 j))
        (coupleOpenTableRare_stepRound aes D P target ε hkeep hfresh A step k ks hA state steps
          hsteps)
        (coupleOpenBudget_stepRound aes D target (liftNet A) k ks state steps hsteps)
        fun z hz => coupleOpenTableRare_executeRounds hkeep hfresh A step hA ks z.1 z.2.1 hz)
        (le_of_eq ?_)
      simp only [List.sum_cons]
      push_cast
      ring

end World

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

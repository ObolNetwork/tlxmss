module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningLogged

/-!
# A charge that grows with the count of the filled target cells

With at most `m` filled cells at a target input, a fresh answer at a target input makes `P` true
with probability at most `g m`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- **Few filled target cells**. The table holds at most `m` cells at a target input. -/
private def CoupleOpenFew (target : HashInput → Prop) (m : ℕ) (table : HashSpec.QueryCache) : Prop :=
  ∃ L : List HashInput, L.length ≤ m ∧ ∀ x, target x → (table x).isSome → x ∈ L

private theorem coupleOpenFew_mono {target : HashInput → Prop} {m m' : ℕ} {table : HashSpec.QueryCache}
    (h : CoupleOpenFew target m table) (hm : m ≤ m') : CoupleOpenFew target m' table := by
  obtain ⟨L, hL, hmem⟩ := h
  exact ⟨L, hL.trans hm, hmem⟩

/-- The charge of `k` target calls from `m` filled target cells. -/
private def coupleOpenCharge (g : ℕ → ℝ≥0∞) (m k : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range k, g (m + i)

private theorem coupleOpenCharge_succ (g : ℕ → ℝ≥0∞) (m k : ℕ) :
    g m + coupleOpenCharge g (m + 1) k = coupleOpenCharge g m (k + 1) := by
  unfold coupleOpenCharge
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- From no filled target cell, the charge `g m = m ε` of `k` target calls is the birthday sum
`k (k - 1) / 2 * ε`. -/
private theorem coupleOpenCharge_birthday (ε : ℝ≥0∞) (k : ℕ) :
    coupleOpenCharge (fun m => m * ε) 0 k = ((k * (k - 1) / 2 : ℕ) : ℝ≥0∞) * ε := by
  unfold coupleOpenCharge
  simp only [Nat.zero_add]
  rw [← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_range_id]

/-- A bound for the first computation and a bound for each output that keeps `P` false bound the
bind. -/
private theorem coupleOpen_prEvent_bind_state {α β : Type} (P : HashSpec.QueryCache → Prop)
    (x : SetupM C α) (f : α → SetupM C β) (s : TableState C) (cache : HashSpec.QueryCache)
    {ε₁ ε₂ : ℝ≥0∞}
    (h1 : Pr{let z ← (simulateQ HashSpec.romImpl (x.run s)).run' cache}[P z.2.table] ≤ ε₁)
    (h2 : ∀ w ∈ support (x.run s), ¬ P w.2.table → ∀ cache' : HashSpec.QueryCache,
      Pr{let z ← (simulateQ HashSpec.romImpl ((f w.1).run w.2)).run' cache'}[P z.2.table] ≤ ε₂) :
    Pr{let z ← (simulateQ HashSpec.romImpl ((x >>= f).run s)).run' cache}[P z.2.table] ≤
      ε₁ + ε₂ := by
  rw [StateT.run_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => P w.1.2.table) _
    fun w hw hP => ?_).trans (add_le_add ?_ le_rfl)
  · have h := h2 w.1 (mem_support_of_mem_support_simulateQ_run _ _ cache hw) hP w.2
    rwa [StateT.run'_eq] at h
  · rwa [StateT.run'_eq, prEvent_map] at h1

/-- A byte call at a filled cell keeps the own table. -/
theorem coupleOpen_byteCall_cached (logged : Bool) (x : HashInput)
    (hset : ∃ q : SetupQuery C, setupBytes q = x) (s : TableState C) (u : HashOutput)
    (hx : s.table x = some u) :
    ∀ z : HashOutput × TableState C,
      z ∈ support ((byteCall logged (.inr x) : SetupM C HashOutput).run s) → z.2.table = s.table := by
  intro z hz'
  obtain ⟨hzx, hother, -⟩ := coupleOpen_byteCall_support logged x hset s z hz'
  ext x' : 1
  by_cases hxx : x' = x
  · subst hxx
    rw [hzx, hx]
    have hw := hz'
    cases logged <;>
    simp only [byteCall, hset, ite_true, tableCall, StateT.run_bind, StateT.run_mk,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff, bind_assoc,
      pure_bind, StateT.run_pure, StateT.run_modify, Bool.false_eq_true, ite_false] at hw
    all_goals obtain ⟨w, hw, rfl⟩ := hw
    all_goals have hw' : w ∈ support ((randomOracle x').run s.table) :=
      (mem_support_liftComp_iff (superSpec := SetupSpec) _ w).1 hw
    all_goals rw [randomOracle.run_eq, hx] at hw'
    all_goals simp only [support_pure, Set.mem_singleton_iff] at hw'
    all_goals subst hw'
    all_goals rfl
  · exact hother x' hxx

/-- A byte call at an empty cell draws a uniform answer for it. -/
private theorem coupleOpen_prEvent_byteCall_fresh (logged : Bool) (x : HashInput)
    (hset : ∃ q : SetupQuery C, setupBytes q = x) (s : TableState C) (cache : HashSpec.QueryCache)
    (hx : s.table x = none) (Q : HashSpec.QueryCache → Prop) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        ((byteCall logged (.inr x) : SetupM C HashOutput).run s)).run' cache}[Q z.2.table] =
      Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[Q (s.table.cacheQuery x u)] := by
  have hrun : (byteCall logged (.inr x) : SetupM C HashOutput).run s =
      (liftM ((randomOracle x).run s.table : ProbComp _) : OracleComp SetupSpec _) >>= fun w =>
        pure (w.1, (⟨w.2, s.typed, s.streams,
          if logged then s.log ++ [(x, w.1)] else s.log, s.typedLog⟩ : TableState C)) := by
    cases logged <;> simp [byteCall, hset, tableCall, StateT.run_bind, StateT.run_mk,
      StateT.run_modify]
  rw [hrun, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, randomOracle.run_eq, hx]
  simp only [simulateQ_pure, StateT.run_pure, map_bind, bind_assoc, pure_bind, map_pure]
  rfl

section World

variable (aes : Aes) (logged : Bool) (P : HashSpec.QueryCache → Prop) (target : HashInput → Prop)
  (g : ℕ → ℝ≥0∞)

/-- One call of the world on bytes adds at most one filled target cell, and only at a target
call. -/
private theorem coupleOpenFew_streamCall (t : (unifSpec + StreamWorld HashSpec C).Domain) (m : ℕ) :
    ∀ s : TableState C, CoupleOpenFew target m s.table →
      ∀ z ∈ support (((byteWorld (C := C) aes).streamCall logged t).run s),
        CoupleOpenFew target (if CoupleOpenTargetQuery target t then m + 1 else m) z.2.table := by
  intro s hf
  rcases t with n | x | x
  · intro z hz
    refine StateT.PreservesInv.lift' _ (fun s : TableState C => CoupleOpenFew target m s.table) s hf
      z hz |> fun h => coupleOpenFew_mono h ?_
    split_ifs <;> omega
  · change ∀ z ∈ support ((byteCall logged (.inr x) : SetupM C HashOutput).run s),
      CoupleOpenFew target (if target x then m + 1 else m) z.2.table
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · intro z hz
      obtain ⟨hzx, hother, -⟩ := coupleOpen_byteCall_support logged x hset s z hz
      obtain ⟨L, hL, hmem⟩ := hf
      by_cases htx : target x
      · simp only [htx, ite_true]
        refine ⟨x :: L, by simp only [List.length_cons]; omega, fun x' ht' hs' => ?_⟩
        by_cases hxx : x' = x
        · exact hxx ▸ List.mem_cons_self
        · rw [hother x' hxx] at hs'
          exact List.mem_cons_of_mem _ (hmem x' ht' hs')
      · simp only [htx, ite_false]
        refine ⟨L, hL, fun x' ht' hs' => ?_⟩
        have hxx : x' ≠ x := fun e => htx (e ▸ ht')
        rw [hother x' hxx] at hs'
        exact hmem x' ht' hs'
    · simp only [byteCall, hset, ite_false]
      intro z hz
      refine StateT.PreservesInv.lift' _ (fun s : TableState C => CoupleOpenFew target m s.table)
        s hf z hz |> fun h => coupleOpenFew_mono h ?_
      split_ifs <;> omega
  · intro z hz
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact coupleOpenFew_mono hf (by split_ifs <;> omega)

/-- One call of the world on bytes with at most `m` filled target cells. Only a fresh answer at a
setup input changes the own table, and a fresh answer at a target input costs `g m`. -/
private theorem coupleOpen_prEvent_streamCall_count
    (hkeep : ∀ (table : HashSpec.QueryCache) (x : HashInput) (y : HashOutput), ¬ P table →
      table x = none → ¬ target x → ¬ P (table.cacheQuery x y))
    (hfresh : ∀ (m : ℕ) (table : HashSpec.QueryCache) (x : HashInput), ¬ P table →
      CoupleOpenFew target m table → table x = none → target x →
        Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[P (table.cacheQuery x y)] ≤ g m)
    (t : (unifSpec + StreamWorld HashSpec C).Domain) (m : ℕ) (s : TableState C)
    (cache : HashSpec.QueryCache) (hs : ¬ P s.table) (hf : CoupleOpenFew target m s.table) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        (((byteWorld (C := C) aes).streamCall logged t).run s)).run' cache}[P z.2.table] ≤
      if CoupleOpenTargetQuery target t then g m else 0 := by
  rcases t with n | x | x
  · exact (coupleOpenTableRare_lift (C := C) P _ s cache hs).trans zero_le
  · change Pr{let z ← (simulateQ HashSpec.romImpl
        ((byteCall logged (.inr x) : SetupM C HashOutput).run s)).run' cache}[P z.2.table] ≤
      if target x then g m else 0
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · cases hx : s.table x with
      | some u =>
        refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_))
          zero_le
        have hz' := support_simulateQ_run'_subset HashSpec.romImpl _ cache hz
        have htable := coupleOpen_byteCall_cached logged x hset s u hx z hz'
        rw [htable]
        exact hs
      | none =>
        have hpr := coupleOpen_prEvent_byteCall_fresh logged x hset s cache hx
          P
        rw [hpr]
        split_ifs with ht
        · exact hfresh m s.table x hs hf hx ht
        · exact le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun u => hkeep s.table x u hs hx ht)
    · simp only [byteCall, hset, ite_false]
      exact (coupleOpenTableRare_lift (C := C) P _ s cache hs).trans zero_le
  · refine (coupleOpenTableRare_of_support (C := C) (P := P) (fun s hs z hz => ?_) s cache hs).trans
      zero_le
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hs

/-- From at most `m` filled target cells, a run of the world on bytes with at most `k` target
calls makes `P` true with probability at most `∑ i < k, g (m + i)`. -/
private theorem coupleOpenTableRareCount_simulateQ
    (hkeep : ∀ (table : HashSpec.QueryCache) (x : HashInput) (y : HashOutput), ¬ P table →
      table x = none → ¬ target x → ¬ P (table.cacheQuery x y))
    (hfresh : ∀ (m : ℕ) (table : HashSpec.QueryCache) (x : HashInput), ¬ P table →
      CoupleOpenFew target m table → table x = none → target x →
        Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[P (table.cacheQuery x y)] ≤ g m)
    {α : Type} :
    ∀ (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (k : ℕ),
      IsQueryBoundP oa (CoupleOpenTargetQuery target) k → ∀ (m : ℕ) (s : TableState C)
        (cache : HashSpec.QueryCache), ¬ P s.table → CoupleOpenFew target m s.table →
          Pr{let z ← (simulateQ HashSpec.romImpl
            ((simulateQ ((byteWorld (C := C) aes).streamCall logged) oa).run s)).run' cache}[
              P z.2.table] ≤ coupleOpenCharge g m k := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro k _ m s cache hs _
    rw [simulateQ_pure]
    exact (coupleOpenTableRare_pure (C := C) P a s cache hs).trans zero_le
  | query_bind t cont ih =>
    intro k hk m s cache hs hf
    rw [isQueryBoundP_query_bind_iff] at hk
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query]
    have hstep := coupleOpen_prEvent_streamCall_count aes logged P target g hkeep hfresh t m s
      cache hs hf
    by_cases ht : CoupleOpenTargetQuery target t
    · have hpos : 0 < k := hk.1.resolve_left (not_not.2 ht)
      simp only [ht, ite_true] at hstep hk
      refine (coupleOpen_prEvent_bind_state P _ _ s cache (ε₂ := coupleOpenCharge g (m + 1) (k - 1))
        hstep fun w hw hP cache' => ?_).trans (le_of_eq ?_)
      · have hfw := coupleOpenFew_streamCall aes logged target t m s hf w hw
        simp only [ht, ite_true] at hfw
        exact ih w.1 (k - 1) (hk.2 w.1) (m + 1) w.2 cache' hP hfw
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hpos
        rw [Nat.zero_add, Nat.add_sub_cancel, coupleOpenCharge_succ]
    · simp only [ht, ite_false] at hstep hk
      refine (coupleOpen_prEvent_bind_state P _ _ s cache (ε₂ := coupleOpenCharge g m k)
        hstep fun w hw hP cache' => ?_).trans (le_of_eq (zero_add _))
      have hfw := coupleOpenFew_streamCall aes logged target t m s hf w hw
      simp only [ht, ite_false] at hfw
      exact ih w.1 k (hk.2 w.1) m w.2 cache' hP hfw

end World

section TwoOpenings

/-- A commit input of the seed generation. -/
def CoupleOpenCommitInput (x : HashInput) : Prop :=
  ∃ (j i : C.Party) (r : List Seed), decodeCommit .seedGen j i x = some r

/-- **Two openings in the setup table**. Distinct reveals with the same commitment header give
the same seed when read from their cells. -/
def CoupleOpenTableTwo (table : HashSpec.QueryCache) : Prop :=
  ∃ (x x' : HashInput) (j i : C.Party) (r r' : List Seed) (y y' : HashOutput),
    decodeCommit .seedGen j i x = some r ∧ decodeCommit .seedGen j i x' = some r' ∧ r ≠ r' ∧
      table x = some y ∧ table x' = some y' ∧ seedOfOutput y = seedOfOutput y'

/-- Filling a noncommitment cell preserves the absence of two openings. -/
private theorem coupleOpenTableTwo_keep (table : HashSpec.QueryCache) (x : HashInput) (y : HashOutput)
    (hP : ¬ CoupleOpenTableTwo (C := C) table) (_ : table x = none)
    (hx : ¬ CoupleOpenCommitInput (C := C) x) :
    ¬ CoupleOpenTableTwo (C := C) (table.cacheQuery x y) := by
  rintro ⟨x1, x2, j, i, r1, r2, y1, y2, h1, h2, hr, hy1, hy2, hs⟩
  have hx1 : x1 ≠ x := fun e => hx ⟨j, i, r1, e ▸ h1⟩
  have hx2 : x2 ≠ x := fun e => hx ⟨j, i, r2, e ▸ h2⟩
  rw [QueryCache.cacheQuery_of_ne _ _ hx1] at hy1
  rw [QueryCache.cacheQuery_of_ne _ _ hx2] at hy2
  exact hP ⟨x1, x2, j, i, r1, r2, y1, y2, h1, h2, hr, hy1, hy2, hs⟩

/-- Each filled commitment cell contributes at most one possible match for the fresh uniform
answer. -/
private theorem coupleOpenTableTwo_fresh (m : ℕ) (table : HashSpec.QueryCache) (x : HashInput)
    (hP : ¬ CoupleOpenTableTwo (C := C) table)
    (hf : CoupleOpenFew (CoupleOpenCommitInput (C := C)) m table) (hx : table x = none)
    (_ : CoupleOpenCommitInput (C := C) x) :
    Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[
      CoupleOpenTableTwo (C := C) (table.cacheQuery x y)] ≤ m * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  obtain ⟨L, hL, hmem⟩ := hf
  have hsub : ∀ y, CoupleOpenTableTwo (C := C) (table.cacheQuery x y) →
      ∃ x' ∈ L.toFinset, ∃ y', table x' = some y' ∧ seedOfOutput y = seedOfOutput y' := by
    rintro y ⟨x1, x2, j, i, r1, r2, y1, y2, h1, h2, hr, hy1, hy2, hs⟩
    by_cases hx1 : x1 = x
    · subst hx1
      have hx2 : x2 ≠ x1 := fun e => hr (by rw [← Option.some.injEq, ← h1, ← h2, e])
      rw [QueryCache.cacheQuery_self] at hy1
      rw [QueryCache.cacheQuery_of_ne _ _ hx2] at hy2
      cases hy1
      exact ⟨x2, List.mem_toFinset.2 (hmem x2 ⟨j, i, r2, h2⟩ (by rw [hy2]; rfl)), y2, hy2, hs⟩
    · by_cases hx2 : x2 = x
      · subst hx2
        rw [QueryCache.cacheQuery_self] at hy2
        rw [QueryCache.cacheQuery_of_ne _ _ hx1] at hy1
        cases hy2
        exact ⟨x1, List.mem_toFinset.2 (hmem x1 ⟨j, i, r1, h1⟩ (by rw [hy1]; rfl)), y1, hy1,
          hs.symm⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ hx1] at hy1
        rw [QueryCache.cacheQuery_of_ne _ _ hx2] at hy2
        exact absurd ⟨x1, x2, j, i, r1, r2, y1, y2, h1, h2, hr, hy1, hy2, hs⟩ hP
  have hone : ∀ x' ∈ L.toFinset, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[
      ∃ y', table x' = some y' ∧ seedOfOutput y = seedOfOutput y'] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    intro x' _
    cases hx' : table x' with
    | none =>
      refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun y => ?_)) zero_le
      rintro ⟨y', hy', -⟩
      cases hy'
    | some u =>
      refine (prEvent_mono _ _ _ fun y hy => ?_).trans (coupleOpen_prEvent_seedOfOutput_le
        (seedOfOutput u))
      obtain ⟨y', hy', hs⟩ := hy
      cases hy'
      exact hs
  have hcard : ((L.toFinset.card : ℕ) : ℝ≥0∞) ≤ m := by
    exact_mod_cast (List.toFinset_card_le L).trans hL
  calc Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[
        CoupleOpenTableTwo (C := C) (table.cacheQuery x y)]
      ≤ Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[
        ∃ x' ∈ L.toFinset, ∃ y', table x' = some y' ∧ seedOfOutput y = seedOfOutput y'] :=
        prEvent_mono _ _ _ fun y hy => hsub y hy
    _ ≤ L.toFinset.card * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
        prEvent_exists_finset_le_card_mul L.toFinset _
          (fun x' y => ∃ y', table x' = some y' ∧ seedOfOutput y = seedOfOutput y') hone
    _ ≤ m * (2 ^ 256 : ℝ≥0∞)⁻¹ := by gcongr

/-- Starting without two openings, sum the probability of a uniform answer matching a filled
commitment cell over all target calls. -/
private theorem coupleOpenTableTwo_simulateQ (aes : Aes) (logged : Bool) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (k : ℕ)
    (hk : IsQueryBoundP oa (CoupleOpenTargetQuery (CoupleOpenCommitInput (C := C))) k) (m : ℕ)
    (s : TableState C) (cache : HashSpec.QueryCache) (hs : ¬ CoupleOpenTableTwo (C := C) s.table)
    (hf : CoupleOpenFew (CoupleOpenCommitInput (C := C)) m s.table) :
    Pr{let z ← (simulateQ HashSpec.romImpl
      ((simulateQ ((byteWorld (C := C) aes).streamCall logged) oa).run s)).run' cache}[
        CoupleOpenTableTwo (C := C) z.2.table] ≤
      coupleOpenCharge (fun m => m * (2 ^ 256 : ℝ≥0∞)⁻¹) m k :=
  coupleOpenTableRareCount_simulateQ aes logged _ _ _ coupleOpenTableTwo_keep
    coupleOpenTableTwo_fresh oa k hk m s cache hs hf

/-- From an empty table, each unordered pair of commitment calls contributes one possible match
of uniform answers. -/
theorem coupleOpenTableTwo_simulateQ_empty (aes : Aes) (logged : Bool) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (k : ℕ)
    (hk : IsQueryBoundP oa (CoupleOpenTargetQuery (CoupleOpenCommitInput (C := C))) k)
    (s : TableState C) (hs : s.table = ∅) (cache : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl
      ((simulateQ ((byteWorld (C := C) aes).streamCall logged) oa).run s)).run' cache}[
        CoupleOpenTableTwo (C := C) z.2.table] ≤
      ((k * (k - 1) / 2 : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← coupleOpenCharge_birthday]
  refine coupleOpenTableTwo_simulateQ aes logged oa k hk 0 s cache ?_ ⟨[], le_rfl, fun x _ hx => ?_⟩
  · rintro ⟨x, x', j, i, r, r', y, y', -, -, -, hy, -, -⟩
    rw [hs] at hy
    simp at hy
  · rw [hs] at hx
    simp at hx

/-- **The log is in the own table**. Each logged call has its value in the own table. -/
def CoupleOpenLogInTable (s : TableState C) : Prop :=
  ∀ e ∈ s.log, s.table e.1 = some e.2

/-- Two logged openings of one header with one value are two openings in the own table when the
log is in the own table. -/
theorem coupleOpenTableTwo_of_twoOpenings (s : TableState C) (hs : CoupleOpenLogInTable s)
    (h : TwoOpenings C s.log) : CoupleOpenTableTwo (C := C) s.table := by
  obtain ⟨e, he, e', he', j, i, r, r', h1, h2, hr, hseed⟩ := h
  exact ⟨e.1, e'.1, j, i, r, r', e.2, e'.2, h1, h2, hr, hs e he, hs e' he', hseed⟩

/-- A call of the world on bytes keeps the log in the own table. -/
private theorem coupleOpen_streamCall_logInTable (aes : Aes) (logged : Bool)
    (t : (unifSpec + StreamWorld HashSpec C).Domain) :
    StateT.PreservesInv ((byteWorld (C := C) aes).streamCall logged t) CoupleOpenLogInTable := by
  rcases t with n | x | x
  · exact StateT.PreservesInv.lift' _ _
  · change StateT.PreservesInv (byteCall logged (.inr x)) CoupleOpenLogInTable
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · intro s hs z hz
      obtain ⟨hzx, hother, hlog⟩ := coupleOpen_byteCall_support logged x hset s z hz
      have hold : ∀ e ∈ s.log, z.2.table e.1 = some e.2 := by
        intro e he
        cases hx : s.table x with
        | some u =>
          rw [coupleOpen_byteCall_cached logged x hset s u hx z hz]
          exact hs e he
        | none =>
          have hne : e.1 ≠ x := fun h => by rw [← h, hs e he] at hx; cases hx
          rw [hother e.1 hne]
          exact hs e he
      intro e he
      rw [hlog] at he
      split_ifs at he
      · rcases List.mem_append.1 he with he | he
        · exact hold e he
        · rw [List.mem_singleton] at he
          subst he
          exact hzx
      · exact hold e he
    · simp only [byteCall, hset, ite_false]
      exact StateT.PreservesInv.lift' _ _
  · intro s hs z hz
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hs

/-- A run of the world on bytes keeps the log in the own table. -/
theorem coupleOpen_simulateQ_logInTable (aes : Aes) (logged : Bool) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    StateT.PreservesInv (simulateQ ((byteWorld (C := C) aes).streamCall logged) oa)
      CoupleOpenLogInTable :=
  OracleComp.simulateQ_run_preservesInv _ _
    (fun t => coupleOpen_streamCall_logInTable aes logged t) oa

/-- The programming keeps the log in the own table, because it writes only empty cells. -/
theorem coupleOpen_programKeys_logInTable (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed) (view : C.Party → C.Party → Parts C)
    (s : TableState C) (hs : CoupleOpenLogInTable s) :
    CoupleOpenLogInTable (programKeys (byteWorld (C := C) aes) D publicParam corrupt high view s) := by
  refine coupleOpen_programKeys_inv aes D CoupleOpenLogInTable (fun t kind parts value ht => ?_)
    publicParam corrupt high view s hs
  unfold writeTable
  dsimp only
  split_ifs with hsome
  · exact ht
  · intro e he
    have hne : e.1 ≠ deriveBytes .seedGen kind parts := fun h => by
      rw [← h, ht e he] at hsome
      exact hsome rfl
    exact (QueryCache.cacheQuery_of_ne _ _ hne).trans (ht e he)

end TwoOpenings

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

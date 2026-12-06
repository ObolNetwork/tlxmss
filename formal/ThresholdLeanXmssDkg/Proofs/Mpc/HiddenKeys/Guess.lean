module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyBirthday

/-!
# A counted computation of the world finds a hidden cell only by a guess

A computation of the world with at most `n` counted calls fills at most `n` new cells of the counted
domain.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {Pd : ι → Prop}

/-- The cells of `Pd` that `cache'` has and `cache` has not are in a set of at most `n` inputs. -/
private def NewCells (Pd : ι → Prop) (cache cache' : hs.QueryCache) (n : ℕ) : Prop :=
  ∃ S : Finset ι, S.card ≤ n ∧ ∀ q, Pd q → cache q = none → cache' q ≠ none → q ∈ S

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem NewCells.refl (cache : hs.QueryCache) (n : ℕ) : NewCells Pd cache cache n :=
  ⟨∅, Nat.zero_le _, fun _ _ h h' => absurd h h'⟩

omit [∀ t, SampleableType (hs.Range t)] in
private theorem NewCells.trans {cache cache' cache'' : hs.QueryCache} {n l : ℕ}
    (h : NewCells Pd cache cache' n) (h' : NewCells Pd cache' cache'' l) :
    NewCells Pd cache cache'' (n + l) := by
  obtain ⟨S, hS, hc⟩ := h
  obtain ⟨S', hS', hc'⟩ := h'
  refine ⟨S ∪ S', (Finset.card_union_le S S').trans (by omega), fun q hq h0 h2 => ?_⟩
  by_cases h1 : cache' q = none
  · exact Finset.mem_union_right _ (hc' q hq h1 h2)
  · exact Finset.mem_union_left _ (hc q hq h0 h1)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem NewCells.mono {cache cache' : hs.QueryCache} {n l : ℕ} (h : NewCells Pd cache cache' n)
    (hnl : n ≤ l) : NewCells Pd cache cache' l := by
  obtain ⟨S, hS, hc⟩ := h
  exact ⟨S, hS.trans hnl, hc⟩

/-- A call of the world fills a new cell of the hash cache only at its own input. -/
private theorem worldImpl_new_cell (t : (unifSpec + StreamWorld hs C).Domain) (w : World hs C)
    (z) (hz : z ∈ support ((worldImpl (hs := hs) (C := C) t).run w)) (q : ι)
    (h0 : w.1 q = none) (h1 : z.2.1 q ≠ none) : t = .inr (.inl q) := by
  rcases t with n | x | x
  · simp only [worldImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact absurd h0 h1
  · have e : (worldImpl (C := C) (.inr (.inl x))).run w =
        (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := rfl
    rw [e] at hz
    cases hc : w.1 x with
    | some v =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hc, map_pure,
        support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact absurd h0 h1
    | none =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hc] at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨⟨u, c⟩, hu, rfl⟩ := hz
      simp only [Prod.mk.injEq] at hu
      obtain ⟨u', _, rfl, rfl⟩ := hu
      dsimp only at h1
      by_cases hq : q = x
      · rw [hq]
      · exact absurd (by rwa [QueryCache.cacheQuery_of_ne _ _ hq] at h1) (not_not.2 h0)
  · have e : (worldImpl (hs := hs) (C := C) (.inr (.inr x))).run w =
        (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run w.2 := rfl
    rw [e] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact absurd h0 h1

/-- A call of the world fills at most one new cell of `Pd`, and only a counted call. -/
private theorem worldImpl_newCells (t : (unifSpec + StreamWorld hs C).Domain) (w : World hs C)
    (z) (hz : z ∈ support ((worldImpl (hs := hs) (C := C) t).run w)) :
    NewCells Pd w.1 z.2.1 (if WorldCounted Pd t then 1 else 0) := by
  rcases t with n | x | x
  · refine ⟨∅, Nat.zero_le _, fun q _ h0 h1 => ?_⟩
    cases worldImpl_new_cell _ w z hz q h0 h1
  · by_cases hx : Pd x
    · refine ⟨{x}, by simp [WorldCounted, hx], fun q _ h0 h1 => ?_⟩
      cases worldImpl_new_cell _ w z hz q h0 h1
      exact Finset.mem_singleton_self _
    · refine ⟨∅, Nat.zero_le _, fun q hq h0 h1 => ?_⟩
      cases worldImpl_new_cell _ w z hz q h0 h1
      exact absurd hq hx
  · refine ⟨∅, Nat.zero_le _, fun q _ h0 h1 => ?_⟩
    cases worldImpl_new_cell _ w z hz q h0 h1

/-- A computation of the world with at most `n` calls of the hash oracles on `Pd` fills at most `n`
new cells of `Pd`. -/
private theorem simulateQ_worldImpl_newCells {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α) :
    ∀ n, IsQueryBoundP oa (WorldCounted (hs := hs) (C := C) Pd) n → ∀ (w : World hs C) z,
      z ∈ support ((simulateQ worldImpl oa).run w) → NewCells Pd w.1 z.2.1 n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ w z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact NewCells.refl _ _
  | query_bind q k ih =>
    intro n hn w z hz
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨⟨u, w1⟩, h1, h2⟩ := hz
    refine ((worldImpl_newCells q w _ h1).trans (ih u _ (hn.2 u) w1 z h2)).mono ?_
    split_ifs with hq
    · have := hn.1.resolve_left (not_not.2 hq)
      omega
    · omega

/-- If each cell has probability at most `ε` of belonging to the hidden set for an independent
secret, at most `n` counted queries hit a fresh cell of that set with probability at most `n *
ε`. -/
private theorem prEvent_newCell_guess_le {α σ : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (n : ℕ) (hn : IsQueryBoundP oa (WorldCounted (hs := hs) (C := C) Pd) n) (w : World hs C)
    (secret : ProbComp σ) (B : σ → ι → Prop) (hB : ∀ s q, B s q → Pd q) (ε : ℝ≥0∞)
    (hε : ∀ q, Pr{let s ← secret}[B s q] ≤ ε) :
    Pr{let z ← (simulateQ worldImpl oa).run w; let s ← secret}[∃ q, B s q ∧ w.1 q = none ∧
      z.2.1 q ≠ none] ≤ n * ε := by
  have key : ∀ z ∈ support ((simulateQ worldImpl oa).run w),
      Pr{let s ← secret}[∃ q, B s q ∧ w.1 q = none ∧ z.2.1 q ≠ none] ≤ n * ε := by
    intro z hz
    obtain ⟨S, hS, hc⟩ := simulateQ_worldImpl_newCells oa n hn w z hz
    calc _ ≤ Pr{let s ← secret}[∃ q ∈ S, B s q] :=
          prEvent_mono_of_support secret _ _ fun s _ ⟨q, hq, h0, h1⟩ =>
            ⟨q, hc q (hB s q hq) h0 h1, hq⟩
      _ ≤ ∑ q ∈ S, Pr{let s ← secret}[B s q] := prEvent_exists_finset_le S secret fun q s => B s q
      _ ≤ ∑ _q ∈ S, ε := Finset.sum_le_sum fun q _ => hε q
      _ = S.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * ε := by gcongr
  have h := prEvent_bind_le_of_forall_le_of_support ((simulateQ worldImpl oa).run w)
    (fun z => do let s ← secret; return (∃ q, B s q ∧ w.1 q = none ∧ z.2.1 q ≠ none)) id
    fun z hz => by simpa only [prEvent_norm, id] using key z hz
  simpa only [prEvent_norm, bind_assoc, pure_bind, id] using h

/-- The guess bound with the secret drawn before the computation that does not read it. -/
theorem prEvent_newCell_guess_le_of_first {α σ : Type}
    (oa : OracleComp (unifSpec + StreamWorld hs C) α) (n : ℕ)
    (hn : IsQueryBoundP oa (WorldCounted (hs := hs) (C := C) Pd) n) (w : World hs C)
    (secret : ProbComp σ) (B : σ → ι → Prop) (hB : ∀ s q, B s q → Pd q) (ε : ℝ≥0∞)
    (hε : ∀ q, Pr{let s ← secret}[B s q] ≤ ε) :
    Pr{let s ← secret; let z ← (simulateQ worldImpl oa).run w}[∃ q, B s q ∧ w.1 q = none ∧
      z.2.1 q ≠ none] ≤ n * ε := by
  have swap := prEvent_bind_bind_swap secret ((simulateQ worldImpl oa).run w)
    fun s z => pure (∃ q, B s q ∧ w.1 q = none ∧ z.2.1 q ≠ none)
  have guess := prEvent_newCell_guess_le oa n hn w secret B hB ε hε
  simp only [prEvent_norm] at swap guess ⊢
  rw [swap]
  exact guess

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.ForwardedCalls

/-!
# Hash charges on a completed oracle path

The output and the number of charged queries compose along the same path of a bind.
-/

@[expose] public section

set_option autoImplicit false

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open OracleComp OracleSpec PFunctor.FreeM

variable {ι κ α β σ : Type} {hs : OracleSpec ι} {gs : OracleSpec κ}

/-- A postcondition of the output and accumulated charge on every completed path. -/
def Tracks (c : ι → ℕ) (oa : OracleComp hs α) (Q : α → ℕ → Prop) : Prop :=
  ∀ path : Path oa, Q (output oa path) (Path.charge c oa path)

/-- Every completed path has this charge. -/
abbrev ExactCalls (c : ι → ℕ) (oa : OracleComp hs α) (n : ℕ) : Prop := Tracks c oa fun _ k => k = n

variable {c : ι → ℕ} {d : κ → ℕ} {x : OracleComp hs α} {Q R : α → ℕ → Prop}

/-- Pure outputs have zero charge. -/
theorem tracks_pure (a : α) (h : Q a 0) : Tracks c (pure a : OracleComp hs α) Q := fun _ => h

/-- A query contributes its own charge, on each possible answer. -/
theorem tracks_query (t : ι) {Q : hs t → ℕ → Prop} (h : ∀ u, Q u (c t)) :
    Tracks c (liftM (hs.query t) : OracleComp hs _) Q := by
  rintro ⟨a,p⟩
  change Q a (c t + 0)
  simpa using h a

/-- Consequence for a postcondition on both the count and the output. -/
theorem Tracks.weaken (h : Tracks c x Q) (hf : ∀ a k, Q a k → R a k) : Tracks c x R :=
  fun path => hf _ _ (h path)

/-- The two costs of a bind add along its path, including when the next step depends on the output. -/
theorem Tracks.bind {f : α → OracleComp hs β} {S : β → ℕ → Prop} (h : Tracks c x Q)
    (hf : ∀ a k, Q a k → Tracks c (f a) fun b m => S b (k + m)) : Tracks c (x >>= f) S := by
  intro path
  change S (output (PFunctor.FreeM.bind x f) path) (Path.charge c (PFunctor.FreeM.bind x f) path)
  rw [Path.output_splitBind, Path.charge_splitBind]
  exact hf _ _ (h (Path.splitBind x f path).1) (Path.splitBind x f path).2

/-- A fixed charge for the prefix and continuation gives their sum. -/
theorem ExactCalls.bind {f : α → OracleComp hs β} {n m : ℕ} (h : ExactCalls c x n)
    (hf : ∀ a, ExactCalls c (f a) m) : ExactCalls c (x >>= f) (n + m) := by
  refine Tracks.bind (f := f) (S := fun _ k => k = n + m) h ?_
  rintro a k rfl path
  exact congrArg (k + ·) (hf a path)

/-- Mapping the output preserves the charge. -/
theorem ExactCalls.map {n : ℕ} (h : ExactCalls c x n) (f : α → β) : ExactCalls c (f <$> x) n := by
  rw [map_eq_bind_pure_comp]
  simpa only [Nat.add_zero, Function.comp_def] using (ExactCalls.bind h (m := 0) fun a => tracks_pure (f a) rfl)

/-- The charge of a list traversal is the sum of its per-element charges. -/
theorem exactCalls_mapM (f : α → OracleComp hs β) (n : α → ℕ) (h : ∀ a, ExactCalls c (f a) (n a)) :
    ∀ l : List α, ExactCalls c (l.mapM f) ((l.map n).sum)
  | [] => tracks_pure _ rfl
  | a :: l => by
    simp only [List.mapM_cons, List.map_cons, List.sum_cons]
    apply (h a).bind
    intro b
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using
      (exactCalls_mapM f n h l).map (List.cons b)

/-- The structural upper bound limits the charge of every completed path. -/
theorem charge_le_of_bound (p : ι → Prop) [DecidablePred p] (n : ℕ) (h : IsQueryBoundP x p n)
    (path : Path x) : Path.charge (fun t => if p t then 1 else 0) x path ≤ n := by
  exact (Nat.zero_add _).ge.trans (Path.charge_le_of_isChargeBound ((isQueryBoundP_iff_isChargeBound p x n).1 h) path)

/-- An uncharged computation on every branch has exact cost zero. -/
theorem exact_zero_of_bound (p : ι → Prop) [DecidablePred p] (h : IsQueryBoundP x p 0) :
    ExactCalls (fun t => if p t then 1 else 0) x 0 := fun path => Nat.eq_zero_of_le_zero (charge_le_of_bound p 0 h path)

/-- A postcondition that holds throughout support holds at the output of a completed path. -/
theorem Tracks.output_mem (oa : OracleComp hs α) (path : Path oa) : output oa path ∈ support oa := by
  rw [support_eq_range_output]
  exact ⟨_, rfl⟩

/-- An exact-count handler on a pair of states preserves both output and charge of a source path. -/
theorem tracks_state_simulate (impl : QueryImpl hs (StateT σ (OracleComp gs)))
    (h : ∀ t s, ExactCalls d ((impl t).run s) (c t)) (oa : OracleComp hs α) (s : σ) :
    Tracks d ((simulateQ impl oa).run s) fun z k =>
      ∃ p : Path oa, output oa p = z.1 ∧ Path.charge c oa p = k := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact tracks_pure _ ⟨PUnit.unit, rfl, rfl⟩
  | query_bind t f ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    refine Tracks.bind (h t s) ?_
    rintro ⟨a,st⟩ k hk
    refine (ih a st).weaken ?_
    rintro z m ⟨p, ho, hm⟩
    exact ⟨⟨a,p⟩, ho, congrArg₂ (· + ·) hk.symm hm⟩

/-- Substituting a single-layer handler also preserves the output and charge of a path. -/
theorem tracks_simulate (impl : QueryImpl hs (OracleComp gs))
    (h : ∀ t, ExactCalls d (impl t) (c t)) (oa : OracleComp hs α) :
    Tracks d (simulateQ impl oa) fun z k =>
      ∃ p : Path oa, output oa p = z ∧ Path.charge c oa p = k := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure]
    exact tracks_pure _ ⟨PUnit.unit, rfl, rfl⟩
  | query_bind t f ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    refine Tracks.bind (h t) ?_
    intro a k hk
    refine (ih a).weaken ?_
    rintro z m ⟨p, ho, hm⟩
    exact ⟨⟨a,p⟩, ho, congrArg₂ (· + ·) hk.symm hm⟩

/-- An exact charge transfers across a query interpretation with matching charges. -/
theorem ExactCalls.simulate {n : ℕ} (hx : ExactCalls c x n) (impl : QueryImpl hs (OracleComp gs))
    (h : ∀ t, ExactCalls d (impl t) (c t)) : ExactCalls d (simulateQ impl x) n := by
  refine (tracks_simulate impl h x).weaken ?_
  rintro _ _ ⟨p, _, rfl⟩
  exact hx p

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

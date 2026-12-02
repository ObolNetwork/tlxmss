module

public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import EthLib.Cryptography.HashSig

/-!
# A calculus of query bounds for a state monad

`Within p n f s m` bounds by `n` the marked queries of the run of `m` from the state `s`. The bound
holds with a continuation that makes at most `f s'` marked queries from each last state `s'`.

- With `f` constant zero, it is a plain bound `n` on the run of `m` from `s`.
- With `n = f s`, the run of `m` and a continuation within the residual potential make at most
  `f s` marked queries. `f` is then a potential, for example the number of empty cache slots.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReductionBudget

open OracleComp OracleSpec

variable {ι : Type} {spec : OracleSpec ι} {σ : Type} (p : ι → Prop) [DecidablePred p]

/-- The run of `m` from `s`, then a continuation with at most `f s'` marked queries from each last
state `s'`, makes at most `n` marked queries. -/
def Within (n : ℕ) (f : σ → ℕ) (s : σ) {α : Type} (m : StateT σ (OracleComp spec) α) : Prop :=
  ∀ (β : Type) (k : α × σ → OracleComp spec β),
    (∀ x, IsQueryBoundP (k x) p (f x.2)) → IsQueryBoundP (m.run s >>= k) p n

/-- From each state `s`, the run of `m` followed by any continuation within the residual
potential makes at most `f s` marked queries. -/
def Spends (f : σ → ℕ) {α : Type} (m : StateT σ (OracleComp spec) α) : Prop :=
  ∀ s, Within p (f s) f s m

variable {p}

theorem Within.run {n : ℕ} {f : σ → ℕ} {s : σ} {α : Type} {m : StateT σ (OracleComp spec) α}
    (h : Within p n f s m) : IsQueryBoundP (m.run s) p n := by
  simpa using h _ pure fun _ => isQueryBoundP_pure p _ _

theorem Within.mono {n n' : ℕ} {f : σ → ℕ} {s : σ} {α : Type} {m : StateT σ (OracleComp spec) α}
    (h : Within p n f s m) (hn : n ≤ n') : Within p n' f s m :=
  fun β k hk => (h β k hk).mono hn

theorem within_pure {n : ℕ} {f : σ → ℕ} {s : σ} {α : Type} (a : α) (h : f s ≤ n) :
    Within p n f s (pure a : StateT σ (OracleComp spec) α) :=
  fun β k hk => by simpa using (hk (a, s)).mono h

theorem within_bind {n : ℕ} {f g : σ → ℕ} {s : σ} {α γ : Type} {m : StateT σ (OracleComp spec) α}
    {h : α → StateT σ (OracleComp spec) γ} (hm : Within p n g s m)
    (hh : ∀ a s', Within p (g s') f s' (h a)) : Within p n f s (m >>= h) := fun β k hk => by
  rw [StateT.run_bind, bind_assoc]
  exact hm _ _ fun x => hh x.1 x.2 β k hk

theorem within_map {n : ℕ} {f : σ → ℕ} {s : σ} {α γ : Type} {m : StateT σ (OracleComp spec) α}
    (g : α → γ) (hm : Within p n f s m) : Within p n f s (g <$> m) := by
  rw [map_eq_bind_pure_comp]
  exact within_bind hm fun a s' => within_pure _ le_rfl

theorem within_get {n : ℕ} {f : σ → ℕ} {s : σ} {γ : Type} {h : σ → StateT σ (OracleComp spec) γ}
    (hh : Within p n f s (h s)) : Within p n f s (get >>= h) := fun β k hk => by
  simpa using hh β k hk

theorem within_modify {n : ℕ} {f : σ → ℕ} {s : σ} {γ : Type} (g : σ → σ)
    {h : PUnit → StateT σ (OracleComp spec) γ}
    (hh : Within p n f (g s) (h ⟨⟩)) : Within p n f s (modify g >>= h) := fun β k hk => by
  simpa using hh β k hk

theorem within_lift {c n : ℕ} {f : σ → ℕ} {s : σ} {α γ : Type} (oa : OracleComp spec α)
    {h : α → StateT σ (OracleComp spec) γ} (hoa : IsQueryBoundP oa p c)
    (hh : ∀ a, Within p n f s (h a)) :
    Within p (c + n) f s ((liftM oa : StateT σ (OracleComp spec) α) >>= h) := fun β k hk => by
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
  exact isQueryBoundP_bind hoa fun a _ => hh a β k hk

theorem within_query {c n : ℕ} {f : σ → ℕ} {s : σ} {γ : Type} (t : ι)
    {h : spec.Range t → StateT σ (OracleComp spec) γ} (hc : p t → 0 < c)
    (hh : ∀ u, Within p n f s (h u)) :
    Within p (c + n) f s ((liftM (liftM (spec.query t) : OracleComp spec _) :
      StateT σ (OracleComp spec) _) >>= h) :=
  within_lift _ ((isQueryBoundP_query_iff p t c).2 hc) hh

theorem within_liftM {c n : ℕ} {f : σ → ℕ} {s : σ} {α : Type} (oa : OracleComp spec α)
    (hoa : IsQueryBoundP oa p c) (hn : f s ≤ n) :
    Within p (c + n) f s (liftM oa : StateT σ (OracleComp spec) α) := by
  rw [← bind_pure (liftM oa : StateT σ (OracleComp spec) α)]
  exact within_lift oa hoa fun a => within_pure a hn

theorem within_bind_spends {f : σ → ℕ} {s : σ} {α γ : Type} {m : StateT σ (OracleComp spec) α}
    {h : α → StateT σ (OracleComp spec) γ} (hm : Spends p f m)
    (hh : ∀ a s', Within p (f s') f s' (h a)) : Within p (f s) f s (m >>= h) :=
  within_bind (hm s) hh

theorem spends_bind {f : σ → ℕ} {α γ : Type} {m : StateT σ (OracleComp spec) α}
    {h : α → StateT σ (OracleComp spec) γ} (hm : Spends p f m) (hh : ∀ a, Spends p f (h a)) :
    Spends p f (m >>= h) :=
  fun s => within_bind (hm s) fun a s' => hh a s'

theorem spends_pure {f : σ → ℕ} {α : Type} (a : α) :
    Spends p f (pure a : StateT σ (OracleComp spec) α) :=
  fun _ => within_pure _ le_rfl

/-- The simulation keeps a potential. If each answer spends from the potential, so does the
simulation of each program. -/
theorem spends_simulateQ {ι₀ : Type} {spec₀ : OracleSpec ι₀} {f : σ → ℕ}
    {impl : QueryImpl spec₀ (StateT σ (OracleComp spec))} (himpl : ∀ t, Spends p f (impl t))
    {α : Type} (oa : OracleComp spec₀ α) : Spends p f (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using spends_pure (p := p) (f := f) a
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    exact spends_bind (by simpa using himpl t) ih

/-- A vector built in order spends from the potential if each entry does. -/
theorem spends_ofFnInOrder {f : σ → ℕ} {α : Type} {n : ℕ} (g : Fin n → StateT σ (OracleComp spec) α)
    (hg : ∀ i, Spends p f (g i)) : Spends p f (EthLib.Cryptography.HashSig.ofFnInOrder n g) := by
  suffices h : ∀ k acc h, Spends p f (EthLib.Cryptography.HashSig.ofFnInOrder.go n g k acc h) from
    h _ _ _
  intro k
  induction k with
  | zero => intro acc h; exact spends_pure _
  | succ k ih => intro acc h; exact spends_bind (hg _) fun x => ih _ _

/-- The count of the empty slots of a cache. It is irreducible, so that no check counts the slots
of a large cache one by one. -/
@[irreducible] def emptyCount {X Y : Type} [Fintype X] (g : X → Option Y) : ℕ :=
  (Finset.univ.filter fun x => (g x).isNone).card

/-- Filling one empty slot of a cache lowers the count of the empty slots by one. -/
theorem emptyCount_update {X Y : Type} [Fintype X] [DecidableEq X] (g : X → Option Y) (a : X) (v : Y)
    (ha : g a = none) : emptyCount (Function.update g a (some v)) + 1 = emptyCount g := by
  have hset : (Finset.univ.filter fun x => (Function.update g a (some v) x).isNone) =
      (Finset.univ.filter fun x => (g x).isNone).erase a := by
    ext x
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  unfold emptyCount
  rw [hset]
  exact Finset.card_erase_add_one (by simpa using ha)

/-- An empty cache has each slot empty. -/
theorem emptyCount_none {X Y : Type} [Fintype X] : emptyCount (fun _ : X => (none : Option Y)) = Fintype.card X := by
  unfold emptyCount
  simp

end ThresholdLeanXmss.Reduction.ReductionBudget

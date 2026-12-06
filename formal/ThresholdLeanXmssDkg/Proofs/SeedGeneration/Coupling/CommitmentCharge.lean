module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentWrites

/-!
# Collision bound for commitment headers

Each pair of distinct inputs with the same header contributes one possible match of a uniform
oracle answer.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
variable {C : Committee} {α γ : Type}

/-- **Collision probability per pair**, the reciprocal of the number of uniform oracle answers. -/
abbrev eps : ℝ≥0∞ := (2 ^ 256 : ℝ≥0∞)⁻¹

/-- **Remaining collision bound**. With finite rows and no collision, acceptance costs at most
the unused pair budget times `eps`. With finite rows and a pair count over budget,
acceptance has probability zero. -/
def Price (B : ℕ) (K : Obs C Bool) : Prop :=
  ∀ s c, finiteRows (C := C) s.table → (¬ Bad C s.table ∨ B < pairs C s.table) →
    Pr{let b ← K s c}[b = true] ≤ ((B - pairs C s.table : ℕ) : ℝ≥0∞) * eps

/-- **Preservation of the collision bound** for every continuation and pair budget. -/
def Pays (m : SetupM C α) : Prop := ∀ B (K : α → Obs C Bool), (∀ a, Price B (K a)) →
  Price B (after m K)

private theorem flat {s u : TableState C}
    (h : ∀ x, CoupleOpenCommitInput (C := C) x → u.table x = s.table x) :
    (∀ p : Header C, row u.table p = row s.table p) ∧ (Bad C u.table ↔ Bad C s.table) := by
  have hr : ∀ p : Header C, row u.table p = row s.table p := by
    intro p
    ext x
    by_cases hx : Names p x
    · obtain ⟨r, hd⟩ := hx
      simp only [row, Set.mem_ofPred_eq, h x ⟨_,_,r,hd⟩]
    · simp [row, hx]
  refine ⟨hr, ?_⟩
  unfold Bad
  simp only [hr]
  apply exists_congr
  intro p
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  obtain ⟨r,hd⟩ := hx.1
  obtain ⟨r',hd'⟩ := hy.1
  rw [h x ⟨_,_,r,hd⟩, h y ⟨_,_,r',hd'⟩]

private theorem pays_flat (m : SetupM C α)
    (h : ∀ s, ∀ z ∈ support (m.run s), ∀ x, CoupleOpenCommitInput (C := C) x →
      z.2.table x = s.table x) : Pays m := by
  intro B K hK s c hfin hg
  apply prEvent_bind_le_of_forall_le_of_support
  intro z hz
  obtain ⟨hr,hb⟩ := flat (h s z.1 (mem_support_of_mem_support_simulateQ_run _ _ c hz))
  have hsize : pairs C z.1.2.table = pairs C s.table := by simp only [pairs, hr]
  have hk := hK z.1.1 z.1.2 z.2 (fun p => hr p ▸ hfin p)
    (by rwa [hb,hsize])
  rwa [hsize] at hk

private theorem pays_byte (hn : C.n ≤ 256) (l : Bool) (x : HashInput)
    (hx : ∃ q : SetupQuery C, setupBytes q = x) : Pays (byteCall l (.inr x) : SetupM C _) := by
  by_cases ht : CoupleOpenCommitInput (C := C) x
  · obtain ⟨j,i,r,hd⟩ := ht
    let p := (j,i)
    have hp : Names p x := ⟨r,hd⟩
    intro B K hK s c hf hg
    rw [after_byte l x hx]
    cases hcell : s.table x with
    | some v =>
      simp only
      have hv := hK v (record l x v s) c
      simpa only [record_table] using (show Pr{let b ← K v (record l x v s) c}[b = true] ≤
        ((B - pairs C (record l x v s).table : ℕ) : ℝ≥0∞) * eps from
        hv (record_table l x v s ▸ hf) (record_table l x v s ▸ hg))
    | none =>
      simp only
      let d := (row s.table p).ncard
      have hcost : ∀ v, pairs C (record l x v (fill s x v)).table = pairs C s.table + d := by
        intro v
        rw [record_table]
        exact pairs_insert hn _ hf _ _ hcell _ hp
      have hfin : ∀ v, finiteRows (C := C) (record l x v (fill s x v)).table := by
        intro v
        rw [record_table]
        exact finiteRows_insert hf x v
      by_cases hcap : B < pairs C s.table + d
      · apply prEvent_bind_le_of_forall_le
        intro v
        have hk := hK v _ c (hfin v) (.inr ((hcost v).symm ▸ hcap))
        rw [hcost v, Nat.sub_eq_zero_of_le hcap.le, Nat.cast_zero, zero_mul] at hk
        exact hk.trans zero_le
      · have hgood := hg.resolve_right (by omega)
        have hbound := bad_fresh hn s.table hf x p hp hgood
        refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun v => Bad C (s.table.cacheQuery x v))
          _ (ε := ((B - (pairs C s.table + d) : ℕ) : ℝ≥0∞) * eps) fun v _ hv => ?_).trans
          ((add_le_add hbound le_rfl).trans (le_of_eq ?_))
        · have hk := hK v _ c (hfin v) (.inl (by rw [record_table]; exact hv))
          rwa [hcost v] at hk
        · change (d : ℝ≥0∞) * eps + _ = _
          rw [← add_mul, ← Nat.cast_add]
          congr 2
          omega
  · apply pays_flat
    intro s z hz a ha
    exact (coupleOpen_byteCall_support l x hx s z hz).2.1 a (fun e => ht (e ▸ ha))

private theorem pays_stream (hn : C.n ≤ 256) (aes : Aes) (l : Bool)
    (t : (unifSpec + StreamWorld HashSpec C).Domain) :
    Pays ((byteWorld (C := C) aes).streamCall l t) := by
  rcases t with n | x | x
  · apply pays_flat
    intro s z hz a _
    exact StateT.PreservesInv.lift' _ (fun u : TableState C => u.table a = s.table a) s rfl z hz
  · change Pays (byteCall l (.inr x) : SetupM C _)
    by_cases hx : ∃ q : SetupQuery C, setupBytes q = x
    · exact pays_byte hn l x hx
    · simp only [byteCall, hx, ite_false]
      apply pays_flat
      intro s z hz a _
      exact StateT.PreservesInv.lift' _ (fun u : TableState C => u.table a = s.table a) s rfl z hz
  · apply pays_flat
    intro s z hz a _
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_,_,rfl⟩ := hz
    rfl

private theorem pays_pure (a : α) : Pays (C := C) (pure a) :=
  fun _ _ h => after_pure a _ ▸ h a

private theorem pays_bind {m : SetupM C α} {f : α → SetupM C γ} (hm : Pays m)
    (hf : ∀ a, Pays (f a)) : Pays (m >>= f) := by
  intro B K hK
  rw [after_bind]
  exact hm _ _ fun a => hf a _ _ hK

/-- The seed operations preserve the remaining collision bound when operator indices fit in a
byte. -/
theorem pays_closed (hn : C.n ≤ 256) (aes : Aes) (D : Coalition C) : Consistent aes D (@Pays C) where
  pure := pays_pure
  bind := fun _ _ => pays_bind
  network := by
    intro α l m
    induction m using OracleComp.inductionOn with
    | pure a => exact pays_pure a
    | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact pays_bind (pays_stream hn aes l t) ih
  read := pays_flat _ fun s z hz a _ => by
    simpa [readLog, StateT.run_get] using congrArg (fun z : Log × TableState C => z.2.table a)
      (show z = (s.log,s) by simpa [readLog, StateT.run_get] using hz)
  program := by
    intro param coalition high view
    apply pays_flat
    intro s z hz a ha
    simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact (program_commit aes D param coalition high view s).2 a ha

/-- From an empty setup table, the probability that a run both has a collision and stays within
the pair cap is at most that cap times `eps`, if the run preserves the bound. -/
theorem pr_bad_cap (m : SetupM C α) (hm : Pays m) (B : ℕ) (cache : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl (m.run ⟨∅, ∅, ∅, [], []⟩)).run' cache}[
      Bad C z.2.table ∧ pairs C z.2.table ≤ B] ≤ B * eps := by
  let K := fun (_ : α) (s : TableState C) (_ : HashSpec.QueryCache) =>
    (pure (decide (Bad C s.table ∧ pairs C s.table ≤ B)) : ProbComp Bool)
  have hk : ∀ a, Price B (K a) := by
    intro a s c _ hg
    have hnot : ¬ (Bad C s.table ∧ pairs C s.table ≤ B) := fun h =>
      hg.elim (fun hn => hn h.1) (fun hn => hn.not_ge h.2)
    simp [K, hnot]
  have hempty (p : Header C) : row ∅ p = ∅ := by ext; simp [row]
  have h := hm B K hk ⟨∅, ∅, ∅, [], []⟩ cache (fun p => hempty p ▸ Set.finite_empty)
    (.inl (by simp [Bad, hempty]))
  simp [after, K, pairs, hempty, bind_pure_comp] at h
  rw [StateT.run'_eq, prEvent_map]
  refine (le_of_eq (prEvent_congr_of_support _ _ _ (fun z _ => ?_))).trans h
  simp [pairs]
  exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

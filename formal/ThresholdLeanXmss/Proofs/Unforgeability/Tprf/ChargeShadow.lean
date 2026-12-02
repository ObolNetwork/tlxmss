module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.ChargeHit

/-!
# The charge of the first hits

- `sum_hit_le` counts the first hits of `T` over the seed values. A query is a candidate for at most
  one value, and the other values take one common step. So each counted query costs at most one.
- `firstHitShadow` proves `FirstHitShadow C`.
- `firstHit` proves `FirstHit C` by `probEvent_resample` over the uniform seed of `T`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf.Charge

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open Tsig (Point)

variable {C : Committee}

/-- Over the seed values outside `V`, the first hits of `T` weigh at most the budget of the tagged
hash calls. -/
theorem sum_hit_le (layout : Layout) (T : C.Term) (master₀ : MasterKey C) {α : Type}
    (oa : OracleComp (DistinguisherSpec C) α) : ∀ (n : ℕ) (V : Finset (BitVec 256)) (p : FlatState C),
      p.1.2 = none → (∀ s ∉ V, Function.Injective (master₀.withSeed T s).seeds) →
      IsQueryBoundP oa (IsDistinguisherHash C) n →
      ∑ s ∈ Finset.univ \ V, Pr{let z ← (simulateQ (shadowImpl C) oa).run (reseed T master₀ s p)}[
        z.2.1.2 = some (.hit T)] ≤ (n : ℝ≥0∞) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n V p hp _ _
    refine le_of_eq_of_le (Finset.sum_eq_zero fun s _ => ?_) bot_le
    simp [hp]
  | query_bind t k ih =>
    intro n V p hp hinj hq
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    by_cases hrev : Reveals T p.1.1.2 t
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun s _ =>
        prEvent_eq_zero_of_forall_mem_support _ _ fun w hw => ?_) bot_le
      rw [mem_support_bind_iff] at hw
      obtain ⟨z, hz, hw⟩ := hw
      obtain ⟨hflag, hhid⟩ := stoppedStep_reveals (reseedState T master₀ s p.1.1, p.1.2) hp t hrev _
        (mem_support_flat hz)
      exact run_dead (k z.1) z.2 ⟨fun h => by simp only at hflag; simp [hflag] at h, fun _ => hhid⟩ w hw
    obtain ⟨H, hH⟩ : ∃ H : Finset (BitVec 256), H = Finset.univ.filter fun s => Candidate s t := ⟨_, rfl⟩
    have hmemH : ∀ s, s ∈ H ↔ Candidate s t := fun s => by simp [hH]
    have hHcard : H.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      candidate_unique ((hmemH a).mp ha) ((hmemH b).mp hb)
    obtain ⟨V', hV'⟩ : ∃ V' : Finset (BitVec 256), V' = V ∪ H := ⟨_, rfl⟩
    have hsplit : Finset.univ \ V = (H \ V) ∪ (Finset.univ \ V') := by
      ext s
      by_cases hs : s ∈ H <;> by_cases hsV : s ∈ V <;> simp [hV', hs, hsV]
    have hdisj : Disjoint (H \ V) (Finset.univ \ V') := by
      rw [Finset.disjoint_left]
      intro s hs hs'
      simp only [hV', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hs hs'
      exact hs'.2 hs.1
    rw [hsplit, Finset.sum_union hdisj]
    obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = if IsDistinguisherHash C t then n - 1 else n := ⟨_, rfl⟩
    have hbud : (H \ V).card + n' ≤ n := by
      rcases (H \ V).eq_empty_or_nonempty with he | ⟨s₀, hs₀⟩
      · rw [he, Finset.card_empty, zero_add, hn']
        split_ifs <;> omega
      · have hc := (hmemH s₀).mp (Finset.mem_sdiff.mp hs₀).1
        have hd : IsDistinguisherHash C t := by
          rcases t with ((_ | input) | _) <;> simp only [Candidate] at hc
          exact hc.1
        have hpos := hq.1.resolve_left (not_not.mpr hd)
        have hcard : (H \ V).card ≤ 1 := (Finset.card_le_card Finset.sdiff_subset).trans hHcard
        rw [hn', ite_eq_left hd]
        omega
    refine (add_le_add (b := ((H \ V).card : ℝ≥0∞)) (d := (n' : ℝ≥0∞)) ?_ ?_).trans (by exact_mod_cast hbud)
    · exact (Finset.sum_le_sum fun s _ => prEvent_le_one _).trans
        (le_of_eq (by simp : ∑ _s ∈ H \ V, (1 : ℝ≥0∞) = (H \ V).card))
    rcases (Finset.univ \ V').eq_empty_or_nonempty with he | ⟨s₁, hs₁⟩
    · rw [he, Finset.sum_empty]
      exact bot_le
    have hnot : ∀ s ∈ Finset.univ \ V', s ∉ V ∧ ¬Candidate s t := fun s hs => by
      simp only [hV', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hs
      exact ⟨hs.1, fun h => hs.2 ((hmemH s).mpr h)⟩
    obtain ⟨hs₁V, hs₁c⟩ := hnot s₁ hs₁
    obtain ⟨M, hM⟩ : ∃ M, M = (shadowImpl C t).run (reseed T master₀ s₁ p) := ⟨_, rfl⟩
    have hstep : ∀ s ∈ Finset.univ \ V', (shadowImpl C t).run (reseed T master₀ s p) =
        Prod.map id (reseed T master₀ s) <$> M := fun s hs => hM ▸
      shadowImpl_reseed layout T master₀ (hinj s (hnot s hs).1) (hinj s₁ hs₁V) p hp t (hnot s hs).2 hs₁c hrev
    have hz : ∀ z ∈ support M, ∑ s ∈ Finset.univ \ V',
        Pr{let w ← (simulateQ (shadowImpl C) (k z.1)).run (reseed T master₀ s z.2)}[w.2.1.2 = some (.hit T)] ≤
          (n' : ℝ≥0∞) := by
      intro z hzM
      by_cases hz2 : z.2.1.2 = none
      · exact ih z.1 n' V' z.2 hz2 (fun s hs => hinj s fun h => hs (hV' ▸ Finset.mem_union_left _ h))
          (hn' ▸ hq.2 z.1)
      · refine le_of_eq_of_le (Finset.sum_eq_zero fun s _ =>
          prEvent_eq_zero_of_forall_mem_support _ _ fun w hw => ?_) bot_le
        have hnh := stoppedStep_not_hit (master₀ := master₀) (s := s₁) (reseedState T master₀ s₁ p.1.1, p.1.2) hp rfl t hs₁c _
          (mem_support_flat (hM ▸ hzM))
        exact run_dead (k z.1) (reseed T master₀ s z.2) ⟨hnh, fun h => absurd h hz2⟩ w hw
    calc _ = ∑ s ∈ Finset.univ \ V', ∑' z, Pr{let y ← M}[y = z] *
          Pr{let w ← (simulateQ (shadowImpl C) (k z.1)).run (reseed T master₀ s z.2)}[w.2.1.2 = some (.hit T)] :=
          Finset.sum_congr rfl fun s hs => by
            rw [hstep s hs, bind_map_left, OracleComp.prEvent_bind_eq_tsum]
            rfl
      _ = ∑' z, Pr{let y ← M}[y = z] * ∑ s ∈ Finset.univ \ V',
          Pr{let w ← (simulateQ (shadowImpl C) (k z.1)).run (reseed T master₀ s z.2)}[w.2.1.2 = some (.hit T)] := by
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          exact tsum_congr fun z => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑' z, Pr{let y ← M}[y = z] * (n' : ℝ≥0∞) := _root_.tsum_le_tsum fun z => by
          by_cases hzM : z ∈ support M
          · gcongr
            exact hz z hzM
          · simp [prEvent_eq_zero_of_not_mem_support _ hzM]
      _ ≤ (n' : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

/-- `shadowRun` as one simulation of the flat steps. -/
theorem shadowRun_eq {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) (master : MasterKey C)
    (f : Point → BitVec 128) (u : C.Term × Point → HashOutput) :
    shadowRun distinguisher master f u = (fun w => (w.1, w.2.1.2)) <$> (simulateQ (shadowImpl C) distinguisher).run
      (((eagerState false master f u, Log.empty),
        if Function.Injective master.seeds then none else some .collision), ∅) := by
  show (simulateQ HashSpec.romImpl ((eagerWW C).stoppedFrom distinguisher (eagerState false master f u, Log.empty))).run' ∅ = _
  rw [World.stoppedFrom_eq, StateT.run'_eq,
    simulateQ_map, StateT.run_map, simulateQ_flat, Functor.map_map, Functor.map_map]
  rfl

/-- The shadow execution, under `Layout`. -/
theorem firstHitShadow_of_layout (layout : Layout) : FirstHitShadow C := by
  intro q α distinguisher hq T master f u
  classical
  obtain ⟨V, hV⟩ : ∃ V : Finset (BitVec 256),
      V = Finset.univ.filter fun s => ¬Function.Injective (master.withSeed T s).seeds := ⟨_, rfl⟩
  have hterm : ∀ s, Pr{let r ← shadowRun distinguisher (master.withSeed T s) f u}[r.2 = some (.hit T)] =
      if s ∈ V then 0 else
        Pr{let z ← (simulateQ (shadowImpl C) distinguisher).run (reseed T master s (((eagerState false master f u, Log.empty), none), ∅))}[
          z.2.1.2 = some (.hit T)] := by
    intro s
    rw [shadowRun_eq, prEvent_map]
    by_cases hs : s ∈ V
    · have hni : ¬Function.Injective (master.withSeed T s).seeds := by simpa [hV] using hs
      rw [ite_eq_left hs]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
      simp only [hni, ↓reduceIte] at hz
      exact run_dead distinguisher _ ⟨by simp, by simp⟩ z hz
    · have hi : Function.Injective (master.withSeed T s).seeds := by simpa [hV] using hs
      rw [ite_eq_right hs]
      simp only [hi, ↓reduceIte]
      rfl
  simp only [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.sdiff_eq_filter]
  exact sum_hit_le layout T master distinguisher q V _ rfl (fun s hs => by simpa [hV] using hs) hq

theorem firstHitShadow (C : Committee) : FirstHitShadow C := firstHitShadow_of_layout layout

/-- A sum over `u` of the event after a uniform draw is at most `c`, if the sum is at most `c` at
each drawn value. -/
theorem sum_tsum_bind_le {β γ : Type} [SampleableType γ] (F : BitVec 256 → γ → ProbComp β) (E : β → Prop) (c : ℝ≥0∞)
    (h : ∀ y, ∑ u : BitVec 256, Pr{let z ← F u y}[E z] ≤ c) : ∑ u : BitVec 256, Pr{let z ← $ᵗ γ >>= F u}[E z] ≤ c := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  calc ∑' y, ∑ u : BitVec 256, Pr{let z ← $ᵗ γ}[z = y] * Pr{let z ← F u y}[E z]
      = ∑' y, Pr{let z ← $ᵗ γ}[z = y] * ∑ u : BitVec 256, Pr{let z ← F u y}[E z] :=
        tsum_congr fun y => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑' y, Pr{let z ← $ᵗ γ}[z = y] * c := _root_.tsum_le_tsum fun y => by gcongr; exact h y
    _ ≤ c := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

/-- The first hit of one term from the shadow execution. -/
theorem firstHit_of_shadow (h : FirstHitShadow C) : FirstHit C := by
  intro q α distinguisher hq T
  rw [eagerWorld_run_eq]
  unfold sampleMasterKey
  simp only [bind_assoc, pure_bind]
  refine (probEvent_resample T _ _ (q : ℝ≥0∞) fun g => ?_).trans (le_of_eq (by rw [card_bitVec]))
  refine sum_tsum_bind_le _ _ _ fun pairKeys => sum_tsum_bind_le _ _ _ fun f => sum_tsum_bind_le _ _ _ fun u => ?_
  have hmaster : ∀ s, (⟨fun T' => Tsig.lanes4 (Function.update g T s T'), fun p => Tsig.lanes4 (pairKeys p)⟩ :
      MasterKey C) = MasterKey.withSeed ⟨fun T' => Tsig.lanes4 (g T'), fun p => Tsig.lanes4 (pairKeys p)⟩ T s :=
    fun s => by
      simp only [MasterKey.withSeed, MasterKey.mk.injEq, and_true]
      funext T'
      by_cases hT : T' = T
      · subst hT
        simp
      · simp [Function.update_of_ne hT]
  simp only [hmaster]
  exact h q distinguisher hq T _ f u

/-- The first hit of one term costs at most `q / 2^256`. -/
theorem firstHit (C : Committee) : FirstHit C := firstHit_of_shadow (firstHitShadow C)

end ThresholdLeanXmss.Tprf.Charge

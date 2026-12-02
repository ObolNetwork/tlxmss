module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyHistory

/-!
# One step of the lazy world and `HistoryStep`

`step_spec` checks the five kinds of query of the lazy world.

The cache invariant `Slack` holds after each step from each state with `Slack`. The history holds
after each step from each state with the history.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Base (listEquivByteArray)
open Tsig (Point)

variable {C : Committee}

/-- A step can change only the table of the other inputs, or `f` at a point with no value. Such a
step keeps the cache invariant and the history. -/
theorem keep_of_cache {st st' : LazyState C} {log : Log C} (hslack : st.Slack log)
    (hc1 : ∀ k v, st.cache k = some v → st'.cache k = some v)
    (hc2 : ∀ k, st'.cache k ≠ st.cache k → ¬Hidden log.corrupt k.1)
    (hf : ∀ y v, st.f y = some v → st'.f y = some v) (hp : st'.points = st.points)
    (hco : st'.completed = st.completed) : st'.Slack log ∧ (st.History log → st'.History log) := by
  have hslack' : st'.Slack log := fun y hy T hT hq => by
    by_contra hne
    have hne' : st'.cache (T, y) ≠ st.cache (T, y) := by
      rw [hslack y (hco ▸ hy) T hT hq]; exact hne
    exact hc2 _ hne' hT
  refine ⟨hslack', fun ⟨_, hcard, hctx, hexp, hfull⟩ => ⟨hslack', hcard, ?_, ?_, ?_⟩⟩
  · rw [hp, hco]; exact hctx
  · rw [hco]; exact hexp
  · rw [hco]; exact fun y hy => LazyState.Full.mono (hfull y hy) hc1 hf

/-- One step of the lazy world with no hit keeps the cache invariant, and it keeps the history. -/
theorem step_spec (layout : Layout) (st : LazyState C × Log C) (t : (DistinguisherSpec C).Domain)
    (hinj : Function.Injective st.1.master.seeds) (hslack : st.1.Slack st.2)
    (hhit : ¬∃ T, HitAt st.1.master.seeds st.2.corrupt T t) :
    ∀ r ∈ support ((lazyWorld C).step st t), r.2.1.Slack r.2.2 ∧ (st.1.History st.2 → r.2.1.History r.2.2) := by
  obtain ⟨s, log⟩ := st
  rcases t with ((n | input) | (i | ⟨i, J, x, ec⟩ | x)) <;> intro r hr
  · simp only [TableWorld.step, support_map, Set.mem_image] at hr
    obtain ⟨u, -, rfl⟩ := hr
    exact ⟨hslack, id⟩
  · by_cases htag : Tagged input
    · simp only [TableWorld.step, htag, ↓reduceIte, support_map] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      revert r'
      dsimp only [lazyWorld_State]
      intro r' hr'
      rcases read_spec input s r' hr' with ⟨-, h⟩ | ⟨slot, hslot, h, hv⟩
      · refine keep_of_cache hslack (fun k v hk => by rw [h]; exact hk) (fun k hk => by rw [h] at hk; exact absurd rfl hk)
          (fun y v hy => by rw [h]; exact hy) (by rw [h]) (by rw [h])
      · refine keep_of_cache hslack (fun k v hk => ?_) (fun k hk hT => ?_) (fun y v hy => by rw [h]; exact hy)
          (by rw [h]) (by rw [h])
        · rw [h]
          by_cases hk' : k = slot
          · subst hk'; rw [hv v hk]; simp
          · simp [Function.update_of_ne hk', hk]
        · have hk' : k = slot := by
            by_contra hne
            rw [h] at hk
            simp [Function.update_of_ne hne] at hk
          subst hk'
          exact hhit ⟨k.1, htag, hT, by rw [← slotOf_some hslot]; exact Layout.prf_key _ _⟩
    · simp only [TableWorld.step, htag, ↓reduceIte, support_map, Set.mem_image] at hr
      obtain ⟨u, -, rfl⟩ := hr
      exact ⟨hslack, id⟩
  · simp only [TableWorld.step] at hr
    split at hr
    · simp only [mem_support_pure_iff] at hr
      subst hr
      exact ⟨hslack, id⟩
    · next next hnext =>
      obtain ⟨rfl, hcard⟩ := step_corrupt_some hnext
      simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hr
      obtain ⟨⟨u, s1⟩, h1, hr⟩ := hr
      revert s1
      dsimp only [lazyWorld_State, lazyWorld_expose]
      intro s1 h1 hr
      simp only [lazyExpose, StateT.run_bind, StateT.run_get, pure_bind] at h1
      subst hr
      obtain ⟨-, -, hp, hc1, hc2, hf, hco, hfull⟩ := sweep_spec _ _ _ _ h1
      dsimp only
      have hhid : ∀ T : C.Term, Hidden (insert i log.corrupt) T → Hidden log.corrupt T :=
        fun T hT => (Finset.subset_insert _ _).trans hT
      have hslack' : s1.Slack { corrupt := insert i log.corrupt, queried := log.queried, context := log.context } :=
        fun y hy T hT hq => by
          have hy' : y ∉ s.completed := fun h => hy ((hco y).mpr (Or.inr h))
          rw [hc2 (T, y) (not_and_or.mp fun h => hy ((hco y).mpr (Or.inl h)))]
          exact hslack y hy' T (hhid T hT) hq
      refine ⟨hslack', fun hhist => ⟨hslack', show (insert i log.corrupt).card < C.t by have := C.one_le_t; omega,
        fun y e he => ?_, fun y => ?_,
        fun y hy => ?_⟩⟩
      · obtain ⟨hctx, hpc⟩ := hhist.2.2.1 y e he
        exact ⟨hctx, hpc.imp (fun h => hp ▸ h) fun h => (hco y).mpr (Or.inr h)⟩
      · rw [hco]
        constructor
        · rintro (⟨-, h⟩ | h)
          · exact h
          · exact exposed_mono (log := log)
              (log' := { corrupt := insert i log.corrupt, queried := log.queried, context := log.context })
              (Finset.subset_insert _ _) (fun _ _ => le_rfl) ((hhist.2.2.2.1 y).mp h)
        · intro h
          by_cases hyc : y ∈ s.completed
          · exact Or.inr hyc
          · refine Or.inl ⟨?_, h⟩
            obtain ⟨e, he⟩ := h
            have hne : (log.queried y e).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              simp only [hempty, Finset.union_empty] at he
              have := C.one_le_t
              omega
            exact ((hhist.2.2.1 y e hne).2).resolve_right hyc
      · by_cases hyc : y ∈ s.completed
        · exact LazyState.Full.mono (hhist.2.2.2.2 y hyc) hc1 hf
        · obtain ⟨hyp, hye⟩ := ((hco y).mp hy).resolve_right hyc
          exact hfull y hyp hye hyc (hhist.free hyc)
  · simp only [TableWorld.step] at hr
    split at hr
    · simp only [mem_support_pure_iff] at hr
      subst hr
      exact ⟨hslack, id⟩
    · next next hnext =>
      obtain ⟨hctxec, hcor, hq, hcx, hcy⟩ := step_eval_some hnext
      simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hr
      obtain ⟨⟨u, s1⟩, h1, ⟨share, s2⟩, h2, hr⟩ := hr
      revert s1 s2
      dsimp only [lazyWorld_State, lazyWorld_expose, lazyWorld_master]
      intro s1 h1 s2 h2 hr
      subst hr
      dsimp only
      have hexpose : s1.master = s.master ∧ (∀ k v, s.cache k = some v → s1.cache k = some v) ∧
          (∀ k, s1.cache k ≠ s.cache k → k.2 = x ∧ x ∈ s1.completed) ∧
          (∀ y v, s.f y = some v → s1.f y = some v) ∧
          (∀ y, y ∈ s1.completed ↔ (y = x ∧ next.Exposed x) ∨ y ∈ s.completed) ∧
          (x ∈ s1.points ∨ x ∈ s1.completed) ∧ (∀ y ∈ s.points, y ∈ s1.points) ∧
          (next.Exposed x → x ∉ s.completed → (∃ T, s.cache (T, x) = none) → s1.Full x) := by
        unfold lazyExpose at h1
        by_cases hx : next.Exposed x
        · simp only [hx, ↓reduceIte] at h1
          obtain ⟨hm, -, hp, hc1, hc2, hf, hco, hfull⟩ := complete_spec x s _ h1
          refine ⟨hm, hc1, fun k hk => ?_, hf, fun y => by simp [hco, hx], Or.inr ((hco x).mpr (Or.inl rfl)),
            fun y hy => hp ▸ hy, fun _ => hfull⟩
          have hkx : k.2 = x := by
            by_contra h
            exact hk (hc2 k h)
          exact ⟨hkx, (hco x).mpr (Or.inl rfl)⟩
        · simp only [hx, ↓reduceIte, StateT.run_modify] at h1
          cases h1
          exact ⟨rfl, fun _ _ h => h, fun k hk => absurd rfl hk, fun _ _ h => h, fun y => by simp [hx],
            Or.inl List.mem_cons_self, fun y hy => List.mem_cons_of_mem _ hy, fun h => absurd h hx⟩
      obtain ⟨hm1, hc1, hc1', hf1, hco1, hx1, hp1, hfull1⟩ := hexpose
      obtain ⟨-, hm2, hf2, hp2, hco2, hc2, hc2'⟩ :=
        evalShare_spec layout s1.master (by rw [hm1]; exact hinj) i J x ec s1 rfl (share, s2) h2
      dsimp only at hm2 hf2 hp2 hco2 hc2 hc2'
      have hqsub : ∀ y e, log.queried y e ⊆ next.queried y e := fun y e => by
        rw [hq]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          exact Finset.subset_insert _ _
        · exact Finset.Subset.refl _
      have hix : i ∈ next.queried x ec := by rw [hq]; simp
      have hslack' : s2.Slack next := fun y hy T hT hqT => by
        have hy1 : y ∉ s1.completed := hco2 ▸ hy
        have h21 : s2.cache (T, y) = s1.cache (T, y) := by
          by_contra hne
          obtain ⟨rfl, hiT⟩ := hc2' (T, y) hne
          exact hiT (hqT ec hix)
        have h10 : s1.cache (T, y) = s.cache (T, y) := by
          by_contra hne
          obtain ⟨rfl, hxc⟩ := hc1' (T, y) hne
          exact hy1 hxc
        rw [h21, h10]
        exact hslack y (fun h => hy1 ((hco1 y).mpr (Or.inr h))) T (hcor ▸ hT) fun e => (hqsub y e).trans (hqT e)
      have hexp_ne : ∀ y, y ≠ x → (next.Exposed y ↔ log.Exposed y) := fun y hy => by
        simp only [Log.Exposed, hcor, hq, hy, false_and, ↓reduceIte]
      refine ⟨hslack', fun hhist => ⟨hslack', hcor ▸ hhist.2.1, fun y e he => ?_, fun y => ?_, fun y hy => ?_⟩⟩
      · rw [hp2, hco2]
        by_cases hyx : y = x
        · subst hyx
          refine ⟨?_, hx1⟩
          by_cases hee : e = ec
          · subst hee
            exact hcx
          · rw [hq] at he
            simp only [hee, and_false, ↓reduceIte] at he
            exact absurd (hctxec e (hhist.2.2.1 y e he).1) hee
        · rw [hq] at he
          simp only [hyx, false_and, ↓reduceIte] at he
          obtain ⟨hc, hpc⟩ := hhist.2.2.1 y e he
          exact ⟨(hcy y hyx).trans hc, hpc.imp (hp1 y) fun h => (hco1 y).mpr (Or.inr h)⟩
      · rw [hco2, hco1]
        by_cases hyx : y = x
        · subst hyx
          constructor
          · rintro (⟨-, h⟩ | h)
            · exact h
            · exact exposed_mono (by rw [hcor]) hqsub ((hhist.2.2.2.1 y).mp h)
          · intro h
            exact Or.inl ⟨rfl, h⟩
        · rw [hexp_ne y hyx, ← hhist.2.2.2.1 y]
          simp [hyx]
      · rw [hco2] at hy
        have hfull1' : s1.Full y := by
          by_cases hyc : y ∈ s.completed
          · exact LazyState.Full.mono (hhist.2.2.2.2 y hyc) hc1 hf1
          · obtain ⟨rfl, hxe⟩ := ((hco1 y).mp hy).resolve_right hyc
            exact hfull1 hxe hyc (hhist.free hyc)
        exact hfull1'.mono hc2 (by rw [hf2]; exact fun _ _ h => h)
  · simp only [TableWorld.step, support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    revert r'
    dsimp only [lazyWorld_State, lazyWorld_value]
    intro r' hr'
    obtain ⟨h, hv⟩ := lazyValue_spec x s r' hr'
    refine keep_of_cache hslack (fun k v hk => by rw [h]; exact hk) (fun k hk => by rw [h] at hk; exact absurd rfl hk)
      (fun y v hy => ?_) (by rw [h]) (by rw [h])
    rw [h]
    by_cases hyx : y = x
    · subst hyx; rw [hv v hy]; simp
    · simp [Function.update_of_ne hyx, hy]

/-- One step of the lazy world with no hit keeps the reachable history. -/
theorem historyStep : HistoryStep C := fun layout st t hinj hhist hhit r hr =>
  (step_spec layout st t hinj hhist.1 hhit r hr).2 hhist

end ThresholdLeanXmss.Tprf

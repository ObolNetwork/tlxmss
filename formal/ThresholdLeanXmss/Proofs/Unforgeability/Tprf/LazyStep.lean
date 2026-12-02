module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.HopFacts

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

theorem sampleAt_spec {κ : Type} [DecidableEq κ] (table : κ → Option HashOutput) (k : κ)
    (r : HashOutput × (κ → Option HashOutput)) (hr : r ∈ support (sampleAt table k)) :
    r.2 = Function.update table k (some r.1) ∧ ∀ v, table k = some v → r.1 = v := by
  unfold sampleAt at hr
  split at hr
  · next v hv =>
    simp only [mem_support_pure_iff] at hr
    subst hr
    refine ⟨?_, fun w hw => by simp_all⟩
    simp [← hv]
  · next hv =>
    simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hr
    obtain ⟨o, -, rfl⟩ := hr
    simp [hv]

theorem lazySlot_spec (slot : C.Term × Point) (st : LazyState C) (r : HashOutput × LazyState C)
    (hr : r ∈ support ((lazySlot slot).run st)) :
    r.2 = { st with cache := Function.update st.cache slot (some r.1) } ∧
      ∀ v, st.cache slot = some v → r.1 = v := by
  simp only [lazySlot, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  obtain ⟨h1, h2⟩ := sampleAt_spec _ _ r' hr'
  exact ⟨by rw [← h1], h2⟩

theorem readTable_spec (x : Point) (table : Table) (r : Digest × Table)
    (hr : r ∈ support ((readTable x).run table)) :
    r.2 = Function.update table x (some r.1) ∧ ∀ v, table x = some v → r.1 = v := by
  unfold readTable at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  split at hr
  · next v hv =>
    simp only [StateT.run_pure, mem_support_pure_iff] at hr
    subst hr
    refine ⟨?_, fun w hw => by simp_all⟩
    simp [← hv]
  · next hv =>
    simp only [StateT.run_bind, StateT.run_monadLift, support_bind,
      Set.mem_iUnion, bind_pure_comp, support_map, Set.mem_image] at hr
    obtain ⟨_, ⟨v, -, rfl⟩, hr⟩ := hr
    simp only [StateT.run_map, StateT.run_modify, support_map, support_pure, Set.image_singleton,
      Set.mem_singleton_iff] at hr
    subst hr
    simp [hv]

theorem lazyValue_spec (x : Point) (st : LazyState C) (r : Digest × LazyState C)
    (hr : r ∈ support ((lazyValue x).run st)) :
    r.2 = { st with f := Function.update st.f x (some r.1) } ∧ ∀ v, st.f x = some v → r.1 = v := by
  simp only [lazyValue, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  obtain ⟨h1, h2⟩ := readTable_spec _ _ r' hr'
  exact ⟨by rw [← h1], h2⟩

/-- Each run of `m` from a state with `P` ends in a state with `P`, in the relation `R` to the
start. -/
def Keeps {σ α : Type} (P : σ → Prop) (R : σ → σ → Prop) (m : StateT σ RomComp α) : Prop :=
  ∀ s, P s → ∀ r ∈ support (m.run s), P r.2 ∧ R s r.2

section Keeps

variable {σ α β : Type} {P : σ → Prop} {R : σ → σ → Prop}

theorem Keeps.pure (hrefl : ∀ s, R s s) (a : α) : Keeps P R (Pure.pure a : StateT σ RomComp α) := by
  intro s hs r hr
  simp only [StateT.run_pure, mem_support_pure_iff] at hr
  subst hr
  exact ⟨hs, hrefl s⟩

theorem Keeps.bind (htrans : ∀ a b c, R a b → R b c → R a c) {m : StateT σ RomComp α}
    {f : α → StateT σ RomComp β} (hm : Keeps P R m) (hf : ∀ a, Keeps P R (f a)) : Keeps P R (m >>= f) := by
  intro s hs r hr
  simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hr
  obtain ⟨r', hr', hr⟩ := hr
  obtain ⟨hp', hR'⟩ := hm s hs r' hr'
  obtain ⟨hp, hR⟩ := hf r'.1 r'.2 hp' r hr
  exact ⟨hp, htrans _ _ _ hR' hR⟩

theorem Keeps.map {m : StateT σ RomComp α} (hm : Keeps P R m) (g : α → β) : Keeps P R (g <$> m) := by
  intro s hs r hr
  simp only [StateT.run_map, support_map, Set.mem_image] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  exact hm s hs r' hr'

theorem Keeps.mapM (hrefl : ∀ s, R s s) (htrans : ∀ a b c, R a b → R b c → R a c) (f : β → StateT σ RomComp α) :
    ∀ l : List β, (∀ b ∈ l, Keeps P R (f b)) → Keeps P R (l.mapM f)
  | [], _ => by simpa using Keeps.pure hrefl []
  | b :: l, h => by
    rw [List.mapM_cons]
    exact Keeps.bind htrans (h b List.mem_cons_self) fun a =>
      Keeps.bind htrans (Keeps.mapM hrefl htrans f l fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ =>
        Keeps.pure hrefl _

end Keeps

/-- The reads of the terms in `l` at `x`, as in a completion. -/
theorem mapM_slots_spec (x : Point) : ∀ (l : List C.Term) (st : LazyState C),
    ∀ r ∈ support ((l.mapM fun T => lowHalf <$> lazySlot (T, x)).run st),
      r.2 = { st with cache := r.2.cache } ∧ (∀ k v, st.cache k = some v → r.2.cache k = some v) ∧
      (∀ k, (k.2 ≠ x ∨ k.1 ∉ l) → r.2.cache k = st.cache k) ∧ (∀ T ∈ l, (r.2.cache (T, x)).isSome) ∧
      r.1 = l.map fun T => lowHalf ((r.2.cache (T, x)).getD 0)
  | [], st, r, hr => by
    simp only [List.mapM_nil, StateT.run_pure, mem_support_pure_iff] at hr
    subst hr
    simp
  | T :: l, st, r, hr => by
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_map, support_bind, support_map, Set.mem_iUnion,
      Set.mem_image, StateT.run_pure, mem_support_pure_iff] at hr
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := hr
    obtain ⟨ha1, ha2⟩ := lazySlot_spec _ _ a ha
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := mapM_slots_spec x l a.2 b hb
    have hT : b.2.cache (T, x) = some a.1 := by
      by_cases hTl : T ∈ l
      · exact hb2 _ _ (by rw [ha1]; simp)
      · rw [hb3 _ (Or.inr hTl), ha1]; simp
    refine ⟨?_, fun k v hk => hb2 k v ?_, fun k hk => ?_, ?_, ?_⟩
    · rw [hb1, ha1]
    · rw [ha1]
      by_cases hkT : k = (T, x)
      · subst hkT; rw [ha2 v hk]; simp
      · simp [Function.update_of_ne hkT, hk]
    · have hk' : k ≠ (T, x) := by
        rintro rfl
        simp at hk
      rw [hb3 k (hk.imp_right fun h h' => h (List.mem_cons_of_mem _ h')), ha1]
      simp [Function.update_of_ne hk']
    · intro T' hT'
      rcases List.mem_cons.mp hT' with rfl | hT'
      · simp [hT]
      · exact hb4 T' hT'
    · simp [hb5, hT]

theorem digest_xor_comm (a b : Digest) : Tsig.xor a b = Tsig.xor b a := by
  simp [Tsig.xor, UInt64.xor_comm]

/-- A sum over a list without repeats is one of its terms and the sum of the others. -/
theorem foldl_xor_split {β : Type} [DecidableEq β] (g : β → Digest) (a : β) :
    ∀ l : List β, l.Nodup → a ∈ l →
      (l.map g).foldl Tsig.xor ⟨0, 0⟩ = Tsig.xor (g a) (((l.filter (· ≠ a)).map g).foldl Tsig.xor ⟨0, 0⟩)
  | [], _, h => absurd h (List.not_mem_nil)
  | b :: l, hn, ha => by
    have hb : b ∉ l := (List.nodup_cons.mp hn).1
    rw [List.map_cons, List.foldl_cons, foldl_xor, digest_zero_xor]
    by_cases hab : b = a
    · subst hab
      have hfilter : l.filter (· ≠ b) = l :=
        List.filter_eq_self.mpr fun c hc => decide_eq_true fun (h : c = b) => hb (h ▸ hc)
      rw [List.filter_cons_of_neg (by simp), hfilter]
    · have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hab)
      rw [List.filter_cons_of_pos (by simpa using hab), List.map_cons, List.foldl_cons, foldl_xor (l := List.map g _),
        digest_zero_xor, foldl_xor_split g a l (List.nodup_cons.mp hn).2 ha', ← digest_xor_assoc,
        digest_xor_comm (g b), digest_xor_assoc, foldl_xor _ (Tsig.xor _ (g b)), digest_zero_xor]

/-- The row of `x` is full and its terms sum to `f x`. -/
def LazyState.Full (st : LazyState C) (x : Point) : Prop :=
  (∀ T, (st.cache (T, x)).isSome) ∧ st.f x = some (termSum fun T => lowHalf ((st.cache (T, x)).getD 0))

/-- A full row stays full when no value of the cache or of `f` changes. -/
theorem LazyState.Full.mono {st st' : LazyState C} {x : Point} (h : st.Full x)
    (hcache : ∀ k v, st.cache k = some v → st'.cache k = some v) (hf : ∀ y v, st.f y = some v → st'.f y = some v) :
    st'.Full x := by
  have hrow : ∀ T, st'.cache (T, x) = st.cache (T, x) := fun T => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.1 T)
    rw [hv, hcache _ _ hv]
  refine ⟨fun T => by rw [hrow]; exact h.1 T, ?_⟩
  rw [hf _ _ h.2]
  simp only [hrow]

/-- The completion of `x` changes the cache only at `x`, it keeps each value, and it puts `x` in
`completed`. If `x` is not in `completed` and a term of `x` has no value, the row of `x` is full
after it. -/
theorem complete_spec (x : Point) (st : LazyState C) (r : Unit × LazyState C)
    (hr : r ∈ support ((lazyComplete x).run st)) :
    r.2.master = st.master ∧ r.2.table = st.table ∧ r.2.points = st.points ∧
      (∀ k v, st.cache k = some v → r.2.cache k = some v) ∧ (∀ k, k.2 ≠ x → r.2.cache k = st.cache k) ∧
      (∀ y v, st.f y = some v → r.2.f y = some v) ∧ (∀ y, y ∈ r.2.completed ↔ y = x ∨ y ∈ st.completed) ∧
      (x ∉ st.completed → (∃ T, st.cache (T, x) = none) → r.2.Full x) := by
  simp only [lazyComplete, StateT.run_bind, StateT.run_get, pure_bind, support_bind, Set.mem_iUnion] at hr
  obtain ⟨⟨value, s1⟩, h1, hr⟩ := hr
  obtain ⟨h1a, h1b⟩ := lazyValue_spec _ _ _ h1
  simp only at h1a
  subst h1a
  simp only at hr h1b
  have hf1 : ∀ y v, st.f y = some v → Function.update st.f x (some value) y = some v := fun y v hy => by
    by_cases hyx : y = x
    · subst hyx; rw [h1b v hy]; simp
    · rw [Function.update_of_ne hyx, hy]
  by_cases hx : x ∈ st.completed
  · simp only [hx, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ => rfl, hf1, fun y => ⟨Or.inr, fun h => h.elim (· ▸ hx) id⟩,
      fun h => absurd hx h⟩
  simp only [hx, ↓reduceIte] at hr
  split at hr
  · next hfind =>
    simp only [StateT.run_modify, mem_support_pure_iff] at hr
    subst hr
    refine ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ => rfl, hf1, fun y => List.mem_cons, fun _ ⟨T, hT⟩ => ?_⟩
    have := List.find?_eq_none.mp hfind T (Finset.mem_toList.mpr (Finset.mem_univ T))
    simp [hT] at this
  · next slack hfind =>
    have hslack : st.cache (slack, x) = none := by simpa using List.find?_some hfind
    have hmem : slack ∈ C.terms := List.mem_of_find?_eq_some hfind
    simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_modify, support_bind, Set.mem_iUnion,
      mem_support_pure_iff] at hr
    obtain ⟨⟨others, s2⟩, h2, _, ⟨rest, -, rfl⟩, _, rfl, rfl⟩ := hr
    dsimp only
    obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := mapM_slots_spec x _ _ _ h2
    simp only at h2a h2b h2c h2d h2e
    rw [h2a]
    have hcache : ∀ k v, st.cache k = some v →
        Function.update s2.cache (slack, x) (some (programmed (others.foldl Tsig.xor value) rest)) k = some v :=
      fun k v hk => by
        have hk' : k ≠ (slack, x) := by rintro rfl; simp [hslack] at hk
        rw [Function.update_of_ne hk', h2b k v hk]
    refine ⟨rfl, rfl, rfl, hcache, fun k hk => ?_, hf1, fun y => List.mem_cons, fun _ _ => ⟨fun T => ?_, ?_⟩⟩
    · have hk' : k ≠ (slack, x) := by rintro rfl; exact hk rfl
      rw [Function.update_of_ne hk', h2c k (Or.inl hk)]
    · by_cases hT : T = slack
      · subst hT; simp
      · dsimp only
        rw [Function.update_of_ne (by simpa using hT)]
        exact h2d T (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ T), by simpa using hT⟩)
    · simp only [Function.update_self]
      rw [termSum, foldl_xor_split _ slack C.terms (Finset.nodup_toList _) hmem]
      simp only [Function.update_self, Option.getD_some]
      have hmap : ((C.terms.filter (· ≠ slack)).map fun T => lowHalf ((Function.update s2.cache (slack, x)
          (some (programmed (others.foldl Tsig.xor value) rest)) (T, x)).getD 0)) = others := by
        rw [h2e]
        refine List.map_congr_left fun T hT => ?_
        rw [Function.update_of_ne (by simpa using (List.mem_filter.mp hT).2)]
      rw [hmap, foldl_xor _ value, lowHalf_programmed _ rest, digest_xor_cancel]

open Classical in
/-- The sweep of a corruption completes each point of `l` that is exposed. -/
theorem sweep_spec (log : Log C) : ∀ (l : List Point) (st : LazyState C) (r : Unit × LazyState C),
    r ∈ support ((l.forM fun x => if log.Exposed x then lazyComplete x else pure ()).run st) →
    r.2.master = st.master ∧ r.2.table = st.table ∧ r.2.points = st.points ∧
      (∀ k v, st.cache k = some v → r.2.cache k = some v) ∧
      (∀ k, (k.2 ∉ l ∨ ¬log.Exposed k.2) → r.2.cache k = st.cache k) ∧
      (∀ y v, st.f y = some v → r.2.f y = some v) ∧
      (∀ y, y ∈ r.2.completed ↔ (y ∈ l ∧ log.Exposed y) ∨ y ∈ st.completed) ∧
      (∀ y ∈ l, log.Exposed y → y ∉ st.completed → (∃ T, st.cache (T, y) = none) → r.2.Full y)
  | [], st, r, hr => by
    simp only [List.forM, StateT.run_pure, mem_support_pure_iff] at hr
    subst hr
    simp
  | a :: l, st, r, hr => by
    simp only [List.forM, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
    obtain ⟨s1, h1, hr⟩ := hr
    obtain ⟨hra, hrb, hrc, hrd, hre, hrf, hrg, hrh⟩ := sweep_spec log l s1.2 r hr
    -- The first step, as a completion of `a` or as no change.
    have hstep : s1.2.master = st.master ∧ s1.2.table = st.table ∧ s1.2.points = st.points ∧
        (∀ k v, st.cache k = some v → s1.2.cache k = some v) ∧
        (∀ k, (k.2 ≠ a ∨ ¬log.Exposed a) → s1.2.cache k = st.cache k) ∧
        (∀ y v, st.f y = some v → s1.2.f y = some v) ∧
        (∀ y, y ∈ s1.2.completed ↔ (y = a ∧ log.Exposed a) ∨ y ∈ st.completed) ∧
        (log.Exposed a → a ∉ st.completed → (∃ T, st.cache (T, a) = none) → s1.2.Full a) := by
      by_cases ha : log.Exposed a
      · simp only [ha, ↓reduceIte] at h1
        obtain ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h⟩ := complete_spec a st s1 h1
        exact ⟨h1a, h1b, h1c, h1d, fun k hk => h1e k (hk.resolve_right (not_not.mpr ha)), h1f,
          fun y => by simp [h1g, ha], fun _ => h1h⟩
      · simp only [ha, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at h1
        subst h1
        exact ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ h => h, fun y => by simp [ha],
          fun h => absurd h ha⟩
    obtain ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h⟩ := hstep
    refine ⟨hra.trans h1a, hrb.trans h1b, hrc.trans h1c, fun k v hk => hrd k v (h1d k v hk), fun k hk => ?_,
      fun y v hy => hrf y v (h1f y v hy), fun y => ?_, fun y hy hexp hy' hfree => ?_⟩
    · have hk1 : k.2 ≠ a ∨ ¬log.Exposed a := by
        rcases hk with hk | hk
        · exact Or.inl fun h => hk (h ▸ List.mem_cons_self)
        · by_cases h : k.2 = a
          · exact Or.inr (h ▸ hk)
          · exact Or.inl h
      rw [hre k (hk.imp (fun h h' => h (List.mem_cons_of_mem _ h')) id), h1e k hk1]
    · rw [hrg, h1g, List.mem_cons]
      by_cases hya : y = a
      · subst hya
        tauto
      · simp [hya]
    · by_cases hya : y = a
      · subst hya
        exact (h1h hexp hy' hfree).mono hrd hrf
      · have hyl : y ∈ l := (List.mem_cons.mp hy).resolve_left hya
        refine hrh y hyl hexp (fun h => ?_) ?_
        · rcases (h1g y).mp h with ⟨h, -⟩ | h
          · exact hya h
          · exact hy' h
        · obtain ⟨T, hT⟩ := hfree
          exact ⟨T, by rw [h1e (T, y) (Or.inl hya), hT]⟩

/-- A term slot of a hash input has that input as the PRF input of its seed and its point. -/
theorem slotOf_some {seeds : C.Term → Seed} {input : HashInput} {slot : C.Term × Point}
    (h : slotOf seeds input = some slot) : listEquivByteArray.symm (Tsig.prfInput (seeds slot.1) slot.2) = input := by
  unfold slotOf at h
  split at h
  · next h' =>
    cases h
    exact h'.choose_spec
  · cases h

/-- A tagged read of the lazy world reads the lazy table of the term slots or the table of the other
inputs. -/
theorem read_spec (input : HashInput) (st : LazyState C) (r : HashOutput × LazyState C)
    (hr : r ∈ support (StateT.run (σ := LazyState C) ((lazyWorld C).read input) st)) :
    (slotOf st.master.seeds input = none ∧ r.2 = { st with table := r.2.table }) ∨
      ∃ slot, slotOf st.master.seeds input = some slot ∧
        r.2 = { st with cache := Function.update st.cache slot (some r.1) } ∧
        ∀ v, st.cache slot = some v → r.1 = v := by
  simp only [lazyWorld, StateT.run_mk] at hr
  split at hr
  · next slot hslot => exact Or.inr ⟨slot, hslot, lazySlot_spec slot st r hr⟩
  · next hslot =>
    simp only [support_map] at hr
    obtain ⟨r', -, rfl⟩ := hr
    exact Or.inl ⟨hslot, rfl⟩

/-- A mask input writes only the table of the other inputs. -/
theorem read_mask_spec (key : Seed) (x : Point) (message : Message) (J : C.Quorum) (st : LazyState C)
    (r : HashOutput × LazyState C)
    (hr : r ∈ support (StateT.run (σ := LazyState C)
      ((lazyWorld C).read (listEquivByteArray.symm (Tsig.maskInput key x message J))) st)) :
    r.2 = { st with table := r.2.table } := by
  rcases read_spec _ st r hr with ⟨-, h⟩ | ⟨slot, hslot, -, -⟩
  · exact h
  · rw [slotOf_mask] at hslot
    cases hslot

/-- A mask of a share keeps each relation that holds for a change of the table of the other
inputs. -/
theorem keeps_mask {P : LazyState C → Prop} {R : LazyState C → LazyState C → Prop}
    (h : ∀ s s' : LazyState C, s' = { s with table := s'.table } → P s → P s' ∧ R s s')
    (key : Seed) (x : Point) (message : Message) (J : C.Quorum) :
    Keeps P R ((lazyWorld C).hash.mask key x message J) := by
  refine Keeps.map (Keeps.map (α := HashOutput) (β := Vector UInt8 32) ?_ _) _
  intro s hs r hr
  exact h s r.2 (read_mask_spec key x message J s r hr) hs

end ThresholdLeanXmss.Tprf

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadHonest

/-!
# Hits and the byte-world flag

From a state with no used keys and empty hidden stream cells, linked stream calls let the
hidden-cell hit probability bound the byte-world flag probability.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- A call whose stream has a name of `Hid` and the key `val` of its name. Each byte call and each
coin is allowed. -/
def StreamLinked (Hid : KeyName C → Prop) (val : KeyName C → Seed) :
    (unifSpec + StreamWorld HashSpec C).Domain → Prop
  | .inr (.inr x) => Hid x.1.1 ∧ x.1.2 = val x.1.1
  | _ => True

/-- A byte call at the stream cell of the key of a name of `Hid`. -/
def hitBool (Hid : KeyName C → Prop) (val : KeyName C → Seed) :
    (unifSpec + StreamWorld HashSpec C).Domain → Bool
  | .inr (.inl x) => decide (∃ n, Hid n ∧ x = streamCell (C := C) (val n))
  | _ => false

/-- **Hit flag handler**. A byte query at the stream cell of a hidden key raises a flag
alongside the byte-world state. -/
def hitImpl (aes : Aes) (Hid : KeyName C → Prop) (val : KeyName C → Seed) :
    QueryImpl (unifSpec + StreamWorld HashSpec C) (StateT (KeyState C × Bool) ProbComp) := fun t =>
  StateT.mk fun st => (fun r => (r.1, (r.2, st.2 || hitBool Hid val t))) <$>
    (byteKeyImpl aes t).run st.1

/-- **Linked state with a hit flag**. Used keys agree with their names. Until a hit, every
cached hidden stream cell belongs to a used key and the byte-world flag stays clear. -/
structure GhostLinked (Hid : KeyName C → Prop) (val : KeyName C → Seed) (st : KeyState C × Bool) :
    Prop where
  used : ∀ k n, st.1.used k = some n → Hid n ∧ k = val n
  cell : st.2 = false → ∀ n, Hid n → st.1.hash (streamCell (C := C) (val n)) ≠ none →
    st.1.used (val n) ≠ none
  good : st.2 = false → st.1.bad = false

section Ghost

variable (aes : Aes) (Hid : KeyName C → Prop) (val : KeyName C → Seed)

/-- The world with the ghost flag has the result and the state of the byte world. -/
private theorem simulateQ_hitImpl_proj {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (s : KeyState C) (g : Bool) :
    (fun w => (w.1, w.2.1)) <$> (simulateQ (hitImpl aes Hid val) oa).run (s, g) =
      (simulateQ (byteKeyImpl (C := C) aes) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s g with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind, hitImpl, StateT.run_mk, bind_map_left]
    exact bind_congr fun r => ih r.1 r.2 _

/-- One step of the world with the ghost flag keeps `GhostLinked`. -/
private theorem hitImpl_ghostLinked (hinj : ∀ n n', Hid n → Hid n' → val n = val n' → n = n')
    (t : (unifSpec + StreamWorld HashSpec C).Domain) (ht : StreamLinked Hid val t)
    (st : KeyState C × Bool) (hs : GhostLinked Hid val st) (z)
    (hz : z ∈ support ((hitImpl aes Hid val t).run st)) : GhostLinked Hid val z.2 := by
  obtain ⟨s, g⟩ := st
  simp only [hitImpl, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  rcases t with n | x | x
  · simp only [byteKeyImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hu
    obtain ⟨_, -, rfl⟩ := hu
    simp only [hitBool, Bool.or_false]
    exact hs
  · simp only [byteKeyImpl, keyHashStep, StateT.run_mk, support_map, Set.mem_image] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    refine ⟨hs.used, fun hg n hn hc => ?_, fun hg => ?_⟩
    · simp only [hitBool, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hg
      rcases randomOracle_run_new x s.hash r hr _ hc with e | e
      · exact (hg.2 ⟨n, hn, e.symm⟩).elim
      · exact hs.cell hg.1 n hn e
    · simp only [hitBool, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hg
      have hcell : ¬ s.UsedCell x := fun ⟨k, hk, e⟩ => by
        obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hk
        obtain ⟨hn', rfl⟩ := hs.used k n hn
        exact hg.2 ⟨n, hn', e⟩
      show (s.bad || decide (s.UsedCell x)) = false
      rw [hs.good hg.1, decide_eq_false hcell]
      rfl
  · obtain ⟨⟨name, k⟩, pos⟩ := x
    obtain ⟨hname, hk⟩ := ht
    simp only at hname hk
    simp only [byteKeyImpl, StateT.run_mk, support_map, Set.mem_image] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    simp only [hitBool, Bool.or_false]
    have hused : ∀ k' n', markUsed s.used k name k' = some n' → Hid n' ∧ k' = val n' := by
      intro k' n' hn'
      by_cases hu : s.used k = none
      · rw [markUsed_of_none name hu] at hn'
        by_cases e : k' = k
        · subst e
          rw [Function.update_self] at hn'
          cases hn'
          exact ⟨hname, hk⟩
        · rw [Function.update_of_ne e] at hn'
          exact hs.used k' n' hn'
      · rw [markUsed_of_ne_none name hu] at hn'
        exact hs.used k' n' hn'
    have hkeep : ∀ k', s.used k' ≠ none → markUsed s.used k name k' ≠ none := by
      intro k' hk'
      unfold markUsed
      split_ifs with hu'
      · by_cases e : k' = k
        · subst e
          simp
        · rwa [Function.update_of_ne e]
      · exact hk'
    have hself : markUsed s.used k name k ≠ none := by
      unfold markUsed
      split_ifs with hu
      · simp
      · exact hu
    refine ⟨hused, fun hg n hn hc => ?_, fun hg => ?_⟩
    · rcases randomOracle_run_new _ s.hash r hr _ hc with e | e
      · have e' : val n = k := streamCell_injective e
        rw [e']
        exact hself
      · exact hkeep _ (hs.cell hg n hn e)
    · have hrisk : ¬ s.StreamRisk name k := by
        rintro (⟨hu, hc⟩ | ⟨n', hn', hne⟩)
        · rw [hk] at hu hc
          exact hs.cell hg name hname hc hu
        · obtain ⟨hn'H, hkn'⟩ := hs.used k n' hn'
          exact hne (hinj n' name hn'H hname (hkn'.symm.trans hk))
      show (s.bad || decide (s.StreamRisk name k)) = false
      rw [hs.good hg, decide_eq_false hrisk]
      rfl

/-- A computation whose streams are linked keeps `GhostLinked` on each path of the world with the
ghost flag. -/
private theorem simulateQ_hitImpl_ghostLinked (hinj : ∀ n n', Hid n → Hid n' → val n = val n' → n = n')
    {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : Reach (StreamLinked Hid val) (fun _ => True) oa) (st : KeyState C × Bool)
    (hs : GhostLinked Hid val st) :
    ∀ z ∈ support ((simulateQ (hitImpl aes Hid val) oa).run st), GhostLinked Hid val z.2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs
  | query_bind t k ih =>
    intro z hz
    obtain ⟨ht, hk⟩ : StreamLinked Hid val t ∧ ∀ u, Reach (StreamLinked Hid val) (fun _ => True)
      (k u) := h
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, hu, hz⟩ := hz
    exact ih u.1 (hk u.1) u.2 (hitImpl_ghostLinked aes Hid val hinj t ht st hs u hu) z hz

/-- From empty hidden stream cells and no used keys, linked streams make the probability of the
byte-world flag at most the hit probability. -/
theorem bad_le_hit (hinj : ∀ n n', Hid n → Hid n' → val n = val n' → n = n') {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : Reach (StreamLinked Hid val) (fun _ => True) oa) (s : KeyState C)
    (hu : ∀ k, s.used k = none) (hc : ∀ n, Hid n → s.hash (streamCell (C := C) (val n)) = none)
    (hb : s.bad = false) :
    Pr{let z ← (simulateQ (byteKeyImpl aes) oa).run s}[z.2.bad = true] ≤
      Pr{let w ← (simulateQ (hitImpl aes Hid val) oa).run (s, false)}[w.2.2 = true] := by
  have e := congrArg (fun m => Pr{let z ← m}[z.2.bad = true])
    (simulateQ_hitImpl_proj aes Hid val oa s false)
  simp only [prEvent_map] at e
  rw [← e]
  refine prEvent_mono_of_support _ _ _ fun w hw hbad => ?_
  have hs : GhostLinked Hid val (s, false) :=
    ⟨fun k n h' => (by rw [hu k] at h'; cases h'), fun _ n hn hc' => (hc' (hc n hn)).elim,
      fun _ => hb⟩
  have hw' := simulateQ_hitImpl_ghostLinked aes Hid val hinj oa h _ hs w hw
  by_contra hg
  have hg' : w.2.2 = false := by simpa using hg
  rw [hw'.good hg'] at hbad
  cases hbad

end Ghost

/-! ## Two phases -/

section Phases

variable (aes : Aes)

private theorem byteKeyImpl_noStream (t : (unifSpec + StreamWorld HashSpec C).Domain) (ht : NoStreamQuery t)
    (s : KeyState C) (hu : ∀ k, s.used k = none) (hb : s.bad = false) (z)
    (hz : z ∈ support ((byteKeyImpl (C := C) aes t).run s)) :
    (∀ k, z.2.used k = none) ∧ z.2.bad = false := by
  rcases t with n | x | x
  · simp only [byteKeyImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨hu, hb⟩
  · simp only [byteKeyImpl, keyHashStep, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    have hcell : ¬ s.UsedCell x := fun ⟨k, hk', _⟩ => hk' (hu k)
    refine ⟨hu, ?_⟩
    show (s.bad || decide (s.UsedCell x)) = false
    rw [hb, decide_eq_false hcell]
    rfl
  · exact ht.elim

/-- A computation with no stream keeps each key unused and the flag down. -/
theorem simulateQ_byteKeyImpl_noStream {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : Reach NoStreamQuery (fun _ => True) oa) (s : KeyState C) (hu : ∀ k, s.used k = none)
    (hb : s.bad = false) :
    ∀ z ∈ support ((simulateQ (byteKeyImpl (C := C) aes) oa).run s),
      (∀ k, z.2.used k = none) ∧ z.2.bad = false := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hu, hb⟩
  | query_bind t k ih =>
    intro z hz
    obtain ⟨ht, hk⟩ : NoStreamQuery t ∧ ∀ u, Reach NoStreamQuery (fun _ => True) (k u) := h
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, hu', hz⟩ := hz
    have hstep := byteKeyImpl_noStream aes t ht s hu hb u hu'
    exact ih u.1 (hk u.1) u.2 hstep.1 hstep.2 z hz

end Phases

end ThresholdLeanXmss.Mpc

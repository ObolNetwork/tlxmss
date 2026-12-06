module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.StreamKeys
public import ThresholdLeanXmssDkg.Proofs.Mpc.RunWindow

/-!
# Linked keys in the byte world

Distinct hidden names have distinct keys under an injective table. If byte calls avoid stream
cells and streams use their assigned keys, the flag stays clear from a linked state.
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

/-- A stream cell fixes its key. -/
theorem streamCell_injective : Function.Injective (streamCell (C := C)) := fun a b h => by
  have h' : (streamKeyInput a).data.toList = (streamKeyInput b).data.toList := h
  have e : streamKeyInput a = streamKeyInput b := by
    cases ha : streamKeyInput a
    cases hb : streamKeyInput b
    rw [ha, hb] at h'
    simp only at h'
    rw [Array.toList_inj] at h'
    rw [h']
  exact streamKeyInput_injective e

/-- **Linked-key query**. Coins are unrestricted, byte calls avoid stream cells and each stream
uses the assigned key of an allowed hidden name. -/
def KeyQuery (Hid : KeyName C → Prop) (val : KeyName C → Seed) :
    (unifSpec + StreamWorld HashSpec C).Domain → Prop
  | .inl _ => True
  | .inr (.inl x) => ∀ k, x ≠ streamCell (C := C) k
  | .inr (.inr x) => Hid x.1.1 ∧ x.1.2 = val x.1.1

/-- **Linked state**. Used keys agree with their names, every cached stream cell belongs to a
used key and the flag is clear. -/
structure KeyState.Linked (Hid : KeyName C → Prop) (val : KeyName C → Seed) (s : KeyState C) :
    Prop where
  used : ∀ k n, s.used k = some n → Hid n ∧ k = val n
  cell : ∀ k, s.hash (streamCell (C := C) k) ≠ none → s.used k ≠ none
  good : s.bad = false

/-- A new answer of the lazy oracle adds only the asked cell. -/
theorem randomOracle_run_new {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] (x : ι) (c : spec.QueryCache)
    (z : spec.Range x × spec.QueryCache) (hz : z ∈ support ((spec.randomOracle x).run c)) (y : ι)
    (hy : z.2 y ≠ none) : y = x ∨ c y ≠ none := by
  rw [randomOracle.run_eq] at hz
  cases h : c x with
  | some u =>
    rw [h] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inr hy
  | none =>
    rw [h] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr (by rwa [QueryCache.cacheQuery_of_ne _ _ hyx] at hy)

section Step

variable (aes : Aes) (Hid : KeyName C → Prop) (val : KeyName C → Seed)

/-- One step of the byte world keeps linked keys. -/
private theorem byteKeyImpl_linked (hinj : ∀ n n', Hid n → Hid n' → val n = val n' → n = n')
    (t : (unifSpec + StreamWorld HashSpec C).Domain) (ht : KeyQuery Hid val t) (s : KeyState C)
    (hs : s.Linked Hid val) (z) (hz : z ∈ support ((byteKeyImpl (C := C) aes t).run s)) :
    z.2.Linked Hid val := by
  rcases t with n | x | x
  · simp only [byteKeyImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hs
  · simp only [byteKeyImpl, keyHashStep, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have hcell : ¬ s.UsedCell x := fun ⟨k, _, e⟩ => ht k e
    refine ⟨hs.used, fun k hk => ?_, ?_⟩
    · rcases randomOracle_run_new x s.hash r hr _ hk with e | e
      · exact (ht k e.symm).elim
      · exact hs.cell k e
    · simp only [hs.good, hcell, decide_false, Bool.or_false]
  · obtain ⟨⟨name, k⟩, pos⟩ := x
    obtain ⟨hname, hk⟩ := ht
    simp only at hname hk
    simp only [byteKeyImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have hrisk : ¬ s.StreamRisk name k := by
      rintro (⟨hu, hc⟩ | ⟨n', hn', hne⟩)
      · exact hs.cell k hc hu
      · obtain ⟨hn'H, hkn'⟩ := hs.used k n' hn'
        exact hne (hinj n' name hn'H hname (hkn'.symm.trans hk))
    refine ⟨fun k' n' hn' => ?_, fun k' hk' => ?_, ?_⟩
    · dsimp only at hn'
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
    · dsimp only at hk' ⊢
      rcases randomOracle_run_new _ s.hash r hr _ hk' with e | e
      · have e' : k' = k := streamCell_injective e
        subst e'
        unfold markUsed
        split_ifs with hu
        · simp
        · exact hu
      · have hu := hs.cell k' e
        unfold markUsed
        split_ifs with hu'
        · by_cases e'' : k' = k
          · subst e''
            simp
          · rwa [Function.update_of_ne e'']
        · exact hu
    · simp only [hs.good, hrisk, decide_false, Bool.or_false]

/-- Linked-key queries preserve a linked state on every execution path when the key table is
injective on hidden names. -/
theorem simulateQ_byteKeyImpl_linked (hinj : ∀ n n', Hid n → Hid n' → val n = val n' → n = n')
    {α : Type} {Q : α → Prop} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : Reach (KeyQuery Hid val) Q oa) (s : KeyState C) (hs : s.Linked Hid val) :
    ∀ z ∈ support ((simulateQ (byteKeyImpl (C := C) aes) oa).run s), z.2.Linked Hid val ∧ Q z.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, h⟩
  | query_bind t k ih =>
    intro z hz
    obtain ⟨ht, hk⟩ : KeyQuery Hid val t ∧ ∀ u, Reach (KeyQuery Hid val) Q (k u) := h
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, hu, hz⟩ := hz
    exact ih u.1 (hk u.1) u.2 (byteKeyImpl_linked aes Hid val hinj t ht s hs u hu) z hz

end Step

end ThresholdLeanXmss.Mpc

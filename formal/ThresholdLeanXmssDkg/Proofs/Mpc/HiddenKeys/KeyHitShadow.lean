module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitMain
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadGame

/-!
# Placeholder substitution for committed keys

Substitution fixes seed-generation keys that avoid placeholders and replaces placeholders in the
dealt keys with the corresponding fresh values.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- The placeholder map fixes each key that is no placeholder. -/
theorem placeMap_of_ne {p v : KeyName C → Seed} {names : Finset (KeyName C)} {k : Seed}
    (h : ∀ n ∈ names, p n ≠ k) : placeMap p v names k = k := by
  have hk : placeName p names k = none := by
    unfold placeName
    rw [dite_eq_right_iff]
    rintro ⟨n, hn, e⟩
    exact (h n hn e).elim
  simp only [placeMap, hk]

/-- The placeholder map takes the placeholder of a name to the value of the name. -/
theorem placeMap_p {p v : KeyName C → Seed} {names : Finset (KeyName C)}
    (hp : ∀ n ∈ names, ∀ n' ∈ names, p n = p n' → n = n') {n : KeyName C} (hn : n ∈ names) :
    placeMap p v names (p n) = v n := by
  simp only [placeMap, placeName_p hp hn]

/-- A map that fixes each key of each operator fixes the keys. -/
theorem map_relabelKeys_of_fix (σ : Seed → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (h : ∀ i k, keys i = some k → (∀ T, σ (k.seed T) = k.seed T) ∧
      ∀ j, σ (k.pairKey j) = k.pairKey j) :
    (fun i => (keys i).map (relabelKeys σ)) = keys := by
  funext i
  cases hk : keys i with
  | none => rfl
  | some k => rw [Option.map_some, relabelKeys_of_fix σ k (h i k hk).1 (h i k hk).2]

/-- The placeholder map fixes the kept keys of the seed generation, when no placeholder is one of
their keys. -/
theorem committed_placeMap {S : Type} (names : Finset (KeyName C)) (p v : KeyName C → Seed)
    (x : S × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hfix : ∀ i k, x.2.1 i = some k → ∀ n ∈ names, (∀ T, p n ≠ k.seed T) ∧
      ∀ j, p n ≠ k.pairKey j) :
    (fun i => (committed x.2.2 x.2.1 i).map (relabelKeys (placeMap p v names))) =
      committed x.2.2 x.2.1 := by
  funext i
  rw [← committed_map, map_relabelKeys_of_fix _ x.2.1 fun i k hk =>
    ⟨fun T => placeMap_of_ne fun n hn => (hfix i k hk n hn).1 T,
      fun j => placeMap_of_ne fun n hn => (hfix i k hk n hn).2 j⟩]

/-- The placeholder map takes the kept dealt keys on the placeholders to the kept dealt keys on
the fresh values, when `names` has each term and each pair, the placeholders differ on `names`, and
no placeholder is a key of the seed generation. -/
theorem committed_dealtOf_placeMap (D : Coalition C) {S : Type} (names : Finset (KeyName C))
    (p v : KeyName C → Seed) (x : S × (C.Party → Option (Tsig.Keys C)) × Bool)
    (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (hp : ∀ n ∈ names, ∀ n' ∈ names, p n = p n' → n = n')
    (hterm : ∀ T, KeyName.term T ∈ names) (hpair : ∀ q, KeyName.pair q ∈ names)
    (hvterm : ∀ T, v (.term T) = fresh T) (hvpair : ∀ q, v (.pair q) = pairs q)
    (hfix : ∀ i k, x.2.1 i = some k → ∀ n ∈ names, (∀ T, p n ≠ k.seed T) ∧
      ∀ j, p n ≠ k.pairKey j) :
    (fun i => (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) i).map
        (relabelKeys (placeMap p v names))) =
      committed x.2.2 (dealtOf D (x, fresh, pairs)) := by
  funext i
  rw [← committed_map]
  congr 1
  funext i
  unfold dealtOf
  cases hk : x.2.1 i with
  | none => rfl
  | some k =>
    have hT : (fun T => placeMap p v names (p (.term T))) = fresh :=
      funext fun T => (placeMap_p hp (hterm T)).trans (hvterm T)
    have hP : (fun q => placeMap p v names (p (.pair q))) = pairs :=
      funext fun q => (placeMap_p hp (hpair q)).trans (hvpair q)
    simp only [Option.map_some, relabelKeys_hiddenKeys,
      relabelKeys_of_fix _ k (fun T => placeMap_of_ne fun n hn => (hfix i k hk n hn).1 T)
        (fun j => placeMap_of_ne fun n hn => (hfix i k hk n hn).2 j), hT, hP]

end ThresholdLeanXmss.Mpc

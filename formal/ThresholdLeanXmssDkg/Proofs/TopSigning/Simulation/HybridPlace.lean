module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.HybridNamed
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitPlace

/-!
# Placeholders for hidden keys

Within the quorum encoding limit, the hidden names have distinct placeholders outside the open
keys and the zero seed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss

attribute [local instance] Classical.propDecidable

variable {C : Committee} (D : Coalition C)

/-- **A placeholder table** assigns distinct values to hidden names and avoids every open value
and the zero seed. -/
def TopPlaceholders (w : SeedPriv C) (u : {n : KeyName C // Hidden D n} → Seed) : Prop :=
  Function.Injective u ∧ (∀ n, u n ∉ openValues D w) ∧ ∀ n, u n ≠ zeroSeed

/-- Within the quorum encoding limit, there are enough unused seeds to assign distinct
placeholders. -/
theorem exists_topPlaceholders (hn : C.n ≤ 32) (w : SeedPriv C) : ∃ u, TopPlaceholders D w u := by
  let R : Finset Seed := insert zeroSeed (Finset.univ.image (privVal w))
  have hroom : R.card + Fintype.card (KeyName C) ≤ 2 ^ 256 := by
    have h1 : R.card ≤ Fintype.card (KeyName C) + 1 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans_eq Finset.card_univ) 1)
    have h2 := card_keyName_le (C := C)
    have hT : Fintype.card C.Term ≤ 2 ^ 32 :=
      card_term_le_pow.trans (Nat.pow_le_pow_right (by norm_num) hn)
    have h4 : C.n * C.n ≤ 32 * 32 := Nat.mul_le_mul hn hn
    omega
  obtain ⟨p, hinj, hR⟩ := exists_injective_avoid R hroom
  refine ⟨fun n => p n.1, fun a b h => Subtype.ext (hinj h), fun n ⟨m, _, _, e⟩ => hR n.1 ?_,
    fun n e => hR n.1 ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨m, Finset.mem_univ _, e⟩)
  · have e' : p n.1 = zeroSeed := e
    rw [e']
    exact Finset.mem_insert_self _ _

variable (u : {n : KeyName C // Hidden D n} → Seed) (v : SeedPriv C)

/-- Replacing placeholders leaves any seed outside the placeholder table unchanged. -/
theorem topPlaceMap_of_forall_ne {k : Seed} (hk : ∀ n, u n ≠ k) : topPlaceMap D u v k = k := by
  have hne : ¬ ∃ n, u n = k := fun ⟨n, e⟩ => hk n e
  have h : topPlaceName D u k = none := by
    unfold topPlaceName
    simp only [hne, ↓reduceDIte]
  unfold topPlaceMap
  rw [h]

private theorem topPlaceMap_place (hu : Function.Injective u) (n : {n : KeyName C // Hidden D n}) :
    topPlaceMap D u v (u n) = privVal v n.1 := by
  have hex : ∃ m, u m = u n := ⟨n, rfl⟩
  have h : topPlaceName D u (u n) = some n := by
    unfold topPlaceName
    simp only [hex, ↓reduceDIte]
    exact congrArg some (hu hex.choose_spec)
  unfold topPlaceMap
  rw [h]

/-- The private values of the placeholders, with `zeroSeed` at each other name. -/
def placePriv : SeedPriv C :=
  ⟨fun _ _ => zeroSeed, fun T => if h : Hidden D (.term T) then u ⟨.term T, h⟩ else zeroSeed,
    fun p => if h : Hidden D (.pair p) then u ⟨.pair p, h⟩ else zeroSeed⟩

variable {D u} {w : SeedPriv C}

/-- Replacing term placeholders in the merged keys gives the corresponding private term seeds.
-/
theorem topPlaceMap_mergePriv_term (hu : TopPlaceholders D w u) (T : C.Term) :
    topPlaceMap D u v ((mergePriv D w (placePriv D u)).term T) = (mergePriv D w v).term T := by
  by_cases h : Hidden D (.term T)
  · simp only [mergePriv, placePriv, h, ↓reduceIte, ↓reduceDIte]
    exact topPlaceMap_place D u v hu.1 ⟨.term T, h⟩
  · simp only [mergePriv, h, ↓reduceIte]
    exact topPlaceMap_of_forall_ne D u v fun n e =>
      hu.2.1 n ⟨.term T, (fun e' => by cases e'), h, e.symm⟩

/-- Replacing pair placeholders in the merged keys gives the corresponding private pair keys. -/
theorem topPlaceMap_mergePriv_pair (hu : TopPlaceholders D w u) (p : C.Pair) :
    topPlaceMap D u v ((mergePriv D w (placePriv D u)).pair p) = (mergePriv D w v).pair p := by
  by_cases h : Hidden D (.pair p)
  · simp only [mergePriv, placePriv, h, ↓reduceIte, ↓reduceDIte]
    exact topPlaceMap_place D u v hu.1 ⟨.pair p, h⟩
  · simp only [mergePriv, h, ↓reduceIte]
    exact topPlaceMap_of_forall_ne D u v fun n e =>
      hu.2.1 n ⟨.pair p, (fun e' => by cases e'), h, e.symm⟩

/-- The top tree on the placeholders with the hash calls after the map of the placeholders is the
top tree on the merged keys. -/
theorem topTree_placePriv (hu : TopPlaceholders D w u) (publicParam : PublicParam) :
    Tsig.topTree (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) publicParam
        (mergePriv D w (placePriv D u)).term =
      Tsig.topTree (Tsig.romHash C) publicParam (mergePriv D w v).term := by
  rw [topTree_relabelTsig]
  congr 1
  funext T
  exact topPlaceMap_mergePriv_term v hu T

/-- A hit of the dealer on the merged keys is a hidden input `topEnc D v x`. -/
theorem exists_topEnc_of_isHiddenInput (publicParam : PublicParam) (top : Tsig.TopTree)
    {t : EthLib.Cryptography.HashSig.HashInput}
    (ht : IsHiddenInput D ⟨publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩ t) :
    ∃ x, topEnc D v x = t := by
  rcases ht with ⟨T, hT, x, rfl⟩ | ⟨p, hp1, hp2, x, message, J, rfl⟩
  · have h : Hidden D (.term T) := fun ⟨j, hj, hjT⟩ => hT j hj hjT
    refine ⟨⟨⟨.term T, h⟩, .inl x⟩, ?_⟩
    simp only [topEnc, keyCell, privVal, mergePriv, h, ↓reduceIte]
  · have h : Hidden D (.pair p) := ⟨hp1, hp2⟩
    refine ⟨⟨⟨.pair p, h⟩, .inr (x, message, J)⟩, ?_⟩
    simp only [topEnc, keyCell, privVal, mergePriv, h, ↓reduceIte]

end ThresholdLeanXmss.Dkg.TreeGeneration

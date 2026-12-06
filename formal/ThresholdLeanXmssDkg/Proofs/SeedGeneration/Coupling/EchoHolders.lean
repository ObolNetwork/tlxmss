module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoPrefix

/-!
# Hidden terms shared by honest operators

The coalition size determines how many distinct hidden term inputs can mark an echo comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
variable {C : Committee} (D : Coalition C)

/-- An empty coalition cannot cause an honest echo collision in the mixed views. -/
theorem noHit_empty (hD : D.1 = ∅) (V : C.Party → C.Party → Parts C)
    (own : C.Party → Parts C) (c : HashSpec.QueryCache) : ¬ Hit D (mixView D V own) c := by
  have e : mixView D V own = fun _ => own := by funext i j; simp [mixView, hD]
  rw [e]
  exact noHit_common _ _ _

/-- If the threshold is at most two, a term held by two distinct honest operators has no
corrupt holder. Their shared-key inputs therefore agree. -/
theorem noHit_small (ht : C.t ≤ 2) (V : C.Party → C.Party → Parts C)
    (own : C.Party → Parts C) (c : HashSpec.QueryCache) : ¬ Hit D (mixView D V own) c := by
  rintro ⟨i, hi, j, hj, hne, -⟩
  have hij : i ≠ j := fun he => hne (he ▸ rfl)
  apply hne
  unfold input
  rw [sharedTerms_comm j i]
  congr 1
  refine List.map_congr_left fun T hT => ?_
  obtain ⟨hiT, hjT⟩ := (of_decide_eq_true (List.mem_filter.1 hT).2 :
    i ∈ C.holders T ∧ j ∈ C.holders T)
  have hK : ¬ KnownTo D.1 T := by
    rintro ⟨k, hk, hkT⟩
    have hcard : (C.holders T).card = C.t := by
      rw [Committee.holders, Finset.card_compl, Fintype.card_fin, T.2]
      have := C.one_le_t
      unfold Committee.n
      omega
    have sub : {i, j, k} ⊆ C.holders T := Finset.insert_subset hiT (Finset.insert_subset hjT (Finset.singleton_subset_iff.2 hkT))
    have h := Finset.card_le_card sub
    rw [Finset.card_triple_eq_three_iff.2 ⟨hij, fun e => hi (e ▸ hk), fun e => hj (e ▸ hk)⟩,
      hcard] at h
    omega
  unfold termSeed
  rw [hidden_input D hK V own i, hidden_input D hK V own j]

/-- The number of distinct hidden terms used in an echo comparison, according to the coalition
size. -/
def markerCount := if D.1.card = C.t - 1 then 1 else 2

/-- With threshold at least three and no alias, distinct honest operators share enough hidden
terms with distinct derivation inputs for the comparison. -/
theorem markers (ht : 3 ≤ C.t) {i j : C.Party} (hi : i ∉ D.1) (hj : j ∉ D.1) (hij : i ≠ j)
    (V : C.Party → C.Party → Parts C) (own : C.Party → Parts C) (hN : ¬ Alias D own V) :
    ∃ M : List C.Term, M.length = markerCount D ∧
      (∀ T ∈ M, T ∈ sharedTerms i j ∧ ¬ KnownTo D.1 T) ∧
      (M.map (termInput (mixView D V own) i)).Nodup := by
  let B := (Finset.univ.erase i).erase j
  have hDB : D.1 ⊆ B := fun x hx => Finset.mem_erase.2 ⟨fun h => hj (h ▸ hx),
    Finset.mem_erase.2 ⟨fun h => hi (h ▸ hx), Finset.mem_univ _⟩⟩
  have hB : C.t - 1 < B.card := by
    rw [show B = (Finset.univ.erase i).erase j from rfl,
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    unfold Committee.n
    omega
  obtain ⟨S, hDS, hSB, hS⟩ := Finset.exists_subsuperset_card_eq hDB D.2 hB.le
  have good (X : Finset C.Party) (hd : D.1 ⊆ X) (hb : X ⊆ B) (hc : X.card = C.t-1) :
      (⟨X, hc⟩ : C.Term) ∈ sharedTerms i j ∧ ¬ KnownTo D.1 ⟨X, hc⟩ := by
    have hiX : i ∉ X := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hb h)).2).1 rfl
    have hjX : j ∉ X := fun h => (Finset.mem_erase.1 (hb h)).1 rfl
    refine ⟨by simp [sharedTerms, Committee.terms, Committee.holders, hiX, hjX], ?_⟩
    rintro ⟨k, hk, h⟩
    exact (Finset.mem_compl.1 h) (hd hk)
  let T : C.Term := ⟨S, hS⟩
  have gT := good S hDS hSB hS
  by_cases hd : D.1.card = C.t - 1
  · exact ⟨[T], by simp [markerCount, hd], by simpa using gT, by simp⟩
  obtain ⟨a, ha, haD⟩ := Finset.exists_of_ssubset (show D.1 ⊂ S from
    Finset.ssubset_iff_subset_ne.2 ⟨hDS, fun e => hd ((congrArg Finset.card e).trans hS)⟩)
  obtain ⟨b, hb, hbS⟩ := Finset.exists_of_ssubset (show S ⊂ B from
    Finset.ssubset_iff_subset_ne.2 ⟨hSB, fun e => by rw [← e, hS] at hB; omega⟩)
  let X := insert b (S.erase a)
  have hb' : b ∉ S.erase a := fun e => hbS (Finset.mem_of_mem_erase e)
  have hX : X.card = C.t - 1 := by
    rw [show X = insert b (S.erase a) from rfl, Finset.card_insert_of_notMem hb',
      Finset.card_erase_of_mem ha, hS]
    omega
  let U : C.Term := ⟨X, hX⟩
  have gU := good X (fun k hk => Finset.mem_insert_of_mem (Finset.mem_erase.2
    ⟨fun e => haD (e ▸ hk), hDS hk⟩)) (Finset.insert_subset hb (Finset.Subset.trans
      (Finset.erase_subset _ _) hSB)) hX
  have hTU : T ≠ U := by
    intro he
    have eq : S = X := congrArg Subtype.val he
    exact hbS (eq ▸ Finset.mem_insert_self b (S.erase a))
  have hne : termInput (mixView D V own) i T ≠ termInput (mixView D V own) i U := by
    rw [hidden_input D gT.2]
    exact fun h => hN ⟨T, U, hTU, gT.2, i, h⟩
  exact ⟨[T,U], by simp [markerCount, hd], by simpa using And.intro gT gU, by simp [hne]⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

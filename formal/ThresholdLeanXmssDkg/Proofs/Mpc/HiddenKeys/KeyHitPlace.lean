module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitShadow
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitCells
public import ThresholdLeanXmssDkg.Proofs.SeedCardinality

/-!
# Placeholder keys

The committee size bound leaves room for disjoint injective tables of placeholders outside the
held keys and the zero seed.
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

variable {C : Committee} {E : Type}

section

/-- Each term is a hidden name in the list. -/
theorem term_mem_hiddenNames (T : C.Term) : KeyName.term T ∈ (hiddenNames (C := C)).toFinset :=
  List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map.2 ⟨T, by simp [Committee.terms], rfl⟩))

/-- Each pair is a hidden name in the list. -/
theorem pair_mem_hiddenNames (q : C.Pair) : KeyName.pair q ∈ (hiddenNames (C := C)).toFinset :=
  List.mem_toFinset.2 (List.mem_append_right _ (List.mem_map.2 ⟨q, by simp, rfl⟩))

end

section

/-- An injective table that avoids a set `R` exists when `R` and the names fit into `Seed`. -/
theorem exists_injective_avoid (R : Finset Seed)
    (h : R.card + Fintype.card (KeyName C) ≤ 2 ^ 256) :
    ∃ p : KeyName C → Seed, Function.Injective p ∧ ∀ n, p n ∉ R := by
  have hcard : Fintype.card (KeyName C) ≤ Fintype.card {s : Seed // s ∉ R} := by
    have hs : Fintype.card Seed = 2 ^ 256 := by convert card_seed
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hs]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun n => (e n).1, fun a b hab => e.injective (Subtype.ext hab), fun n => (e n).2⟩

/-- The keys of the operators and `zeroSeed`. -/
def heldKeySet (keys : C.Party → Option (Tsig.Keys C)) : Finset Seed :=
  insert zeroSeed (Finset.univ.biUnion fun i => match keys i with
    | some k => Finset.univ.image k.seed ∪ Finset.univ.image k.pairKey
    | none => ∅)

/-- Each key of an operator is in `heldKeySet`. -/
theorem mem_heldKeySet {keys : C.Party → Option (Tsig.Keys C)} {i : C.Party} {k : Tsig.Keys C}
    (hk : keys i = some k) :
    (∀ T, k.seed T ∈ heldKeySet keys) ∧ ∀ j, k.pairKey j ∈ heldKeySet keys := by
  refine ⟨fun T => Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩),
    fun j => Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)⟩
  · simp only [hk]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ T))
  · simp only [hk]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Count the zero seed once, then allow each operator one seed per term and one pair key per
operator. -/
theorem card_heldKeySet_le (keys : C.Party → Option (Tsig.Keys C)) :
    (heldKeySet keys).card ≤ 1 + C.n * (Fintype.card C.Term + C.n) := by
  have hone : ∀ i, (match keys i with
      | some k => Finset.univ.image k.seed ∪ Finset.univ.image k.pairKey
      | none => (∅ : Finset Seed)).card ≤ Fintype.card C.Term + C.n := by
    intro i
    cases keys i with
    | none => simp
    | some k =>
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
  calc (heldKeySet keys).card ≤ 1 + (Finset.univ.biUnion fun i => match keys i with
        | some k => Finset.univ.image k.seed ∪ Finset.univ.image k.pairKey
        | none => (∅ : Finset Seed)).card := by
        rw [add_comm]
        exact Finset.card_insert_le _ _
    _ ≤ 1 + C.n * (Fintype.card C.Term + C.n) := by
        refine Nat.add_le_add_left ((Finset.card_biUnion_le).trans ?_) 1
        refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hone i).trans ?_
        simp

/-- The names are the parameter, the terms and the pairs. -/
theorem card_keyName_le : Fintype.card (KeyName C) ≤ 1 + Fintype.card C.Term + C.n * C.n := by
  have e : Fintype.card (KeyName C) = Fintype.card (Unit ⊕ C.Term ⊕ C.Pair) :=
    Fintype.card_congr
      ⟨fun | .parameter => .inl () | .term T => .inr (.inl T) | .pair p => .inr (.inr p),
       fun | .inl () => .parameter | .inr (.inl T) => .term T | .inr (.inr p) => .pair p,
       fun x => by cases x <;> rfl, fun x => by rcases x with u | T | p <;> rfl⟩
  have hpair : Fintype.card C.Pair ≤ C.n * C.n :=
    (Fintype.card_subtype_le _).trans (by simp)
  rw [e, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, add_assoc]
  omega

/-- The terms are sets of operators. -/
theorem card_term_le_pow : Fintype.card C.Term ≤ 2 ^ C.n :=
  (Fintype.card_subtype_le _).trans (by simp)

/-- **Placeholder table**. Distinct names have distinct values, and the values avoid the zero
seed and all operator keys. -/
def Placeholders (keys : C.Party → Option (Tsig.Keys C)) (p : KeyName C → Seed) : Prop :=
  Function.Injective p ∧ (∀ n, p n ≠ zeroSeed) ∧
    ∀ i k, keys i = some k → ∀ n, (∀ T, p n ≠ k.seed T) ∧ ∀ j, p n ≠ k.pairKey j

/-- Under the committee size bound, placeholders exist for any choice of operator keys. -/
theorem exists_placeholders (hn : C.n ≤ 32) (keys : C.Party → Option (Tsig.Keys C)) :
    ∃ p, Placeholders keys p := by
  have hT : Fintype.card C.Term ≤ 2 ^ 32 :=
    card_term_le_pow.trans (Nat.pow_le_pow_right (by norm_num) hn)
  have hroom : (heldKeySet keys).card + Fintype.card (KeyName C) ≤ 2 ^ 256 := by
    have h1 := card_heldKeySet_le keys
    have h2 := card_keyName_le (C := C)
    have h3 : C.n * (Fintype.card C.Term + C.n) ≤ 32 * (2 ^ 32 + 32) :=
      Nat.mul_le_mul hn (Nat.add_le_add hT hn)
    have h4 : C.n * C.n ≤ 32 * 32 := Nat.mul_le_mul hn hn
    omega
  obtain ⟨p, hinj, hR⟩ := exists_injective_avoid (heldKeySet keys) hroom
  refine ⟨p, hinj, fun n h => hR n (h ▸ Finset.mem_insert_self _ _), fun i k hk n =>
    ⟨fun T h => hR n (h ▸ (mem_heldKeySet hk).1 T), fun j h => hR n (h ▸ (mem_heldKeySet hk).2 j)⟩⟩

/-- Under the committee size bound, the operator keys admit disjoint placeholder tables. -/
theorem exists_two_placeholders (hn : C.n ≤ 32) (keys : C.Party → Option (Tsig.Keys C)) :
    ∃ p v, Placeholders keys p ∧ Placeholders keys v ∧ ∀ n m, p n ≠ v m := by
  obtain ⟨p, hp⟩ := exists_placeholders hn keys
  have hT : Fintype.card C.Term ≤ 2 ^ 32 :=
    card_term_le_pow.trans (Nat.pow_le_pow_right (by norm_num) hn)
  have hroom : (heldKeySet keys ∪ Finset.univ.image p).card + Fintype.card (KeyName C) ≤
      2 ^ 256 := by
    have h0 := Finset.card_union_le (heldKeySet keys) (Finset.univ.image p)
    have h1 := card_heldKeySet_le keys
    have h2 := card_keyName_le (C := C)
    have h5 : (Finset.univ.image p).card ≤ Fintype.card (KeyName C) :=
      Finset.card_image_le.trans (by simp)
    have h3 : C.n * (Fintype.card C.Term + C.n) ≤ 32 * (2 ^ 32 + 32) :=
      Nat.mul_le_mul hn (Nat.add_le_add hT hn)
    have h4 : C.n * C.n ≤ 32 * 32 := Nat.mul_le_mul hn hn
    omega
  obtain ⟨v, hinj, hR⟩ := exists_injective_avoid _ hroom
  have hheld : ∀ n s, s ∈ heldKeySet keys → v n ≠ s := fun n s hs h =>
    hR n (Finset.mem_union_left _ (h ▸ hs))
  refine ⟨p, v, hp, ⟨hinj, fun n => hheld n _ (Finset.mem_insert_self _ _), fun i k hk n =>
    ⟨fun T => hheld n _ ((mem_heldKeySet hk).1 T), fun j => hheld n _ ((mem_heldKeySet hk).2 j)⟩⟩,
    fun n m h => hR m (Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, Finset.mem_univ _, h⟩))⟩

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes) (K : Constants C E)
  (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode) (sessions : ℕ)

variable {F} in
/-- A call by name of a hidden name under the key of the same name, a byte call, a byte call by
name or a coin. No stream call is outside the calls by name. It is the stream part of `NamedIn`. -/
def NamedStreamIn {Q : Type} (D : Coalition C) : (NamedWorld C Q).Domain → Prop
  | .inr (.inl (.inr _)) => False
  | .inr (.inr (.inl x)) => Hidden D x.1 ∧ x.2.1 = x.1
  | _ => True

variable {F} in
/-- Two reaches give the reach with both properties. -/
theorem reach_and {κ : Type} {spec : OracleSpec κ} {P P' : κ → Prop} {α : Type}
    {R R' : α → Prop} : ∀ (oa : OracleComp spec α), Reach P R oa → Reach P' R' oa →
      Reach (fun t => P t ∧ P' t) (fun a => R a ∧ R' a) oa
  | .pure _, h, h' => ⟨h, h'⟩
  | .liftBind _ k, h, h' => ⟨⟨h.1, h'.1⟩, fun u => reach_and (k u) (h.2 u) (h'.2 u)⟩

variable {F} in
/-- A byte call by name of a name of `names` at a cell that is no stream cell, or each other
call. It is the byte part of `NamedIn`. -/
def NamedByteIn {Q : Type} (names : Finset (KeyName C)) : (NamedWorld C Q).Domain → Prop
  | .inr (.inr (.inr x)) => x.1 ∈ names ∧ x.2 ≠ none
  | _ => True

end

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentLog

/-!
# Pairs of filled inputs with the same commitment header

A fresh cell adds one possible pair for each filled cell of its header.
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
variable {C : Committee}

/-- **Commitment header** consisting of the sender and receiver. -/
abbrev Header (C : Committee) := C.Party × C.Party
/-- The input decodes as a commitment with this header. -/
def Names (p : Header C) (x : HashInput) := ∃ r, decodeCommit .seedGen p.1 p.2 x = some r
/-- The filled commitment inputs with a given header. -/
def row (t : HashSpec.QueryCache) (p : Header C) : Set HashInput := {x | Names p x ∧ (t x).isSome}
/-- Each commitment header has finitely many filled inputs. -/
def finiteRows (t : HashSpec.QueryCache) : Prop := ∀ p : Header C, (row t p).Finite
/-- **Commitment pair count**. Sum the number of unordered pairs of distinct filled inputs over
all headers. -/
def pairs (C : Committee) (t : HashSpec.QueryCache) : ℕ :=
  ∑ p : Header C, (row t p).ncard.choose 2

/-- A commitment input has a unique header when operator indices fit in a byte. -/
theorem names_unique (hn : C.n ≤ 256) {x : HashInput} {p q : Header C}
    (hp : Names p x) (hq : Names q x) : p = q := by
  obtain ⟨_, h⟩ := hp
  obtain ⟨_, h'⟩ := hq
  obtain ⟨h1,h2⟩ := same_header hn h h'
  exact Prod.ext h1 h2

private theorem row_insert (t : HashSpec.QueryCache) (x : HashInput) (y : HashOutput) (p : Header C) :
    row (t.cacheQuery x y) p = if Names p x then insert x (row t p) else row t p := by
  ext a
  by_cases ha : a = x
  · subst a
    by_cases hx : Names p x <;> simp [row, hx]
  · by_cases hx : Names p x <;> simp [row, hx, ha]

/-- Filling one cell preserves finiteness of the rows. -/
theorem finiteRows_insert {t : HashSpec.QueryCache} (ht : finiteRows (C := C) t)
    (x : HashInput) (y : HashOutput) : finiteRows (C := C) (t.cacheQuery x y) := by
  intro p
  rw [row_insert]
  split_ifs
  · exact (ht p).insert x
  · exact ht p

/-- A fresh input adds one pair for each filled input in the same row when headers are unique. -/
theorem pairs_insert (hn : C.n ≤ 256) (t : HashSpec.QueryCache) (ht : finiteRows (C := C) t)
    (x : HashInput) (y : HashOutput) (hx : t x = none) (p : Header C) (hp : Names p x) :
    pairs C (t.cacheQuery x y) = pairs C t + (row t p).ncard := by
  have hf : ∀ q : Header C, (row (t.cacheQuery x y) q).ncard.choose 2 =
      (row t q).ncard.choose 2 + if q = p then (row t p).ncard else 0 := by
    intro q
    rw [row_insert]
    by_cases hq : q = p
    · subst q
      have hnot : x ∉ row t p := by simp [row, hx]
      rw [ite_eq_left hp, ite_eq_left rfl, Set.ncard_insert_of_notMem hnot (ht p), Nat.choose_succ_succ' _ 1,
        Nat.choose_one_right, add_comm]
    · have hnot : ¬ Names q x := fun h => hq (names_unique hn h hp)
      rw [ite_eq_right hnot, ite_eq_right hq, add_zero]
  simp only [pairs, hf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Distinct opened inputs of the same header have the same oracle answer. -/
def Bad (C : Committee) (t : HashSpec.QueryCache) : Prop :=
  ∃ p : Header C, ∃ x ∈ row t p, ∃ x' ∈ row t p, x ≠ x' ∧ t x = t x'

private theorem bad_insert_cases {t : HashSpec.QueryCache} {x : HashInput} {y : HashOutput}
    (hg : ¬ Bad C t) (hb : Bad C (t.cacheQuery x y)) :
    ∃ p : Header C, Names p x ∧ ∃ a ∈ row t p, t a = some y := by
  obtain ⟨p, a, ha, b, hB, hab, he⟩ := hb
  have old {z : HashInput} (hz : z ≠ x) (h : z ∈ row (t.cacheQuery x y) p) : z ∈ row t p :=
    ⟨h.1, by simpa only [QueryCache.cacheQuery_of_ne _ _ hz] using h.2⟩
  by_cases hax : a = x
  · subst a
    have hbx := Ne.symm hab
    rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_of_ne _ _ hbx] at he
    exact ⟨p, ha.1, b, old hbx hB, he.symm⟩
  · by_cases hbx : b = x
    · subst b
      rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_of_ne _ _ hax] at he
      exact ⟨p, hB.1, a, old hax ha, he⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hax, QueryCache.cacheQuery_of_ne _ _ hbx] at he
      exact (hg ⟨p, a, old hax ha, b, old hbx hB, hab, he⟩).elim

/-- A fresh answer can create a collision in a collision-free table only by matching an answer
in its row, when headers are unique. -/
theorem bad_fresh (hn : C.n ≤ 256) (t : HashSpec.QueryCache) (ht : finiteRows (C := C) t)
    (x : HashInput) (p : Header C) (hp : Names p x) (hg : ¬ Bad C t) :
    Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[Bad C (t.cacheQuery x y)] ≤
      (row t p).ncard * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let L := (ht p).toFinset
  have hsub : ∀ y, Bad C (t.cacheQuery x y) → ∃ a ∈ L, t a = some y := by
    intro y hy
    obtain ⟨q, hq, a, ha, he⟩ := bad_insert_cases hg hy
    obtain rfl := names_unique hn hq hp
    exact ⟨a, (ht q).mem_toFinset.2 ha, he⟩
  calc _ ≤ Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[∃ a ∈ L, t a = some y] :=
      prEvent_mono _ _ _ hsub
    _ ≤ L.card * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
      apply prEvent_exists_finset_le_card_mul
      intro a ha
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.1 (((ht p).mem_toFinset.1 ha).2)
      refine (prEvent_mono _ _ _ (fun y (hy : t a = some y) => ?_)).trans
        (coupleOpen_prEvent_seedOfOutput_le (seedOfOutput v))
      exact congrArg seedOfOutput (Option.some.inj (hy.symm.trans hv))
    _ = _ := by rw [Set.ncard_eq_toFinset_card _ (ht p)]

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

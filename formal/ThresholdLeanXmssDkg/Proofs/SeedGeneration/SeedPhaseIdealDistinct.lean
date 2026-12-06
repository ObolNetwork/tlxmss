module

public import ThresholdLeanXmssDkg.Proofs.Mpc.EventProbability
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealLaw

/-!
# Collisions among hidden cells

A commitment or pair derivation collision requires a repeated pair part. A collision between
distinct term derivations requires two matching term parts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

section Resample

/-- A sequence of independent draws with one position drawn again has the law of the sequence. -/
private theorem sequenceFin_update_evalDistEq {α : Type} (μ : ProbComp α) :
    ∀ {n : ℕ} (j : Fin n), (OverPermutation.sequenceFin (fun _ : Fin n => μ) >>= fun xs =>
      μ >>= fun p => (pure (Function.update xs j p) : ProbComp (Fin n → α))) =ᵈ
        OverPermutation.sequenceFin fun _ : Fin n => μ
  | 0, j => j.elim0
  | n + 1, j => by
    simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
    refine Fin.cases ?_ (fun j' => ?_) j
    · have e : ∀ (h : α) (r : Fin n → α) (p : α),
          Function.update (Fin.cases h r : Fin (n + 1) → α) 0 p = Fin.cases p r :=
        fun h r p => (Fin.update_cons_zero (α := fun _ => α) h r p :)
      simp only [e]
      exact (EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_bind_swap _ _ _)
    · have e : ∀ (h : α) (r : Fin n → α) (p : α),
          Function.update (Fin.cases h r : Fin (n + 1) → α) j'.succ p =
            Fin.cases h (Function.update r j' p) :=
        fun h r p => (Fin.cons_update (α := fun _ => α) h r j' p).symm
      simp only [e]
      refine EvalDistEq.bind_right _ fun h => ?_
      have := (sequenceFin_update_evalDistEq μ j').bind_left
        fun r => (pure (Fin.cases h r : Fin (n + 1) → α) : ProbComp (Fin (n + 1) → α))
      simpa only [bind_assoc, pure_bind] using this

/-- The parts `c` with the term part of `T` replaced by `v`. -/
def setTermPart (c : Parts C) (T : C.Term) (v : Seed) : Parts C :=
  ⟨c.parameter, Function.update c.term T v, c.pair⟩

/-- The parts `c` with the pair part for `k` replaced by `v`. -/
def setPairPart (c : Parts C) (k : C.Party) (v : Seed) : Parts C :=
  ⟨c.parameter, c.term, Function.update c.pair k v⟩

/-- Resampling one term part preserves the distribution of an operator's parts. -/
theorem sampleParts_setTerm (T : C.Term) :
    (sampleParts >>= fun c => seedLaw >>= fun v =>
      (pure (setTermPart c T v) : ProbComp (Parts C))) =ᵈ (sampleParts : ProbComp (Parts C)) := by
  unfold sampleParts
  simp only [bind_assoc, pure_bind, setTermPart]
  refine EvalDistEq.bind_right _ fun par => ?_
  refine (EvalDistEq.bind_right _ fun term => EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have h := (seedTable_update_evalDistEq (D := C.Term) T).bind_left fun t' =>
    ($ᵗ (C.Party → BitVec 256)) >>= fun pair =>
      (pure ⟨Tsig.lanes4 par, t', fun j => Tsig.lanes4 (pair j)⟩ : ProbComp (Parts C))
  simpa only [bind_assoc, pure_bind, bind_map_left] using h

/-- Resampling one pair part preserves the distribution of an operator's parts. -/
theorem sampleParts_setPair (k : C.Party) :
    (sampleParts >>= fun c => seedLaw >>= fun v =>
      (pure (setPairPart c k v) : ProbComp (Parts C))) =ᵈ (sampleParts : ProbComp (Parts C)) := by
  unfold sampleParts
  simp only [bind_assoc, pure_bind, setPairPart]
  refine EvalDistEq.bind_right _ fun par => EvalDistEq.bind_right _ fun term => ?_
  have h := (seedTable_update_evalDistEq (D := C.Party) k).bind_left fun pr =>
    (pure ⟨Tsig.lanes4 par, fun T => Tsig.lanes4 (term T), pr⟩ : ProbComp (Parts C))
  simpa only [bind_assoc, pure_bind, bind_map_left] using h

/-- The parts of all operators with one fresh seed in the parts of `i` have the law of `allParts`,
for each change `g` that keeps the law of `sampleParts`. -/
theorem allParts_set (i : C.Party) (g : Parts C → Seed → Parts C)
    (hg : (sampleParts >>= fun c => seedLaw >>= fun v => (pure (g c v) : ProbComp (Parts C))) =ᵈ
      (sampleParts : ProbComp (Parts C))) :
    (allParts >>= fun own => seedLaw >>= fun v =>
      (pure (Function.update own i (g (own i) v)) : ProbComp (C.Party → Parts C))) =ᵈ
      (allParts : ProbComp (C.Party → Parts C)) := by
  have R : (allParts >>= fun own => sampleParts >>= fun c =>
      (pure (Function.update own i c) : ProbComp (C.Party → Parts C))) =ᵈ
      (allParts : ProbComp (C.Party → Parts C)) :=
    sequenceFin_update_evalDistEq (sampleParts (C := C)) i
  calc (allParts >>= fun own => seedLaw >>= fun v =>
        (pure (Function.update own i (g (own i) v)) : ProbComp (C.Party → Parts C)))
      =ᵈ ((allParts >>= fun own => sampleParts >>= fun c =>
          (pure (Function.update own i c) : ProbComp (C.Party → Parts C))) >>= fun own =>
          seedLaw >>= fun v =>
            (pure (Function.update own i (g (own i) v)) : ProbComp (C.Party → Parts C))) :=
        R.symm.bind_left _
    _ = (allParts >>= fun own => (sampleParts >>= fun c => seedLaw >>= fun v =>
          (pure (g c v) : ProbComp (Parts C))) >>= fun c =>
          (pure (Function.update own i c) : ProbComp (C.Party → Parts C))) := by
        simp only [bind_assoc, pure_bind, Function.update_idem, Function.update_self]
    _ =ᵈ (allParts >>= fun own => sampleParts >>= fun c =>
          (pure (Function.update own i c) : ProbComp (C.Party → Parts C))) :=
        EvalDistEq.bind_right _ fun _ => hg.bind_left _
    _ =ᵈ _ := R

/-- A uniform seed matches a fixed value with probability at most the reciprocal of the seed
space. -/
theorem prEvent_seedLaw_eq_le (y : Seed) : Pr{let v ← seedLaw}[v = y] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  unfold seedLaw
  simp only [prEvent_map]
  rw [SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter fun x : BitVec 256 => Tsig.lanes4 x = y).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => lanes4_injective'
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hbv : (Fintype.card (BitVec 256) : ℝ≥0∞) = 2 ^ 256 := by
    simp
    norm_num
  rw [hbv, ENNReal.div_eq_inv_mul]
  calc ((2 : ℝ≥0∞) ^ 256)⁻¹ * ((Finset.univ.filter fun x : BitVec 256 => Tsig.lanes4 x = y).card :
        ℝ≥0∞)
      ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ * 1 := by gcongr; exact_mod_cast hcard
    _ = _ := mul_one _

/-- Matching a value independent of the fresh part costs one guess of a uniform seed. -/
theorem prEvent_allParts_set_eq_le (i : C.Party) (g : Parts C → Seed → Parts C)
    (hg : (sampleParts >>= fun c => seedLaw >>= fun v => (pure (g c v) : ProbComp (Parts C))) =ᵈ
      (sampleParts : ProbComp (Parts C)))
    (r : Parts C → Seed) (hr : ∀ c v, r (g c v) = v) (y : (C.Party → Parts C) → Seed)
    (hy : ∀ own v, y (Function.update own i (g (own i) v)) = y own) :
    Pr{let own ← allParts}[r (own i) = y own] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← (allParts_set i g hg).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun own => ?_
  have key : ∀ v, (r (Function.update own i (g (own i) v) i) =
      y (Function.update own i (g (own i) v))) = (v = y own) := fun v => by
    rw [Function.update_self, hr, hy]
  simp only [map_bind, map_pure, key]
  simpa only [prEvent_map, Function.comp_def, bind_pure_comp] using prEvent_seedLaw_eq_le (y own)

/-- Matching two values independent of the two fresh parts costs two independent seed guesses. -/
theorem prEvent_allParts_set₂_eq_le (i₀ i₁ : C.Party) (hi : i₀ ≠ i₁)
    (g₀ g₁ : Parts C → Seed → Parts C)
    (hg₀ : (sampleParts >>= fun c => seedLaw >>= fun v => (pure (g₀ c v) : ProbComp (Parts C))) =ᵈ
      (sampleParts : ProbComp (Parts C)))
    (hg₁ : (sampleParts >>= fun c => seedLaw >>= fun v => (pure (g₁ c v) : ProbComp (Parts C))) =ᵈ
      (sampleParts : ProbComp (Parts C)))
    (r₀ r₁ : Parts C → Seed) (hr₀ : ∀ c v, r₀ (g₀ c v) = v) (hr₁ : ∀ c v, r₁ (g₁ c v) = v)
    (y₀ y₁ : (C.Party → Parts C) → Seed)
    (hy₀ : ∀ own v, y₀ (Function.update own i₀ (g₀ (own i₀) v)) = y₀ own ∧
      y₀ (Function.update own i₁ (g₁ (own i₁) v)) = y₀ own)
    (hy₁ : ∀ own v, y₁ (Function.update own i₀ (g₀ (own i₀) v)) = y₁ own ∧
      y₁ (Function.update own i₁ (g₁ (own i₁) v)) = y₁ own) :
    Pr{let own ← allParts}[r₀ (own i₀) = y₀ own ∧ r₁ (own i₁) = y₁ own] ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← (allParts_set i₀ g₀ hg₀).prEvent_eq, ← ((allParts_set i₁ g₁ hg₁).bind_left _).prEvent_eq]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun own => ?_
  have key : ∀ v₁ v₀,
      (r₀ (Function.update (Function.update own i₁ (g₁ (own i₁) v₁)) i₀
          (g₀ (Function.update own i₁ (g₁ (own i₁) v₁) i₀) v₀) i₀) =
        y₀ (Function.update (Function.update own i₁ (g₁ (own i₁) v₁)) i₀
          (g₀ (Function.update own i₁ (g₁ (own i₁) v₁) i₀) v₀)) ∧
      r₁ (Function.update (Function.update own i₁ (g₁ (own i₁) v₁)) i₀
          (g₀ (Function.update own i₁ (g₁ (own i₁) v₁) i₀) v₀) i₁) =
        y₁ (Function.update (Function.update own i₁ (g₁ (own i₁) v₁)) i₀
          (g₀ (Function.update own i₁ (g₁ (own i₁) v₁) i₀) v₀))) = (v₀ = y₀ own ∧ v₁ = y₁ own) :=
    fun v₁ v₀ => by
    rw [Function.update_self, Function.update_of_ne hi.symm, Function.update_self, hr₀, hr₁,
      (hy₀ _ v₀).1, (hy₀ own v₁).2, (hy₁ _ v₀).1, (hy₁ own v₁).2]
  simp only [map_bind, map_pure, key]
  have h := prEvent_bind_and_eq_mul seedLaw (fun _ => seedLaw) (· = y₀ own) (· = y₁ own)
    (c := Pr{let v ← seedLaw}[v = y₀ own]) fun _ => rfl
  simp only [bind_pure_comp]
  rw [h]
  exact mul_le_mul' (prEvent_seedLaw_eq_le _) (prEvent_seedLaw_eq_le _)

end Resample

section Bytes

private theorem seedsBytes_injective : ∀ {l l' : List Seed}, seedsBytes l = seedsBytes l' → l = l'
  | [], l', h => by
    have := congrArg List.length h
    rw [length_seedsBytes, length_seedsBytes, List.length_nil] at this
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | x :: l, [], h => by
    have := congrArg List.length h
    rw [length_seedsBytes, length_seedsBytes, List.length_nil, List.length_cons] at this
    omega
  | x :: l, x' :: l', h => by
    simp only [seedsBytes, List.flatMap_cons] at h
    obtain ⟨hx, hl⟩ := List.append_inj h (by simp)
    rw [Hash.Keccak.Lanes4.bytes_injective (Vector.toList_inj.mp hx), seedsBytes_injective hl]

/-- Two equal commitments of the seed generation end with the same pair part. -/
theorem pair_eq_of_commitBytes_eq {i j i' j' : C.Party} {c c' : Parts C}
    (h : commitBytes .seedGen i j (revealTo .seedGen c i j) =
      commitBytes .seedGen i' j' (revealTo .seedGen c' i' j')) : c.pair j = c'.pair j' := by
  simp only [commitBytes, revealTo, ↓reduceIte, seedsBytes, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc] at h
  obtain ⟨-, h2⟩ := List.append_inj' h (by simp)
  exact Hash.Keccak.Lanes4.bytes_injective (Vector.toList_inj.mp h2)

/-- Two equal derivation cells of the seed generation have one kind and one list of parts. -/
theorem deriveBytes_inj {k k' : KeyKind} {L L' : List Seed}
    (h : deriveBytes .seedGen k L = deriveBytes .seedGen k' L') : k = k' ∧ L = L' := by
  unfold deriveBytes at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  refine ⟨?_, seedsBytes_injective h2⟩
  have hk := List.append_cancel_left h1
  simp only [List.cons.injEq, true_and, and_true] at hk
  revert hk
  cases k <;> cases k' <;> decide

/-- Commitments and derivations use distinct tags. -/
theorem commitBytes_ne_deriveBytes (i j : C.Party) (r : List Seed) (k : KeyKind) (L : List Seed) :
    commitBytes .seedGen i j r ≠ deriveBytes .seedGen k L := by
  intro h
  have := congrArg List.length h
  simp only [commitBytes, deriveBytes, List.length_append,
    Tsig.length_tag "thlxmss-commit" (by decide), Tsig.length_tag "thlxmss-derive" (by decide),
    List.length_cons, List.length_nil, length_seedsBytes] at this
  omega

end Bytes

section Union

/-- If each two different entries give equal values with probability at most `p`, some two
entries give equal values with probability at most `C(|L|, 2) * p`. -/
theorem prEvent_not_nodup_map_le {Ω α β : Type} (μ : ProbComp Ω) (f : Ω → α → β) (p : ℝ≥0∞) :
    ∀ L : List α, L.Nodup → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Pr{let ω ← μ}[f ω a = f ω b] ≤ p) →
      Pr{let ω ← μ}[¬ (L.map (f ω)).Nodup] ≤ (L.length.choose 2 : ℝ≥0∞) * p
  | [], _, _ => by simp
  | a :: L, hnd, hp => by
    rw [List.nodup_cons] at hnd
    have ih := prEvent_not_nodup_map_le μ f p L hnd.2 fun x hx y hy =>
      hp x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have head : Pr{let ω ← μ}[∃ b ∈ L.toFinset, f ω a = f ω b] ≤ (L.length : ℝ≥0∞) * p := by
      refine (prEvent_exists_finset_le_card_mul _ _ _ fun b hb =>
        hp a List.mem_cons_self b (List.mem_cons_of_mem a (List.mem_toFinset.1 hb))
          fun e => hnd.1 (e ▸ List.mem_toFinset.1 hb)).trans ?_
      gcongr
      exact_mod_cast List.toFinset_card_le L
    calc Pr{let ω ← μ}[¬ ((a :: L).map (f ω)).Nodup]
        ≤ Pr{let ω ← μ}[(∃ b ∈ L.toFinset, f ω a = f ω b) ∨ ¬ (L.map (f ω)).Nodup] := by
          refine prEvent_mono _ _ _ fun ω h => ?_
          rw [List.map_cons, List.nodup_cons, not_and_or, not_not] at h
          rcases h with h | h
          · obtain ⟨b, hb, e⟩ := List.mem_map.1 h
            exact Or.inl ⟨b, List.mem_toFinset.2 hb, e.symm⟩
          · exact Or.inr h
      _ ≤ _ := prEvent_or_le _ _ _
      _ ≤ L.length * p + (L.length.choose 2) * p := add_le_add head ih
      _ = _ := by
          rw [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right]
          push_cast
          ring

end Union

section Cells

private theorem pair_update_setPairPart (own : C.Party → Parts C) {a b k k' : C.Party} (h : (b, k') ≠ (a, k))
    (v : Seed) : (Function.update own a (setPairPart (own a) k v) b).pair k' = (own b).pair k' := by
  by_cases hb : b = a
  · subst hb
    have hk : k' ≠ k := fun e => h (by rw [e])
    simp [setPairPart, Function.update_of_ne hk]
  · simp [Function.update_of_ne hb]

/-- Updating one term part preserves every other term's part. -/
theorem term_update_setTermPart (own : C.Party → Parts C) (a b : C.Party) {T T' : C.Term}
    (h : T' ≠ T) (v : Seed) :
    (Function.update own a (setTermPart (own a) T v) b).term T' = (own b).term T' := by
  by_cases hb : b = a
  · subst hb
    simp [setTermPart, Function.update_of_ne h]
  · simp [Function.update_of_ne hb]

/-- Distinct pair parts match with probability at most the reciprocal of the seed space. -/
theorem prEvent_pair_eq_le {a k a' k' : C.Party} (h : (a', k') ≠ (a, k)) :
    Pr{let own ← allParts (C := C)}[(own a).pair k = (own a').pair k'] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  prEvent_allParts_set_eq_le a (fun c v => setPairPart c k v) (sampleParts_setPair k)
    (fun c => c.pair k) (fun c v => by simp [setPairPart]) (fun own => (own a').pair k')
    fun own v => pair_update_setPairPart own h v

/-- Each term has as many holders as the threshold. -/
theorem length_holderList (T : C.Term) : (C.parties.filter (· ∈ C.holders T)).length = C.t := by
  have hnd : (C.parties.filter (· ∈ C.holders T)).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange C.n)
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter, Committee.parties,
    List.toFinset_finRange]
  simp only [decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Committee.holders, Finset.card_compl, Fintype.card_fin, T.2]
  have := C.one_le_t
  unfold Committee.n
  omega

/-- A list of length at least two has a first and a second entry. -/
theorem exists_two_of_le_length {α : Type} : ∀ {l : List α}, 2 ≤ l.length → ∃ a b r, l = a :: b :: r
  | a :: b :: r, _ => ⟨a, b, r, rfl⟩
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)

/-- Equality of the cells of distinct terms requires two independent uniform seed matches. -/
private theorem prEvent_term_eq_le {T T' : C.Term} (hne : T ≠ T') :
    Pr{let own ← allParts (C := C)}[deriveBytes .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T) =
      deriveBytes .seedGen .term
        ((C.parties.filter (· ∈ C.holders T')).map fun j => (own j).term T')] ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have ht : 2 ≤ C.t := by
    by_contra h
    have h0 : ∀ U : C.Term, U.1 = ∅ := fun U => Finset.card_eq_zero.1 (by rw [U.2]; omega)
    exact hne (Subtype.ext ((h0 T).trans (h0 T').symm))
  obtain ⟨j₀, j₁, rest, e⟩ := exists_two_of_le_length ((length_holderList T).symm ▸ ht)
  obtain ⟨j₀', j₁', rest', e'⟩ := exists_two_of_le_length ((length_holderList T').symm ▸ ht)
  have hj : j₀ ≠ j₁ := by
    have hnd : (C.parties.filter (· ∈ C.holders T)).Nodup :=
      List.Nodup.filter _ (List.nodup_finRange C.n)
    rw [e] at hnd
    exact fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
  rw [e, e']
  refine (prEvent_mono _ _ _ fun own h => ?_).trans (prEvent_allParts_set₂_eq_le j₀ j₁ hj
    (fun c v => setTermPart c T v) (fun c v => setTermPart c T v) (sampleParts_setTerm T)
    (sampleParts_setTerm T) (fun c => c.term T) (fun c => c.term T)
    (fun c v => by simp [setTermPart]) (fun c v => by simp [setTermPart])
    (fun own => (own j₀').term T') (fun own => (own j₁').term T')
    (fun own v => ⟨term_update_setTermPart own j₀ j₀' (Ne.symm hne) v,
      term_update_setTermPart own j₁ j₀' (Ne.symm hne) v⟩)
    (fun own v => ⟨term_update_setTermPart own j₀ j₁' (Ne.symm hne) v,
      term_update_setTermPart own j₁ j₁' (Ne.symm hne) v⟩))
  have := (deriveBytes_inj h).2
  simp only [List.map_cons, List.cons.injEq] at this
  exact ⟨this.1, this.2.1⟩

/-- Equal commitment cells for distinct ordered pairs require a match of uniform pair parts. -/
private theorem prEvent_commit_eq_le {ij ij' : C.Party × C.Party} (hne : ij ≠ ij') :
    Pr{let own ← allParts (C := C)}[
      commitBytes .seedGen ij.1 ij.2 (revealTo .seedGen (own ij.1) ij.1 ij.2) =
        commitBytes .seedGen ij'.1 ij'.2 (revealTo .seedGen (own ij'.1) ij'.1 ij'.2)] ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine le_trans (prEvent_mono _ _ (fun own => (own ij.1).pair ij.2 = (own ij'.1).pair ij'.2)
    fun own h => pair_eq_of_commitBytes_eq h) (prEvent_pair_eq_le ?_)
  exact fun e => hne (Prod.ext (Prod.mk.inj e).1.symm (Prod.mk.inj e).2.symm)

/-- Equal derivation cells for distinct pairs require a match of uniform pair parts. -/
private theorem prEvent_pairCell_eq_le {p p' : C.Pair} (hne : p ≠ p') :
    Pr{let own ← allParts (C := C)}[
      deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1] =
        deriveBytes .seedGen .pair [(own p'.1.1).pair p'.1.2, (own p'.1.2).pair p'.1.1]] ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine le_trans (prEvent_mono _ _ (fun own => (own p.1.1).pair p.1.2 = (own p'.1.1).pair p'.1.2)
    fun own h => ?_) (prEvent_pair_eq_le ?_)
  · have := (deriveBytes_inj h).2
    simp only [List.cons.injEq] at this
    exact this.1
  · exact fun e => hne (Subtype.ext (Prod.ext (Prod.mk.inj e).1.symm (Prod.mk.inj e).2.symm))

variable (D : Coalition C)

private theorem prEvent_not_nodup_commits_le :
    Pr{let own ← allParts (C := C)}[¬ ((C.parties.filter (· ∉ D.1)).flatMap fun i =>
      (C.parties.filter (· ∉ D.1)).map fun j =>
        commitBytes .seedGen i j (revealTo .seedGen (own i) i j)).Nodup] ≤
      ((C.n * C.n).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have hH : (C.parties.filter (· ∉ D.1)).Nodup := List.Nodup.filter _ (List.nodup_finRange C.n)
  have hlen : (C.parties.filter (· ∉ D.1)).length ≤ C.n :=
    (List.length_filter_le _ _).trans (by simp [Committee.parties])
  have e : ∀ own : C.Party → Parts C, ((C.parties.filter (· ∉ D.1)).flatMap fun i =>
      (C.parties.filter (· ∉ D.1)).map fun j =>
        commitBytes .seedGen i j (revealTo .seedGen (own i) i j)) =
      ((C.parties.filter (· ∉ D.1)) ×ˢ (C.parties.filter (· ∉ D.1))).map fun ij =>
        commitBytes .seedGen ij.1 ij.2 (revealTo .seedGen (own ij.1) ij.1 ij.2) := fun own => by
    simp [List.product, SProd.sprod, List.map_flatMap, Function.comp_def]
  simp only [e]
  refine (prEvent_not_nodup_map_le allParts _ (2 ^ 256 : ℝ≥0∞)⁻¹ _ (hH.product hH) ?_).trans ?_
  · intro ij _ ij' _ hne
    exact prEvent_commit_eq_le hne
  · gcongr ?_ * _
    rw [List.length_product]
    exact_mod_cast Nat.choose_le_choose 2 (Nat.mul_le_mul hlen hlen)

/-- The union bound charges two independent seed matches for each pair of distinct terms. -/
theorem prEvent_not_nodup_terms_le (L : List C.Term) (hL : L.Nodup) :
    Pr{let own ← allParts (C := C)}[¬ (L.map fun T => deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)).Nodup] ≤
      (L.length.choose 2 : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹ * (2 ^ 256 : ℝ≥0∞)⁻¹) :=
  prEvent_not_nodup_map_le allParts (fun own T => deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)) _ L hL
    fun _ _ _ _ hne => prEvent_term_eq_le hne

/-- The union bound charges one seed match for each pair of distinct pair cells. -/
theorem prEvent_not_nodup_pairs_le (L : List C.Pair) (hL : L.Nodup) :
    Pr{let own ← allParts (C := C)}[¬ (L.map fun p => deriveBytes .seedGen .pair
      [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1]).Nodup] ≤
      (L.length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine prEvent_not_nodup_map_le allParts _ _ L hL ?_
  intro p _ p' _ hne
  exact prEvent_pairCell_eq_le hne

/-- The hidden cells are pairwise different if the cells of each kind are. -/
private theorem nodup_idealHiddenCells (own : C.Party → Parts C)
    (hA : ((C.parties.filter (· ∉ D.1)).flatMap fun i => (C.parties.filter (· ∉ D.1)).map fun j =>
      commitBytes .seedGen i j (revealTo .seedGen (own i) i j)).Nodup)
    (hB : ((C.terms.filter fun T => ¬ KnownTo D.1 T).map (fun T => deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T))).Nodup)
    (hP : (((Finset.univ : Finset C.Pair).toList.filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1).map
      fun p => deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1]).Nodup) :
    (idealHiddenCells D own).Nodup := by
  unfold idealHiddenCells
  refine List.Nodup.append (List.Nodup.append hA hB fun x hxA hxB => ?_) hP fun x hx hxP => ?_
  · obtain ⟨i, -, j, -, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hxA
    obtain ⟨T, -, e⟩ := List.mem_map.1 hxB
    exact commitBytes_ne_deriveBytes _ _ _ _ _ e.symm
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hxP
    rcases List.mem_append.1 hx with hxA | hxB
    · obtain ⟨i, -, j, -, e⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hxA
      exact commitBytes_ne_deriveBytes _ _ _ _ _ e
    · obtain ⟨T, -, e⟩ := List.mem_map.1 hxB
      exact absurd (deriveBytes_inj e).1 (by decide)

end Cells

/-- Counting both orders of each distinct pair costs at most the square of the list length. -/
theorem two_mul_choose_two_le (m : ℕ) : 2 * m.choose 2 ≤ m * m := by
  rw [Nat.choose_two_right]
  exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le m 1))

/-- The arithmetic of `idealHiddenCellsDistinct`. -/
private theorem choose_bound_le (n P T cA cT cP : ℕ) (hn : 1 ≤ n) (h5 : 2 * P + n = n * n) (h4 : P ≤ T)
    (h1 : 2 * cA ≤ n * n * (n * n)) (h2 : 2 * cT ≤ T * T) (h3 : 2 * cP ≤ P * P) :
    (cA : ℝ) * ((2 : ℝ) ^ 256)⁻¹ + ((cT : ℝ) * (((2 : ℝ) ^ 256)⁻¹ * ((2 : ℝ) ^ 256)⁻¹) +
        (cP : ℝ) * ((2 : ℝ) ^ 256)⁻¹) ≤
      (((n * n + (1 + T + P)) ^ 2 : ℕ) : ℝ) / 2 ^ 258 := by
  have h1r : 2 * (cA : ℝ) ≤ n * n * (n * n) := by exact_mod_cast h1
  have h2r : 2 * (cT : ℝ) ≤ T * T := by exact_mod_cast h2
  have h3r : 2 * (cP : ℝ) ≤ P * P := by exact_mod_cast h3
  have h4r : (P : ℝ) ≤ T := by exact_mod_cast h4
  have h5r : 2 * (P : ℝ) + n = n * n := by exact_mod_cast h5
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcT : (0 : ℝ) ≤ cT := Nat.cast_nonneg _
  have hPe : (P : ℝ) = (n * n - n) / 2 := by linarith
  have poly : 2 * ((n : ℝ) * n) ^ 2 + 2 * (P : ℝ) ^ 2 + (T : ℝ) ^ 2 ≤
      ((n : ℝ) * n + 1 + T + P) ^ 2 := by
    have hTP : 0 ≤ ((T : ℝ) - P) * ((n : ℝ) * n + 1 + P) :=
      mul_nonneg (by linarith) (by rw [hPe]; nlinarith)
    rw [hPe] at hTP ⊢
    nlinarith [sq_nonneg ((n : ℝ) * n - n), sq_nonneg ((n : ℝ) - 1), sq_nonneg (n : ℝ)]
  push_cast
  rw [show (2 : ℝ) ^ 258 = 4 * 2 ^ 256 by rw [show (258 : ℕ) = 2 + 256 from rfl, pow_add]; norm_num]
  have hK : (2 : ℝ) ≤ 2 ^ 256 := by norm_num
  generalize (2 : ℝ) ^ 256 = K at *
  have hKpos : 0 < K := by linarith
  have hKinv : 4 * (cT : ℝ) * K⁻¹ ≤ 2 * cT := by
    rw [mul_assoc]
    have : K⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hK
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have e : ((cA : ℝ) * K⁻¹ + ((cT : ℝ) * (K⁻¹ * K⁻¹) + (cP : ℝ) * K⁻¹)) * (4 * K) =
      4 * cA + 4 * cT * K⁻¹ + 4 * cP := by
    field_simp
    ring
  rw [e]
  nlinarith

/-- A union bound over commitment, term and pair collisions bounds the probability of any
repeated hidden cell. -/
theorem idealHiddenCellsDistinct : IdealHiddenCellsDistinct C := by
  intro D
  have hT : (C.terms.filter fun T => ¬ KnownTo D.1 T).Nodup :=
    List.Nodup.filter _ (Finset.nodup_toList _)
  have hP : ((Finset.univ : Finset C.Pair).toList.filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1).Nodup :=
    List.Nodup.filter _ (Finset.nodup_toList _)
  have lenT : (C.terms.filter fun T => ¬ KnownTo D.1 T).length ≤ termCount C := by
    refine (List.length_filter_le _ _).trans (le_of_eq ?_)
    rw [Committee.terms, Finset.length_toList, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin]
    rfl
  have lenP : ((Finset.univ : Finset C.Pair).toList.filter
      fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1).length ≤ C.n.choose 2 := by
    refine (List.length_filter_le _ _).trans ?_
    rw [Finset.length_toList, Finset.card_univ]
    exact card_pair_le
  set ε : ℝ≥0∞ := (2 ^ 256 : ℝ≥0∞)⁻¹
  have hprob : Pr{let own ← allParts (C := C)}[¬ (idealHiddenCells D own).Nodup] ≤
      ((C.n * C.n).choose 2 : ℝ≥0∞) * ε + (((termCount C).choose 2 : ℝ≥0∞) * (ε * ε) +
        ((C.n.choose 2).choose 2 : ℝ≥0∞) * ε) := by
    refine (prEvent_mono _ _ (fun own =>
      ¬ ((C.parties.filter (· ∉ D.1)).flatMap fun i => (C.parties.filter (· ∉ D.1)).map fun j =>
        commitBytes .seedGen i j (revealTo .seedGen (own i) i j)).Nodup ∨
      (¬ ((C.terms.filter fun T => ¬ KnownTo D.1 T).map (fun T => deriveBytes .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T))).Nodup ∨
      ¬ (((Finset.univ : Finset C.Pair).toList.filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1).map
        fun p => deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1]).Nodup))
      fun own h => by
        by_contra hn
        simp only [not_or, not_not] at hn
        exact h (nodup_idealHiddenCells D own hn.1 hn.2.1 hn.2.2)).trans ?_
    refine (prEvent_or_le _ _ _).trans (add_le_add (prEvent_not_nodup_commits_le D)
      ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_)))
    · refine (prEvent_not_nodup_terms_le _ hT).trans ?_
      gcongr
    · refine (prEvent_not_nodup_pairs_le _ hP).trans ?_
      gcongr
  have fin : ((C.n * C.n).choose 2 : ℝ≥0∞) * ε + (((termCount C).choose 2 : ℝ≥0∞) * (ε * ε) +
      ((C.n.choose 2).choose 2 : ℝ≥0∞) * ε) ≠ ⊤ := by
    have hε : ε ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε,
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top hε hε), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε⟩⟩
  refine (ENNReal.toReal_mono fin hprob).trans ?_
  have hε : ε ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε)
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top hε hε), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hε hε))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε)]
  simp only [ε, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hn : 1 ≤ C.n := by have := C.one_le_t; unfold Committee.n; omega
  have h5 : 2 * C.n.choose 2 + C.n = C.n * C.n := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self C.n).two_dvd,
      Nat.mul_sub_one]
    have := Nat.le_mul_self C.n
    omega
  have h4 : C.n.choose 2 ≤ termCount C := by
    have h := Nat.choose_le_middle 2 C.n
    have e : C.n / 2 = C.t - 1 := by unfold Committee.n; omega
    rwa [e] at h
  unfold hiddenCellsError seedHideCells
  exact choose_bound_le C.n (C.n.choose 2) (termCount C) _ _ _ hn h5 h4
    (two_mul_choose_two_le _) (two_mul_choose_two_le _) (two_mul_choose_two_le _)

section Claim

variable {E : Type} (aes : Aes) (Th : HashInput → HashOutput)

/-- `SeedPhaseIdealRest` from the guess bound of the ideal seed phase. -/
theorem seedPhaseIdealRest_of_hit (hit : SeedPhaseIdealHit C E aes Th) :
    SeedPhaseIdealRest C E aes Th :=
  seedPhaseIdealRest_of_eager aes Th
    (seedPhaseIdealRestEager_of_split aes Th presampledPrivLaw hit idealHiddenCellsDistinct)

end Claim

end ThresholdLeanXmss.Dkg.SeedGeneration

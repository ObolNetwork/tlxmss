module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentTable

/-!
# Logged hits on honest commitments

Matching an honest commitment requires guessing both a term part and a pair part. A union bound
counts the candidates for each logged query.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- Two operators hold one term together. -/
private theorem exists_shared_term (i j : C.Party) : ∃ T : C.Term, i ∈ C.holders T ∧ j ∈ C.holders T := by
  have hle : C.t - 1 ≤ (((Finset.univ : Finset C.Party).erase i).erase j).card := by
    have hu : (Finset.univ : Finset C.Party).card = 2 * C.t - 1 := by simp [Committee.n]
    by_cases hij : j = i
    · subst hij
      rw [Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ _), hu]
      omega
    · have hi := i.2
      have hj := j.2
      have hne : j.val ≠ i.val := fun e => hij (Fin.ext e)
      unfold Committee.n at hi hj
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), hu]
      omega
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨⟨S, hScard⟩, ?_, ?_⟩ <;> simp only [Committee.holders, Finset.mem_compl]
  · exact fun h => by simpa using hS h
  · exact fun h => by simpa using hS h

attribute [local instance] Classical.propDecidable

/-- A fixed input is the commit input of `i` to `j` with probability at most `2^-512`. The
reveal holds the part of `i` for a term of `i` and `j` and the pair part of `i` for `j`. -/
private theorem prEvent_commitInput_eq_le (i j : C.Party) (x : HashInput) :
    Pr{let own ← allParts (C := C)}[x = commitBytes .seedGen i j (revealTo .seedGen (own i) i j)] ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2 := by
  by_cases hx : ∃ r, x = commitBytes .seedGen i j r
  · obtain ⟨r, rfl⟩ := hx
    obtain ⟨T, hTi, hTj⟩ := exists_shared_term i j
    have hT : T ∈ sharedTerms i j := by
      simp [sharedTerms, Committee.terms, hTi, hTj]
    let v : PartCoord C → Seed := fun c => match c with
      | .inl _ => r.getD (1 + (sharedTerms i j).idxOf T) zeroSeed
      | .inr _ => r.getD (1 + (sharedTerms i j).length) zeroSeed
    have key : ∀ own : C.Party → Parts C,
        commitBytes .seedGen i j r = commitBytes .seedGen i j (revealTo .seedGen (own i) i j) →
          ∀ c ∈ [Sum.inl (i, T), Sum.inr (i, j)], coordGet c own = v c := by
      intro own h
      have hr := commitBytes_injective .seedGen i j h
      subst hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        coordGet, v, revealTo, ite_true]
      constructor
      · rw [List.getD_eq_getElem?_getD, List.append_assoc, List.singleton_append, Nat.add_comm,
          List.getElem?_cons_succ, List.getElem?_append_left (by
            simpa [List.idxOf_lt_length_iff] using hT), List.getElem?_map,
          List.getElem?_idxOf hT]
        rfl
      · rw [List.getD_eq_getElem?_getD, List.append_assoc, List.singleton_append, Nat.add_comm,
          List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
        simp
    refine (prEvent_mono _ _ _ key).trans ?_
    exact prEvent_allParts_coords_eq_le _ (by simp) v
  · refine (prEvent_mono _ _ (fun _ => False) fun own h => hx ⟨_, h⟩).trans ?_
    simp

/-- Each honest sender and receiver contributes a guess of both a term part and a pair part. -/
theorem prEvent_honestCommit_le (D : Coalition C) (x : HashInput) :
    Pr{let own ← allParts (C := C)}[HonestCommit D own x] ≤
      (((C.n - D.1.card) * C.n : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2 := by
  have h := prEvent_exists_finset_le_card_mul ((Finset.univ \ D.1) ×ˢ Finset.univ) allParts
    (fun p own => x = commitBytes .seedGen p.1 p.2 (revealTo .seedGen (own p.1) p.1 p.2))
    (ε := (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2) fun p _ => prEvent_commitInput_eq_le p.1 p.2 x
  have hcard : ((Finset.univ \ D.1) ×ˢ (Finset.univ : Finset C.Party)).card =
      (C.n - D.1.card) * C.n := by
    rw [Finset.card_product, Finset.card_univ_sdiff, Finset.card_univ, Fintype.card_fin]
  rw [hcard] at h
  refine (prEvent_mono _ _ _ fun own hv => ?_).trans h
  obtain ⟨i, j, hi, hx⟩ := hv
  exact ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩,
    Finset.mem_univ _⟩, hx⟩

/-- The bound sums the two-part guesses over log entries, honest senders and receivers. -/
theorem prEvent_commitHit_le (D : Coalition C) (log : List (HashInput × HashOutput)) :
    Pr{let own ← allParts (C := C)}[CommitHit D own log] ≤
      ((log.length * ((C.n - D.1.card) * C.n) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2 := by
  have h := prEvent_exists_finset_le_card_mul log.toFinset allParts
    (fun e own => HonestCommit D own e.1) fun e _ => prEvent_honestCommit_le D e.1
  refine (prEvent_mono _ _ _ fun own ⟨e, he, hv⟩ => ⟨e, List.mem_toFinset.2 he, hv⟩).trans
    (h.trans ?_)
  rw [Nat.cast_mul (log.length), mul_assoc]
  gcongr
  exact_mod_cast List.toFinset_card_le log

/-- A bound on an event after each possible draw bounds it after the draw. -/
theorem prEvent_bind_le_of_support' {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, prEvent (f a) ≤ ε) : prEvent (mx >>= f) ≤ ε := by
  have := prEvent_bind_le_of_forall_le_of_support mx f (fun e => e) (ε := ε) fun a ha => by
    simpa only [prEvent_norm, id_map'] using h a ha
  simpa only [prEvent_norm, id_map'] using this

/-- When indices fit in a byte and the coalition is nonempty, the log budget bounds the cost of
hitting an honest commitment. -/
private theorem commitHit_bound_le (hn : C.n ≤ 256) (D : Coalition C) (hD : 1 ≤ D.1.card) (q L : ℕ)
    (hL : L ≤ q) :
    ((L * ((C.n - D.1.card) * C.n) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2 ≤
      ENNReal.ofReal (((2 * q * D.1.card : ℕ) : ℝ) / 2 ^ 257) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    show (2 : ℝ≥0∞) ^ 257 = 2 ^ 256 * 2 from pow_succ 2 256]
  have hle : (((C.n - D.1.card) * C.n : ℕ) : ℝ≥0∞) ≤ 2 ^ 256 * D.1.card := by
    have h1 : (C.n - D.1.card) * C.n ≤ 256 * 256 := Nat.mul_le_mul (by omega) hn
    have : (C.n - D.1.card) * C.n ≤ 2 ^ 256 * D.1.card :=
      h1.trans ((by norm_num : 256 * 256 ≤ 2 ^ 256).trans (Nat.le_mul_of_pos_right _ hD))
    exact_mod_cast this
  have hK0 : (2 : ℝ≥0∞) ^ 256 ≠ 0 := by positivity
  have hKtop : (2 : ℝ≥0∞) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  generalize (2 : ℝ≥0∞) ^ 256 = K at hle hK0 hKtop ⊢
  have step : ((L * ((C.n - D.1.card) * C.n) : ℕ) : ℝ≥0∞) * K⁻¹ ^ 2 ≤
      ((q * D.1.card : ℕ) : ℝ≥0∞) * K⁻¹ := by
    calc ((L * ((C.n - D.1.card) * C.n) : ℕ) : ℝ≥0∞) * K⁻¹ ^ 2
        = (L : ℝ≥0∞) * K⁻¹ * ((((C.n - D.1.card) * C.n : ℕ) : ℝ≥0∞) * K⁻¹) := by
          push_cast; ring
      _ ≤ (q : ℝ≥0∞) * K⁻¹ * ((K * D.1.card) * K⁻¹) := by
          gcongr
      _ = ((q * D.1.card : ℕ) : ℝ≥0∞) * K⁻¹ := by
          rw [mul_comm K, mul_assoc (D.1.card : ℝ≥0∞), ENNReal.mul_inv_cancel hK0 hKtop, mul_one]
          push_cast; ring
  refine step.trans (le_of_eq ?_)
  rw [← div_eq_mul_inv,
    ← ENNReal.mul_div_mul_right ((q * D.1.card : ℕ) : ℝ≥0∞) K two_ne_zero (by norm_num),
    ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), ← Nat.cast_mul]
  congr 2
  ring

section Guess

variable (aes : Aes) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- When indices fit in a byte, hiding the views up to a hit on an honest commitment bounds
guesses of honest parts in corrupt entries. -/
theorem collideGuessRunHit_of_hidden (hn : C.n ≤ 256)
    (h : SetupViewsHidden aes circuits settings ceremonies (C := C) (E := E)) :
    CollideGuessRunHit aes circuits settings ceremonies (C := C) (E := E) := by
  intro D A q hq pub bottom cache
  rw [prEvent_collideGuess_eq_prefix]
  rcases Nat.eq_zero_or_pos D.1.card with hD | hD
  · refine (prEvent_mono _ _ (fun _ => False) fun z hz => ?_).trans (by simp)
    have hnone : ∀ j, j ∉ D.1 := fun j hj => by
      simp [Finset.card_eq_zero.1 hD] at hj
    unfold CollideGuess at hz
    rcases hz with ⟨T, T', hT, m, hm, m', hm', h1, h2, -⟩ | ⟨j, i, j', i', hj, -⟩
    · exact hnone _ h2
    · exact hnone _ hj
  obtain ⟨μ, hlen, hP⟩ := h D A q hq cache
  refine (hP fun own log sent => CollideGuess D own (logView log sent)).trans ?_
  refine prEvent_bind_le_of_support' _ _ fun y hy => ?_
  have hsplit : Pr{let own ← allParts (C := C)}[CollideGuess D own (logView y.1 y.2) ∨
      CommitHit D own y.1] ≤
      Pr{let own ← allParts (C := C)}[CollideGuess D own (logView y.1 y.2)] +
        Pr{let own ← allParts (C := C)}[CommitHit D own y.1] :=
    prEvent_or_le _ _ _
  have hhit : Pr{let own ← allParts (C := C)}[CommitHit D own y.1] ≤
      ENNReal.ofReal (collideHitError D q) := by
    refine ((prEvent_commitHit_le D y.1).trans
      (commitHit_bound_le hn D hD q _ (hlen y hy))).trans ?_
    unfold collideHitError
    gcongr
    omega
  refine hsplit.trans (add_le_add ?_ hhit)
  exact le_iSup (fun view : C.Party → C.Party → Parts C =>
    Pr{let own ← allParts (C := C)}[CollideGuess D own view]) (logView y.1 y.2)

end Guess

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

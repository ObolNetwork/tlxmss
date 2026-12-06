module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RareSetup

/-!
# Collisions of fresh honest parts are rare

`CollideHonest` holds on `allParts` with probability at most `collideHonestError`
(`prEvent_collideHonest_le`).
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

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- For a symmetric family of events with probability at most `p` for each two different entries
of a list with no repeats, some two different entries give their event with probability at most
`C(|L|, 2) * p`. -/
theorem prEvent_exists_pair_le {Ω α : Type} [DecidableEq α] (μ : ProbComp Ω) (R : Ω → α → α → Prop) (p : ℝ≥0∞)
    (hR : ∀ ω a b, R ω a b → R ω b a) :
    ∀ L : List α, L.Nodup → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Pr{let ω ← μ}[R ω a b] ≤ p) →
      Pr{let ω ← μ}[∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ R ω a b] ≤ (L.length.choose 2 : ℝ≥0∞) * p
  | [], _, _ => by simp
  | a :: L, hnd, hp => by
    rw [List.nodup_cons] at hnd
    have ih := prEvent_exists_pair_le μ R p hR L hnd.2 fun x hx y hy =>
      hp x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have head : Pr{let ω ← μ}[∃ b ∈ L.toFinset, R ω a b] ≤ (L.length : ℝ≥0∞) * p := by
      refine (prEvent_exists_finset_le_card_mul _ _ _ fun b hb =>
        hp a List.mem_cons_self b (List.mem_cons_of_mem a (List.mem_toFinset.1 hb))
          fun e => hnd.1 (e ▸ List.mem_toFinset.1 hb)).trans ?_
      gcongr
      exact_mod_cast List.toFinset_card_le L
    calc Pr{let ω ← μ}[∃ x ∈ a :: L, ∃ y ∈ a :: L, x ≠ y ∧ R ω x y]
        ≤ Pr{let ω ← μ}[(∃ b ∈ L.toFinset, R ω a b) ∨ ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ R ω x y] := by
          refine prEvent_mono _ _ _ fun ω ⟨x, hx, y, hy, hxy, h⟩ => ?_
          rcases List.mem_cons.1 hx with rfl | hxL <;> rcases List.mem_cons.1 hy with rfl | hyL
          · exact absurd rfl hxy
          · exact Or.inl ⟨y, List.mem_toFinset.2 hyL, h⟩
          · exact Or.inl ⟨x, List.mem_toFinset.2 hxL, hR _ _ _ h⟩
          · exact Or.inr ⟨x, hxL, y, hyL, hxy, h⟩
      _ ≤ _ := prEvent_or_le _ _ _
      _ ≤ L.length * p + (L.length.choose 2) * p := add_le_add head ih
      _ = _ := by
          rw [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right]
          push_cast
          ring

/-- The holder of a term at a place, as `CollideHonest` reads it. -/
private def holderAt (T : C.Term) (m : ℕ) : C.Party :=
  (C.parties.filter (· ∈ C.holders T)).getD m (firstParty C)

/-- The term part of `CollideHonest` for two terms. -/
private def TermsCollide (D : Coalition C) (own : C.Party → Parts C) (T T' : C.Term) : Prop :=
  (∃ m < C.t, holderAt T m ∉ D.1 ∧ holderAt T' m ∉ D.1) ∧
    ∀ m < C.t, holderAt T m ∉ D.1 → holderAt T' m ∉ D.1 →
      (own (holderAt T m)).term T = (own (holderAt T' m)).term T'

private theorem termsCollide_symm {D : Coalition C} {own : C.Party → Parts C} {T T' : C.Term}
    (h : TermsCollide D own T T') : TermsCollide D own T' T :=
  ⟨let ⟨m, hm, a, b⟩ := h.1; ⟨m, hm, b, a⟩, fun m hm a b => (h.2 m hm b a).symm⟩

private theorem prEvent_termsCollide_le (D : Coalition C) {T T' : C.Term} (hT : T ≠ T') :
    Pr{let own ← allParts (C := C)}[TermsCollide D own T T'] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  by_cases hm : ∃ m < C.t, holderAt T m ∉ D.1 ∧ holderAt T' m ∉ D.1
  · obtain ⟨m, hmt, h1, h2⟩ := hm
    exact (prEvent_mono _ _ _ fun own h => h.2 m hmt h1 h2).trans (prEvent_termPart_eq_le hT)
  · exact (prEvent_mono _ _ (fun _ => False) fun own h => hm h.1).trans (by simp)

private theorem two_mul_choose_two_le (k : ℕ) : 2 * k.choose 2 ≤ k ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))

/-- A collision of fresh honest parts has probability at most `collideHonestError`. -/
private theorem prEvent_collideHonest_le (D : Coalition C) :
    Pr{let own ← allParts (C := C)}[CollideHonest D own] ≤
      ENNReal.ofReal (collideHonestError C) := by
  let terms := (Finset.univ : Finset C.Term).toList
  let cells := (Finset.univ : Finset (C.Party × C.Party)).toList
  have hterms := prEvent_exists_pair_le allParts (fun own T T' => TermsCollide D own T T')
    (2 ^ 256 : ℝ≥0∞)⁻¹ (fun _ _ _ h => termsCollide_symm h) terms (Finset.nodup_toList _)
    fun _ _ _ _ hT => prEvent_termsCollide_le D hT
  have hcells := prEvent_exists_pair_le allParts
    (fun own (c c' : C.Party × C.Party) => (own c.1).pair c.2 = (own c'.1).pair c'.2)
    (2 ^ 256 : ℝ≥0∞)⁻¹ (fun _ _ _ h => h.symm) cells (Finset.nodup_toList _)
    fun c _ c' _ hc => prEvent_pair_eq_le fun e =>
      hc (Prod.ext (congrArg Prod.fst e).symm (congrArg Prod.snd e).symm)
  have hlength_terms : terms.length = termCount C := by
    simp only [terms, Finset.length_toList, Finset.card_univ, card_term_eq]
  have hlength_cells : cells.length = C.n * C.n := by
    simp only [cells, Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hreal : ∀ k : ℕ, (k : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((k : ℝ) / 2 ^ 256) :=
    fun k => by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
  calc Pr{let own ← allParts (C := C)}[CollideHonest D own]
      ≤ Pr{let own ← allParts (C := C)}[(∃ T ∈ terms, ∃ T' ∈ terms, T ≠ T' ∧
          TermsCollide D own T T') ∨ ∃ c ∈ cells, ∃ c' ∈ cells, c ≠ c' ∧
          (own c.1).pair c.2 = (own c'.1).pair c'.2] := by
        refine prEvent_mono _ _ _ fun own h => ?_
        rcases h with ⟨T, T', hT, h1, h2⟩ | ⟨j, i, j', i', -, -, -, -, hne, heq⟩
        · exact .inl ⟨T, by simp [terms], T', by simp [terms], hT, h1, h2⟩
        · refine .inr ⟨(i, j), by simp [cells], (i', j'), by simp [cells], fun e => ?_, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact hne rfl
    _ ≤ _ := prEvent_or_le _ _ _
    _ ≤ (terms.length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
        (cells.length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := add_le_add hterms hcells
    _ ≤ ENNReal.ofReal (collideHonestError C) := by
        rw [hreal, hreal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hlength_terms, hlength_cells]
        have h1 := two_mul_choose_two_le (termCount C)
        have h2 := two_mul_choose_two_le (C.n * C.n)
        have hsum : ((2 * ((termCount C).choose 2 + (C.n * C.n).choose 2) : ℕ) : ℝ) ≤
            ((termCount C ^ 2 + C.n ^ 4 : ℕ) : ℝ) := by
          have e : (C.n * C.n) ^ 2 = C.n ^ 4 := by ring
          exact_mod_cast (by omega)
        unfold collideHonestError
        rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity),
          show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ 2 256]
        push_cast at hsum ⊢
        have hscaled := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ 2 ^ 256)
        linarith

private theorem prEvent_two_coords_le {c₁ c₂ : PartCoord C} (hc : c₁ ≠ c₂) (v₁ v₂ : Seed) :
    Pr{let own ← allParts (C := C)}[coordGet c₁ own = v₁ ∧ coordGet c₂ own = v₂] ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2 := by
  have h := prEvent_allParts_coords_eq_le [c₁, c₂] (by simp [hc]) fun c => if c = c₁ then v₁ else v₂
  refine (prEvent_mono _ _ _ fun own hv => ?_).trans h
  simp [hc.symm, hv.1, hv.2]

variable (C) in
/-- **Fixed-view collision error**. Each eligible pair of term or pair cells requires two
independent guesses of honest parts in fixed corrupt entries. -/
def collideFixedError : ℝ := ((2 * termCount C * C.n ^ 2 + 2 * C.n ^ 2 : ℕ) : ℝ) / 2 ^ 257

/-- The part of `collideGuessError` allocated to a hit on an honest commitment. -/
def collideHitError (D : Coalition C) (q : ℕ) : ℝ :=
  ((1 + 2 * termCount C + 2 * q * D.1.card : ℕ) : ℝ) / 2 ^ 257

private theorem collideGuessErrors_eq (D : Coalition C) (q : ℕ) :
    collideFixedError C + collideHitError D q = collideGuessError D q := by
  unfold collideFixedError collideHitError collideGuessError
  rw [← add_div]
  congr 1
  push_cast
  ring

/-- With corrupt entries fixed before the parts, two fresh honest parts in corrupt entries have
probability at most `collideFixedError`. -/
private theorem prEvent_collideGuess_le_fixed (D : Coalition C) (view : C.Party → C.Party → Parts C) :
    Pr{let own ← allParts (C := C)}[CollideGuess D own view] ≤
      ENNReal.ofReal (collideFixedError C) := by
  by_cases hbig : 1 ≤ collideFixedError C
  · exact (prEvent_le_one _).trans
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hbig)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ 256 := ⟨_, rfl⟩
  have hK257 : (2 : ℝ) ^ 257 = 2 * (K : ℝ) := by
    rw [hK, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
  have hK512 : (2 : ℝ) ^ 512 = (K : ℝ) * K := by
    rw [hK, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hlt : 2 * (termCount C * C.n ^ 2) + 2 * C.n ^ 2 < 2 * K := by
    unfold collideFixedError at hbig
    rw [not_le, div_lt_one (by positivity), hK257] at hbig
    have e : 2 * termCount C * C.n ^ 2 + 2 * C.n ^ 2 = 2 * (termCount C * C.n ^ 2) + 2 * C.n ^ 2 := by
      ring
    rw [e] at hbig
    exact_mod_cast hbig
  let holder := fun (T : C.Term) (m : ℕ) => (C.parties.filter (· ∈ C.holders T)).getD m (firstParty C)
  let reader := fun (T : C.Term) =>
    (C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1).getD (firstParty C)
  let terms : Finset (C.Term × C.Term × ℕ × ℕ) :=
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.range C.t ×ˢ Finset.range C.t
  let pairs : Finset (C.Party × C.Party × C.Party × C.Party) := Finset.univ
  have hterms := prEvent_exists_finset_le_card_mul terms allParts
    (fun x own => x.1 ≠ x.2.1 ∧
      (own (holder x.1 x.2.2.1)).term x.1 = (view (reader x.2.1) (holder x.2.1 x.2.2.1)).term x.2.1 ∧
      (own (holder x.2.1 x.2.2.2)).term x.2.1 = (view (reader x.1) (holder x.1 x.2.2.2)).term x.1)
    (ε := (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2) fun x _ => by
      by_cases hx : x.1 = x.2.1
      · simp [hx]
      · exact (prEvent_mono _ _ _ fun own h => h.2).trans
          (prEvent_two_coords_le (c₁ := .inl (holder x.1 x.2.2.1, x.1))
            (c₂ := .inl (holder x.2.1 x.2.2.2, x.2.1)) (by simp [hx]) _ _)
  have hpairs := prEvent_exists_finset_le_card_mul pairs allParts
    (fun x own => (x.1, x.2.1) ≠ (x.2.2.1, x.2.2.2) ∧
      (own x.2.1).pair x.1 = (view x.2.2.2 x.2.2.1).pair x.2.2.2 ∧
      (own x.2.2.2).pair x.2.2.1 = (view x.2.1 x.1).pair x.2.1)
    (ε := (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2) fun x _ => by
      by_cases hx : (x.1, x.2.1) = (x.2.2.1, x.2.2.2)
      · simp [hx]
      · refine (prEvent_mono _ _ _ fun own h => h.2).trans
          (prEvent_two_coords_le (c₁ := .inr (x.2.1, x.1)) (c₂ := .inr (x.2.2.2, x.2.2.1)) ?_ _ _)
        intro e
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj e)
        exact hx (by rw [h1, h2])
  have hcard_terms : terms.card = termCount C * termCount C * C.t * C.t := by
    simp only [terms, Finset.card_product, Finset.card_univ, Finset.card_range, card_term_eq]
    ring
  have hcard_pairs : pairs.card = C.n * C.n * C.n * C.n := by
    simp only [pairs, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have htn : C.t ≤ C.n := by
    have := C.one_le_t
    unfold Committee.n
    omega
  have hn : 1 ≤ C.n := le_trans C.one_le_t htn
  have hsq : 1 ≤ C.n ^ 2 := Nat.one_le_pow _ _ hn
  have htc : termCount C * C.n ^ 2 < K := by omega
  have hnn : C.n ^ 2 < K := by omega
  have hA : termCount C * termCount C * C.t * C.t ≤ K * (termCount C * C.n ^ 2) := by
    calc termCount C * termCount C * C.t * C.t = termCount C * (termCount C * (C.t * C.t)) := by ring
      _ ≤ termCount C * (termCount C * C.n ^ 2) := by
          rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul htn htn))
      _ ≤ termCount C * K := Nat.mul_le_mul_left _ htc.le
      _ ≤ K * (termCount C * C.n ^ 2) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hsq)
  have hB : C.n * C.n * C.n * C.n ≤ K * C.n ^ 2 := by
    calc C.n * C.n * C.n * C.n = C.n ^ 2 * C.n ^ 2 := by ring
      _ ≤ K * C.n ^ 2 := Nat.mul_le_mul_right _ hnn.le
  have hnat : (termCount C * termCount C * C.t * C.t + C.n * C.n * C.n * C.n) * 2 ≤
      K * (2 * termCount C * C.n ^ 2 + 2 * C.n ^ 2) :=
    calc (termCount C * termCount C * C.t * C.t + C.n * C.n * C.n * C.n) * 2
        ≤ (K * (termCount C * C.n ^ 2) + K * C.n ^ 2) * 2 := Nat.mul_le_mul_right _ (add_le_add hA hB)
      _ = _ := by ring
  have hinv : ((2 ^ 256 : ℝ≥0∞)⁻¹) ^ 2 = (2 ^ 512 : ℝ≥0∞)⁻¹ := by
    show _ = ((2 : ℝ≥0∞) ^ (256 * 2))⁻¹
    rw [pow_mul]
    exact ENNReal.inv_pow.symm
  have hreal : ∀ k : ℕ, (k : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((k : ℝ) / 2 ^ 512) :=
    fun k => by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
  calc Pr{let own ← allParts (C := C)}[CollideGuess D own view]
      ≤ Pr{let own ← allParts (C := C)}[(∃ x ∈ terms, x.1 ≠ x.2.1 ∧
          (own (holder x.1 x.2.2.1)).term x.1 =
            (view (reader x.2.1) (holder x.2.1 x.2.2.1)).term x.2.1 ∧
          (own (holder x.2.1 x.2.2.2)).term x.2.1 =
            (view (reader x.1) (holder x.1 x.2.2.2)).term x.1) ∨
          ∃ x ∈ pairs, (x.1, x.2.1) ≠ (x.2.2.1, x.2.2.2) ∧
            (own x.2.1).pair x.1 = (view x.2.2.2 x.2.2.1).pair x.2.2.2 ∧
            (own x.2.2.2).pair x.2.2.1 = (view x.2.1 x.1).pair x.2.1] := by
        refine prEvent_mono _ _ _ fun own h => ?_
        rcases h with ⟨T, T', hT, m, hm, m', hm', -, -, -, -, e1, e2⟩ |
          ⟨j, i, j', i', -, -, -, -, hne, e1, e2⟩
        · exact .inl ⟨(T, T', m, m'), by simp [terms, hm, hm'], hT, e1, e2⟩
        · exact .inr ⟨(j, i, j', i'), Finset.mem_univ _, hne, e1, e2⟩
    _ ≤ _ := prEvent_or_le _ _ _
    _ ≤ (terms.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2 +
        (pairs.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2 := add_le_add hterms hpairs
    _ ≤ ENNReal.ofReal (collideFixedError C) := by
        rw [hinv, hreal, hreal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hcard_terms, hcard_pairs, ← add_div]
        unfold collideFixedError
        rw [div_le_div_iff₀ (by positivity) (by positivity), hK257, hK512]
        have hscaled := Nat.mul_le_mul_right K hnat
        rw [← Nat.cast_add]
        have e : ∀ a b : ℕ, a * 2 * K ≤ K * b * K → a * (2 * K) ≤ b * (K * K) := fun a b h => by
          calc a * (2 * K) = a * 2 * K := by ring
            _ ≤ K * b * K := h
            _ = b * (K * K) := by ring
        exact_mod_cast e _ _ hscaled

/-- A draw of coins by the emulated honest operators on bytes is a draw of the signing game, with
no change of the table. -/
theorem byteWorld_honest_liftComp (aes : Aes) {α : Type} (oa : ProbComp α) :
    (byteWorld (C := C) aes).roles.honest (liftComp oa (unifSpec + StreamWorld HashSpec C)) =
      (StateT.lift (liftM oa) : SetupM C α) := by
  change simulateQ ((byteWorld (C := C) aes).streamCall false) _ = _
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply _
    (fun n => (byteWorld (C := C) aes).streamCall false (.inl n)) fun _ => rfl]
  induction oa using OracleComp.inductionOn with
  | pure x => exact StateT.ext fun s => by simp
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    refine StateT.ext fun s => ?_
    simp only [ForgerWorld.streamCall, byteWorld, byteCall, forwardCall, StateT.run_bind,
      StateT.run_lift, liftM_bind, bind_assoc, pure_bind]
    rfl

/-- A flag that is a function of the parts drawn after a prefix holds with at most the
probability of that function on `allParts`. -/
private theorem prEvent_flag_le_draw {β γ : Type} (m : SetupM C γ) (F : γ → Bool) (pre : SetupM C β)
    (R : β → (C.Party → Parts C) → SetupM C γ) (P : (C.Party → Parts C) → Prop)
    (hm : m = pre >>= fun s => (StateT.lift (liftM (allParts (C := C))) : SetupM C _) >>=
      fun parts => R s parts)
    (hR : ∀ s parts, F <$> R s parts = (fun _ => decide (P parts)) <$> R s parts)
    (init : TableState C) (cache : HashSpec.QueryCache) :
    Pr{let b ← (simulateQ HashSpec.romImpl ((F <$> m).run' init)).run' cache}[b = true] ≤
      Pr{let own ← allParts (C := C)}[P own] := by
  have hrun : (F <$> m).run' init = pre.run init >>= fun x => liftM (allParts (C := C)) >>=
      fun parts => (R x.1 parts).run x.2 >>= fun _ => pure (decide (P parts)) := by
    rw [hm]
    simp only [map_bind, hR]
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
      pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  rw [hrun]
  refine prEvent_run'_bind_le _ _ _ _ _ _ fun x s' => ?_
  rw [prEvent_run'_discard]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, simulateQ_romImpl_liftM_run,
    Functor.map_map]
  exact le_of_eq (by simp)

section Draw

variable (aes : Aes)

/-- `CollideHonest` on `setupSplitRun` is at most `CollideHonest` on `allParts`. -/
private theorem prEvent_collideHonest_setupSplitRun_le (D : Coalition C) (A : DkgForger HashSpec C E)
    (pub : TopPublic C) (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest))
    (cache : HashSpec.QueryCache) :
    Pr{let b ← (simulateQ HashSpec.romImpl
      ((fun f => f.2.2.2.1) <$> setupSplitRun aes D A pub bottom)).run' cache}[b = true] ≤
      Pr{let own ← allParts (C := C)}[CollideHonest D own] := by
  have e : (fun f => f.2.2.2.1) <$> setupSplitRun aes D A pub bottom =
      ((fun r => r.2.2.2.2.1) <$> forgerSetupTopSplit aes D (liftNet A.net) pub bottom).run'
        ⟨∅, ∅, ∅, [], []⟩ := by
    unfold setupSplitRun
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [e]
  refine prEvent_flag_le_draw (β := (liftNet A.net).State) _ _ ?pre ?R _ ?hm ?hR _ _
  case hm =>
    unfold forgerSetupTopSplit seedGenEmulationSplit
    simp only [byteWorld_honest_liftComp, bind_assoc]
    rfl
  case hR =>
    intro s parts
    simp only [map_bind, map_pure, pure_bind]

/-- **A collision of fresh honest parts on the setup alone is rare**, with no premise. -/
private theorem collideHonestRunRare : CollideHonestRunRare aes (C := C) (E := E) :=
  fun D A pub bottom cache =>
    (prEvent_collideHonest_setupSplitRun_le aes D A pub bottom cache).trans
      (prEvent_collideHonest_le D)

/-- **The views of the coalition at the programming carry no information on the fresh parts, up
to a hit**. For each public data, bottom trees and cache, `CollideGuess` on `setupSplitRun`
is at most its largest probability on `allParts` with fixed views, plus `collideHitError`. -/
def CollideGuessRunHit (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ) : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ pub bottom cache,
      Pr{let b ← (simulateQ HashSpec.romImpl
        ((fun f => f.2.2.2.2) <$> setupSplitRun aes D A pub bottom)).run' cache}[b = true] ≤
        (⨆ view : C.Party → C.Party → Parts C,
          Pr{let own ← allParts (C := C)}[CollideGuess D own view]) +
          ENNReal.ofReal (collideHitError D q)

private theorem collideGuessRunRare_of_hit (circuits : RowCircuits) (settings : Settings)
    (ceremonies : ℕ) (h : CollideGuessRunHit aes circuits settings ceremonies (C := C) (E := E)) :
    CollideGuessRunRare aes circuits settings ceremonies (C := C) (E := E) :=
  fun D A q hq pub bottom cache => by
    refine (h D A q hq pub bottom cache).trans ?_
    rw [← collideGuessErrors_eq, ENNReal.ofReal_add (by unfold collideFixedError; positivity)
      (by unfold collideHitError; positivity)]
    exact add_le_add (iSup_le fun view => prEvent_collideGuess_le_fixed D view) le_rfl

/-- A bound on guesses of fresh honest parts in corrupt entries completes the bound on
conflicting writes. -/
private theorem cellsCollideRunRare_of_guess (circuits : RowCircuits) (settings : Settings)
    (ceremonies : ℕ) (h : CollideGuessRunRare aes circuits settings ceremonies (C := C) (E := E)) :
    CellsCollideRunRare aes circuits settings ceremonies (C := C) (E := E) :=
  cellsCollideRunRare_of_split aes circuits settings ceremonies (collideHonestRunRare aes) h

/-- Hiding the fresh parts from the coalition up to a commitment hit bounds conflicting writes
during setup. -/
theorem cellsCollideRunRare_of_hit (circuits : RowCircuits) (settings : Settings)
    (ceremonies : ℕ) (h : CollideGuessRunHit aes circuits settings ceremonies (C := C) (E := E)) :
    CellsCollideRunRare aes circuits settings ceremonies (C := C) (E := E) :=
  cellsCollideRunRare_of_guess aes circuits settings ceremonies
    (collideGuessRunRare_of_hit aes circuits settings ceremonies h)

end Draw

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

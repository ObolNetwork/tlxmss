module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealCount

/-!
# The guess bound of the ideal seed phase

The ideal seed phase reads only the public parts, so each hidden cell is a guess of fresh seeds for
each counted call.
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

section Guess

variable {E : Type} (aes : Aes) (Th : HashInput → HashOutput) (D : Coalition C)

/-- Pointwise implication bounds the probabilities of events after successive draws. -/
theorem prEvent_bind_map_mono {α β : Type} (mx : ProbComp α) (R : α → ProbComp β)
    (P Q : α → β → Prop) (h : ∀ a z, P a z → Q a z) :
    Pr{let a ← mx; let z ← R a}[P a z] ≤ Pr{let a ← mx; let z ← R a}[Q a z] := by
  have := prEvent_bind_mono_of_forall_le mx (fun a => (fun z => P a z) <$> R a)
    (fun a => (fun z => Q a z) <$> R a) (fun e => e) (fun e => e) fun a => by
      simpa only [prEvent_norm, id_map'] using prEvent_mono (R a) (P a) (Q a) (h a)
  simpa only [prEvent_norm, id_map'] using this

/-- A uniform bound on conditional acceptance also bounds acceptance over the first draw. -/
theorem prEvent_bind_le_of_forall_le' {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    {ε : ℝ≥0∞} (h : ∀ a, prEvent (f a) ≤ ε) : prEvent (mx >>= f) ≤ ε := by
  have := prEvent_bind_le_of_forall_le mx f (fun e => e) (ε := ε) fun a => by
    simpa only [prEvent_norm, id_map'] using h a
  simpa only [prEvent_norm, id_map'] using this

private theorem idealRun_mixParts (net : NetAdversary HashSpec C E)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (priv : SeedPriv C) (a b : C.Party → Parts C) :
    idealRun aes Th D net rest priv (mixParts D a b) = idealRun aes Th D net rest priv a := by
  unfold idealRun
  rw [seedPhaseIdealWith_fst_eq (hiddenHash (romHash C aes) D) D priv (liftNet net)
    (publicAgree_mixParts D a b)]

/-- The ideal seed phase with a rest fills a hidden cell of one kind with probability at most
its count of calls at that kind times the guess bound of a fixed cell. -/
theorem prEvent_idealRun_hit_le (k : HiddenKind) (net : NetAdversary HashSpec C E)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (cells : (C.Party → Parts C) → List HashInput)
    (hcells : ∀ own q, q ∈ cells own → KindCell C k q) (ε : ℝ≥0∞)
    (hε : ∀ q a, Pr{let b ← allParts}[q ∈ cells (mixParts D a b)] ≤ ε) (N : ℕ)
    (hN : ∀ priv own, IsQueryBoundP (Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D)
      D priv (liftNet net) own >>= rest) (WorldCounted (hs := HashSpec) (C := C) (KindCell C k)) N) :
    Pr{let own ← allParts
        let priv ← samplePriv
        let z ← idealRun aes Th D net rest priv own}[∃ y ∈ cells own, z.2.1 y ≠ none] ≤ N * ε := by
  have mix : (allParts >>= fun own => samplePriv >>= fun priv =>
        (fun z => ∃ y ∈ cells own, z.2.1 y ≠ none) <$> idealRun aes Th D net rest priv own) =ᵈ
      (allParts >>= fun a => samplePriv >>= fun priv => allParts >>= fun b =>
        (fun z => ∃ y ∈ cells (mixParts D a b), z.2.1 y ≠ none) <$>
          idealRun aes Th D net rest priv a) := by
    refine ((allParts_mixParts D).bind_left _).symm.trans ?_
    simp only [bind_assoc, pure_bind, idealRun_mixParts]
    exact EvalDistEq.bind_right _ fun a => EvalDistEq.bind_bind_swap _ _ _
  have h := mix.prEvent_eq (fun e => e)
  simp only [id_map'] at h
  rw [h]
  refine prEvent_bind_le_of_forall_le' _ _ fun a => prEvent_bind_le_of_forall_le' _ _ fun priv => ?_
  have guess := prEvent_newCell_guess_le_of_first (Prod.fst <$> seedPhaseIdealWith
    (hiddenHash (romHash C aes) D) D priv (liftNet net) a >>= rest) N (hN priv a)
    (baseCache Th, ∅) allParts (fun b q => q ∈ cells (mixParts D a b))
    (fun b q hq => hcells _ q hq) ε (fun q => hε q a)
  refine le_trans ?_ guess
  have mono := prEvent_bind_map_mono allParts (fun _ => idealRun aes Th D net rest priv a)
    (fun b z => ∃ y ∈ cells (mixParts D a b), z.2.1 y ≠ none)
    (fun b z => ∃ q, q ∈ cells (mixParts D a b) ∧
      (baseCache Th, (∅ : (StreamInput C →ₒ Bit).QueryCache)).1 q = none ∧ z.2.1 q ≠ none)
    fun b z ⟨y, hy, hz⟩ => ⟨y, hy,
      baseCache_seedGenCell Th (seedGenCell_of_kindCell (hcells _ y hy)), hz⟩
  simpa only [prEvent_norm, idealRun] using mono

/-- A hidden commitment contributes to the commitment count. -/
theorem kindCell_of_mem_hiddenCommits {own : C.Party → Parts C} {q : HashInput}
    (h : q ∈ hiddenCommits D own) : KindCell C .commit q := by
  obtain ⟨i, _, hq⟩ := List.mem_flatMap.1 h
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
  exact ⟨i, j, _, rfl⟩

/-- A hidden term cell contributes to the term count. -/
theorem kindCell_of_mem_hiddenTerms {own : C.Party → Parts C} {q : HashInput}
    (h : q ∈ hiddenTerms D own) : KindCell C .term q := by
  obtain ⟨T, _, rfl⟩ := List.mem_map.1 h
  exact ⟨_, rfl⟩

/-- A hidden pair cell contributes to the pair count. -/
theorem kindCell_of_mem_hiddenPairs {own : C.Party → Parts C} {q : HashInput}
    (h : q ∈ hiddenPairs D own) : KindCell C .pair q := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
  exact ⟨_, rfl⟩

/-- **Hidden-cell hit bound**. Each kind contributes its call count times its probability of a
successful guess. -/
def hitBound (D : Coalition C) (Q : ℕ) : ℝ≥0∞ :=
  ((Q + (C.n - D.1.card) * kindCount D .commit : ℕ) : ℝ≥0∞) *
      ((C.n * C.n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
    ((Q + (C.n - D.1.card) * kindCount D .term : ℕ) : ℝ≥0∞) *
      ((termCount C : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ C.t) +
    ((Q + (C.n - D.1.card) * kindCount D .pair : ℕ) : ℝ≥0∞) *
      ((C.n.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)

/-- The ideal seed phase with a rest fills a hidden cell with probability at most `hitBound`. -/
theorem prEvent_idealRun_hidden_le (net : NetAdversary HashSpec C E) (start step tail : ℕ)
    (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hrest : ∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail) :
    Pr{let b ← allParts >>= fun own => samplePriv >>= fun priv =>
        (fun z => decide (∃ y, y ∈ idealHiddenCells D own ∧ z.2.1 y ≠ none)) <$>
          idealRun aes Th D net rest priv own}[b = true] ≤
      hitBound D (start + (setupRounds + 1) * step + tail) := by
  have hc := prEvent_idealRun_hit_le aes Th D .commit net rest (hiddenCommits D)
    (fun _ _ => kindCell_of_mem_hiddenCommits D) _ (fun q a => prEvent_mem_hiddenCommits_le D q a) _
    fun priv own => idealRest_kind_bound aes D priv .commit net start step tail hstart hstep rest
      hrest own
  have ht := prEvent_idealRun_hit_le aes Th D .term net rest (hiddenTerms D)
    (fun _ _ => kindCell_of_mem_hiddenTerms D) _ (fun q a => prEvent_mem_hiddenTerms_le_pow D q a) _
    fun priv own => idealRest_kind_bound aes D priv .term net start step tail hstart hstep rest
      hrest own
  have hp := prEvent_idealRun_hit_le aes Th D .pair net rest (hiddenPairs D)
    (fun _ _ => kindCell_of_mem_hiddenPairs D) _ (fun q a => prEvent_mem_hiddenPairs_le D q a) _
    fun priv own => idealRest_kind_bound aes D priv .pair net start step tail hstart hstep rest
      hrest own
  let Z := allParts >>= fun own => samplePriv >>= fun priv =>
    (fun z => (own, z)) <$> idealRun aes Th D net rest priv own
  have split := prEvent_mono Z (fun x => ∃ y, y ∈ idealHiddenCells D x.1 ∧ x.2.2.1 y ≠ none)
    (fun x => (∃ y ∈ hiddenCommits D x.1, x.2.2.1 y ≠ none) ∨
      ((∃ y ∈ hiddenTerms D x.1, x.2.2.1 y ≠ none) ∨ ∃ y ∈ hiddenPairs D x.1, x.2.2.1 y ≠ none))
    fun x ⟨y, hy, hz⟩ => by
      rw [idealHiddenCells_eq_append, List.mem_append, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact Or.inl ⟨y, hy, hz⟩
      · exact Or.inr (Or.inl ⟨y, hy, hz⟩)
      · exact Or.inr (Or.inr ⟨y, hy, hz⟩)
  have u₁ := prEvent_or_le Z (fun x => ∃ y ∈ hiddenCommits D x.1, x.2.2.1 y ≠ none)
    (fun x => (∃ y ∈ hiddenTerms D x.1, x.2.2.1 y ≠ none) ∨
      ∃ y ∈ hiddenPairs D x.1, x.2.2.1 y ≠ none)
  have u₂ := prEvent_or_le Z (fun x => ∃ y ∈ hiddenTerms D x.1, x.2.2.1 y ≠ none)
    (fun x => ∃ y ∈ hiddenPairs D x.1, x.2.2.1 y ≠ none)
  simp only [Z, prEvent_norm] at split u₁ u₂
  simp only [prEvent_norm, decide_eq_true_eq]
  refine split.trans (u₁.trans ?_)
  unfold hitBound
  rw [add_assoc]
  exact add_le_add hc (u₂.trans (add_le_add ht hp))

/-- The committee size and the number of terms bound the polynomial in the guess estimate. -/
private theorem hit_poly (d e r : ℕ) :
    8 * ((d + 2 * e + 1) * (2 * d + 1) * ((2 * (d + e) + 1) * (2 * (d + e) + 1))) +
        8 * ((d + 2 * e + 1) * d * ((2 * (d + e) + 1) * (d + e))) +
        ((2 * (d + e) + 1) * (d + e) + r) * ((2 * (d + e) + 1) * (d + e) + r) ≤
      2 * ((2 * (d + e) + 1) * (2 * (d + e) + 1) +
        (1 + ((2 * (d + e) + 1) * (d + e) + r) + (2 * (d + e) + 1) * (d + e))) ^ 2 := by
  have hd : 17 * d ^ 2 + 8 * d ≤ 44 * d ^ 4 := by
    rcases d with _ | d
    · simp
    · have h1 : (d + 1) ^ 2 ≤ (d + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos d) (by omega)
      have h2 : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
      omega
  have key : 2 * ((2 * (d + e) + 1) * (2 * (d + e) + 1) +
        (1 + ((2 * (d + e) + 1) * (d + e) + r) + (2 * (d + e) + 1) * (d + e))) ^ 2 +
        (17 * d ^ 2 + 8 * d) =
      8 * ((d + 2 * e + 1) * (2 * d + 1) * ((2 * (d + e) + 1) * (2 * (d + e) + 1))) +
        8 * ((d + 2 * e + 1) * d * ((2 * (d + e) + 1) * (d + e))) +
        ((2 * (d + e) + 1) * (d + e) + r) * ((2 * (d + e) + 1) * (d + e) + r) +
        (44 * d ^ 4 + 4 * d ^ 3 + 39 * e ^ 2 + 124 * e ^ 3 + 124 * e ^ 4 + 6 * d * e +
          180 * d * e ^ 2 + 336 * d * e ^ 3 + 60 * d ^ 2 * e + 344 * d ^ 2 * e ^ 2 +
          176 * d ^ 3 * e +
          r * (4 * ((2 * (d + e) + 1) * (2 * (d + e) + 1)) + 4 + 6 * ((2 * (d + e) + 1) * (d + e))) +
          r ^ 2) := by
    ring
  omega

/-- The seed space grows fast enough to bound the linear factor for a positive number of seeds. -/
theorem eight_mul_le_two_pow (s : ℕ) (hs : 1 ≤ s) : 8 * (2 * s + 1) ≤ 2 ^ (256 * s) := by
  have h1 : s < 2 ^ s := Nat.lt_two_pow_self
  have h2 : 2 ^ (s + 5) ≤ 2 ^ (256 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (s + 5) = 32 * 2 ^ s := by ring
  omega

private theorem hit_real {Q h a n2 T P d u w : ℝ} (hu : 0 ≤ u) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hw1 : w ≤ 1)
    (honest : 4 * (h * a * n2 + h * T * T * w + h * d * P) ≤ (n2 + (1 + T + P)) ^ 2) :
    (Q + h * a) * (n2 * u) + (Q + h * T) * (T * (w * u)) + (Q + h * d) * (P * u) ≤
      Q * (n2 + (1 + T + P)) * u + (n2 + (1 + T + P)) ^ 2 * (u * 4⁻¹) := by
  have hQTw : Q * T * w ≤ Q * T := by
    have := mul_le_mul_of_nonneg_left hw1 (mul_nonneg hQ hT)
    linarith
  have bracket : (Q + h * a) * n2 + (Q + h * T) * (T * w) + (Q + h * d) * P ≤
      Q * (n2 + (1 + T + P)) + (n2 + (1 + T + P)) ^ 2 * 4⁻¹ := by
    nlinarith
  have := mul_le_mul_of_nonneg_right bracket hu
  refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_)) <;> ring

/-- The three guess bounds fit in the bound of `SeedPhaseIdealHit`. -/
private theorem hitBound_toReal_le (D : Coalition C) (Q : ℕ) :
    (hitBound D Q).toReal ≤
      ((Q * (C.n * C.n + seedHideCells C) : ℕ) : ℝ) / 2 ^ 256 + hiddenCellsError C := by
  have kc : kindCount D .commit = 2 * D.1.card + 1 := by simp [kindCount, kindWeight]
  have kt : kindCount D .term = termCount C := by simp [kindCount, kindWeight]
  have kp : kindCount D .pair = D.1.card := by simp [kindCount, kindWeight]
  have hT : C.n.choose 2 ≤ termCount C := by
    have h := Nat.choose_le_middle 2 C.n
    have e : C.n / 2 = C.t - 1 := by unfold Committee.n; omega
    rwa [e] at h
  have hdt : D.1.card ≤ C.t - 1 := D.2
  obtain ⟨e, he⟩ : ∃ e, C.t = D.1.card + e + 1 := ⟨C.t - 1 - D.1.card, by have := C.one_le_t; omega⟩
  have hn : C.n = 2 * (D.1.card + e) + 1 := by unfold Committee.n; omega
  have hh : C.n - D.1.card = D.1.card + 2 * e + 1 := by omega
  have hP : C.n.choose 2 = (2 * (D.1.card + e) + 1) * (D.1.card + e) := by
    rw [Nat.choose_two_right, hn, Nat.add_sub_cancel,
      show (2 * (D.1.card + e) + 1) * (2 * (D.1.card + e)) =
        2 * ((2 * (D.1.card + e) + 1) * (D.1.card + e)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  obtain ⟨r, hr⟩ : ∃ r, termCount C = C.n.choose 2 + r := ⟨_, (Nat.add_sub_cancel' hT).symm⟩
  have hsmall : D.1.card + e = 0 → r = 1 := by
    intro h0
    have h1 : termCount C = 1 := by
      unfold termCount
      rw [show C.t - 1 = 0 by omega]
      exact Nat.choose_zero_right _
    rw [hP, h0] at hr
    omega
  have poly := hit_poly D.1.card e r
  have inv_ne : (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
  have add_ne : ∀ x y : ℝ≥0∞, x ≠ ⊤ → y ≠ ⊤ → x + y ≠ ⊤ :=
    fun x y hx hy => ENNReal.add_ne_top.2 ⟨hx, hy⟩
  have ht : (2 ^ 256 : ℝ≥0∞)⁻¹ ^ C.t = (2 ^ 256 : ℝ≥0∞)⁻¹ ^ (D.1.card + e + 1) := congrArg _ he
  unfold hitBound hiddenCellsError seedHideCells
  rw [kc, kt, kp, hh, hr, hP, hn, ht,
    ENNReal.toReal_add (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top,
      ENNReal.pow_ne_top]) (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top,
      ENNReal.pow_ne_top]),
    ENNReal.toReal_add (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top,
      ENNReal.pow_ne_top]) (by apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top,
      ENNReal.pow_ne_top])]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  have h258 : ((2 : ℝ) ^ 258) = 2 ^ 256 * 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  rw [div_eq_mul_inv, div_eq_mul_inv, h258, mul_inv, pow_succ ((2 ^ 256 : ℝ)⁻¹) (D.1.card + e)]
  have hu : (0 : ℝ) ≤ (2 ^ 256 : ℝ)⁻¹ := by positivity
  have hw1 : ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e) ≤ 1 :=
    pow_le_one₀ hu (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have hw8 : 1 ≤ D.1.card + e →
      8 * ((D.1.card : ℝ) + 2 * e + 1) * ((2 ^ 256 : ℝ)⁻¹) ^ (D.1.card + e) ≤ 1 := by
    intro hs
    have nat := eight_mul_le_two_pow (D.1.card + e) hs
    have hcast : (8 * (2 * ((D.1.card : ℝ) + e) + 1)) ≤ 2 ^ (256 * (D.1.card + e)) := by
      exact_mod_cast nat
    have hpos : (0 : ℝ) < 2 ^ (256 * (D.1.card + e)) := by positivity
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_one hpos]
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    linarith
  generalize (2 ^ 256 : ℝ)⁻¹ = u at hu hw1 hw8 ⊢
  generalize D.1.card = d at poly hsmall hw1 hw8 ⊢
  generalize u ^ (d + e) = w at hw1 hw8 ⊢
  have poly' : (8 * ((d + 2 * e + 1) * (2 * d + 1) * ((2 * (d + e) + 1) * (2 * (d + e) + 1))) +
        8 * ((d + 2 * e + 1) * d * ((2 * (d + e) + 1) * (d + e))) +
        ((2 * (d + e) + 1) * (d + e) + r) * ((2 * (d + e) + 1) * (d + e) + r) : ℝ) ≤
      2 * ((2 * (d + e) + 1) * (2 * (d + e) + 1) +
        (1 + ((2 * (d + e) + 1) * (d + e) + r) + (2 * (d + e) + 1) * (d + e))) ^ 2 := by
    exact_mod_cast poly
  have hT0 : (0 : ℝ) ≤ (2 * ((d : ℝ) + e) + 1) * ((d : ℝ) + e) + r := by positivity
  have honest : 4 * (((d : ℝ) + 2 * e + 1) * (2 * d + 1) *
        ((2 * ((d : ℝ) + e) + 1) * (2 * ((d : ℝ) + e) + 1)) +
      ((d : ℝ) + 2 * e + 1) * ((2 * ((d : ℝ) + e) + 1) * ((d : ℝ) + e) + r) *
        ((2 * ((d : ℝ) + e) + 1) * ((d : ℝ) + e) + r) * w +
      ((d : ℝ) + 2 * e + 1) * d * ((2 * ((d : ℝ) + e) + 1) * ((d : ℝ) + e))) ≤
      ((2 * ((d : ℝ) + e) + 1) * (2 * ((d : ℝ) + e) + 1) +
        (1 + ((2 * ((d : ℝ) + e) + 1) * ((d : ℝ) + e) + r) +
          (2 * ((d : ℝ) + e) + 1) * ((d : ℝ) + e))) ^ 2 := by
    rcases Nat.eq_zero_or_pos (d + e) with hs | hs
    · have hd0 : d = 0 := by omega
      have he0 : e = 0 := by omega
      have hr1 := hsmall hs
      subst hd0 he0 hr1
      have hw : w ≤ 1 := hw1
      norm_num
      linarith
    · have hhw := hw8 hs
      have hTT := mul_le_mul_of_nonneg_left hhw (mul_nonneg hT0 hT0)
      linarith
  have := hit_real (Q := Q) hu (Nat.cast_nonneg Q) hT0 hw1 honest
  push_cast
  refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_)) <;> ring

/-- The bound on a hidden-cell hit is finite. -/
theorem hitBound_ne_top (Q : ℕ) : hitBound D Q ≠ ⊤ := by
  have inv_ne : (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
  unfold hitBound
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩ <;>
    apply_rules [ENNReal.mul_ne_top, ENNReal.natCast_ne_top, ENNReal.pow_ne_top]

/-- The ideal seed phase with a rest fills a hidden cell with probability at most
`SeedPhaseIdealHit` allows. -/
private theorem seedPhaseIdealHit : SeedPhaseIdealHit C E aes Th := by
  intro D net start step tail hstart hstep rest hrest
  exact (ENNReal.toReal_mono (hitBound_ne_top D _)
    (prEvent_idealRun_hidden_le aes Th D net start step tail hstart hstep rest hrest)).trans
    (hitBound_toReal_le D _)

/-- The real seed phase with a rest is the ideal seed phase with the same rest, up to
`seedPhaseIdealError`. -/
theorem seedPhaseIdealRest : SeedPhaseIdealRest C E aes Th :=
  seedPhaseIdealRest_of_hit aes Th (seedPhaseIdealHit aes Th)

end Guess

end ThresholdLeanXmss.Dkg.SeedGeneration

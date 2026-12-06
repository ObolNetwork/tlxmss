module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableSupport

/-!
# Logged calls at inputs chosen for programming

Any early programmed cell appears in the log. Under fixed views, a logged input can match a
derivation or a commitment according to its tag.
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

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- Each programmed cell is at a derive input. -/
theorem programCells_isDeriveInput (D : Coalition C) (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed) (view : C.Party → C.Party → Parts C) :
    ∀ c ∈ programCells D publicParam corrupt high view, IsDeriveInput c.1 := by
  intro c hc
  simp only [programCells, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_flatMap,
    Option.map_eq_some_iff] at hc
  rcases hc with rfl | (⟨T, -, j, -, rfl⟩ | ⟨j, -, i, -, hc⟩)
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · split_ifs at hc
    · cases hc
      exact ⟨_, _, rfl⟩

/-- The derivation and commitment tags are distinct. For each logged input the bound charges
only the possible matches of its kind. -/
private theorem prEvent_cellOrCommit_le (hn : C.n ≤ 256) (D : Coalition C) (view : C.Party → C.Party → Parts C)
    (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed)
    (x : HashInput) :
    Pr{let own ← allParts (C := C)}[(∃ c ∈ programCells D publicParam corrupt high
        (mixView D view own), c.1 = x) ∨ HonestCommit D own x] ≤
      ((1 + knownTermCount D + D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  by_cases hx : ∃ (i j : C.Party) (r : List Seed), x = commitBytes .seedGen i j r
  · have hcell : ∀ own : C.Party → Parts C, ¬ ∃ c ∈ programCells D publicParam corrupt high
        (mixView D view own), c.1 = x := by
      rintro own ⟨c, hc, rfl⟩
      obtain ⟨k, L, hkL⟩ := programCells_isDeriveInput D _ _ _ _ c hc
      obtain ⟨i, j, r, hr⟩ := hx
      exact commitBytes_ne_deriveBytes i j r k L (hr.symm.trans hkL)
    refine (prEvent_mono _ _ (fun own => HonestCommit D own x) fun own h =>
      h.resolve_left (hcell own)).trans ((prEvent_honestCommit_le D x).trans ?_)
    have hle : (((C.n - D.1.card) * C.n : ℕ) : ℝ≥0∞) ≤
        ((1 + knownTermCount D + D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) * 2 ^ 256 := by
      have h1 : (C.n - D.1.card) * C.n ≤ 256 * 256 := Nat.mul_le_mul (by omega) hn
      have : (C.n - D.1.card) * C.n ≤ (1 + knownTermCount D + D.1.card * (C.n - D.1.card)) * 2 ^ 256 :=
        h1.trans ((by norm_num : 256 * 256 ≤ 2 ^ 256).trans (Nat.le_mul_of_pos_left _ (by omega)))
      exact_mod_cast this
    have hK0 : (2 : ℝ≥0∞) ^ 256 ≠ 0 := by positivity
    have hKtop : (2 : ℝ≥0∞) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    generalize (2 : ℝ≥0∞) ^ 256 = K at hle hK0 hKtop ⊢
    calc (((C.n - D.1.card) * C.n : ℕ) : ℝ≥0∞) * K⁻¹ ^ 2
        = (((C.n - D.1.card) * C.n : ℕ) : ℝ≥0∞) * K⁻¹ * K⁻¹ := by ring
      _ ≤ ((1 + knownTermCount D + D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) * K * K⁻¹ * K⁻¹ := by
          gcongr
      _ = ((1 + knownTermCount D + D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) * K⁻¹ := by
          rw [mul_assoc _ K, ENNReal.mul_inv_cancel hK0 hKtop, mul_one]
  · have hcommit : ∀ own : C.Party → Parts C, ¬ HonestCommit D own x := by
      rintro own ⟨i, j, -, hij⟩
      exact hx ⟨i, j, _, hij⟩
    refine (prEvent_mono _ _ (fun own => ∃ c ∈ programCells D publicParam corrupt high
      (mixView D view own), c.1 ∈ [x]) fun own h => ?_).trans ?_
    · obtain ⟨c, hc, hcx⟩ := h.resolve_right (hcommit own)
      exact ⟨c, hc, List.mem_singleton.2 hcx⟩
    · refine (prEvent_earlyCell_le_fixed D view publicParam corrupt high [x]).trans_eq ?_
      simp

/-- At most `q` inputs, each with the bound of `prEvent_cellOrCommit_le`, cost at most
`coupleEarlyError`. -/
private theorem card_mul_le_coupleEarlyError (D : Coalition C) (q L : ℕ) (hL : L ≤ q) :
    (L : ℝ≥0∞) * (((1 + knownTermCount D + D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) *
      (2 ^ 256 : ℝ≥0∞)⁻¹) ≤ ENNReal.ofReal (coupleEarlyError D q) := by
  unfold coupleEarlyError
  set M := 1 + knownTermCount D + D.1.card * (C.n - D.1.card)
  rw [← mul_assoc, ← Nat.cast_mul, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← div_eq_mul_inv,
    show (2 : ℝ≥0∞) ^ 257 = 2 ^ 256 * 2 from pow_succ 2 256]
  have hN : L * M * 2 ≤ 2 * q * M := by
    calc L * M * 2 ≤ q * M * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL)
      _ = 2 * q * M := by ring
  have hK0 : (2 : ℝ≥0∞) ^ 256 ≠ 0 := by positivity
  have hKtop : (2 : ℝ≥0∞) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  generalize (2 : ℝ≥0∞) ^ 256 = K at hK0 hKtop ⊢
  rw [← ENNReal.mul_div_mul_right ((L * M : ℕ) : ℝ≥0∞) K (two_ne_zero) (by norm_num),
    ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), ← Nat.cast_mul]
  gcongr

section Early

variable (aes : Aes) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- When operator indices fit in a byte, hiding the views up to a commitment hit bounds the
probability of an early cell. -/
theorem earlyCellRunRare_of_hidden (hn : C.n ≤ 256)
    (h : SetupViewsHidden aes circuits settings ceremonies (C := C) (E := E)) :
    EarlyCellRunRare aes circuits settings ceremonies (C := C) (E := E) := by
  intro D A q hq pub bottom cache
  rw [prEvent_early_eq_prefix]
  have hsupp : ∀ z ∈ support ((simulateQ HashSpec.romImpl
      ((setupPrefix aes D (liftNet A.net)).run' ⟨∅, ∅, ∅, [], []⟩)).run' cache),
      EarlyCell z.2.2 (programCells D pub.publicKey.publicParam pub.coalition zeroSeed
        (mixView D (logView z.2.2.log z.2.1.2.2) z.1)) →
      ∃ c ∈ programCells D pub.publicKey.publicParam pub.coalition zeroSeed
        (mixView D (logView z.2.2.log z.2.1.2.2) z.1), ∃ e ∈ z.2.2.log, e.1 = c.1 := by
    intro z hz hE
    have hz' := support_simulateQ_run'_subset _ _ _ hz
    rw [StateT.run'_eq, support_map] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hT := tableLogged_setupPrefix aes D (liftNet A.net) w hw
    obtain ⟨c, hc, hsome⟩ := hE
    obtain ⟨e, he, hec⟩ := hT c.1 hsome (programCells_isDeriveInput _ _ _ _ _ c hc)
    exact ⟨c, hc, e, he, hec⟩
  obtain ⟨μ, hlen, hP⟩ := h D A q hq cache
  refine (prEvent_mono_of_support _ _ _ hsupp).trans ((hP fun own log sent =>
    ∃ c ∈ programCells D pub.publicKey.publicParam pub.coalition zeroSeed
      (mixView D (logView log sent) own), ∃ e ∈ log, e.1 = c.1).trans ?_)
  refine prEvent_bind_le_of_support' _ _ fun y hy => ?_
  have hunion := prEvent_exists_finset_le_card_mul (y.1.map Prod.fst).toFinset allParts
    (fun x own => (∃ c ∈ programCells D pub.publicKey.publicParam pub.coalition zeroSeed
      (mixView D (logView y.1 y.2) own), c.1 = x) ∨ HonestCommit D own x)
    fun x _ => prEvent_cellOrCommit_le hn D _ _ _ _ x
  refine (prEvent_mono _ _ _ fun own hE => ?_).trans (hunion.trans
    (card_mul_le_coupleEarlyError D q _ ((List.toFinset_card_le _).trans
      ((List.length_map _).trans_le (hlen y hy)))))
  rcases hE with ⟨c, hc, e, he, hec⟩ | ⟨e, he, hv⟩
  · exact ⟨e.1, List.mem_toFinset.2 (List.mem_map_of_mem he), .inl ⟨c, hc, hec.symm⟩⟩
  · exact ⟨e.1, List.mem_toFinset.2 (List.mem_map_of_mem he), .inr hv⟩

end Early

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoHolders

/-!
# Probability of a missed inconsistency in the echo round

For committees within the protocol size limit, the commit prefix and the honest echo comparisons
bound the error for every dealer and initial byte cache.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys
variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

private def Bad (q : ℕ) (own : C.Party → Parts C) (log : List (HashInput × HashOutput))
    (sent : C.Party → C.Party → Option (Msg E)) : Prop :=
  q < log.length ∨ Old D own log ∨ Alias D own (logView log sent)

private def roundsError (q : ℕ) : ℝ≥0∞ :=
  ((C.n - D.1.card).choose 2 : ℝ≥0∞) * (q * unitError ^ markerCount D + unitError)

private theorem pair_symm (v : C.Party → C.Party → Parts C) (i j : C.Party) (c : HashSpec.QueryCache)
    (h : PairHit v i j c) : PairHit v j i c := by
  obtain ⟨hne, ⟨y, hi, hj⟩, hf⟩ := h
  refine ⟨hne.symm, ⟨y, hj, hi⟩, fun T hT => ?_⟩
  exact (hf T (sharedTerms_comm i j ▸ hT)).symm

private theorem hit_le {Ω : Type} (μ : ProbComp Ω) (c : Ω → HashSpec.QueryCache)
    (v : C.Party → C.Party → Parts C) (p : ℝ≥0∞)
    (hp : ∀ i ∉ D.1, ∀ j ∉ D.1, i ≠ j → Pr{let z ← μ}[PairHit v i j (c z)] ≤ p) :
    Pr{let z ← μ}[Hit D v (c z)] ≤ ((C.n-D.1.card).choose 2 : ℝ≥0∞) * p := by
  let L := (Finset.univ \ D.1).toList
  have mem (i : C.Party) : i ∈ L ↔ i ∉ D.1 := by simp [L]
  have len : L.length = C.n-D.1.card := by simp [L, Finset.card_sdiff_of_subset]
  rw [← len]
  have union := prEvent_exists_pair_le μ (fun z i j => PairHit v i j (c z)) p
    (fun z i j => pair_symm v i j (c z)) L (Finset.nodup_toList _)
    (fun i hi j hj => hp i ((mem i).1 hi) j ((mem j).1 hj))
  refine le_trans (prEvent_mono μ _ _ ?_) union
  rintro z ⟨i, hi, j, hj, h⟩
  exact ⟨i, (mem i).2 hi, j, (mem j).2 hj, fun e => h.1 (e ▸ rfl), h⟩

private theorem rounds_le (ht : 3 ≤ C.t) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (dealer : Tsig.Dealer C) (q : ℕ) {w : Before A}
    (hw : w ∈ support ((setupPrefix aes D A).run ⟨∅, ∅, ∅, [], []⟩))
    (hgood : ¬ Bad D q w.1.1 w.1.2.2.log w.1.2.1.2.2) (high : Seed) (cache : HashSpec.QueryCache) :
    Pr{let r ← (simulateQ HashSpec.romImpl
      ((rounds aes D A w.1).run (start aes D A w.1 dealer high))).run cache}[
        Hit D (view D A w.1) (tableWorld r.2 r.1.2).1] ≤ roundsError D q := by
  let s := start aes D A w.1 dealer high
  let raw := executeRounds (univRoles C) D A (setupRounds-1) w.1.2.1.1 w.1.2.1.2.1
  let oa := executeRounds publicRoles D A (setupRounds-1) w.1.2.1.1 w.1.2.1.2.1
  have h := coupleProgrammed_run_tableWorld_roles aes raw s cache
  unfold raw at h
  rw [coupleProgrammed_simulateQ_worldImpl_add] at h
  simp only [ThresholdLeanXmss.Dkg.simulateQ_executeRounds, univRoles_through_roles,
    univRoles_through_public] at h
  have eq : (fun z => (z.1.1, tableWorld z.2 z.1.2)) <$>
      (simulateQ HashSpec.romImpl ((rounds aes D A w.1).run s)).run cache =
      (simulateQ worldImpl oa).run (tableWorld cache s) := by
    unfold oa
    rw [ThresholdLeanXmss.Dkg.simulateQ_executeRounds]
    exact h
  have hp := hit_le D ((simulateQ worldImpl oa).run (tableWorld cache s)) (fun z => z.2.1) (view D A w.1)
    (q * unitError ^ markerCount D + unitError)
  suffices hh : Pr{let z ← (simulateQ worldImpl oa).run (tableWorld cache s)}[Hit D (view D A w.1) z.2.1] ≤ roundsError D q by
    rwa [← eq, prEvent_map] at hh
  apply hp
  intro i hi j hj hij
  refine (pairHit_le_compareOpenings _ _ _ oa _).trans ?_
  obtain ⟨hl, hO, hN⟩ := (show w.1.2.2.log.length ≤ q ∧ ¬ Old D w.1.1 w.1.2.2.log ∧
    ¬ Alias D w.1.1 (logView w.1.2.2.log w.1.2.1.2.2) from by simpa [Bad] using hgood)
  obtain ⟨M, hM, hg, hd⟩ := markers D ht hi hj hij _ _ hN
  refine (compareOpenings_le (view D A w.1) i j (tableWorld cache s) M (fun T ht => (hg T ht).1) hd
    (fun T ht => ?_) (w.1.2.2.log.map Prod.fst) (start_shared aes D A dealer high hw cache)).trans ?_
  · change (tableWorld cache s).1 (termInput (mixView D _ w.1.1) i T) = none
    rw [hidden_input D (hg T ht).2 _ _ i]
    exact start_hidden aes D A dealer high hw hO hN (hg T ht).2 cache
  · rw [List.length_map, hM]
    gcongr

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

section

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys
variable {C : Committee} {E : Type}

private def prefixError (D : Coalition C) : ℝ≥0∞ := ((2 + (C.n-D.1.card)*C.n : ℕ) : ℝ≥0∞) * unitError

private theorem budget_mul (q : ℕ) (hq : q ≤ 2^256) : (q : ℝ≥0∞) * unitError ≤ 1 := by
  have h : (q : ℝ≥0∞) ≤ (2:ℝ≥0∞)^256 := by exact_mod_cast hq
  exact (mul_le_mul' h (le_refl unitError)).trans_eq
    (ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)))

private theorem budget_mul_sq (q : ℕ) (hq : q ≤ 2^256) : (q : ℝ≥0∞) * unitError^2 ≤ unitError := by
  simpa only [pow_two, ← mul_assoc, one_mul] using mul_le_mul' (budget_mul q hq) (le_refl unitError)

private theorem term_count (hn : C.n ≤ 32) : termCount C ≤ 2^32 :=
  (Nat.choose_le_two_pow C.n _).trans (Nat.pow_le_pow_right (by decide) hn)

private theorem ideal_bad_le (D : Coalition C) (hn : C.n ≤ 32) (ht : 3 ≤ C.t)
    (q : ℕ) (hq : q ≤ 2^256) (log : List (HashInput × HashOutput)) (hl : log.length ≤ q)
    (sent : C.Party → C.Party → Option (Msg E)) :
    Pr{let own ← allParts (C := C)}[Bad D q own log sent ∨ CommitHit D own log] ≤ prefixError D := by
  have hT := term_count hn
  have small : termCount C ≤ 2^256 := hT.trans (by norm_num)
  have small' : termCount C * termCount C * C.n ≤ 2^256 :=
    (Nat.mul_le_mul (Nat.mul_le_mul hT hT) hn).trans (by norm_num)
  have old : Pr{let own ← allParts (C := C)}[Old D own log] ≤ unitError := by
    refine (old_le D log).trans ?_
    have h1 : unitError ≤ 1 := by norm_num [unitError]
    calc ↑log.length * (↑(termCount C) * unitError ^ C.t)
        ≤ ↑log.length * (↑(termCount C) * unitError ^ 3) := by
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le h1 ht))
      _ = (↑log.length * unitError) * (↑(termCount C) * unitError) * unitError := by ring
      _ ≤ 1 * 1 * unitError := by
          exact mul_le_mul' (mul_le_mul' (budget_mul _ (hl.trans hq)) (budget_mul _ small)) le_rfl
      _ = _ := by simp
  have halias : Pr{let own ← allParts (C := C)}[Alias D own (logView log sent)] ≤ unitError :=
    (alias_le D _ (by omega)).trans (budget_mul_sq _ small')
  have commit := prEvent_commitHit_le D log
  have cb : Pr{let own ← allParts (C := C)}[CommitHit D own log] ≤
      (((C.n-D.1.card)*C.n : ℕ) : ℝ≥0∞) * unitError := by
    refine commit.trans ?_
    rw [Nat.cast_mul log.length]
    calc _ = (((C.n-D.1.card)*C.n : ℕ) : ℝ≥0∞) * (↑log.length * unitError^2) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (budget_mul_sq _ (hl.trans hq))
  have eq : ∀ own : C.Party → Parts C, Bad D q own log sent ↔
      Old D own log ∨ Alias D own (logView log sent) := fun own => by simp [Bad, not_lt.2 hl]
  simp only [eq]
  refine (prEvent_or_le _ _ _).trans ((add_le_add ((prEvent_or_le _ _ _).trans
    (add_le_add old halias)) cb).trans_eq ?_)
  simp only [prefixError, Nat.cast_add, Nat.cast_ofNat]
  ring

private theorem prefix_le (aes : Aes) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
    (hn : C.n ≤ 32) (ht : 3 ≤ C.t) (D : Coalition C) (A : DkgForger HashSpec C E)
    (q : ℕ) (hq : DkgForgerHashBounded circuits settings ceremonies A q) (hq' : q ≤ 2^256)
    (cache : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl
      ((setupPrefix aes D (liftNet A.net)).run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[
      Bad D q z.1 z.2.2.log z.2.1.2.2] ≤ prefixError D := by
  obtain ⟨μ, hlen, hP⟩ := setupViewsHidden_of_logged circuits settings ceremonies aes (by omega)
    (setupEncLogged circuits settings ceremonies) D A q hq cache
  refine (hP (Bad D q)).trans (prEvent_bind_le_of_support' _ _ fun y hy => ?_)
  exact ideal_bad_le D hn ht q hq' y.1 (hlen y hy) y.2

end

section

variable {C : Committee} (D : Coalition C)

private theorem scale (a b : ℕ) (h : 2*a ≤ b) :
    (a : ℝ≥0∞) * unitError ≤ ENNReal.ofReal ((b : ℝ)/2^257) := by
  have hL : (a : ℝ≥0∞) * unitError = ENNReal.ofReal ((a : ℝ)/2^256) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
  rw [hL]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (by positivity) (by positivity), show (2 : ℝ)^257 = 2 * 2^256 from pow_succ' _ _]
  have h' : 2*(a : ℝ) ≤ b := by exact_mod_cast h
  rw [← mul_assoc, mul_comm (a : ℝ) 2]
  exact mul_le_mul_of_nonneg_right h' (by positivity)

private theorem constant_le (n d h : ℕ) (hd : 1 ≤ d) (hh : 3 ≤ h) (hh' : h ≤ n) :
    2 + h*n + 2*h.choose 2 ≤ n*h*(d*h) := by
  have h2 : 2 ≤ h*n := (show 2 ≤ 3*3 by decide).trans (Nat.mul_le_mul hh (hh.trans hh'))
  calc 2 + h*n + 2*h.choose 2 ≤ h*n + h*n + h*n :=
        Nat.add_le_add (Nat.add_le_add_right h2 _) ((two_mul_choose_two_le h).trans
          (Nat.mul_le_mul_left _ hh'))
    _ = 3*(n*h) := by ring
    _ ≤ h*(n*h) := Nat.mul_le_mul_right _ hh
    _ ≤ d*(h*(n*h)) := Nat.le_mul_of_pos_left _ hd
    _ = _ := by ring

private theorem errors_le (ht : 3 ≤ C.t) (hd : 1 ≤ D.1.card) (q : ℕ) (hq : q ≤ 2^256) :
    prefixError D + roundsError D q ≤ ENNReal.ofReal (coupleOpenEchoError D q) := by
  let h := C.n - D.1.card
  let a := 2 + h*C.n + 2*h.choose 2
  have hh : 3 ≤ h := by have := D.2; dsimp [h]; unfold Committee.n; omega
  have ca : a ≤ C.n*h*(D.1.card*h) := constant_le _ _ _ hd hh (Nat.sub_le _ _)
  let b := if D.1.card = C.t-1 then q*h.choose 2 else 0
  have cb : 2*b ≤ q*(D.1.card*h) := by
    by_cases he : D.1.card = C.t-1
    · have h' : h - 1 = D.1.card := by dsimp [h]; unfold Committee.n; omega
      have eq : 2 * h.choose 2 = D.1.card*h := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd, h',
          Nat.mul_comm]
      simp only [b, he, ite_true]
      rw [← he, ← eq]
      exact le_of_eq (by ring)
    · simp [b, he]
  have cr : prefixError D + roundsError D q ≤ ((a+b : ℕ) : ℝ≥0∞) * unitError := by
    change ((2+h*C.n : ℕ) : ℝ≥0∞)*unitError +
      (h.choose 2 : ℝ≥0∞)*(q*unitError^markerCount D+unitError) ≤ _
    by_cases he : D.1.card = C.t-1
    · simp only [a, b, markerCount, he, ite_true, pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      refine le_trans (show _ ≤ _ + (h.choose 2 : ℝ≥0∞)*unitError from le_add_right le_rfl) (le_of_eq ?_)
      ring
    · have he' : q*unitError^markerCount D + unitError ≤ unitError + unitError := by
        simpa only [markerCount, he, ite_false] using add_le_add (budget_mul_sq q hq) (le_refl unitError)
      refine (add_le_add le_rfl (mul_le_mul' le_rfl he')).trans_eq ?_
      simp only [a, b, he, ite_false, Nat.add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
  refine cr.trans (scale _ _ ?_)
  change 2*(a+b) ≤ (q+2*C.n*h)*(D.1.card*h)
  calc 2*(a+b) = 2*b + 2*a := by ring
    _ ≤ q*(D.1.card*h) + 2*(C.n*h*(D.1.card*h)) :=
      Nat.add_le_add cb (Nat.mul_le_mul_left _ ca)
    _ = _ := by ring

private theorem big_budget (ht : 3 ≤ C.t) (hd : 1 ≤ D.1.card) (q : ℕ) (hq : 2^256 ≤ q) :
    1 ≤ ENNReal.ofReal (coupleOpenEchoError D q) := by
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  unfold coupleOpenEchoError
  rw [one_le_div (by positivity)]
  have hh : 2 ≤ C.n - D.1.card := by have := D.2; unfold Committee.n; omega
  have hF : 2 ≤ D.1.card * (C.n-D.1.card) := hh.trans (Nat.le_mul_of_pos_left _ hd)
  have hN : 2^256*2 ≤ (q+2*C.n*(C.n-D.1.card))*(D.1.card*(C.n-D.1.card)) :=
    Nat.mul_le_mul (hq.trans (Nat.le_add_right _ _)) hF
  rw [show (2 : ℝ)^257 = 2^256*2 from pow_succ 2 256]
  exact_mod_cast hN

end

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

end

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys
variable {C : Committee} {E : Type}

/-- A predicate on the commit prefix can be charged once before bounding the remaining game. -/
private theorem bind_le {α β : Type} (m : SetupM C α) (g : α → SetupM C β) (init : TableState C)
    (cache : HashSpec.QueryCache) (P : α → Prop) (Q : β → Prop) (δ ε : ℝ≥0∞)
    (hP : Pr{let z ← (simulateQ HashSpec.romImpl (m.run' init)).run' cache}[P z] ≤ δ)
    (hQ : ∀ w ∈ support (m.run init), ¬ P w.1 → ∀ c,
      Pr{let z ← (simulateQ HashSpec.romImpl ((g w.1).run' w.2)).run' c}[Q z] ≤ ε) :
    Pr{let z ← (simulateQ HashSpec.romImpl ((m >>= g).run' init)).run' cache}[Q z] ≤ δ + ε := by
  have he : (m >>= g).run' init = m.run init >>= fun w => (g w.1).run' w.2 := by
    simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  rw [he, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => P w.1.1) _ (ε := ε)
    fun w hw hg => ?_).trans (add_le_add ?_ le_rfl)
  · exact hQ w.1 (mem_support_of_mem_support_simulateQ_run _ _ cache hw) hg w.2
  · simpa only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, prEvent_map] using hP

private theorem no_hit_run (aes : Aes) (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (hn : C.n ≤ 256) (dealer : Tsig.Dealer C) (cache : HashSpec.QueryCache)
    (h : ∀ (V : C.Party → C.Party → Parts C) (own : C.Party → Parts C) c, ¬ Hit D (mixView D V own) c) :
    Pr{let z ← (simulateQ HashSpec.romImpl ((setupPrefix aes D A >>=
        coupleOpenRest aes D dealer.publicParam (coalitionKeys D dealer) A).run'
          ⟨∅, ∅, ∅, [], []⟩)).run' cache}[event (E := E) D dealer z] ≤ 0 := by
  apply coupleOpen_prEvent_bind_le
  intro w hw c
  apply rest_le aes D hn A dealer hw c 0
  intro high cc
  exact (prEvent_eq_zero_of_forall_mem_support _ _ fun r _ => h _ _ _).le

/-- Under the committee size limit, `coupleOpenEchoError` bounds the probability of an
undetected pre-vote discrepancy without a late hit for each bounded forger, dealer and
initial cache. -/
private theorem echoRunRare (aes : Aes) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
    (hn : C.n ≤ 32) : CoupleOpenEchoRunRare aes circuits settings ceremonies (C := C) (E := E) := by
  intro D A q hq dealer cache
  by_cases hd : D.1 = ∅
  · exact (no_hit_run aes D (liftNet A.net) (by omega) dealer cache (noHit_empty D hd)).trans bot_le
  by_cases ht : C.t ≤ 2
  · exact (no_hit_run aes D (liftNet A.net) (by omega) dealer cache (noHit_small D ht)).trans bot_le
  have hd' : 1 ≤ D.1.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hd)
  by_cases hb : q ≤ 2^256
  · refine (bind_le _ _ _ cache (fun z : PrefixOut (liftNet A.net) => Bad D q z.1 z.2.2.log z.2.1.2.2)
      (event (E := E) D dealer) (prefixError D) (roundsError D q)
      (prefix_le aes circuits settings ceremonies hn (by omega) D A q hq hb cache) ?_).trans
      (errors_le D (by omega) hd' q hb)
    intro w hw hg c
    exact rest_le aes D (by omega) (liftNet A.net) dealer hw c _ (rounds_le aes D (by omega)
      (liftNet A.net) dealer q hw hg)
  · exact (prEvent_le_one _).trans (big_budget D (by omega) hd' q (by omega))

/-- Under the committee size limit, `coupleLateError` bounds the pre-vote discrepancy in the
raw seed generation game after excluding the other failure events. -/
theorem lateOpeningRareRaw [Field E] [Algebra Bit E] (aes : Aes) (Th : HashInput → HashOutput)
    (K : Constants C E) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
    (hn : C.n ≤ 32) : LateOpeningRareRaw aes Th K circuits settings ceremonies :=
  coupleOpen_lateOpeningRareRaw_of_echo aes circuits settings ceremonies Th K (by omega)
    (echoRunRare aes circuits settings ceremonies hn)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

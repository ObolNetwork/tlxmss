module

public import VCVio.OracleComp.EvalDist.Sum
public import ThresholdLeanXmssDkg.Mpc.Transport

/-!
# Composition of transport bounds

Weakening the relation and sequencing computations preserve the transport bound with the
corresponding error.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal MeasureTheory Set
open ThresholdLeanXmss.Mpc

noncomputable section

namespace ThresholdLeanXmss.Mpc

attribute [local instance] Classical.propDecidable

/-- The measure of the part of the open unit interval below `c`. -/
private def level (c : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) 1, if ENNReal.ofReal t < c then 1 else 0

private lemma measurable_ite_ofReal_lt (c : ℝ≥0∞) :
    Measurable fun t : ℝ => if ENNReal.ofReal t < c then (1 : ℝ≥0∞) else 0 :=
  Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const) measurable_const
    measurable_const

private lemma level_eq (c : ℝ≥0∞) : level c = volume ({t : ℝ | ENNReal.ofReal t < c} ∩ Ioo 0 1) := by
  have hs : MeasurableSet {t : ℝ | ENNReal.ofReal t < c} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have h : (fun t : ℝ => if ENNReal.ofReal t < c then (1 : ℝ≥0∞) else 0) =
      {t : ℝ | ENNReal.ofReal t < c}.indicator 1 := by
    funext t
    simp [Set.indicator]
  rw [level, h, lintegral_indicator_one hs, Measure.restrict_apply hs]

private lemma level_le (c : ℝ≥0∞) : level c ≤ c := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  rw [level_eq]
  calc volume ({t : ℝ | ENNReal.ofReal t < c} ∩ Ioo 0 1)
      ≤ volume (Ioo (0 : ℝ) c.toReal) := by
        refine measure_mono fun t ht => ⟨ht.2.1, ?_⟩
        exact (ENNReal.ofReal_lt_iff_lt_toReal ht.2.1.le hc).1 ht.1
    _ = c := by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hc]

private lemma le_level {c : ℝ≥0∞} (h : c ≤ 1) : c ≤ level c := by
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top one_ne_top h
  have hc1 : c.toReal ≤ 1 := by simpa using ENNReal.toReal_mono one_ne_top h
  rw [level_eq]
  calc c = volume (Ioo (0 : ℝ) c.toReal) := by
        rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hc]
    _ ≤ volume ({t : ℝ | ENNReal.ofReal t < c} ∩ Ioo 0 1) := by
        refine measure_mono fun t ht => ⟨?_, ht.1, ht.2.trans_le hc1⟩
        exact (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le hc).2 ht.2

/-- The integral over the levels of the probability that a level is below `φ` is the weighted sum
of `level ∘ φ`. -/
private lemma lintegral_prEvent_ofReal_lt {α : Type} (x : ProbComp α) (φ : α → ℝ≥0∞) :
    ∫⁻ t in Ioo (0 : ℝ) 1, Pr{let a ← x}[ENNReal.ofReal t < φ a] =
      ∑' a, Pr{let z ← x}[z = a] * level (φ a) := by
  set s := (support_finite x).toFinset
  have hzero : ∀ a ∉ s, Pr{let z ← x}[z = a] = 0 := fun a ha =>
    prEvent_eq_zero_of_not_mem_support x (by simpa [s] using ha)
  have hsum : ∀ t : ℝ, Pr{let a ← x}[ENNReal.ofReal t < φ a] =
      ∑ a ∈ s, Pr{let z ← x}[z = a] * (if ENNReal.ofReal t < φ a then 1 else 0) := by
    intro t
    rw [prEvent_eq_tsum_ite, tsum_eq_sum (s := s) fun a ha => by simp [hzero a ha]]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  simp_rw [hsum]
  rw [lintegral_finsetSum _ fun a _ => (measurable_ite_ofReal_lt (φ a)).const_mul _,
    tsum_eq_sum (s := s) fun a ha => by simp [hzero a ha]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_const_mul _ (measurable_ite_ofReal_lt (φ a)), level]

/-- Transport bounds the expectation of a weight in the unit interval by the expectation of any
weight that dominates it on related results, plus the transport error. -/
private lemma tsum_le_of_transports {α β : Type} {ε : ℝ≥0∞} {R : α → β → Prop} {x : ProbComp α}
    {y : ProbComp β} (h : Transports ε R x y) (φ : α → ℝ≥0∞) (ψ : β → ℝ≥0∞)
    (hφ : ∀ a, φ a ≤ 1) (hR : ∀ a b, R a b → φ a ≤ ψ b) :
    ∑' a, Pr{let z ← x}[z = a] * φ a ≤ ∑' b, Pr{let z ← y}[z = b] * ψ b + ε := by
  calc ∑' a, Pr{let z ← x}[z = a] * φ a
      ≤ ∑' a, Pr{let z ← x}[z = a] * level (φ a) :=
        tsum_le_tsum fun a => mul_le_mul_right (le_level (hφ a)) _
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, Pr{let a ← x}[ENNReal.ofReal t < φ a] :=
        (lintegral_prEvent_ofReal_lt x φ).symm
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, (Pr{let b ← y}[ENNReal.ofReal t < ψ b] + ε) :=
        lintegral_mono fun t => h _ _ fun a b hab ha => ha.trans_le (hR a b hab)
    _ = (∫⁻ t in Ioo (0 : ℝ) 1, Pr{let b ← y}[ENNReal.ofReal t < ψ b]) + ε := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    _ = ∑' b, Pr{let z ← y}[z = b] * level (ψ b) + ε := by
        rw [lintegral_prEvent_ofReal_lt y ψ]
    _ ≤ ∑' b, Pr{let z ← y}[z = b] * ψ b + ε := by
        gcongr with b
        exact level_le _

/-- A larger error and a weaker relation keep `Transports`. -/
theorem transports_mono {α β : Type} {ε ε' : ℝ≥0∞} {R R' : α → β → Prop} {x : ProbComp α}
    {y : ProbComp β} (hε : ε ≤ ε') (hR : ∀ a b, R a b → R' a b) (h : Transports ε R x y) :
    Transports ε' R' x y := fun p q hpq =>
  (h p q fun a b hab => hpq a b (hR a b hab)).trans (by gcongr)

/-- A computation transports to itself along equality, with no error. -/
theorem transports_of_eq {α : Type} (x : ProbComp α) : Transports 0 (· = ·) x x :=
  fun p q hpq => by
    rw [add_zero]
    exact prEvent_mono x p q fun a => hpq a a rfl

/-- The sequence rule of `Transports`. -/
theorem transports_bind : TransportsBind := by
  intro α β γ δ ε ε' R S x y f g h h' p q hpq
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  calc ∑' a, Pr{let z ← x}[z = a] * Pr{let c ← f a}[p c]
      ≤ ∑' b, Pr{let z ← y}[z = b] * (Pr{let d ← g b}[q d] + ε') + ε :=
        tsum_le_of_transports h _ _ (fun a => prEvent_le_one _)
          fun a b hab => h' a b hab p q hpq
    _ = ∑' b, Pr{let z ← y}[z = b] * Pr{let d ← g b}[q d] +
          (∑' b, Pr{let z ← y}[z = b]) * ε' + ε := by
        simp_rw [mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ ∑' b, Pr{let z ← y}[z = b] * Pr{let d ← g b}[q d] + 1 * ε' + ε := by
        gcongr
        exact tsum_prEvent_le_one y
    _ = ∑' b, Pr{let z ← y}[z = b] * Pr{let d ← g b}[q d] + (ε + ε') := by
        rw [one_mul, add_assoc, add_comm ε']

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.SplitBase

/-!
# The birthday bound of the term seeds

`seedCollision` proves `SeedCollision C`. The cause `collision` is fixed at the start and stays.

So its probability is the probability that two of the `M` uniform term seeds are equal.

The helper lemmas are in the namespace `Charge`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal Finset
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open Tsig (Point)

variable {C : Committee}

namespace Charge

/-- Two 256-bit values with the same four lanes are equal. -/
theorem lanes4_injective : Function.Injective Tsig.lanes4 := by
  intro v w h
  simp only [Tsig.lanes4] at h
  injection h with h0 h1 h2 h3
  have k0 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h0)
  have k1 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h1)
  have k2 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h2)
  have k3 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h3)
  simp only [BitVec.getLsbD_extractLsb'] at k0 k1 k2 k3
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i < 64 ∨ (64 ≤ i ∧ i < 128) ∨ (128 ≤ i ∧ i < 192) ∨ 192 ≤ i by omega) with h | h | h | h
  · simpa [h] using k0 i
  · have := k1 (i - 64)
    simp only [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, decide_true, Bool.true_and] at this
    exact this
  · have := k2 (i - 128)
    simp only [show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega, decide_true, Bool.true_and] at this
    exact this
  · have := k3 (i - 192)
    simp only [show i - 192 < 64 by omega, show 192 + (i - 192) = i by omega, decide_true, Bool.true_and] at this
    exact this

theorem card_bitVec : (Fintype.card (BitVec 256) : ℝ≥0∞) = 2 ^ 256 := by
  simp
  norm_num

/-- If `f a` never gives `q` when `p a` fails, then `mx >>= f` gives `q` at most as often as `mx`
gives `p`. -/
theorem probEvent_bind_le_of_ite {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (p : α → Prop)
    (q : β → Prop) (h : ∀ a, ¬p a → Pr{let z ← f a}[q z] = 0) : Pr{let z ← mx >>= f}[q z] ≤ Pr{let z ← mx}[p z] := by
  classical
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
  refine _root_.tsum_le_tsum fun a => ?_
  by_cases ha : p a
  · rw [ite_eq_left ha]; exact mul_le_of_le_one_right' (prEvent_le_one _)
  · rw [ite_eq_right ha, h a ha, mul_zero]

/-- An event that holds for at most one value at the entry `d` of each table has probability at most
`2^-256` under a uniform table. -/
theorem probEvent_update_le {Ω : Type} [Fintype Ω] [DecidableEq Ω] [SampleableType (Ω → BitVec 256)]
    (E : (Ω → BitVec 256) → Prop) (d : Ω)
    (h : ∀ g x y, E (Function.update g d x) → E (Function.update g d y) → x = y) :
    Pr{let z ← $ᵗ (Ω → BitVec 256)}[E z] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  classical
  let : MeasurableSpace (BitVec 256) := ⊤
  have hupd : (($ᵗ BitVec 256) >>= fun u => ($ᵗ (Ω → BitVec 256)) >>= fun g =>
      (pure (Function.update g d u) : ProbComp (Ω → BitVec 256))) =ᵈ ($ᵗ (Ω → BitVec 256) >>= pure) :=
    EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update ($ᵗ BitVec 256) ($ᵗ (Ω → BitVec 256))
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample d pure)
  rw [bind_pure] at hupd
  rw [← ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans hupd).prEvent_eq E]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun g _ => ?_
  rw [bind_pure_comp, prEvent_map, SampleableType.prEvent_uniformSample, card_bitVec]
  have hcard : (Finset.univ.filter (E ∘ Function.update g d)).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy => h g x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  rw [ENNReal.div_eq_inv_mul]
  calc ((2 : ℝ≥0∞) ^ 256 : ℝ≥0∞)⁻¹ * ((Finset.univ.filter (E ∘ Function.update g d)).card : ℝ≥0∞)
      ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ * 1 := by gcongr; exact_mod_cast hcard
    _ = _ := mul_one _

/-- A uniform table has a collision with probability at most `C(|Ω|, 2) / 2 ^ 256`. -/
theorem probEvent_not_injective {Ω : Type} [Fintype Ω] [DecidableEq Ω] [SampleableType (Ω → BitVec 256)] :
    Pr{let g ← $ᵗ (Ω → BitVec 256)}[¬Function.Injective g] ≤
      (Fintype.card Ω).choose 2 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let E : Finset Ω → (Ω → BitVec 256) → Prop := fun s g => ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ g a = g b
  calc Pr{let g ← $ᵗ (Ω → BitVec 256)}[¬Function.Injective g]
      ≤ Pr{let g ← $ᵗ (Ω → BitVec 256)}[∃ s ∈ powersetCard 2 (univ : Finset Ω), E s g] := by
        refine prEvent_mono_of_support _ _ _ fun g _ hg => ?_
        simp only [Function.Injective, not_forall] at hg
        obtain ⟨a, b, hab, hne⟩ := hg
        exact ⟨{a, b}, by simp [mem_powersetCard, Finset.card_pair hne], a, by simp, b, by simp, hne, hab⟩
    _ ≤ ∑ s ∈ powersetCard 2 (univ : Finset Ω), Pr{let z ← $ᵗ (Ω → BitVec 256)}[E s z] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _s ∈ powersetCard 2 (univ : Finset Ω), (2 ^ 256 : ℝ≥0∞)⁻¹ := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
        refine (prEvent_mono_of_support _ _ _ fun g _ (hg : E {a, b} g) => (?_ : g a = g b)).trans
          (probEvent_update_le (fun g => g a = g b) a fun g x y hx hy => ?_)
        · obtain ⟨c, hc, d, hd, hcd, h⟩ := hg
          simp only [mem_insert, mem_singleton] at hc hd
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact absurd rfl hcd
          · exact h
          · exact h.symm
          · exact absurd rfl hcd
        · simp only [Function.update_self, Function.update_of_ne hab.symm] at hx hy
          rw [hx, hy]
    _ = (Fintype.card Ω).choose 2 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

/-! ## The eager world from its start values -/

/-- The eager world samples the master key, `f` and the slots, and then runs `shadowRun`. -/
theorem eagerWorld_run_eq {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) :
    (eagerWorld C false).world.run distinguisher = sampleMasterKey >>= fun master =>
      $ᵗ (Point → BitVec 128) >>= fun f => $ᵗ (C.Term × Point → HashOutput) >>= fun u =>
        shadowRun distinguisher master f u := by
  rw [World.run, EthLib.Cryptography.SufCma.runIn_randomOracleModel]
  simp [TableWorld.world, eagerWorld, StateT.run'_eq, OracleSpec.simulateQ_romImpl_liftM_run, shadowRun,
    EthLib.Cryptography.SufCma.runIn_randomOracleModel]

/-- With distinct seeds at the start, no output of the stopped run has the cause `collision`. -/
theorem World.stoppedFrom_not_collision (world : World C) {α : Type}
    (distinguisher : OracleComp (DistinguisherSpec C) α) (s : world.State) (hs : Function.Injective (world.seeds s))
    (c : Cache) :
    ∀ z ∈ support ((simulateQ HashSpec.romImpl (world.stoppedFrom distinguisher s)).run' c), z.2 ≠ some .collision := by
  intro z hz
  replace hz := support_simulateQ_run'_subset _ _ _ hz
  rw [World.stoppedFrom_eq] at hz
  simp only [hs, ↓reduceIte, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have key : ∀ (t : (DistinguisherSpec C).Domain) (st : world.State × Option (Stop C)), st.2 ≠ some .collision →
      ∀ r ∈ support ((world.stoppedOracle t).run st), r.2.2 ≠ some .collision := by
    intro t st hst r hr
    simp only [World.stoppedOracle, StateT.run_mk, World.stoppedStep] at hr
    split_ifs at hr with h1 h2
    · simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact hst
    · simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp
    · simp only [support_map, Set.mem_image] at hr
      obtain ⟨r', -, rfl⟩ := hr
      simp
  -- The invariant holds along the run of the distinguisher.
  have hinv : ∀ {β : Type} (oa : OracleComp (DistinguisherSpec C) β) (st : world.State × Option (Stop C)),
      st.2 ≠ some .collision → ∀ r ∈ support ((simulateQ world.stoppedOracle oa).run st), r.2.2 ≠ some .collision := by
    intro β oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro st hst r hr
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact hst
    | query_bind t k ih =>
      intro st hst r hr
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨w, hw, hr⟩ := hr
      exact ih w.1 w.2 (key t st hst w hw) r hr
  exact hinv distinguisher _ (by simp) w hw

/-! ## The birthday bound -/

/-- The term seeds of a uniform master key collide with probability at most `C(M, 2) / 2^256`. -/
theorem prob_seeds_not_injective :
    Pr{let master ← sampleMasterKey (C := C)}[¬Function.Injective master.seeds] ≤
      (((termCount C).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  unfold sampleMasterKey
  refine (probEvent_bind_le_of_ite _ _ (fun g => ¬Function.Injective g) _ fun g hg => ?_).trans ?_
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun master hmaster => ?_
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmaster
    obtain ⟨_, -, rfl⟩ := hmaster
    intro h
    exact h fun a b hab => not_not.mp hg (lanes4_injective hab)
  · rw [← card_term C, div_eq_mul_inv]
    exact probEvent_not_injective

end Charge

/-- The birthday bound for two terms with one seed. -/
theorem seedCollision (C : Committee) : SeedCollision C := by
  intro α distinguisher
  rw [Charge.eagerWorld_run_eq]
  refine (Charge.probEvent_bind_le_of_ite _ _ (fun master => ¬Function.Injective master.seeds) _
    fun master hmaster => ?_).trans Charge.prob_seeds_not_injective
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
  simp only [mem_support_bind_iff] at hz
  obtain ⟨f, -, u, -, hz⟩ := hz
  rw [shadowRun, EthLib.Cryptography.SufCma.runIn_randomOracleModel] at hz
  exact Charge.World.stoppedFrom_not_collision (eagerWorld C false).world distinguisher (eagerState false master f u, Log.empty)
    (not_not.mp hmaster) ∅ z hz

end ThresholdLeanXmss.Tprf

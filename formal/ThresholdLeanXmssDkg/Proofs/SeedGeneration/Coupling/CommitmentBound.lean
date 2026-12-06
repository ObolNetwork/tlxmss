module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentCharge
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentErase
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentLength
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentSupport
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentZero

/-!
# Two openings before the seed vote

The log can have one unlogged honest partner per header. Counting these partners bounds the
probability of two openings for the same commitment.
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

private def honestEntry (a : Allowed C) (t : HashSpec.QueryCache) (j i : C.Party) : Log :=
  ((a (j,i)).bind fun x => (t x).map fun y => (x,y)).toList

private theorem entry_mem (a : Allowed C) (t : HashSpec.QueryCache) (j i : C.Party) (e : HashInput × HashOutput) :
    e ∈ honestEntry a t j i ↔ a (j,i) = some e.1 ∧ t e.1 = some e.2 := by
  cases e with
  | mk x y =>
    cases h : a (j,i) with
    | none => simp [honestEntry,h]
    | some u =>
      cases ht : t u with
      | none => simp [honestEntry,h,ht]; rintro rfl; simp [ht]
      | some v =>
        simp [honestEntry,h,ht]
        constructor <;> rintro ⟨rfl,hv⟩ <;> simp_all

private theorem bad_of_hit {s : TableState C} (hlog : CoupleOpenLogInTable s) (a : Allowed C)
    (h : Hit (honestEntry a s.table) s.log) : Bad C s.table := by
  obtain ⟨e,he,j,i,f,hf,r,r',hd,hd',hr,hy⟩ := h
  have hentry : s.table f.1 = some f.2 := (List.mem_append.1 hf).elim (hlog f)
    (fun hm => ((entry_mem _ _ _ _ _).1 hm).2)
  exact ⟨(j,i),e.1,⟨⟨r,hd⟩,by rw [hlog _ he]; rfl⟩,f.1,⟨⟨r',hd'⟩,by rw [hentry]; rfl⟩,
    (fun eq => hr (Option.some.inj (hd.symm.trans (eq ▸ hd')))), by
      rw [hlog _ he, hentry, coupleOpen_seedOfOutput_injective hy]⟩

private theorem hit_iff_bad (a : Allowed C) (s : TableState C) (hc : Covered a s)
    (hl : CoupleOpenLogInTable s) : Hit (honestEntry a s.table) s.log ↔ Bad C s.table := by
  refine ⟨bad_of_hit hl a, ?_⟩
  rintro ⟨p,x,hx,y,hy,hne,ht⟩
  have make {x y : HashInput} (hx : x ∈ row s.table p) (hy : y ∈ row s.table p)
      (hne : x ≠ y) (ht : s.table x = s.table y) (e : HashInput × HashOutput) (he : e ∈ s.log)
      (hex : e.1 = x) : Hit (honestEntry a s.table) s.log := by
    obtain ⟨r,hd⟩ := hx.1
    obtain ⟨r',hd'⟩ := hy.1
    have hne' : r ≠ r' := by
      rintro rfl
      exact hne ((decode_bytes hd).trans (decode_bytes hd').symm)
    have hv : s.table y = some e.2 := ht.symm.trans (hex ▸ hl e he)
    have hm : (y,e.2) ∈ s.log ++ honestEntry a s.table p.1 p.2 := by
      rcases hc p y hy with h | ⟨f,hf,ef⟩
      · exact List.mem_append_right _ ((entry_mem _ _ _ _ _).2 ⟨h,hv⟩)
      · have hfv := hl f hf
        rw [ef,hv] at hfv
        have hf' : f = (y,e.2) := Prod.ext ef (Option.some.inj hfv).symm
        exact List.mem_append_left _ (hf' ▸ hf)
    exact ⟨e,he,p.1,p.2,_,hm,r,r',hex ▸ hd,hd',hne',rfl⟩
  rcases hc p x hx with ha | ⟨e,he,heq⟩
  · rcases hc p y hy with h | ⟨f,hf,hfy⟩
    · exact (hne (Option.some.inj (ha.symm.trans h))).elim
    · exact make hy hx (Ne.symm hne) ht.symm f hf hfy
  · exact make hx hy hne ht e he heq

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys
variable {C : Committee} {E : Type}

private theorem after_log (m : SetupM C Unit) (s : TableState C) (c : HashSpec.QueryCache) :
    Pr{let b ← after m (fun _ s _ => pure (decide (TwoOpenings C s.log))) s c}[b = true] =
      Pr{let z ← (simulateQ HashSpec.romImpl (m.run s)).run' c}[TwoOpenings C z.2.log] := by
  simp only [after, bind_pure_comp, StateT.run'_eq, prEvent_map, decide_eq_true_eq]

/-- The pre-vote log has a birthday bound with one extra input per header. -/
private theorem pre_vote (hn : C.n ≤ 256) (aes : Aes) (D : Coalition C)
    (A : NetAdversary HashSpec C E) (start step : ℕ) (hstart : IsQueryBoundP A.start
      (IsNetHash HashSpec) start) (hr : ∀ st msg, IsQueryBoundP (A.round st msg) (IsNetHash HashSpec) step)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) (cache : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl ((run aes D (liftNet A) param coalition).run
      ⟨∅, ∅, ∅, [], []⟩)).run' cache}[TwoOpenings C z.2.log] ≤
      ((start + 3*step + 1).choose 2 : ℝ≥0∞) * eps := by
  let init : TableState C := ⟨∅, ∅, ∅, [], []⟩
  let m := experiment aes D true (liftNet A) param coalition
  let B := (start + 3*step + 1).choose 2
  rw [← experiment_eq, ← after_log]
  rw [(erase_law aes D (liftNet A) param coalition init cache).prEvent_eq (· = true), after_log]
  refine (prEvent_mono_of_support _ _ (fun z => Bad C z.2.table ∧ pairs C z.2.table ≤ B)
    (fun z hz ho => ?_)).trans (pr_bad_cap m ((pays_closed hn aes D).experiment_ok _ _ _ _) B cache)
  have hz' := support_simulateQ_run'_subset HashSpec.romImpl (m.run init) cache hz
  obtain ⟨a,ha⟩ := experiment_covered aes D hn (liftNet A) param coalition z hz'
  have hlen := experiment_length aes D true A start step hstart hr param coalition init z hz'
  have hlog := experiment_logged aes D true (liftNet A) param coalition init (fun e he => by
    simp [init] at he) z hz'
  exact ⟨(hit_iff_bad a z.2 ha hlog).1 (hit_of_twoOpenings _ ho), (pairs_le_log hn a z.2 ha).trans
    (Nat.choose_le_choose 2 (Nat.add_le_add_right (by simpa [init] using hlen) 1))⟩

private theorem charge_le_error (C : Committee) {B q : ℕ} (h : B ≤ q.choose 2) :
    (B : ℝ≥0∞) * eps ≤ ENNReal.ofReal (coupleExtractTargetsError C q) := by
  have hscale : (B : ℝ≥0∞) * eps = ENNReal.ofReal ((B : ℝ) / 2 ^ 256) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
  rw [hscale]
  apply ENNReal.ofReal_le_ofReal
  unfold coupleExtractTargetsError
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnat : B * 2 ≤ q ^ 2 + 2*q*(commitTargets C - 1) := by
    rw [Nat.choose_two_right] at h
    have hl : B*2 ≤ q*(q-1) := by omega
    exact (hl.trans (Nat.mul_le_mul_left q (Nat.sub_le _ _))).trans
      (by rw [sq]; exact Nat.le_add_right _ _)
  have hreal : (B : ℝ)*2 ≤ ((q ^ 2 + 2*q*(commitTargets C - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  calc (B : ℝ) * 2^257 = ((B : ℝ)*2) * 2^256 := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hreal (by positivity)

/-- When operator indices fit in a byte, the extraction bound covers two openings in the setup
run. -/
private theorem run_rare (hn : C.n ≤ 256) (aes : Aes) (circuits : RowCircuits) (settings : Settings)
    (ceremonies : ℕ) : TwoOpeningsRunRareTargets aes circuits settings ceremonies (C := C) (E := E) := by
  intro D A q hb pub bottom cache
  obtain ⟨start,step,main,hq,hstart,hr,_⟩ := hb
  rw [flag_eq aes D A pub bottom cache]
  by_cases he : step = 0
  · subst step
    have h := start_only aes D A.net start hstart hr pub.publicKey.publicParam pub.coalition cache
    rw [← Nat.choose_two_right] at h
    exact h.trans (charge_le_error C (Nat.choose_le_choose 2 (by omega)))
  · have hfour : 4 ≤ ceremonyRounds C circuits settings ceremonies := by
      unfold ceremonyRounds
      exact Nat.le_add_right _ _
    have hmul := Nat.mul_le_mul_right step hfour
    have hslack : start + 3*step + 1 ≤ q := by omega
    exact (pre_vote hn aes D A.net start step hstart hr pub.publicKey.publicParam pub.coalition
      cache).trans (charge_le_error C (Nat.choose_le_choose 2 hslack))

/-- The extraction error bounds the probability of two openings in the forgery game. -/
theorem rare [Field E] [Algebra Bit E] (hn : C.n ≤ 256) (aes : Aes) (Th : HashInput → HashOutput)
    (K : Constants C E) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ) :
    TwoOpeningsRareTargets aes Th K circuits settings ceremonies :=
  twoOpeningsRareTargets_of_setup aes Th K circuits settings ceremonies
    (twoOpeningsSetupRareTargets_of_run aes Th circuits settings ceremonies
      (run_rare hn aes circuits settings ceremonies))

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

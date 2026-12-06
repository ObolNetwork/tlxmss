module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckInv

/-!
# Soundness of the first coin

The difference between the first claim and its target is a polynomial in the coins. Goyal and
Song's delinearization bound controls its roots.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal Finset

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [bitAlgebra : Algebra Bit E] (K : Constants C E)
  (R : Run C P)

/-- The additive error at flat position `k` of the counts `counts`. -/
private def flatError (st : C.Party → Option (ExecState C P)) (counts : List ℕ) (k : ℕ) : Bit :=
  match flatPos counts k with
  | some (m, g) => deviation R.D st m g
  | none => 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When each honest operator is live and no copy splits, the bad event of the first coin is the
zero of the polynomial of the coins in the additive errors at the flat positions. -/
private theorem firstBad_iff (N : ℕ) (hN : N ≠ 0) (counts : List ℕ) (st : C.Party → Option (ExecState C P))
    (live : AllLive R.D st) (split : NoSplit st)
    (hcounts : ∀ i a, st i = some a → a.tuples.map (·.count) = counts) (τ : List E) :
    firstBad K R N st τ ↔
      ∑ a ∈ range (2 ^ coins N), coinProduct τ 0 (coins N) a *
        soundWeightError K N (flatError R st counts) a = 0 := by
  have held : ∀ (part : Tuple C → Shares C Bit),
      (∀ T (τ τ' : Tuple C), τ.x T = τ'.x T ∧ τ.y T = τ'.y T ∧ τ.z T = τ'.z T →
        part τ T = part τ' T) →
      ∀ i, i ∉ R.D.1 → ∀ T, i ∈ C.holders T →
        ((st i).map fun a => liftedPart (E := E) a.tuples part).getD 0 T =
          fun k => algebraMap Bit E (flatShare R.D st counts part T k) := by
    intro part hpart i hi T hT
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (live i hi)
    rw [ha, Option.map_some, Option.getD_some]
    exact liftedPart_flatShare R.D st counts live split hcounts part hpart i a ha hi T hT
  have identity := sound_initial_identity K R.D N hN (flatShare R.D st counts (·.x))
    (flatShare R.D st counts (·.y)) (flatShare R.D st counts (·.z))
    (fun i => ((st i).map fun a => liftedPart a.tuples (·.x)).getD 0)
    (fun i => ((st i).map fun a => liftedPart a.tuples (·.y)).getD 0)
    (fun i => ((st i).map fun a => liftedPart a.tuples (·.z)).getD 0)
    (held _ fun _ _ _ h => h.1) (held _ fun _ _ _ h => h.2.1) (held _ fun _ _ _ h => h.2.2) τ
  have errors : (fun k => shareValue (flatShare R.D st counts (·.z)) k -
      shareValue (flatShare R.D st counts (·.x)) k * shareValue (flatShare R.D st counts (·.y)) k) =
      flatError R st counts := by
    funext k
    unfold flatError
    cases hk : flatPos counts k with
    | none => simp [shareValue, flatShare, hk]
    | some p =>
      obtain ⟨m, g⟩ := p
      unfold shareValue
      rw [sum_flatShare R.D st _ _ k m g hk, sum_flatShare R.D st _ _ k m g hk,
        sum_flatShare R.D st _ _ k m g hk, CharTwo.sub_eq_add]
      rfl
  rw [errors] at identity
  unfold firstBad soundInitialBad
  rw [← sub_eq_zero, identity]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- The coin product reads only the coins below `offset + width`. -/
private theorem coinProduct_take (τ : List E) {n offset width : ℕ} (h : offset + width ≤ n) (a : ℕ) :
    coinProduct (τ.take n) offset width a = coinProduct τ offset width a := by
  unfold coinProduct
  refine Finset.prod_congr rfl fun b hb => ?_
  have hlt : offset + b < n := by have := Finset.mem_range.1 hb; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt, ite_true]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The bad event of the first coin reads only the first `coins N` values of the coin. -/
private theorem firstBad_take (N : ℕ) (hN : N ≠ 0) (st : C.Party → Option (ExecState C P)) (τ : List E) :
    firstBad K R N st (τ.take (coins N)) ↔ firstBad K R N st τ := by
  have hs := sliceBits_le_coins hN
  have h1 : 0 + sliceBits ≤ coins N := by omega
  have h2 : 0 + (sliceBits - 0) ≤ coins N := by omega
  have h3 : sliceBits + (coins N - sliceBits) ≤ coins N := by omega
  unfold firstBad soundInitialBad ThresholdLeanXmss.Dkg.claimOf
    ThresholdLeanXmss.Dkg.wordWeightOf sliceWeight
  simp only [coinProduct_take τ h1, coinProduct_take τ h2, coinProduct_take τ h3]

/-- A uniform vector of `n + m` values, read at its first `n` values, is a uniform vector of `n`
values. -/
private theorem prEvent_uniform_castAdd
    {E : Type} [Field E] [Algebra Bit E] [Fintype E] [SampleableType E] (n m : ℕ) (G : (Fin n → E) → Prop) :
    Pr{let v ← $ᵗ (Fin (n + m) → E)}[G (fun i => v (Fin.castAdd m i))] =
      Pr{let u ← $ᵗ (Fin n → E)}[G u] := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter fun v : Fin (n + m) → E => G (fun i => v (Fin.castAdd m i))).card =
      (Finset.univ.filter G).card * Fintype.card E ^ m := by
    rw [← Finset.card_map (Fin.appendEquiv n m).symm.toEmbedding]
    have : (Finset.univ.filter fun v : Fin (n + m) → E => G (fun i => v (Fin.castAdd m i))).map
        (Fin.appendEquiv n m).symm.toEmbedding = (Finset.univ.filter G) ×ˢ Finset.univ := by
      ext p
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true, Equiv.symm_symm]
      simp [Fin.appendEquiv]
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hE : (Fintype.card E : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have hE' : (Fintype.card E : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [hcard, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, pow_add, ENNReal.mul_div_mul_right _ _ hE hE']

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With an additive error at a position of the counts, a uniform coin makes the claim of the
first slice right with probability at most `coins N / (|E| - 2)` (Goyal and Song, Lemma 4). -/
private theorem firstBad_uniform_short [Fintype E] [SampleableType E] (N : ℕ) (hN : N ≠ 0) (counts : List ℕ)
    (hsum : counts.sum ≤ N) (st : C.Party → Option (ExecState C P)) (live : AllLive R.D st)
    (split : NoSplit st) (hcounts : ∀ i a, st i = some a → a.tuples.map (·.count) = counts)
    (m g : ℕ) (hm : m < counts.length) (hg : g < counts.getD m 0)
    (hd : deviation R.D st m g ≠ 0) :
    Pr{let v : Fin (coins N) → E ← $ᵗ (Fin (coins N) → E)}[firstBad K R N st (List.ofFn v)] ≤
      (coins N : ℝ≥0∞) / (Fintype.card E - 2 : ℕ) := by
  obtain ⟨k, hk, hflat⟩ := sound_flatPos_surj counts m g hm hg
  have he : ∃ a < 2 ^ coins N, soundWeightError K N (flatError R st counts) a ≠ 0 :=
    soundWeightError_nonzero K N _ ⟨k, lt_of_lt_of_le hk (hsum.trans (sound_padding N)),
      by unfold flatError; rw [hflat]; exact hd⟩
  refine le_trans (prEvent_mono_of_support _ _ _ fun v _ hbad => ?_)
    (sound_delinearization K (coins N) _ he)
  exact (firstBad_iff K R N hN counts st live split hcounts _).1 hbad

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The bound of `firstBad_uniform_short` also holds with the comparison weights because the event
reads only the first `coins N` values. -/
theorem firstBad_uniform [Fintype E] [SampleableType E] (N : ℕ) (hN : N ≠ 0) (counts : List ℕ)
    (hsum : counts.sum ≤ N) (st : C.Party → Option (ExecState C P)) (live : AllLive R.D st)
    (split : NoSplit st) (hcounts : ∀ i a, st i = some a → a.tuples.map (·.count) = counts)
    (m g : ℕ) (hm : m < counts.length) (hg : g < counts.getD m 0)
    (hd : deviation R.D st m g ≠ 0) :
    Pr{let v ← $ᵗ (Fin (coins N + Nat.clog 2 (viewBitsOf N)) → E)}[
      firstBad K R N st (List.ofFn v)] ≤ (coins N : ℝ≥0∞) / (Fintype.card E - 2 : ℕ) := by
  have e : ∀ v : Fin (coins N + Nat.clog 2 (viewBitsOf N)) → E, firstBad K R N st (List.ofFn v) ↔
      firstBad K R N st (List.ofFn fun i => v (Fin.castAdd _ i)) := fun v => by
    rw [← firstBad_take K R N hN st (List.ofFn v)]
    congr! 1
    apply List.ext_getElem <;> simp
  simp only [e]
  rw [prEvent_uniform_castAdd (coins N) _ fun u => firstBad K R N st (List.ofFn u)]
  exact firstBad_uniform_short K R N hN counts hsum st live split hcounts m g hm hg hd

/-- Each nonzero additive error of the emulated run at a check is at a bit inside the counts of
the tuples. -/
def CheckTails (real : Hash C (OracleComp (unifSpec + hs))) (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ {σ : Type} (cL cR : Cut C P (World hs C) σ),
      Related real R pre s cL cR → ∀ k g, deviation R.D cR.1.2 k g ≠ 0 →
        k < s.tupleCounts.length ∧ g < s.tupleCounts.getD k 0

/-- The first-coin bound and localization of errors establish the initial slice invariant. -/
theorem checkFirst_of_firstBound [Fintype E] (real : Hash C (OracleComp (unifSpec + hs)))
    (bound : FirstBound K real P) (tails : CheckTails real P) (R : Run C P) (proper : R.Proper)
    (s : Sym) (pre : Program P)
    (path : pre ++ [.check] <+: R.program) (hsym : pre.symFrom Sym.start = some s)
    (hst : s.stage = .rerandomized) (net₀ : NetAdversary hs C E)
    (cL cR : Cut C P (World hs C) net₀.State) (rel : Related real R pre s cL cR) :
    Transports (ENNReal.ofReal ((coins s.tupleBits : ℝ) / (Fintype.card E - 2)))
      (SliceInv real K R pre s s.tupleBits 0)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cL)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cR) :=
  checkFirst_of_bound K real bound R proper s pre path hsym hst net₀ cL cR rel
    (tails R proper s pre path hsym hst cL cR rel)

omit [Field E] in
/-- The error of the first conjunct of `CheckSteps` in the form of `firstBad_uniform`. -/
theorem ofReal_coins_div [Fintype E] (N : ℕ) (hE : 2 < Fintype.card E) :
    ENNReal.ofReal ((coins N : ℝ) / (Fintype.card E - 2)) =
      (coins N : ℝ≥0∞) / (Fintype.card E - 2 : ℕ) := by
  have pos : (0 : ℝ) < (Fintype.card E : ℝ) - 2 := by
    have : (2 : ℝ) < Fintype.card E := by exact_mod_cast hE
    linarith
  rw [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast]
  congr 1
  rw [show ((Fintype.card E : ℝ) - 2) = ((Fintype.card E - 2 : ℕ) : ℝ) by
    rw [Nat.cast_sub hE.le]; norm_num]
  exact ENNReal.ofReal_natCast _

end ThresholdLeanXmss.Mpc

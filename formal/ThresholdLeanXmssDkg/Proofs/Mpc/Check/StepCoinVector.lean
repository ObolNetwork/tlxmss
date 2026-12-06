module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepFrontStages

/-!
# The uniform law of a coin of many elements

The draws of a coin of `count` elements in the emulated run couple with themselves with the elements
of one hidden term shifted by any `u` (`coinDrawsOf_shift`, by the law of a fresh block).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P) (real : Hash C (OracleComp (unifSpec + hs)))

/-- The draws of a coin round of `count` elements from the entries `st`. -/
abbrev coinDrawsOf {ρ₀ α : Type} (count : ℕ) (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀) (w : World hs C) :
    ProbComp ((C.Party → Option (PrssOutput C E)) × World hs C) :=
  (OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound (coinLoc K R real ctx lbl count)
    (coinOut K ctx count) (fun e rz inbox => pure (g e rz inbox)) st).1)).run w

omit [Field E] [Algebra Bit E] in
/-- The coupling of the local steps of all operators with themselves, from the coupling of the
local steps of each live honest operator that keeps a relation `J` of the worlds. -/
private theorem entryLocals_transports_of {ρ₀ ρ α : Type} (st : C.Party → Option ρ₀) (w : World hs C)
    (J : World hs C → World hs C → Prop) (start : J w w)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ) (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (Q : C.Party → ρ → ρ → Prop)
    (hloc : ∀ i a, i ∉ R.D.1 → st i = some a → ∀ wL wR, J wL wR →
      Transports 0 (fun x y : ρ × World hs C => Q i x.1 y.1 ∧ J x.2 y.2)
        ((simulateQ worldImpl (loc a)).run wL) ((simulateQ worldImpl (loc a)).run wR)) :
    Transports 0
      (fun x y : (C.Party → Option ρ) × World hs C =>
        (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ st i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
          ∀ rL rR, x.1 i = some rL → y.1 i = some rR → Q i rL rR) ∧ J x.2 y.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound loc out post st).1)).run w)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound loc out post st).1)).run w) := by
  refine transports_sequenceFin J _ _
    (fun i (x y : Option ρ) =>
      (x = none ↔ (i ∈ R.D.1 ∨ st i = none)) ∧ (y = none ↔ x = none) ∧
        ∀ rL rR, x = some rL → y = some rR → Q i rL rR)
    (fun i wL wR inv => ?_) w w start
  unfold roundLocal cutRound
  by_cases hi : i ∈ R.D.1
  · simp only [hi, ite_true, StateT.run_pure]
    exact transports_pure _ _ _ ⟨⟨by simp, Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
  · simp only [hi, ite_false]
    cases ha : st i with
    | none =>
      simp only [Option.map_none, StateT.run_pure]
      exact transports_pure _ _ _ ⟨⟨by simp, Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
    | some a =>
      simp only [Option.map_some, worldRoles, StateT.run_map]
      refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
        (transports_map_map (hloc i a hi ha wL wR inv) _ _)
      rintro x y ⟨x₀, y₀, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨⟨by simp, by simp, fun rL rR hL hR => by
        obtain rfl : x₀.1 = rL := Option.some.inj hL
        obtain rfl : y₀.1 = rR := Option.some.inj hR
        exact h1⟩, h2⟩

/-- The shift `u` on the elements of the term `T₀`, and no shift on each other name. -/
private def termShift (T₀ : C.Term) (u : ℕ → E) : KeyName C → ℕ → E := fun n =>
  if n = .term T₀ then u else fun _ => 0

/-- The draws of a coin of `count` elements in the emulated run couple with themselves with the
elements of the hidden term `T₀` shifted by `u`. -/
private theorem coinDrawsOf_shift {ρ₀ α : Type} (count : ℕ) (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀) (ρ : ℕ)
    (w : World hs C) (window : R.window ρ) (freshW : FreshFrom R ρ w)
    (keysR : ∀ i b, i ∉ R.D.1 → st i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ)
    (T₀ : C.Term) (hidden : Hidden R.D (.term T₀)) (u : ℕ → E) :
    Transports 0
      (fun x y : (C.Party → Option (PrssOutput C E)) × World hs C =>
        ∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ st i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
          ∀ ra rb, x.1 i = some ra → y.1 i = some rb → DrawShift i (termShift T₀ u) count ra rb)
      (coinDrawsOf K R real count ctx lbl g st w) (coinDrawsOf K R real count ctx lbl g st w) := by
  have hδ : ∀ n, ¬ Hidden R.emuRun.D n → termShift T₀ u n = fun _ => 0 := fun n hn => by
    have ne : n ≠ .term T₀ := fun e => hn (e ▸ hidden)
    simp [termShift, ne]
  have start : BlockInv K R.emuRun.D R.emuRun.keyL R.emuRun.keyR ρ 1 (termShift T₀ u) w w w w :=
    { hash := rfl
      leL := le_rfl
      leR := le_rfl
      newL := fun x hx => Or.inl hx
      newR := fun x hx => Or.inl hx
      blocks := fun n k _ => Or.inl fun b => ⟨by
          by_contra no
          exact lt_irrefl _ (freshW _ (Option.isSome_iff_ne_none.2 no) window), by
          by_contra no
          exact lt_irrefl _ (freshW _ (Option.isSome_iff_ne_none.2 no) window)⟩ }
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun x y h => h.1)
    (entryLocals_transports_of R st w
      (BlockInv K R.emuRun.D R.emuRun.keyL R.emuRun.keyR ρ 1 (termShift T₀ u) w w) start
      (coinLoc K R real ctx lbl count) (coinOut K ctx count) (fun a rz inbox => pure (g a rz inbox))
      (fun i ra rb => DrawShift i (termShift T₀ u) count ra rb)
      fun i a hi ha wL wR inv => ?_)
  obtain ⟨ca, la⟩ := keysR i a hi ha
  simp only [coinLoc, ca, la]
  have h := checkDraws_shift K real R.emuRun ρ 1 (termShift T₀ u) hδ w w i count wL wR inv
  rw [Run.emuRun_emuSeeds, Run.emuRun_emuPairs] at h
  exact h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When the honest draws differ only by `δ` at element `k` of the term `T₀`, element `k` of the
coin of the honest draws moves by `δ`. -/
private theorem honestCoinAt_shift {ρ₀ : Type} (ctx : ρ₀ → Context C) (st : C.Party → Option ρ₀)
    (rsa rsb : C.Party → Option (PrssOutput C E)) (T₀ : C.Term) (k : ℕ) (δ : E)
    (hself : ∀ j a, j ∉ R.D.1 → st j = some a → (ctx a).self = j)
    (all : ∀ j, j ∉ R.D.1 → (st j).isSome)
    (rel : ∀ j, j ∉ R.D.1 → ∃ ra rb, rsa j = some ra ∧ rsb j = some rb ∧
      (∀ T, T ≠ T₀ → ra.1 T k = rb.1 T k) ∧ (j ∈ C.holders T₀ → ra.1 T₀ k = rb.1 T₀ k + δ)) :
    honestCoinAt K R ctx st rsa k = honestCoinAt K R ctx st rsb k + δ := by
  unfold honestCoinAt
  rw [interpolate_honest_congr K R.D.1 _ (fun j => coinShare K ctx st rsb j k + psi K T₀ j * δ) 0
    fun j hj => ?_, interpolate_add_mul, interpolate_psi K R.D T₀, one_mul]
  obtain ⟨ra, rb, ha, hb, ho, hp⟩ := rel j hj
  obtain ⟨a, hst⟩ := Option.isSome_iff_exists.1 (all j hj)
  simp only [coinShare, hst, ha, hb]
  rw [conv_pad K (ctx a) ra.1 rb.1 T₀ δ k ho fun h => hp (hself j a hj hst ▸ h),
    hself j a hj hst]

/-- **The uniform law of a coin of many elements.** The vector of the `count` elements of the coin
of the honest draws of a coin round in the emulated run is uniform when each honest operator is
live. Each event of the vector has at most its probability under a uniform vector. The draws are
at a label `ρ` of the session with new stream inputs. -/
private theorem coinUniformOf [SampleableType E] (count : ℕ) {ρ₀ α : Type} (st : C.Party → Option ρ₀)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (ρ : ℕ)
    (w : World hs C) (window : R.window ρ) (freshW : FreshFrom R ρ w)
    (all : ∀ i, i ∉ R.D.1 → (st i).isSome)
    (keysR : ∀ i b, i ∉ R.D.1 → st i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ)
    (F : (Fin count → E) → Prop) :
    Pr{let x ← coinDrawsOf K R real count ctx lbl g st w}[F fun k => honestCoinAt K R ctx st x.1 k] ≤
      Pr{let v ← $ᵗ (Fin count → E)}[F v] := by
  obtain ⟨T₀, hidden⟩ := exists_lacked R
  have hself : ∀ j a, j ∉ R.D.1 → st j = some a → (ctx a).self = j := fun j a hj ha => by
    rw [(keysR j a hj ha).1]
    rfl
  have someOf : ∀ (x : (C.Party → Option (PrssOutput C E)) × World hs C) j, j ∉ R.D.1 →
      (x.1 j = none ↔ (j ∈ R.D.1 ∨ st j = none)) → ∃ r, x.1 j = some r := fun x j hj h =>
    Option.ne_none_iff_exists'.1 fun e => (h.1 e).elim hj (Option.isSome_iff_ne_none.1 (all j hj))
  let ext : (Fin count → E) → ℕ → E := fun u k => if h : k < count then u ⟨k, h⟩ else 0
  refine prEvent_le_uniform_of_pads (U := Fin count → E) (Y := Fin count → E)
    (coinDrawsOf K R real count ctx lbl g st w) (fun x k => honestCoinAt K R ctx st x.1 k)
    (fun u y k => honestCoinAt K R ctx st y.1 k + u k) F
    (fun u => ((coinDrawsOf_shift K R real count ctx lbl g st ρ w window freshW keysR T₀ hidden
      (ext u)) _ _ fun a b hab hF => ?_).trans (add_zero _).le) fun y _ => ?_
  · convert hF using 1
    funext k
    refine (honestCoinAt_shift K R ctx st a.1 b.1 T₀ k (u k) hself all fun j hj => ?_).symm
    obtain ⟨na, nb, hrel⟩ := hab j
    obtain ⟨ra, hra⟩ := someOf a j hj na
    obtain ⟨rb, hrb⟩ := someOf b j hj (by rw [nb]; exact na)
    have shift := (hrel ra rb hra hrb).1
    refine ⟨ra, rb, hra, hrb, fun T hT => ?_, fun hjT => ?_⟩
    · have e := shift T k k.2
      have ne : (KeyName.term T : KeyName C) ≠ .term T₀ := fun h => hT (by cases h; rfl)
      simpa [termShift, ne] using e
    · have e := shift T₀ k k.2
      simpa [termShift, hjT, ext] using e
  · exact (Equiv.addLeft fun k : Fin count => honestCoinAt K R ctx st y.1 k).bijective

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- An event of the first component of a nonempty uniform vector has probability at most its
probability under a uniform element. -/
private theorem prEvent_head_le [AddCommGroup E] [SampleableType E] (d : ℕ) (F : E → Prop) :
    Pr{let v ← $ᵗ (Fin (1 + d) → E)}[F (v ⟨0, by omega⟩)] ≤ Pr{let r ← $ᵗ E}[F r] := by
  refine prEvent_le_uniform_of_pads (U := E) (Y := E) ($ᵗ (Fin (1 + d) → E))
    (fun v => v ⟨0, by omega⟩) (fun u v => v ⟨0, by omega⟩ + u) F (fun u => ?_)
    fun y _ => (Equiv.addLeft (y ⟨0, by omega⟩)).bijective
  let ext : Fin (1 + d) → E := fun j => if j.val = 0 then u else 0
  rw [← SampleableType.prEvent_uniformSample_comp_of_bijective (Equiv.addRight ext).bijective
    (fun y : Fin (1 + d) → E => F (y ⟨0, by omega⟩))]
  have e : ∀ v : Fin (1 + d) → E, (Equiv.addRight ext) v ⟨0, by omega⟩ = v ⟨0, by omega⟩ + u :=
    fun v => by simp [ext]
  simp only [e]
  exact le_rfl

/-- If a set of challenges is fixed before the honest coin draw, uniformity bounds the probability
of hitting it by its size divided by the field size. -/
private theorem coinHead_mem_le [Fintype E] [SampleableType E] (d : ℕ) {ρ₀ α : Type}
    (st : C.Party → Option ρ₀) (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (ρ : ℕ) (w : World hs C)
    (window : R.window ρ) (freshW : FreshFrom R ρ w) (all : ∀ i, i ∉ R.D.1 → (st i).isSome)
    (keysR : ∀ i b, i ∉ R.D.1 → st i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ)
    (S : Finset E) :
    Pr{let x ← coinDrawsOf K R real (1 + d) ctx lbl g st w}[honestCoinAt K R ctx st x.1 0 ∈ S] ≤
      (S.card : ℝ≥0∞) / Fintype.card E := by
  refine ((coinUniformOf K R real (1 + d) st ctx lbl g ρ w window freshW all keysR
    (fun v => v ⟨0, by omega⟩ ∈ S)).trans (prEvent_head_le d (· ∈ S))).trans (le_of_eq ?_)
  rw [SampleableType.prEvent_uniformSample, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Fix the masks, the wrong product claim and the reshare errors before the emulated coin draw.
The first component is uniform, and at most two roots of the product test can pass, giving
probability at most `2 / |E|`. -/
theorem coinTailClaim_le [Fintype E] [SampleableType E] [CharP E 2] (d : ℕ) {ρ₀ α : Type}
    (st : C.Party → Option ρ₀) (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (ρ : ℕ) (w : World hs C)
    (window : R.window ρ) (freshW : FreshFrom R ρ w) (all : ∀ i, i ∉ R.D.1 → (st i).isSome)
    (keysR : ∀ i b, i ∉ R.D.1 → st i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ)
    (wa wb A B D e₀ e₂ : E) (wrong : D ≠ A * B) :
    Pr{let x ← coinDrawsOf K R real (1 + d) ctx lbl g st w}[
      (wa + honestCoinAt K R ctx st x.1 0 * (wa + A)) *
          (wb + honestCoinAt K R ctx st x.1 0 * (wb + B)) =
        (wa * wb + e₀) + (D + (wa * wb + e₀) + ((wa + A) * (wb + B) + e₂)) *
            honestCoinAt K R ctx st x.1 0 +
          ((wa + A) * (wb + B) + e₂) * honestCoinAt K R ctx st x.1 0 ^ 2] ≤
      2 / Fintype.card E := by
  refine (le_of_eq ?_).trans ((coinHead_mem_le K R real d st ctx lbl g ρ w window freshW all keysR
    (Finset.univ.filter fun r : E => (wa + r * (wa + A)) * (wb + r * (wb + B)) =
      (wa * wb + e₀) + (D + (wa * wb + e₀) + ((wa + A) * (wb + B) + e₂)) * r +
        ((wa + A) * (wb + B) + e₂) * r ^ 2)).trans
    (ENNReal.div_le_div_right (by exact_mod_cast tailClaim_card wa wb A B D e₀ e₂ wrong) _))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end ThresholdLeanXmss.Mpc

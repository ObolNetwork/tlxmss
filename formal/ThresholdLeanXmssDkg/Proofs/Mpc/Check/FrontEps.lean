module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.FrontOpened

/-!
# The shift of the lacked terms of the front for each challenge

`frontOutShift` is the move of the output of a lacked term of the last reshare of the front under
`frontShift` alone.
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

section Defs

variable {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P)

/-- The values of the last reshare of the front at operator `f`, or `0` with no entry. -/
def frontVal (st : C.Party → Option (HeadEntry C P E)) (m : C.Party → Option (PrssOutput C E))
    (f : C.Party) : ℕ → E :=
  ((frontEntries st m f).map fun z => frontValues K z.1 z.2.1).getD fun _ => 0

/-- **Output shift.** For a filled term, use the value of the filler on the differences and
shifted draws. For an unfilled term, use the shift of its draw. -/
def frontOutShift (stL stR : C.Party → Option (HeadEntry C P E))
    (mL mR : C.Party → Option (PrssOutput C E)) (T : C.Term) (g : ℕ) : E :=
  if T ∈ filledTerms K then
    reshareU K (localContext (carrier K T))
      (fun g => frontVal K stL mL (carrier K T) g - frontVal K stR mR (carrier K T) g)
      (drawsOfShift (carrier K T) (frontShift K R stL stR mL mR)) g
  else frontShift K R stL stR mL mR (.term T) g

/-- The shifts on terms that the coalition lacks make the final product shares agree across runs
at the given challenge, using the claim preimages (no source). -/
def frontEps0 (k : E) (W W' : C.Party → Shares C E) (stL stR : C.Party → Option (HeadEntry C P E))
    (mL mR : C.Party → Option (PrssOutput C E)) (T : C.Term) (g : ℕ) : E :=
  if g = 0 then frontOutShift K R stL stR mL mR T 0 + k * frontOutShift K R stL stR mL mR T 1 +
    k / (1 + k) * (W (carrier K T) T 0 - W' (carrier K T) T 0) else 0

/-- **Shift of the terms that the coalition lacks.** Use `frontEps0` at the challenge when its
shifts sum to zero. Otherwise use zero. -/
def frontEps (k : E) (W W' : C.Party → Shares C E) (stL stR : C.Party → Option (HeadEntry C P E))
    (mL mR : C.Party → Option (PrssOutput C E)) (T : C.Term) (g : ℕ) : E :=
  if ∑ T' ∈ Finset.univ.filter (fun T' => ¬ KnownTo R.D.1 T'), frontEps0 K R k W W' stL stR mL mR T' 0 = 0
  then frontEps0 K R k W W' stL stR mL mR T g else 0

/-- The moves of `frontEps` sum to `0` over the lacked terms. -/
theorem frontEps_sum (k : E) (W W' : C.Party → Shares C E)
    (stL stR : C.Party → Option (HeadEntry C P E)) (mL mR : C.Party → Option (PrssOutput C E))
    (g : ℕ) :
    ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), frontEps K R k W W' stL stR mL mR T g = 0 := by
  unfold frontEps
  split_ifs with h
  · by_cases hg : g = 0
    · subst hg
      exact h
    · exact Finset.sum_eq_zero fun T _ => by simp [frontEps0, hg]
  · exact Finset.sum_const_zero

end Defs

section Outputs

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P) {σ : Type}
  (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ : ℕ)
  (δ₁ : KeyName C → ℕ → E)
  (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
  (hε : ∀ mL mR g, ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), ε mL mR T g = 0)
  (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
  (mid : FrontMid K R xL xR ρ δ₁ ε x y)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
include hε mid in
/-- **The move of `u` of the filler of a lacked term.** With `FrontMid`, the value `u_f` of an honest
operator `f` whose filled term is lacked moves by `frontOutShift` and `ε` of that term. -/
private theorem front_reshareU_sub (f : C.Party) (hf : f ∉ R.D.1) (a b : HeadEntry C P E)
    (p q : PrssOutput C E × PrssOutput C E) (ha : xL.1.2 f = some a) (hb : xR.1.2 f = some b)
    (hp : x.1 f = some p) (hq : y.1 f = some q) (sa : a.1.ctx.self = f) (sb : b.1.ctx.self = f)
    (hT : ¬ KnownTo R.D.1 (K.filled f)) (g : ℕ) (hg : g < 2) :
    reshareU K a.1.ctx (frontValues K a p.1.1) p.2 g =
      reshareU K b.1.ctx (frontValues K b q.1.1) q.2 g +
        frontOutShift K R xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst)
          (K.filled f) g +
        ε (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst) (K.filled f) g := by
  let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
  have d := (mid.2.1 f a b p q hf ha hb hp hq).2.2.2
  have e := reshareU_sub_shift K R (shiftTerm R) (ε (fun j => (x.1 j).map Prod.fst)
    (fun j => (y.1 j).map Prod.fst)) (frontShift K R xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
    (fun j => (y.1 j).map Prod.fst)) a.1.ctx (frontValues K a p.1.1) (frontValues K b q.1.1) p.2 q.2 g
    (hε _ _ g) (fun T => by rw [sa]; exact d.1 T g hg) (fun j h => by subst sa; exact d.2 j h g hg)
  rw [sa, ite_eq_right hT] at e
  rw [reshareU_eq_of_self K b.1.ctx a.1.ctx (by rw [sa, sb])]
  have vL : frontVal K xL.1.2 (fun j => (x.1 j).map Prod.fst) f = frontValues K a p.1.1 := by
    simp [frontVal, frontEntries, ha, hp]
  have vR : frontVal K xR.1.2 (fun j => (y.1 j).map Prod.fst) f = frontValues K b q.1.1 := by
    simp [frontVal, frontEntries, hb, hq]
  have hfill : K.filled f ∈ filledTerms K := Finset.mem_map_of_mem _ (Finset.mem_univ f)
  unfold frontOutShift
  rw [ite_eq_left hfill, carrier_filled, vL, vR,
    reshareU_eq_of_self K (localContext f) a.1.ctx (by rw [sa]; rfl)]
  linear_combination e

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
include hε mid in
/-- **The new shares of the last reshare of the front.** At an honest operator `i` with an entry
after the first round of the front in the two runs, when each honest operator has an entry and
draws, the new share of a known term is equal in the two runs, and the new share of a lacked term
moves by `frontOutShift` and `ε`. -/
theorem front_output (selfL : ∀ i a, xL.1.2 i = some a → a.1.ctx.self = i)
    (selfR : ∀ i b, xR.1.2 i = some b → b.1.ctx.self = i)
    (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (agreeL : ReshareAgree K R 2 (fun i => (x.1 i).map Prod.snd))
    (agreeR : ReshareAgree K R 2 (fun i => (y.1 i).map Prod.snd))
    (sent : C.Party → C.Party → Option (Msg E)) (i : C.Party)
    (zL zR : HeadEntry C P E × (Shares C E × Shares C E) × RunState C)
    (hzL : roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) xL.1.2 x.1 sent i = some zL)
    (hzR : roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) xR.1.2 y.1 sent i = some zR)
    (all : ∀ j, j ∉ R.D.1 → (x.1 j).isSome)
    (T : C.Term) (hiT : i ∈ C.holders T) (g : ℕ) (hg : g < 2) :
    (KnownTo R.D.1 T → zL.2.1.2 T g = zR.2.1.2 T g) ∧
    (¬ KnownTo R.D.1 T → zL.2.1.2 T g = zR.2.1.2 T g +
      frontOutShift K R xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst) T g +
      ε (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst) T g) := by
  set mL := fun j => (x.1 j).map Prod.fst with hmL
  set mR := fun j => (y.1 j).map Prod.fst with hmR
  rw [frontRoundState_eq K real R] at hzL hzR
  obtain ⟨eL, rL, heL, hrL, hiD, -, -, qL, -, -⟩ := frontReshareState_some K real R sent _ _ i zL hzL
  obtain ⟨eR, rR, heR, hrR, -, -, -, qR, -, -⟩ := frontReshareState_some K real R sent _ _ i zR hzR
  have selfL' : ∀ j (e : HeadEntry C P E × PrssOutput C E), frontEntries xL.1.2 mL j = some e →
      e.1.1.ctx.self = j := fun j e h => selfL j e.1 (frontEntries_some h).1
  have selfR' : ∀ j (e : HeadEntry C P E × PrssOutput C E), frontEntries xR.1.2 mR j = some e →
      e.1.1.ctx.self = j := fun j e h => selfR j e.1 (frontEntries_some h).1
  rw [qL, qR]
  refine ⟨fun hT => reshareZ_known K R real _ _ _ _ _ 2 (ρ + 1) _ _ _ selfL' selfR'
    (frontEntries_live K R xL xR ρ δ₁ ε x y live mid) _ _
    (frontReshareMid K R xL xR ρ (ρ + 1) δ₁ ε x y mid agreeL agreeR) sent i eL eR rL rR heL heR hrL
    hrR T hT g hg, fun hT => ?_⟩
  have sL := selfL' i eL heL
  have sR := selfR' i eR heR
  obtain ⟨hxL, hmLi⟩ := frontEntries_some heL
  obtain ⟨hxR, hmRi⟩ := frontEntries_some heR
  obtain ⟨p, hp, hp1⟩ := Option.map_eq_some_iff.1 hmLi
  obtain ⟨q, hq, hq1⟩ := Option.map_eq_some_iff.1 hmRi
  have hp2 : p.2 = rL := by
    have h := hrL
    simp only [hp, Option.map_some, Option.some.injEq] at h
    exact h
  have hq2 : q.2 = rR := by
    have h := hrR
    simp only [hq, Option.map_some, Option.some.injEq] at h
    exact h
  have cond : ¬ (i ∉ C.holders T ∨ 2 ≤ g) := fun h => h.elim (· hiT) (by omega)
  unfold reshareZ
  simp only [sL, sR, ite_eq_right cond]
  by_cases hfill : T ∈ filledTerms K
  · obtain ⟨f, -, rfl⟩ := Finset.mem_map.1 hfill
    have hfD : f ∉ R.D.1 := fun m => hT ⟨f, m, K.filled_held f⟩
    have single : Finset.univ.filter (K.filled · = K.filled f) = {f} := by
      ext j
      simp [K.filled.injective.eq_iff]
    rw [ite_eq_left hfill, ite_eq_left hfill, single, Finset.sum_singleton, Finset.sum_singleton]
    obtain ⟨pf, hpf⟩ := Option.isSome_iff_exists.1 (all f hfD)
    obtain ⟨af, haf⟩ : ∃ af, xL.1.2 f = some af := by
      cases h : xL.1.2 f with
      | none => rw [(mid.1 f).1.2 (Or.inr h)] at hpf; cases hpf
      | some af => exact ⟨af, rfl⟩
    obtain ⟨bf, hbf⟩ := Option.isSome_iff_exists.1 ((live f).symm.trans (by rw [haf]; rfl))
    obtain ⟨qf, hqf⟩ := Option.ne_none_iff_exists'.1 fun e => by
      rw [(mid.1 f).2.1 e] at hpf; cases hpf
    have key := front_reshareU_sub K R xL xR ρ δ₁ ε hε x y mid f hfD af bf pf qf haf hbf hpf hqf
      (selfL f af haf) (selfR f bf hbf) hT g hg
    by_cases hfi : f = i
    · subst hfi
      rw [ite_eq_left rfl, ite_eq_left rfl]
      obtain rfl : af = eL.1 := Option.some.inj (haf.symm.trans hxL)
      obtain rfl : bf = eR.1 := Option.some.inj (hbf.symm.trans hxR)
      obtain rfl : pf = p := Option.some.inj (hpf.symm.trans hp)
      obtain rfl : qf = q := Option.some.inj (hqf.symm.trans hq)
      rw [← hp1, ← hq1, ← hp2, ← hq2]
      exact key
    · rw [ite_eq_right hfi, ite_eq_right hfi]
      have heLf : frontEntries xL.1.2 mL f = some (af, pf.1) := by
        simp [frontEntries, haf, hmL, hpf]
      have heRf : frontEntries xR.1.2 mR f = some (bf, qf.1) := by
        simp [frontEntries, hbf, hmR, hqf]
      rw [reshareInbox_honest K R real (r := pf.2) hfD heLf (by simp [hpf]),
        reshareInbox_honest K R real (r := qf.2) hfD heRf (by simp [hqf])]
      have hif : i ≠ f := Ne.symm hfi
      rw [unpack_reshareOut K (hiddenHash real R.D) _ _ 2 _ i (by rw [selfL f af haf]; exact hif)
          (by rw [selfL f af haf]; exact hiT) g hg,
        unpack_reshareOut K (hiddenHash real R.D) _ _ 2 _ i (by rw [selfR f bf hbf]; exact hif)
          (by rw [selfR f bf hbf]; exact hiT) g hg]
      exact key
  · rw [ite_eq_right hfill, ite_eq_right hfill]
    obtain ⟨a, ha⟩ : ∃ a, xL.1.2 i = some a := ⟨_, hxL⟩
    have d := (mid.2.1 i eL.1 eR.1 p q hiD hxL hxR hp hq).2.2.2
    rw [← hp2, ← hq2, d.1 T g hg, ite_eq_left hiT]
    simp only [frontShiftWith, frontOutShift, ite_eq_right hfill, lackedShift, ite_eq_left (And.intro hT hfill)]
    ring

end Outputs

end ThresholdLeanXmss.Mpc

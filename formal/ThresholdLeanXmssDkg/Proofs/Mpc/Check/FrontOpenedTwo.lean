module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.FrontEps

/-!
# Agreement on the final product opening

For each challenge, the shifts on terms that the coalition lacks make the product shares agree.
Together with the masked vector openings this gives `FrontOpened`.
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

section Alg

variable {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P)

/-- `interpolate` is linear in the shares. -/
private theorem interpolate_comb (D : Finset C.Party) (f g h : C.Party → E) (a b c x : E) :
    interpolate K D (fun j => a * f j + b * g j + c * h j) x =
      a * interpolate K D f x + b * interpolate K D g x + c * interpolate K D h x := by
  simp only [interpolate, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- `interpolate` of a difference is the difference. -/
private theorem interpolate_sub_shares (D : Finset C.Party) (f g : C.Party → E) (x : E) :
    interpolate K D (fun j => f j - g j) x = interpolate K D f x - interpolate K D g x := by
  simp only [interpolate, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- If the honest masked openings match and the reshare and claim differences equal the
corresponding product differences, the honest values of the final product opening also match. -/
private theorem opened2_value_alg [CharP E 2] (k : E)
    (o2L o2R c0L c0R c1L c1R DL DR aL aR bL bR AL AR BL BR : C.Party → E)
    (h2L : ∀ j, j ∉ R.D.1 → o2L j = (1 + k) * c0L j + k * (1 + k) * c1L j + k * DL j)
    (h2R : ∀ j, j ∉ R.D.1 → o2R j = (1 + k) * c0R j + k * (1 + k) * c1R j + k * DR j)
    (h0 : ∀ j, j ∉ R.D.1 → (1 + k) * aL j + k * AL j = (1 + k) * aR j + k * AR j)
    (h1 : ∀ j, j ∉ R.D.1 → (1 + k) * bL j + k * BL j = (1 + k) * bR j + k * BR j)
    (r0 : interpolate K R.D.1 c0L 0 - interpolate K R.D.1 c0R 0 =
      ∑ j ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K j * (aL j * bL j - aR j * bR j))
    (r1 : interpolate K R.D.1 c1L 0 - interpolate K R.D.1 c1R 0 =
      ∑ j ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K j *
        ((aL j + AL j) * (bL j + BL j) - (aR j + AR j) * (bR j + BR j)))
    (hD : interpolate K R.D.1 DL 0 - interpolate K R.D.1 DR 0 =
      ∑ j ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K j * (AL j * BL j - AR j * BR j)) :
    interpolate K R.D.1 o2L 0 = interpolate K R.D.1 o2R 0 := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have eL : interpolate K R.D.1 o2L 0 = (1 + k) * interpolate K R.D.1 c0L 0 +
      k * (1 + k) * interpolate K R.D.1 c1L 0 + k * interpolate K R.D.1 DL 0 := by
    rw [interpolate_honest_congr K R.D.1 o2L _ 0 h2L, interpolate_comb]
  have eR : interpolate K R.D.1 o2R 0 = (1 + k) * interpolate K R.D.1 c0R 0 +
      k * (1 + k) * interpolate K R.D.1 c1R 0 + k * interpolate K R.D.1 DR 0 := by
    rw [interpolate_honest_congr K R.D.1 o2R _ 0 h2R, interpolate_comb]
  set SAB := ∑ j ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K j * (AL j * BL j - AR j * BR j)
  have s : (1 + k) * (∑ j ∈ Finset.univ.filter (· ∉ R.D.1),
      lagrangeAll K j * (aL j * bL j - aR j * bR j)) +
      k * (1 + k) * (∑ j ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K j *
        ((aL j + AL j) * (bL j + BL j) - (aR j + AR j) * (bR j + BR j))) = k * SAB := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_filter.1 hj).2
    linear_combination lagrangeAll K j * (((1 + k) * bL j + k * BL j) * h0 j hj' +
      ((1 + k) * aR j + k * AR j) * h1 j hj')
  linear_combination eL - eR + (1 + k) * r0 + k * (1 + k) * r1 + k * hD + s + k * SAB * two

/-- The first value of the last reshare of the front is the `MulSh` product of the masks. -/
private theorem frontValues_zero (e : HeadEntry C P E) (w : Shares C E) :
    frontValues K e w 0 = lagrangeAll K e.1.ctx.self * (conv K e.1.ctx w 0 * conv K e.1.ctx w 1) := by
  simp [frontValues, productValues, frontProducts, productShare, mulSh]

/-- The second value of the last reshare of the front is the `MulSh` product of the masked
vectors. -/
private theorem frontValues_one (e : HeadEntry C P E) (w : Shares C E) :
    frontValues K e w 1 = lagrangeAll K e.1.ctx.self *
      ((conv K e.1.ctx w 0 + e.2.1.1 0) * (conv K e.1.ctx w 1 + e.2.1.2.1 0)) := by
  simp [frontValues, productValues, frontProducts, productShare, mulSh]

end Alg

section Front

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] [Fintype E] (K : Constants C E)
  (real : Hash C (OracleComp (unifSpec + hs)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] in
/-- At the final halving step, the folded vectors have a single entry. The honest claims differ
across runs by the difference between the honest products. -/
private theorem halvingErr_last [CharP E 2] (R : Run C P) {σ : Type} (N j : ℕ)
    (cL₀ : Cut C P (World hs C) σ) (xL xR : HeadCut C P E (World hs C) σ)
    (selfL : ∀ i a, xL.1.2 i = some a → a.1.ctx.self = i)
    (selfR : ∀ i b, xR.1.2 i = some b → b.1.ctx.self = i)
    (allL : ∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome) (allR : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome)
    (hn : NoSplit cL₀.1.2) (errEq : HalvingErrEq K R N j cL₀ xL xR)
    (length : halvedLength^[j] (sliceWidth N) = 1) :
    interpolate K R.D.1 (fun i => ((xL.1.2 i).map (·.2.1.2.2)).getD 0) 0 -
        interpolate K R.D.1 (fun i => ((xR.1.2 i).map (·.2.1.2.2)).getD 0) 0 =
      ∑ i ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K i *
        (((xL.1.2 i).map (·.2.1.1 0)).getD 0 * ((xL.1.2 i).map (·.2.1.2.1 0)).getD 0 -
          ((xR.1.2 i).map (·.2.1.1 0)).getD 0 * ((xR.1.2 i).map (·.2.1.2.1 0)).getD 0) := by
  obtain ⟨⟨U, V, U', V', agree, convs⟩, err⟩ := errEq allL hn
  rw [length, Finset.sum_range_one, Finset.sum_range_one] at err
  have cU := common_of_agree R U fun i i' T hi hi' hT hT' => (agree i i' T hi hi' hT hT').1
  have cV := common_of_agree R V fun i i' T hi hi' hT hT' => (agree i i' T hi hi' hT hT').2.1
  have cU' := common_of_agree R U' fun i i' T hi hi' hT hT' => (agree i i' T hi hi' hT hT').2.2.1
  have cV' := common_of_agree R V' fun i i' T hi hi' hT hT' => (agree i i' T hi hi' hT hT').2.2.2
  set Uc : Shares C E := fun T => if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then U h.choose T else 0
  set Vc : Shares C E := fun T => if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then V h.choose T else 0
  set Uc' : Shares C E := fun T => if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then U' h.choose T else 0
  set Vc' : Shares C E := fun T => if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then V' h.choose T else 0
  have pairAt : ∀ i, i ∉ R.D.1 → ∃ a b, xL.1.2 i = some a ∧ xR.1.2 i = some b := fun i hi => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allR i hi)
    exact ⟨a, b, ha, hb⟩
  have knownC : ∀ T, KnownTo R.D.1 T → Uc T = Uc' T ∧ Vc T = Vc' T := fun T hT => by
    by_cases h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T
    · obtain ⟨a, b, ha, hb⟩ := pairAt _ h.choose_spec.1
      have e := (convs _ a b ha hb).2.2.2.2 T hT
      simp only [Uc, Vc, Uc', Vc', dite_eq_left_of_eq_true (eq_true h)]
      exact e
    · simp only [Uc, Vc, Uc', Vc', dite_eq_right_of_eq_false (eq_false h), and_self]
  have congr : ∀ (ctx : Context C) (X X' : Shares C E),
      (∀ T, ctx.self ∈ C.holders T → X T = X' T) → conv K ctx X = conv K ctx X' :=
    fun ctx X X' h => funext fun g => Finset.sum_congr rfl fun T hT => by
      rw [h T (Finset.mem_filter.1 hT).2]
  have convL : ∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      a.2.1.1 = conv K a.1.ctx Uc ∧ a.2.1.2.1 = conv K a.1.ctx Vc := fun i a hi ha => by
    obtain ⟨-, b, -, hb⟩ := pairAt i hi
    obtain ⟨e1, e2, -⟩ := convs i a b ha hb
    rw [e1, e2]
    exact ⟨congr _ _ _ fun T hT => cU i T hi (selfL i a ha ▸ hT),
      congr _ _ _ fun T hT => cV i T hi (selfL i a ha ▸ hT)⟩
  have convR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      b.2.1.1 = conv K b.1.ctx Uc' ∧ b.2.1.2.1 = conv K b.1.ctx Vc' := fun i b hi hb => by
    obtain ⟨a, -, ha, -⟩ := pairAt i hi
    obtain ⟨-, -, e1, e2, -⟩ := convs i a b ha hb
    rw [e1, e2]
    exact ⟨congr _ _ _ fun T hT => cU' i T hi (selfR i b hb ▸ hT),
      congr _ _ _ fun T hT => cV' i T hi (selfR i b hb ▸ hT)⟩
  let ctxL : C.Party → Context C := fun i => ((xL.1.2 i).map (·.1.ctx)).getD (localContext i)
  let ctxR : C.Party → Context C := fun i => ((xR.1.2 i).map (·.1.ctx)).getD (localContext i)
  have sL : ∀ i, (ctxL i).self = i := fun i => by
    cases ha : xL.1.2 i with
    | none => simp [ctxL, ha, localContext]
    | some a => simp only [ctxL, ha, Option.map_some, Option.getD_some]; exact selfL i a ha
  have sR : ∀ i, (ctxR i).self = i := fun i => by
    cases hb : xR.1.2 i with
    | none => simp [ctxR, hb, localContext]
    | some b => simp only [ctxR, hb, Option.map_some, Option.getD_some]; exact selfR i b hb
  have prods := honest_mulSh_sub K R ctxL ctxR sL sR Uc Vc Uc' Vc' 1 knownC
  simp only [Finset.sum_range_one] at prods
  have value : ∀ (st : C.Party → Option (HeadEntry C P E)) (self : ∀ i a, st i = some a →
      a.1.ctx.self = i) (all : ∀ i, i ∉ R.D.1 → (st i).isSome) (f : HeadEntry C P E → ℕ → E)
      (X : Shares C E) (hf : ∀ i a, i ∉ R.D.1 → st i = some a → f a = conv K a.1.ctx X) (k : ℕ),
      (honestValue K R fun i => (st i).map fun e => f e k) = ∑ T, X T k := by
    intro st self all f X hf k
    have e : (honestValue K R fun i => (st i).map fun e => f e k) =
        honestValue K R fun i => (st i).map fun e => conv K e.1.ctx X k := by
      unfold honestValue
      exact interpolate_congr_honest K R.D.1 _ _ (fun i hi => by
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all i hi)
        simp only [ha, Option.map_some, Option.getD_some, hf i a hi ha]) 0
    rw [e]
    exact honestValue_conv_eq K R st (fun e => e.1.ctx) self all (fun _ => X) X
      (fun _ _ _ _ _ _ => rfl) k
  rw [value xL.1.2 selfL allL (fun e => e.2.1.1) Uc fun i a hi ha => (convL i a hi ha).1,
    value xL.1.2 selfL allL (fun e => e.2.1.2.1) Vc fun i a hi ha => (convL i a hi ha).2,
    value xR.1.2 selfR allR (fun e => e.2.1.1) Uc' fun i a hi ha => (convR i a hi ha).1,
    value xR.1.2 selfR allR (fun e => e.2.1.2.1) Vc' fun i a hi ha => (convR i a hi ha).2] at err
  unfold honestValue at err
  have sumL : ∑ i ∈ Finset.univ.filter (· ∉ R.D.1),
      productShare K (ctxL i) (.shamir (conv K (ctxL i) Uc) (conv K (ctxL i) Vc) 1) =
      ∑ i ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K i *
        (((xL.1.2 i).map (·.2.1.1 0)).getD 0 * ((xL.1.2 i).map (·.2.1.2.1 0)).getD 0) :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := (Finset.mem_filter.1 hi).2
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi')
      obtain ⟨e1, e2⟩ := convL i a hi' ha
      simp only [ctxL, ha, Option.map_some, Option.getD_some, productShare, mulSh,
        Finset.sum_range_one, selfL i a ha, e1, e2]
  have sumR : ∑ i ∈ Finset.univ.filter (· ∉ R.D.1),
      productShare K (ctxR i) (.shamir (conv K (ctxR i) Uc') (conv K (ctxR i) Vc') 1) =
      ∑ i ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K i *
        (((xR.1.2 i).map (·.2.1.1 0)).getD 0 * ((xR.1.2 i).map (·.2.1.2.1 0)).getD 0) :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := (Finset.mem_filter.1 hi).2
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allR i hi')
      obtain ⟨e1, e2⟩ := convR i b hi' hb
      simp only [ctxR, hb, Option.map_some, Option.getD_some, productShare, mulSh,
        Finset.sum_range_one, selfR i b hb, e1, e2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linear_combination err - prods + sumL - sumR

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [Field E] [Algebra Bit E] in
/-- A round state is `none` at a corrupt operator. -/
private theorem roundState_corrupt {ρ₀ ρ α : Type} (D : Coalition C)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ) (out : ρ₀ → ρ → Mail C E)
    (g : ρ₀ → ρ → Mail C E → Option α) (st : C.Party → Option ρ₀) (rs : C.Party → Option ρ)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) (hj : j ∈ D.1) :
    roundState D loc out g st rs sent j = none := by
  unfold roundState
  split <;> simp [hj]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] in
/-- After the first round of the front, a live honest operator has an entry with its head entry and
its mask draws. -/
private theorem frontRoundState_pick (R : Run C P) (st : C.Party → Option (HeadEntry C P E))
    (xs : C.Party → Option (PrssOutput C E × PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (rs : C.Party → Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C))
    (hrs : ∀ i, roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) st xs sent i = rs i)
    (all : ∀ i, i ∉ R.D.1 → (rs i).isSome) (i : C.Party) (hi : i ∉ R.D.1) :
    ∃ z p, rs i = some z ∧ st i = some z.1 ∧ xs i = some p ∧ z.2.1.1 = p.1.1 := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (all i hi)
  obtain ⟨e, p, he, hp, h1, h4⟩ := frontRoundState_link K real R st xs sent i z ((hrs i).trans hz)
  exact ⟨z, p, hz, h1 ▸ he, hp, h4⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] in
/-- Suppose the initial cut has no split, every honest operator survives the front reshare, and
halving leaves a single vector entry. Equal shares of the masked openings then give equal honest
values for the final product opening. -/
private theorem front_value2 (R : Run C P) {σ : Type} (xL xR : HeadCut C P E (World hs C) σ) (ρ : ℕ)
    (δ₁ : KeyName C → ℕ → E)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (mid : FrontMid K R xL xR ρ δ₁ ε x y)
    (selfL : ∀ i a, xL.1.2 i = some a → a.1.ctx.self = i)
    (selfR : ∀ i b, xR.1.2 i = some b → b.1.ctx.self = i)
    (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (agreeL : ReshareAgree K R 2 (fun i => (x.1 i).map Prod.snd))
    (agreeR : ReshareAgree K R 2 (fun i => (y.1 i).map Prod.snd))
    (sent : C.Party → C.Party → Option (Msg E))
    (rsL rsR : C.Party → Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C))
    (hrsL : ∀ i, roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) xL.1.2 x.1 sent i = rsL i)
    (hrsR : ∀ i, roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) xR.1.2 y.1 sent i = rsR i)
    (allL : ∀ i, i ∉ R.D.1 → (rsL i).isSome) (allR : ∀ i, i ∉ R.D.1 → (rsR i).isSome)
    (N j : ℕ) (cL₀ : Cut C P (World hs C) σ) (hn : NoSplit cL₀.1.2)
    (errEq : HalvingErrEq K R N j cL₀ xL xR) (length : halvedLength^[j] (sliceWidth N) = 1)
    (k : E)
    (h0 : ∀ i zL zR, i ∉ R.D.1 → rsL i = some zL → rsR i = some zR →
      (1 + k) * conv K zL.1.1.ctx zL.2.1.1 0 + k * zL.1.2.1.1 0 =
        (1 + k) * conv K zR.1.1.ctx zR.2.1.1 0 + k * zR.1.2.1.1 0)
    (h1 : ∀ i zL zR, i ∉ R.D.1 → rsL i = some zL → rsR i = some zR →
      (1 + k) * conv K zL.1.1.ctx zL.2.1.1 1 + k * zL.1.2.1.2.1 0 =
        (1 + k) * conv K zR.1.1.ctx zR.2.1.1 1 + k * zR.1.2.1.2.1 0) :
    interpolate K R.D.1 (fun i => ((rsL i).map fun z => (1 + k) * conv K z.1.1.ctx z.2.1.2 0 +
      k * (1 + k) * conv K z.1.1.ctx z.2.1.2 1 + k * z.1.2.1.2.2).getD 0) 0 =
    interpolate K R.D.1 (fun i => ((rsR i).map fun z => (1 + k) * conv K z.1.1.ctx z.2.1.2 0 +
      k * (1 + k) * conv K z.1.1.ctx z.2.1.2 1 + k * z.1.2.1.2.2).getD 0) 0 := by
  let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
  have pickL := frontRoundState_pick K real R xL.1.2 x.1 sent rsL hrsL allL
  have pickR := frontRoundState_pick K real R xR.1.2 y.1 sent rsR hrsR allR
  have selfL' : ∀ i (e : HeadEntry C P E × PrssOutput C E),
      frontEntries xL.1.2 (fun k => (x.1 k).map Prod.fst) i = some e → e.1.1.ctx.self = i :=
    fun i e h => selfL i e.1 (frontEntries_some h).1
  have selfR' : ∀ i (e : HeadEntry C P E × PrssOutput C E),
      frontEntries xR.1.2 (fun k => (y.1 k).map Prod.fst) i = some e → e.1.1.ctx.self = i :=
    fun i e h => selfR i e.1 (frontEntries_some h).1
  have shift : ∀ i rL rR, i ∉ R.D.1 → (fun k => (x.1 k).map Prod.snd) i = some rL →
      (fun k => (y.1 k).map Prod.snd) i = some rR →
      (∀ T, ∀ g < 2, rL.1 T g = rR.1 T g + if i ∈ C.holders T then frontShiftWith K R ε xL.1.2 xR.1.2
        (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst) (.term T) g else 0) ∧
      ∀ j (h : i ≠ j), ∀ g < 2, rL.2 j g = rR.2 j g + frontShiftWith K R ε xL.1.2 xR.1.2
        (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst) (.pair (C.pairOf i j h)) g :=
    fun i rL rR hi hrL hrR => by
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hrL
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hrR
      obtain ⟨a, ha⟩ : ∃ a, xL.1.2 i = some a := Option.ne_none_iff_exists'.1 fun e => by
        rw [(mid.1 i).1.2 (Or.inr e)] at hp; cases hp
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((live i).symm.trans (by rw [ha]; rfl))
      exact (mid.2.1 i a b p q hi ha hb hp hq).2.2.2
  have liveRound : ∀ i, (roundState R.D (reshareLoc K R real
      (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx) (fun e => e.1.2.2.label + 1) 2)
      (reshareMsg K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
        (fun e => frontValues K e.1 e.2.1) 2)
      (fun e r inbox => frontG K (hiddenHash real R.D) e.1 (e.2, r) inbox)
      (frontEntries xL.1.2 fun k => (x.1 k).map Prod.fst) (fun k => (x.1 k).map Prod.snd)
      sent i).isSome =
      (roundState R.D (reshareLoc K R real
        (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx) (fun e => e.1.2.2.label + 1) 2)
      (reshareMsg K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
        (fun e => frontValues K e.1 e.2.1) 2)
      (fun e r inbox => frontG K (hiddenHash real R.D) e.1 (e.2, r) inbox)
      (frontEntries xR.1.2 fun k => (y.1 k).map Prod.fst) (fun k => (y.1 k).map Prod.snd)
      sent i).isSome := fun i => by
    rw [← frontRoundState_eq K real R xL.1.2 x.1 sent i,
      ← frontRoundState_eq K real R xR.1.2 y.1 sent i]
    by_cases hi : i ∈ R.D.1
    · rw [roundState_corrupt _ _ _ _ _ _ _ _ hi, roundState_corrupt _ _ _ _ _ _ _ _ hi]
    · rw [hrsL, hrsR, allL i hi, allR i hi]
  have base := reshareErrEq_of_round K R real (frontEntries xL.1.2 fun k => (x.1 k).map Prod.fst)
    (frontEntries xR.1.2 fun k => (y.1 k).map Prod.fst) (fun e => e.1.1.ctx)
    (fun e => e.1.2.2.label + 1) (fun e => frontValues K e.1 e.2.1) (ρ + 1)
    (fun e r inbox => frontG K (hiddenHash real R.D) e.1 (e.2, r) inbox) x.2 y.2 selfL' selfR'
    (frontEntries_live K R xL xR ρ δ₁ ε x y live mid) _ _
    (frontReshareMid K R xL xR ρ (ρ + 1) δ₁ ε x y mid agreeL agreeR) _
    (frontShiftWith_known K R ε _ _ _ _) shift sent (fun z => z.1.1.ctx) (fun z => z.2.1.2)
    (fun e r inbox z h => by
      simp only [frontG, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩) liveRound cL₀
    (fun i hi => by rw [← frontRoundState_eq K real R xL.1.2 x.1 sent i, hrsL]; exact allL i hi) hn
  simp only [← frontRoundState_eq K real R xL.1.2 x.1 sent,
    ← frontRoundState_eq K real R xR.1.2 y.1 sent, hrsL, hrsR] at base
  have allHL : ∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome := fun i hi => by
    obtain ⟨z, p, -, hx, -⟩ := pickL i hi
    simp [hx]
  have allHR : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by
    obtain ⟨z, p, -, hx, -⟩ := pickR i hi
    simp [hx]
  have hD := halvingErr_last K R N j cL₀ xL xR selfL selfR allHL allHR hn errEq length
  have prodL : ∀ m, ∑ i ∈ Finset.univ.filter (· ∉ R.D.1),
      ((frontEntries xL.1.2 (fun k => (x.1 k).map Prod.fst) i).map
        fun e => frontValues K e.1 e.2.1 m).getD 0 =
      ∑ i ∈ Finset.univ.filter (· ∉ R.D.1), ((rsL i).map fun z => frontValues K z.1 z.2.1.1 m).getD 0 :=
    fun m => Finset.sum_congr rfl fun i hi => by
      obtain ⟨z, p, hz, hx, hp, hzp⟩ := pickL i (Finset.mem_filter.1 hi).2
      simp [frontEntries, hz, hx, hp, hzp]
  have prodR : ∀ m, ∑ i ∈ Finset.univ.filter (· ∉ R.D.1),
      ((frontEntries xR.1.2 (fun k => (y.1 k).map Prod.fst) i).map
        fun e => frontValues K e.1 e.2.1 m).getD 0 =
      ∑ i ∈ Finset.univ.filter (· ∉ R.D.1), ((rsR i).map fun z => frontValues K z.1 z.2.1.1 m).getD 0 :=
    fun m => Finset.sum_congr rfl fun i hi => by
      obtain ⟨z, p, hz, hx, hp, hzp⟩ := pickR i (Finset.mem_filter.1 hi).2
      simp [frontEntries, hz, hx, hp, hzp]
  have b0 := base 0 (by norm_num)
  have b1 := base 1 (by norm_num)
  unfold honestValue at b0 b1
  rw [prodL, prodR] at b0 b1
  refine opened2_value_alg K R k _ _
    (fun i => ((rsL i).map fun z => conv K z.1.1.ctx z.2.1.2 0).getD 0)
    (fun i => ((rsR i).map fun z => conv K z.1.1.ctx z.2.1.2 0).getD 0)
    (fun i => ((rsL i).map fun z => conv K z.1.1.ctx z.2.1.2 1).getD 0)
    (fun i => ((rsR i).map fun z => conv K z.1.1.ctx z.2.1.2 1).getD 0)
    (fun i => ((xL.1.2 i).map (·.2.1.2.2)).getD 0) (fun i => ((xR.1.2 i).map (·.2.1.2.2)).getD 0)
    (fun i => ((rsL i).map fun z => conv K z.1.1.ctx z.2.1.1 0).getD 0)
    (fun i => ((rsR i).map fun z => conv K z.1.1.ctx z.2.1.1 0).getD 0)
    (fun i => ((rsL i).map fun z => conv K z.1.1.ctx z.2.1.1 1).getD 0)
    (fun i => ((rsR i).map fun z => conv K z.1.1.ctx z.2.1.1 1).getD 0)
    (fun i => ((xL.1.2 i).map (·.2.1.1 0)).getD 0) (fun i => ((xR.1.2 i).map (·.2.1.1 0)).getD 0)
    (fun i => ((xL.1.2 i).map (·.2.1.2.1 0)).getD 0)
    (fun i => ((xR.1.2 i).map (·.2.1.2.1 0)).getD 0)
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) ?_ ?_ hD
  · obtain ⟨z, p, hz, hx, -⟩ := pickL i hi
    simp only [hz, hx, Option.map_some, Option.getD_some]
  · obtain ⟨z, p, hz, hx, -⟩ := pickR i hi
    simp only [hz, hx, Option.map_some, Option.getD_some]
  · obtain ⟨zL, -, hzL, hxL, -⟩ := pickL i hi
    obtain ⟨zR, -, hzR, hxR, -⟩ := pickR i hi
    simp only [hzL, hxL, hzR, hxR, Option.map_some, Option.getD_some]
    exact h0 i zL zR hi hzL hzR
  · obtain ⟨zL, -, hzL, hxL, -⟩ := pickL i hi
    obtain ⟨zR, -, hzR, hxR, -⟩ := pickR i hi
    simp only [hzL, hxL, hzR, hxR, Option.map_some, Option.getD_some]
    exact h1 i zL zR hi hzL hzR
  · have sL : ∑ i ∈ Finset.univ.filter (· ∉ R.D.1),
        ((rsL i).map fun z => frontValues K z.1 z.2.1.1 0).getD 0 =
        ∑ i ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K i *
          (((rsL i).map fun z => conv K z.1.1.ctx z.2.1.1 0).getD 0 *
            ((rsL i).map fun z => conv K z.1.1.ctx z.2.1.1 1).getD 0) :=
      Finset.sum_congr rfl fun i hi => by
        obtain ⟨z, p, hz, hx, -⟩ := pickL i (Finset.mem_filter.1 hi).2
        simp only [hz, Option.map_some, Option.getD_some, frontValues_zero, selfL i z.1 hx]
    have sR : ∑ i ∈ Finset.univ.filter (· ∉ R.D.1),
        ((rsR i).map fun z => frontValues K z.1 z.2.1.1 0).getD 0 =
        ∑ i ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K i *
          (((rsR i).map fun z => conv K z.1.1.ctx z.2.1.1 0).getD 0 *
            ((rsR i).map fun z => conv K z.1.1.ctx z.2.1.1 1).getD 0) :=
      Finset.sum_congr rfl fun i hi => by
        obtain ⟨z, p, hz, hx, -⟩ := pickR i (Finset.mem_filter.1 hi).2
        simp only [hz, Option.map_some, Option.getD_some, frontValues_zero, selfR i z.1 hx]
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination b0 + sL - sR
  · have sL : ∑ i ∈ Finset.univ.filter (· ∉ R.D.1),
        ((rsL i).map fun z => frontValues K z.1 z.2.1.1 1).getD 0 =
        ∑ i ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K i *
          ((((rsL i).map fun z => conv K z.1.1.ctx z.2.1.1 0).getD 0 +
              ((xL.1.2 i).map (·.2.1.1 0)).getD 0) *
            (((rsL i).map fun z => conv K z.1.1.ctx z.2.1.1 1).getD 0 +
              ((xL.1.2 i).map (·.2.1.2.1 0)).getD 0)) :=
      Finset.sum_congr rfl fun i hi => by
        obtain ⟨z, p, hz, hx, -⟩ := pickL i (Finset.mem_filter.1 hi).2
        simp only [hz, hx, Option.map_some, Option.getD_some, frontValues_one, selfL i z.1 hx]
    have sR : ∑ i ∈ Finset.univ.filter (· ∉ R.D.1),
        ((rsR i).map fun z => frontValues K z.1 z.2.1.1 1).getD 0 =
        ∑ i ∈ Finset.univ.filter (· ∉ R.D.1), lagrangeAll K i *
          ((((rsR i).map fun z => conv K z.1.1.ctx z.2.1.1 0).getD 0 +
              ((xR.1.2 i).map (·.2.1.1 0)).getD 0) *
            (((rsR i).map fun z => conv K z.1.1.ctx z.2.1.1 1).getD 0 +
              ((xR.1.2 i).map (·.2.1.2.1 0)).getD 0)) :=
      Finset.sum_congr rfl fun i hi => by
        obtain ⟨z, p, hz, hx, -⟩ := pickR i (Finset.mem_filter.1 hi).2
        simp only [hz, hx, Option.map_some, Option.getD_some, frontValues_one, selfR i z.1 hx]
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination b1 + sL - sR

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] in
/-- With `frontEps` at the challenge and all honest operators live, equality of the honest values
for the product opening gives equality of each honest operator's share. -/
private theorem front_opened2 (R : Run C P) {σ : Type} (xL xR : HeadCut C P E (World hs C) σ) (ρ : ℕ)
    (δ₁ : KeyName C → ℕ → E) (k : E) (hk : 1 + k ≠ 0) (W W' : C.Party → Shares C E)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (mid : FrontMid K R xL xR ρ δ₁ (frontEps K R k W W' xL.1.2 xR.1.2) x y)
    (selfL : ∀ i a, xL.1.2 i = some a → a.1.ctx.self = i)
    (selfR : ∀ i b, xR.1.2 i = some b → b.1.ctx.self = i)
    (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (agreeL : ReshareAgree K R 2 (fun i => (x.1 i).map Prod.snd))
    (agreeR : ReshareAgree K R 2 (fun i => (y.1 i).map Prod.snd))
    (sent : C.Party → C.Party → Option (Msg E))
    (rsL rsR : C.Party → Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C))
    (hrsL : ∀ i, roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) xL.1.2 x.1 sent i = rsL i)
    (hrsR : ∀ i, roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) xR.1.2 y.1 sent i = rsR i)
    (allL : ∀ i, i ∉ R.D.1 → (rsL i).isSome) (allR : ∀ i, i ∉ R.D.1 → (rsR i).isSome)
    (agreeW : ∀ i j T, ¬ KnownTo R.D.1 T → i ∈ C.holders T → j ∈ C.holders T →
      W i T = W j T ∧ W' i T = W' j T)
    (convW : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b →
      a.2.1.2.2 = conv K a.1.ctx (W i) 0 ∧ b.2.1.2.2 = conv K b.1.ctx (W' i) 0 ∧
        ∀ T, KnownTo R.D.1 T → W i T = W' i T)
    (value : interpolate K R.D.1 (fun i => ((rsL i).map fun z => (1 + k) * conv K z.1.1.ctx z.2.1.2 0 +
      k * (1 + k) * conv K z.1.1.ctx z.2.1.2 1 + k * z.1.2.1.2.2).getD 0) 0 =
      interpolate K R.D.1 (fun i => ((rsR i).map fun z => (1 + k) * conv K z.1.1.ctx z.2.1.2 0 +
        k * (1 + k) * conv K z.1.1.ctx z.2.1.2 1 + k * z.1.2.1.2.2).getD 0) 0)
    (i : C.Party) (hi : i ∉ R.D.1)
    (zL zR : HeadEntry C P E × (Shares C E × Shares C E) × RunState C)
    (hzL : rsL i = some zL) (hzR : rsR i = some zR) :
    (1 + k) * conv K zL.1.1.ctx zL.2.1.2 0 + k * (1 + k) * conv K zL.1.1.ctx zL.2.1.2 1 +
        k * zL.1.2.1.2.2 =
      (1 + k) * conv K zR.1.1.ctx zR.2.1.2 0 + k * (1 + k) * conv K zR.1.1.ctx zR.2.1.2 1 +
        k * zR.1.2.1.2.2 := by
  let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have hc : (1 + k) * (k / (1 + k)) = k := by field_simp
  have pickL := frontRoundState_pick K real R xL.1.2 x.1 sent rsL hrsL allL
  have pickR := frontRoundState_pick K real R xR.1.2 y.1 sent rsR hrsR allR
  have allX : ∀ j, j ∉ R.D.1 → (x.1 j).isSome := fun j hj => by
    obtain ⟨z, p, -, -, hp, -⟩ := pickL j hj
    simp [hp]
  let ZL : C.Party → Shares C E := fun j => ((rsL j).map (·.2.1.2)).getD fun _ _ => 0
  let ZR : C.Party → Shares C E := fun j => ((rsR j).map (·.2.1.2)).getD fun _ _ => 0
  let dsh : C.Party → Shares C E := fun j T _ =>
    (1 + k) * (ZL j T 0 - ZR j T 0) + k * (1 + k) * (ZL j T 1 - ZR j T 1) +
      k * (W j T 0 - W' j T 0)
  let w : C.Term → E := fun T =>
    (1 + k) * (frontOutShift K R xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
        (fun j => (y.1 j).map Prod.fst) T 0 +
      frontEps K R k W W' xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
        (fun j => (y.1 j).map Prod.fst) T 0) +
    k * (1 + k) * (frontOutShift K R xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
        (fun j => (y.1 j).map Prod.fst) T 1 +
      frontEps K R k W W' xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
        (fun j => (y.1 j).map Prod.fst) T 1) +
    k * (W (carrier K T) T 0 - W' (carrier K T) T 0)
  have outAt : ∀ j T, j ∉ R.D.1 → j ∈ C.holders T → ∀ g < 2,
      (KnownTo R.D.1 T → ZL j T g = ZR j T g) ∧
      (¬ KnownTo R.D.1 T → ZL j T g = ZR j T g +
        frontOutShift K R xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
          (fun j => (y.1 j).map Prod.fst) T g +
        frontEps K R k W W' xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
          (fun j => (y.1 j).map Prod.fst) T g) := fun j T hj hjT g hg => by
    obtain ⟨zLj, -, hzLj, -⟩ := pickL j hj
    obtain ⟨zRj, -, hzRj, -⟩ := pickR j hj
    have o := front_output K real R xL xR ρ δ₁ (frontEps K R k W W' xL.1.2 xR.1.2)
      (frontEps_sum K R k W W' xL.1.2 xR.1.2) x y mid selfL selfR live agreeL agreeR sent j zLj zRj
      ((hrsL j).trans hzLj) ((hrsR j).trans hzRj) allX T hjT g hg
    simp only [ZL, ZR, hzLj, hzRj, Option.map_some, Option.getD_some]
    exact o
  have knownD : ∀ j T, j ∉ R.D.1 → KnownTo R.D.1 T → j ∈ C.holders T → dsh j T 0 = 0 := by
    intro j T hj hT hjT
    obtain ⟨zLj, -, -, hxL, -⟩ := pickL j hj
    obtain ⟨zRj, -, -, hxR, -⟩ := pickR j hj
    simp only [dsh]
    rw [(outAt j T hj hjT 0 (by norm_num)).1 hT, (outAt j T hj hjT 1 (by norm_num)).1 hT,
      (convW j _ _ hxL hxR).2.2 T hT]
    ring
  have lackedD : ∀ j T, j ∉ R.D.1 → ¬ KnownTo R.D.1 T → j ∈ C.holders T → dsh j T 0 = w T := by
    intro j T hj hT hjT
    obtain ⟨a1, a2⟩ := agreeW j (carrier K T) T hT hjT (carrier_held K T)
    simp only [dsh, w]
    rw [(outAt j T hj hjT 0 (by norm_num)).2 hT, (outAt j T hj hjT 1 (by norm_num)).2 hT, a1, a2]
    ring
  have convD : ∀ j, j ∉ R.D.1 → conv K (localContext j) (dsh j) 0 =
      ((rsL j).map fun z => (1 + k) * conv K z.1.1.ctx z.2.1.2 0 +
        k * (1 + k) * conv K z.1.1.ctx z.2.1.2 1 + k * z.1.2.1.2.2).getD 0 -
      ((rsR j).map fun z => (1 + k) * conv K z.1.1.ctx z.2.1.2 0 +
        k * (1 + k) * conv K z.1.1.ctx z.2.1.2 1 + k * z.1.2.1.2.2).getD 0 := by
    intro j hj
    obtain ⟨zLj, -, hzLj, hxL, -⟩ := pickL j hj
    obtain ⟨zRj, -, hzRj, hxR, -⟩ := pickR j hj
    obtain ⟨cL, cR, -⟩ := convW j _ _ hxL hxR
    simp only [hzLj, hzRj, Option.map_some, Option.getD_some, cL, cR,
      conv_eq_of_self K zLj.1.1.ctx (localContext j) (by rw [selfL j _ hxL]; rfl),
      conv_eq_of_self K zRj.1.1.ctx (localContext j) (by rw [selfR j _ hxR]; rfl), dsh, ZL, ZR]
    simp only [conv, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => by ring
  have sumw : ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), w T = 0 := by
    have e := interpolate_conv_sub K R dsh (fun _ _ _ => 0) localContext localContext
      (fun _ => rfl) (fun _ => rfl) 0 (fun j T hj hT hjT => knownD j T hj hT hjT) w (fun _ => 0)
      (fun j T hj hT hjT => ⟨lackedD j T hj hT hjT, rfl⟩)
    have hv : interpolate K R.D.1 (fun j => conv K (localContext j) (dsh j) 0) 0 = 0 := by
      rw [interpolate_honest_congr K R.D.1 _ (fun j =>
          ((rsL j).map fun z => (1 + k) * conv K z.1.1.ctx z.2.1.2 0 +
            k * (1 + k) * conv K z.1.1.ctx z.2.1.2 1 + k * z.1.2.1.2.2).getD 0 -
          ((rsR j).map fun z => (1 + k) * conv K z.1.1.ctx z.2.1.2 0 +
            k * (1 + k) * conv K z.1.1.ctx z.2.1.2 1 + k * z.1.2.1.2.2).getD 0) 0 convD,
        interpolate_sub_shares, value, sub_self]
    have z0 : interpolate K R.D.1 (fun j => conv K (localContext j) ((fun _ _ _ => (0 : E)) j) 0) 0
        = 0 := by
      simp [conv, interpolate]
    rw [hv, z0] at e
    simp only [sub_zero, sub_self] at e
    exact e.symm
  have wzero : ∀ T, ¬ KnownTo R.D.1 T → w T = 0 := by
    intro T hT
    by_cases cond : ∑ T' ∈ Finset.univ.filter (fun T' => ¬ KnownTo R.D.1 T'),
        frontEps0 K R k W W' xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
          (fun j => (y.1 j).map Prod.fst) T' 0 = 0
    · have e0 : frontEps K R k W W' xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
          (fun j => (y.1 j).map Prod.fst) T 0 = frontEps0 K R k W W' xL.1.2 xR.1.2
            (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst) T 0 := by
        unfold frontEps
        rw [ite_eq_left cond]
      have e1 : frontEps K R k W W' xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
          (fun j => (y.1 j).map Prod.fst) T 1 = 0 := by
        simp [frontEps, frontEps0]
      simp only [w]
      rw [e0, e1]
      unfold frontEps0
      rw [ite_eq_left rfl]
      linear_combination ((1 + k) * frontOutShift K R xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
          (fun j => (y.1 j).map Prod.fst) T 0 + k * (1 + k) * frontOutShift K R xL.1.2 xR.1.2
          (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst) T 1 +
        k * (W (carrier K T) T 0 - W' (carrier K T) T 0)) * two +
        (W (carrier K T) T 0 - W' (carrier K T) T 0) * hc
    · exfalso
      apply cond
      have e : ∀ T', ¬ KnownTo R.D.1 T' → w T' = (1 + k) * frontEps0 K R k W W' xL.1.2 xR.1.2
          (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst) T' 0 := by
        intro T' _
        have e0 : ∀ g, frontEps K R k W W' xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
            (fun j => (y.1 j).map Prod.fst) T' g = 0 := fun g => by
          unfold frontEps
          rw [ite_eq_right cond]
        simp only [w]
        rw [e0, e0]
        unfold frontEps0
        rw [ite_eq_left rfl]
        linear_combination (-(W (carrier K T') T' 0 - W' (carrier K T') T' 0)) * hc
      have m : (1 + k) * ∑ T' ∈ Finset.univ.filter (fun T' => ¬ KnownTo R.D.1 T'),
          frontEps0 K R k W W' xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
            (fun j => (y.1 j).map Prod.fst) T' 0 = 0 := by
        rw [Finset.mul_sum, ← sumw]
        exact Finset.sum_congr rfl fun T' hT' => (e T' (Finset.mem_filter.1 hT').2).symm
      exact (mul_eq_zero.1 m).resolve_left hk
  have ci := convD i hi
  simp only [hzL, hzR, Option.map_some, Option.getD_some] at ci
  have zero : conv K (localContext i) (dsh i) 0 = 0 := Finset.sum_eq_zero fun T hT => by
    have hiT : i ∈ C.holders T := (Finset.mem_filter.1 hT).2
    by_cases hT' : KnownTo R.D.1 T
    · rw [knownD i T hi hT' hiT, mul_zero]
    · rw [lackedD i T hi hT' hiT, wzero T hT', mul_zero]
  linear_combination zero - ci

/-- **Agreement on the front openings.** The last halving invariant and `SplitFree` in the real
run give a coupling without error. It preserves the frame, coin agreement and equal honest shares
of all openings at admissible challenges. -/
def FrontOpened (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s → s.stage = .rerandomized →
    ∀ (net₀ : NetAdversary hs C E) (hL hR : HeadCut C P E (World hs C) net₀.State),
    HalvingInv real K R pre s s.tupleBits (halvings s.tupleBits - sliceBits) hL hR →
    SplitFree R (fun e : HeadEntry C P E => e.1) hL →
    ∃ cL₀ cR₀ : Cut C P (World hs C) net₀.State,
      CheckFrame real R pre s (·.1) (·.2.2)
        (R.label pre + 1 + 2 * (sliceBits + (halvings s.tupleBits - sliceBits)))
        (s.tupleCounts.sum + elementBits * (2 * (sliceBits + (halvings s.tupleBits - sliceBits))))
        cL₀ cR₀ hL hR ∧
      HalvingSound K R s.tupleBits (halvings s.tupleBits - sliceBits) cR₀ hR ∧ Transports 0
      (fun a b => CheckFrame real R pre s (fun e : FrontEntry C P E => e.1.1) (fun e => e.2.2)
          (R.label pre + 1 + 2 * (sliceBits + (halvings s.tupleBits - sliceBits)) + 3)
          (s.tupleCounts.sum + elementBits * (2 * (sliceBits + (halvings s.tupleBits - sliceBits))) +
            2 * elementBits) cL₀ cR₀ a b ∧
        (∀ i ea eb, a.1.2 i = some ea → b.1.2 i = some eb → ea.2.1.2 = eb.2.1.2) ∧
        (∀ i i' ea ea', a.1.2 i = some ea → a.1.2 i' = some ea' → ea.2.1.2 = ea'.2.1.2) ∧
        ∀ i ea eb, a.1.2 i = some ea → b.1.2 i = some eb → ea.2.1.2.getD 0 0 ≠ 0 →
          ea.2.1.2.getD 0 0 ≠ 1 → tailOpened ea = tailOpened eb)
      (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hL)
      (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hR)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [Algebra Bit E] in
/-- Agreement on the three openings suffices because `tailOpened` returns the last component for
every larger index. -/
private theorem tailOpened_eq_of_three (ea eb : FrontEntry C P E) (h0 : tailOpened ea 0 = tailOpened eb 0)
    (h1 : tailOpened ea 1 = tailOpened eb 1) (h2 : tailOpened ea 2 = tailOpened eb 2) :
    tailOpened ea = tailOpened eb := by
  funext m
  rcases m with _ | _ | m
  · exact h0
  · exact h1
  · exact h2

/-- **The opened values of the front hold.** The mask shift `frontMaskShift` and the shift
`frontEps` of the lacked terms in the fiber of each challenge give `FrontOpened`. -/
theorem frontOpened : FrontOpened K real P := by
  intro R proper s pre path hsym stage net₀ hL hR inv splitFree
  obtain ⟨cL₀, cR₀, frame, ⟨U, V, U', V', agree, convs⟩, ⟨W, W', agreeW, convW⟩, soundR, errEq⟩ :=
    inv
  refine ⟨cL₀, cR₀, frame, soundR, ?_⟩
  set N := s.tupleBits
  set ρ := R.label pre + 1 + 2 * (sliceBits + (halvings N - sliceBits)) with hρ
  have hle : sliceBits ≤ halvings N := Nat.le_add_right _ _
  have win : ∀ m < 3, R.window (ρ + m) := fun m hm => by
    have w := R.window_check proper hsym path (k := 2 * (sliceBits + (halvings N - sliceBits)) + 1 + m)
      (by have h2 : halvings s.tupleBits = halvings N := rfl; omega)
    rwa [show R.label pre + (2 * (sliceBits + (halvings N - sliceBits)) + 1 + m) = ρ + m by omega] at w
  have keysL : ∀ i a, i ∉ R.D.1 → hL.1.2 i = some a →
      a.1.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ a.2.2.label = ρ :=
    fun i a _ ha => ⟨(frame.before.scheduleL i a.1 (frame.stateL i a ha)).1, (frame.runL i a ha).1⟩
  have keysR : ∀ i b, i ∉ R.D.1 → hR.1.2 i = some b →
      b.1.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ b.2.2.label = ρ :=
    fun i b _ hb => ⟨(frame.before.scheduleR i b.1 (frame.stateR i b hb)).1, (frame.runR i b hb).1⟩
  have selfL : ∀ i a, hL.1.2 i = some a → a.1.ctx.self = i := fun i a h => by
    rw [(frame.before.scheduleL i a.1 (frame.stateL i a h)).1]
    rfl
  have selfR : ∀ i b, hR.1.2 i = some b → b.1.ctx.self = i := fun i b h => by
    rw [(frame.before.scheduleR i b.1 (frame.stateR i b h)).1]
    rfl
  have length : halvedLength^[halvings N - sliceBits] (sliceWidth N) = 1 := by
    rw [show halvings N - sliceBits = halvingSteps (sliceWidth N) by simp [halvings]]
    exact halvedLength_iterate_halvingSteps _ (zero_lt_sliceWidth (check_counts R proper pre s path hsym
      stage).1)
  let δ : Option E → KeyName C → ℕ → E := fun o =>
    maskShift (frontMaskShift R.D U V U' V' (o.getD 0))
  have hδ : ∀ o n, ¬ Hidden R.D n → δ o n = fun _ => 0 := fun o n hn =>
    maskShift_known R.D _ (fun T hT => funext fun g => by simp [frontMaskShift, hT]) n hn
  let ε : Option E → (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) →
      C.Term → ℕ → E := fun o => frontEps K R (o.getD 0) W W' hL.1.2 hR.1.2
  refine transports_of_fibers firstChallenge firstChallenge fun o => ?_
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b h ho => ?_)
    (transports_support (front_frame K real R net₀ N hL hR frame (by simpa using win 0 (by omega))
      (win 1 (by omega)) (win 2 (by omega)) keysL keysR (δ o) (hδ o) (ε o)
      (frontEps_sum K R (o.getD 0) W W' hL.1.2 hR.1.2))
      (fun a => ∀ j, (a.1.2 j).isSome → ∀ k, k ∉ R.D.1 → (hL.1.2 k).isSome)
      (fun b => True)
      (fun a ha j hj => frontPhase_live K real R.D (liftNet net₀) N hL a ha hj) fun _ _ => trivial)
  obtain ⟨⟨⟨x, y, mid, linkL, linkR, agreeL, agreeR, sent, stL, stR, roundL, roundR⟩, fr, coins, agreeC⟩,
    liveA, -⟩ := h
  have keyEq : firstChallenge a = firstChallenge b := by
    unfold firstChallenge
    congr 1
    funext i
    have hl := fr.live i
    cases ha : a.1.2 i <;> cases hb : b.1.2 i
    · rfl
    · rw [ha, hb] at hl
      cases hl
    · rw [ha, hb] at hl
      cases hl
    · rw [Option.map_some, Option.map_some, coins i _ _ ha hb]
  have open01 : ∀ i ea eb, a.1.2 i = some ea → b.1.2 i = some eb → ea.2.1.2.getD 0 0 ≠ 0 →
      ea.2.1.2.getD 0 0 ≠ 1 → tailOpened ea 0 = tailOpened eb 0 ∧ tailOpened ea 1 = tailOpened eb 1 := by
    intro i ea eb ha hb _ h1
    have hi : i ∉ R.D.1 := fun hD => by
      have := fr.stateL i ea ha
      rw [(fr.before.corrupt i hD).1] at this
      cases this
    have hko : o = some (ea.2.1.2.getD 0 0) := by
      rw [← ho]
      exact firstChallenge_eq a agreeC i ea ha
    have mid' := mid
    rw [hko] at mid'
    exact front_opened01_at K R hL hR ρ U V U' V' _ h1 _ x y mid' a.1.2 b.1.2 linkL linkR
      (agree (liveA i (by simp [ha]))) convs i hi ea eb ha hb
      (by rw [(fr.before.scheduleL i ea.1.1 (fr.stateL i ea ha)).1]; rfl)
      (by rw [(fr.before.scheduleR i eb.1.1 (fr.stateR i eb hb)).1]; rfl) rfl
      (by rw [← coins i ea eb ha hb])
  refine ⟨keyEq ▸ ho, fr, coins, agreeC, fun i ea eb ha hb h0 h1 => ?_⟩
  have hi : i ∉ R.D.1 := fun hD => by
    have := fr.stateL i ea ha
    rw [(fr.before.corrupt i hD).1] at this
    cases this
  have hko : o = some (ea.2.1.2.getD 0 0) := by
    rw [← ho]
    exact firstChallenge_eq a agreeC i ea ha
  set k := ea.2.1.2.getD 0 0 with hk
  have hk1 : 1 + k ≠ 0 := one_add_ne_zero_of_ne_one h1
  subst hko
  have allRL : ∀ j, j ∉ R.D.1 → (roundState R.D (frontLoc (hiddenHash real R.D) K)
      (frontOut (hiddenHash real R.D) K) (frontG K (hiddenHash real R.D)) hL.1.2 x.1 sent j).isSome :=
    roundL i (by simp [ha])
  have allRR : ∀ j, j ∉ R.D.1 → (roundState R.D (frontLoc (hiddenHash real R.D) K)
      (frontOut (hiddenHash real R.D) K) (frontG K (hiddenHash real R.D)) hR.1.2 y.1 sent j).isSome :=
    roundR i (by rw [← fr.live i]; simp [ha])
  have allHL : ∀ j, j ∉ R.D.1 → (hL.1.2 j).isSome := liveA i (by simp [ha])
  have hn : NoSplit cL₀.1.2 := by
    rw [states_eq_of_live R (fun e : HeadEntry C P E => e.1) cL₀ hL
      (fun j hj => (frame.before.corrupt j hj).1) frame.stateL allHL]
    exact splitFree allHL
  -- The entry after the front of a round state at the challenge `k`, for an operator that the coin
  -- round may have stopped.
  let atK : HeadEntry C P E × (Shares C E × Shares C E) × RunState C → FrontEntry C P E := fun z =>
    (z.1, ((conv K z.1.1.ctx z.2.1.1 0, conv K z.1.1.ctx z.2.1.1 1, conv K z.1.1.ctx z.2.1.2 0,
      conv K z.1.1.ctx z.2.1.2 1), [k]), z.2.2)
  let aL : C.Party → Option (FrontEntry C P E) := fun j =>
    (roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) hL.1.2 x.1 sent j).map atK
  let aR : C.Party → Option (FrontEntry C P E) := fun j =>
    (roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) hR.1.2 y.1 sent j).map atK
  have linkK : ∀ (st : C.Party → Option (HeadEntry C P E))
      (xs : C.Party → Option (PrssOutput C E × PrssOutput C E)) j ea,
      ((roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
        (frontG K (hiddenHash real R.D)) st xs sent j).map atK) = some ea →
      ∃ e p, st j = some e ∧ xs j = some p ∧ ea.1 = e ∧
        ea.2.1.1.1 = conv K e.1.ctx p.1.1 0 ∧ ea.2.1.1.2.1 = conv K e.1.ctx p.1.1 1 := by
    intro st xs j ea h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e, p, he, hp, h1, h2⟩ := frontRoundState_link K real R st xs sent j z hz
    refine ⟨e, p, he, hp, h1, ?_, ?_⟩ <;> simp only [atK, h1, h2]
  have opened : ∀ j zL zR, j ∉ R.D.1 →
      roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
        (frontG K (hiddenHash real R.D)) hL.1.2 x.1 sent j = some zL →
      roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
        (frontG K (hiddenHash real R.D)) hR.1.2 y.1 sent j = some zR →
      ((1 + k) * conv K zL.1.1.ctx zL.2.1.1 0 + k * zL.1.2.1.1 0 =
        (1 + k) * conv K zR.1.1.ctx zR.2.1.1 0 + k * zR.1.2.1.1 0) ∧
      ((1 + k) * conv K zL.1.1.ctx zL.2.1.1 1 + k * zL.1.2.1.2.1 0 =
        (1 + k) * conv K zR.1.1.ctx zR.2.1.1 1 + k * zR.1.2.1.2.1 0) := by
    intro j zL zR hj hzL hzR
    obtain ⟨e0, e1⟩ := front_opened01_at K R hL hR ρ U V U' V' k h1 _ x y mid aL aR
      (linkK hL.1.2 x.1) (linkK hR.1.2 y.1) (agree allHL) convs j hj (atK zL) (atK zR)
      (by simp only [aL, hzL, Option.map_some]) (by simp only [aR, hzR, Option.map_some])
      (by obtain ⟨e, -, he, -, h1, -⟩ := frontRoundState_link K real R hL.1.2 x.1 sent j zL hzL
          simp only [atK, h1]
          rw [(frame.before.scheduleL j e.1 (frame.stateL j e he)).1]; rfl)
      (by obtain ⟨e, -, he, -, h1, -⟩ := frontRoundState_link K real R hR.1.2 y.1 sent j zR hzR
          simp only [atK, h1]
          rw [(frame.before.scheduleR j e.1 (frame.stateR j e he)).1]; rfl)
      rfl rfl
    simp only [tailOpened, atK, List.getD_cons_zero] at e0 e1
    exact ⟨by linear_combination e0, by linear_combination e1⟩
  have value := front_value2 K real R hL hR ρ (δ (some k)) (ε (some k)) x y mid selfL selfR
    frame.live agreeL agreeR sent _ _ (fun _ => rfl) (fun _ => rfl) allRL allRR N
    (halvings N - sliceBits) cL₀ hn errEq length k
    (fun j zL zR hj hzL hzR => (opened j zL zR hj hzL hzR).1)
    (fun j zL zR hj hzL hzR => (opened j zL zR hj hzL hzR).2)
  obtain ⟨zL, hzL, h1L, h4L⟩ := stL i ea ha
  obtain ⟨zR, hzR, h1R, h4R⟩ := stR i eb hb
  have fin := front_opened2 K real R hL hR ρ (δ (some k)) k hk1 W W' x y mid selfL selfR frame.live
    agreeL agreeR sent _ _ (fun _ => rfl) (fun _ => rfl) allRL allRR (agreeW allHL) convW value i hi
    zL zR hzL hzR
  have cB : eb.2.1.2.getD 0 0 = k := by rw [← coins i ea eb ha hb]
  have two : tailOpened ea 2 = tailOpened eb 2 := by
    show ea.2.1.1.2.2.1 + (ea.1.2.1.2.2 + ea.2.1.1.2.2.1 + ea.2.1.1.2.2.2) * ea.2.1.2.getD 0 0 +
        ea.2.1.1.2.2.2 * ea.2.1.2.getD 0 0 ^ 2 =
      eb.2.1.1.2.2.1 + (eb.1.2.1.2.2 + eb.2.1.1.2.2.1 + eb.2.1.1.2.2.2) * eb.2.1.2.getD 0 0 +
        eb.2.1.1.2.2.2 * eb.2.1.2.getD 0 0 ^ 2
    rw [cB, ← hk]
    simp only [h1L, h1R, h4L, h4R]
    linear_combination fin
  obtain ⟨o0, o1⟩ := open01 i ea eb ha hb h0 h1
  exact tailOpened_eq_of_three ea eb o0 o1 two

end Front

end ThresholdLeanXmss.Mpc

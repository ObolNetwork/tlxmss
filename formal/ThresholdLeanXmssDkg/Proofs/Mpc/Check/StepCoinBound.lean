module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepHalving
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepSound

/-!
# The bound of the bad event of a coin of a step

The bad event of the coin of a slice step or of a halving step makes the claim of the next step
right.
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
  {C : Committee} {E : Type} {P : Type}

section Generic

variable [Field E] [Algebra Bit E] (K : Constants C E) (R : Run C P)
  (real : Hash C (OracleComp (unifSpec + hs)))

/-- The draws of a coin round of one element from the entries `st`. -/
abbrev coinDraws {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀) (w : World hs C) :
    ProbComp ((C.Party → Option (PrssOutput C E)) × World hs C) :=
  (OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound (coinLoc K R real ctx lbl 1)
    (coinOut K ctx 1) (fun e rz inbox => pure (g e rz inbox)) st).1)).run w

/-- **Coin of the honest draws.** Interpolate the honest converted shares. -/
def honestCoin {ρ₀ : Type} (ctx : ρ₀ → Context C) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option (PrssOutput C E)) : E :=
  interpolate K R.D.1 (fun j => coinShare K ctx st rs j 0) 0

/-- The bad event of a coin round of `count` elements implies an event of the draws, when it implies the event at
each state after the network round and fails at the state with no entry. -/
theorem coinPhase_le_draws (net₀ : NetAdversary hs C E) {ρ₀ α : Type} {count : ℕ}
    (xR : (net₀.State × (C.Party → Option ρ₀)) × World hs C) (ctx : ρ₀ → Context C)
    (lbl : ρ₀ → ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (coinLoc K R real ctx lbl count e) (coinOut K ctx count e)
      (fun rz inbox => pure (g e rz inbox)))
    (Bad : (net₀.State × (C.Party → Option α)) × World hs C → Prop)
    (Bad' : (C.Party → Option (PrssOutput C E)) × World hs C → Prop)
    (dead : ∀ w, ¬ Bad ((xR.1.1, fun _ => none), w))
    (after : ∀ x state' sent h', Bad ((state', roundState R.D (coinLoc K R real ctx lbl count)
      (coinOut K ctx count) g xR.1.2 x.1 sent), (h', x.2.2)) → Bad' x) :
    Pr{let b ← (cutPhase R.D (liftNet net₀) 1 prog xR)}[Bad b] ≤
      Pr{let x ← (OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound
        (coinLoc K R real ctx lbl count) (coinOut K ctx count) (fun e rz inbox => pure (g e rz inbox))
        xR.1.2).1)).run xR.2}[Bad' x] := by
  rw [cutPhase_oneRound R.D (liftNet net₀) 0 _ _ _ _ hx xR, StateT.run_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ fun x _ hp => ?_).trans (add_zero _).le
  refine le_of_eq ((prEvent_eq_zero_iff _ _).2 fun b hb hev => hp ?_)
  have e := roundRest_transports R.D net₀ (coinLoc K R real ctx lbl count) (coinOut K ctx count) g
    xR.1.1 xR.1.2 xR.1.2 x.1 x.1 x.2 x.2 Iff.rfl rfl rfl
    (fun a => ¬ (((∀ i, i ∉ R.D.1 → x.1 i = none) ∧ a = ((xR.1.1, fun _ => none), x.2)) ∨
      ∃ state' sent h', x.2.1 ≤ h' ∧
        a = ((state', roundState R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count) g xR.1.2
          x.1 sent), (h', x.2.2))))
    (fun _ => False) (fun a b hab hna => hna (hab.imp (fun h => ⟨h.1, h.2.1⟩)
      fun ⟨state', sent, h', hle, ha, _⟩ => ⟨state', sent, h', hle, ha⟩))
  have shape := (prEvent_eq_zero_iff _ _).1 (le_antisymm (e.trans (le_of_eq (by
    rw [add_zero]
    exact (prEvent_eq_zero_iff _ _).2 fun _ _ h => h))) zero_le) b hb
  rcases not_not.1 shape with ⟨_, rfl⟩ | ⟨state', sent, h', _, rfl⟩
  · exact absurd hev (dead _)
  · exact after x state' sent h' hev

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An accepted coin of one element at an honest operator is the coin of the honest draws, when
each honest operator has an entry and a draw. -/
private theorem openedCoin_eq_honest {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (hself : ∀ i a, st i = some a → (ctx a).self = i)
    (live : ∀ j, j ∉ R.D.1 → ∃ a r, st j = some a ∧ rs j = some r)
    (i : C.Party) (e : ρ₀) (r : PrssOutput C E) (he : st i = some e) (hr : rs i = some r)
    (ok : openShOk K (ctx e) (conv K (ctx e) r.1) 1 (coinInbox K R real ctx lbl 1 g st rs sent i)) :
    openedCoin K (ctx e) r (coinInbox K R real ctx lbl 1 g st rs sent i) =
      honestCoin K R ctx st rs := by
  let v := coinShare K ctx st rs
  have hvi : v (ctx e).self = conv K (ctx e) r.1 := by
    simp only [v, coinShare, hself i e he, he, hr]
  have hin : ∀ j, j ∉ R.D.1 → j ≠ (ctx e).self →
      coinInbox K R real ctx lbl 1 g st rs sent i j = some (.elements (vector 1 (v j))) := by
    intro j hj hne
    obtain ⟨b, rb, hb, hrb⟩ := live j hj
    have hvj : v j = conv K (ctx b) rb.1 := by
      simp only [v, coinShare, hb, hrb]
    have hji : i ≠ (ctx b).self := by
      rw [hself j b hb, ← hself i e he]
      exact Ne.symm hne
    show (if j ∈ R.D.1 then _ else _) = _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
    simp only [hrb, roundStep, cutRound, hb, coinOut, hvj]
    show openShOut (ctx b) (conv K (ctx b) rb.1) 1 i = _
    simp [openShOut, hji]
  have h := openShValue_eq_interpolate K R (ctx e) v 1 _ hin (hvi ▸ ok) 0 Nat.one_pos
  rw [hvi] at h
  unfold openedCoin honestCoin
  simp only [vector, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero]
  exact h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest value of a map of new entries, each with an old entry at the same operator. -/
theorem honestValue_after {α β : Type} (y : C.Party → Option α) (x : C.Party → Option β)
    (all : ∀ i, i ∉ R.D.1 → (y i).isSome) (f : α → E) (f' : β → E)
    (h : ∀ i, i ∉ R.D.1 → ∀ a, y i = some a → ∃ b, x i = some b ∧ f a = f' b) :
    honestValue K R (fun i => (y i).map f) = honestValue K R (fun i => (x i).map f') :=
  interpolate_honest_congr K R.D.1 _ _ 0 fun i hi => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all i hi)
    obtain ⟨b, hb, hab⟩ := h i hi a ha
    dsimp only
    rw [ha, hb, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, hab]

omit [Field E] in
/-- A nonzero quadratic has at most two roots. The probability of hitting one under a uniform draw
lies within the single-challenge error bound. -/
theorem two_div_card_le [Fintype E] (hE : 2 < Fintype.card E) :
    (2 : ℝ≥0∞) / Fintype.card E ≤ ENNReal.ofReal (2 / (Fintype.card E - 2)) := by
  have pos : (0 : ℝ) < (Fintype.card E : ℝ) - 2 := by
    have : (2 : ℝ) < Fintype.card E := by exact_mod_cast hE
    linarith
  rw [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_ofNat]
  refine ENNReal.div_le_div_left ?_ 2
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Coin uniformity.** With all honest operators live and fresh draws at the session label, each
coin event in the emulated run has probability at most its probability under a uniform field
element. -/
def CoinUniform [SampleableType E] (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ {ρ₀ α : Type} (st : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (lbl : ρ₀ → ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (ρ : ℕ) (w : World hs C),
    R.window ρ → FreshFrom R ρ w → (∀ i, i ∉ R.D.1 → (st i).isSome) →
    (∀ i b, i ∉ R.D.1 → st i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ) →
    ∀ F : E → Prop, Pr{let x ← coinDraws K R real ctx lbl g st w}[F (honestCoin K R ctx st x.1)] ≤
      Pr{let v ← $ᵗ E}[F v]

end Generic

/-- A slice of a positive count of tuples has a positive width. -/
theorem zero_lt_sliceWidth {N : ℕ} (h : N ≠ 0) : 0 < sliceWidth N := by
  unfold sliceWidth sliceLength
  have w := Nat.one_le_two_pow (n := wordBits)
  have b := Nat.one_le_two_pow (n := sliceBits)
  have h1 : 0 < (N + 2 ^ wordBits - 1) / 2 ^ wordBits := Nat.div_pos (by omega) (by omega)
  have h2 : 0 < ((N + 2 ^ wordBits - 1) / 2 ^ wordBits + 2 ^ sliceBits - 1) / 2 ^ sliceBits :=
    Nat.div_pos (by omega) (by omega)
  have h3 : 0 < (((N + 2 ^ wordBits - 1) / 2 ^ wordBits + 2 ^ sliceBits - 1) / 2 ^ sliceBits + 7) /
      8 := Nat.div_pos (by omega) (by norm_num)
  positivity

section Slice

variable [Field E] [Algebra Bit E] (K : Constants C E)

variable (real : Hash C (OracleComp (unifSpec + hs))) [Fintype E] [SampleableType E]

/-- `SliceCoinBound` from the uniform law of the coin of the honest draws. -/
theorem sliceCoinBound_of_uniform (hE : 2 < Fintype.card E) (uniform : CoinUniform K real P) :
    SliceCoinBound real K P := by
  intro R proper s pre path hsym hst net₀ j hj cL₀ cR₀ xL xR hmid
  obtain ⟨frame, -, -, coinsR, -, -, -, -, -, soundR, -, -⟩ := hmid
  set N := s.tupleBits
  set ρ := R.label pre + 1 + 2 * j + 1 with hρ
  have hle : sliceBits ≤ halvings N := Nat.le_add_right _ _
  have window : R.window ρ := by
    have w := R.window_check proper hsym path (k := 2 * j + 2)
      (by have h2 : halvings s.tupleBits = halvings N := rfl; omega)
    rwa [show R.label pre + (2 * j + 2) = ρ by omega] at w
  have hself : ∀ i a, xR.1.2 i = some a → (sliceCtx a).self = i := fun i a ha => by
    show a.1.1.ctx.self = i
    rw [(frame.before.scheduleR i a.1.1 (frame.stateR i a ha)).1]
    rfl
  have keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      sliceCtx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ sliceLbl b = ρ :=
    fun i b _ hb => ⟨(frame.before.scheduleR i b.1.1 (frame.stateR i b hb)).1, (frame.runR i b hb).1⟩
  let S : List E → Finset E := fun τ => Finset.univ.filter fun r : E =>
    honestValue K R (fun i => (xR.1.2 i).map fun e =>
        (sliceNext K N e.1.1.ctx τ j e.1.2.2.1 e.2 r).2.2) =
      sliceTarget N (j + 1) τ
        (fun k => honestValue K R fun i => (xR.1.2 i).map fun e =>
          conv K e.1.1.ctx (sliceNext K N e.1.1.ctx τ j e.1.2.2.1 e.2 r).1 k)
        (fun k => honestValue K R fun i => (xR.1.2 i).map fun e =>
          conv K e.1.1.ctx (sliceNext K N e.1.1.ctx τ j e.1.2.2.1 e.2 r).2.1 k)
  have key : ∀ (x : (C.Party → Option (PrssOutput C E)) × World hs C) state' sent h',
      ¬ SliceSound K R N (j + 1) cR₀ ((state', roundState R.D (coinLoc K R real sliceCtx sliceLbl 1)
        (coinOut K sliceCtx 1) (sliceCoinPost K N j) xR.1.2 x.1 sent), (h', x.2.2)) →
      ((∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome) ∧ AllLive R.D cR₀.1.2 ∧ NoSplit cR₀.1.2 ∧
        ∃ k g, deviation R.D cR₀.1.2 k g ≠ 0) ∧
      ∀ τ, (∀ i e, xR.1.2 i = some e → e.1.2.1 = τ) →
        honestCoin K R sliceCtx xR.1.2 x.1 ∈ S τ := by
    intro x state' sent h' hbad
    simp only [SliceSound, not_imp, not_forall, not_not] at hbad
    obtain ⟨allB, live, split, dev, τ', hτ', heq⟩ := hbad
    have post := fun i e' (h : roundState R.D (coinLoc K R real sliceCtx sliceLbl 1)
        (coinOut K sliceCtx 1) (sliceCoinPost K N j) xR.1.2 x.1 sent i = some e') =>
      coinState_some K R real sliceCtx sliceLbl 1 (sliceCoinPost K N j) xR.1.2 x.1 sent i e' h
    have liveX : ∀ i, i ∉ R.D.1 → ∃ a r, xR.1.2 i = some a ∧ x.1 i = some r := fun i hi => by
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (allB i hi)
      obtain ⟨a, r, ha, hr, -⟩ := post i e' he'
      exact ⟨a, r, ha, hr⟩
    have form : ∀ i e', roundState R.D (coinLoc K R real sliceCtx sliceLbl 1)
        (coinOut K sliceCtx 1) (sliceCoinPost K N j) xR.1.2 x.1 sent i = some e' →
        ∃ e, xR.1.2 i = some e ∧ e' = (e.1.1, e.1.2.1,
          sliceNext K N e.1.1.ctx e.1.2.1 j e.1.2.2.1 e.2 (honestCoin K R sliceCtx xR.1.2 x.1),
          ({ e.1.2.2.2 with label := e.1.2.2.2.label + 1 } : RunState C)) := by
      intro i e' h
      obtain ⟨e, r, he, hr, hp⟩ := post i e' h
      refine ⟨e, he, ?_⟩
      rw [sliceCoinPost_some K N j e r _ e' hp, openedCoin_eq_honest K R real sliceCtx sliceLbl
        (sliceCoinPost K N j) xR.1.2 x.1 sent hself liveX i e r he hr
        (sliceCoinPost_ok K N j e r _ e' hp)]
    have allX : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by
      obtain ⟨a, r, ha, -⟩ := liveX i hi
      simp [ha]
    refine ⟨⟨allX, live, split, dev⟩, fun τ hτ => ?_⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i, i ∉ R.D.1 := by
      by_contra none
      push Not at none
      obtain ⟨k, g, hd⟩ := dev
      exact hd (deviation_of_corrupt R.D cR₀.1.2 none k g)
    have hττ : τ' = τ := by
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (allB i₀ hi₀)
      obtain ⟨e, he, rfl⟩ := form i₀ e' he'
      exact (hτ' i₀ _ he').symm.trans (hτ i₀ e he)
    have e1 := honestValue_after K R _ xR.1.2 allB (fun e' : SliceEntry C P E => e'.2.2.1.2.2)
      (fun e => (sliceNext K N e.1.1.ctx τ j e.1.2.2.1 e.2 (honestCoin K R sliceCtx xR.1.2 x.1)).2.2)
      fun i _ e' h => by
        obtain ⟨e, he, rfl⟩ := form i e' h
        exact ⟨e, he, by rw [hτ i e he]⟩
    have e2 : ∀ k, honestValue K R (fun i => (roundState R.D (coinLoc K R real sliceCtx sliceLbl 1)
        (coinOut K sliceCtx 1) (sliceCoinPost K N j) xR.1.2 x.1 sent i).map
          fun e' => conv K e'.1.ctx e'.2.2.1.1 k) =
        honestValue K R (fun i => (xR.1.2 i).map fun e => conv K e.1.1.ctx
          (sliceNext K N e.1.1.ctx τ j e.1.2.2.1 e.2 (honestCoin K R sliceCtx xR.1.2 x.1)).1 k) :=
      fun k => honestValue_after K R _ xR.1.2 allB _ _ fun i _ e' h => by
        obtain ⟨e, he, rfl⟩ := form i e' h
        exact ⟨e, he, by rw [hτ i e he]⟩
    have e3 : ∀ k, honestValue K R (fun i => (roundState R.D (coinLoc K R real sliceCtx sliceLbl 1)
        (coinOut K sliceCtx 1) (sliceCoinPost K N j) xR.1.2 x.1 sent i).map
          fun e' => conv K e'.1.ctx e'.2.2.1.2.1 k) =
        honestValue K R (fun i => (xR.1.2 i).map fun e => conv K e.1.1.ctx
          (sliceNext K N e.1.1.ctx τ j e.1.2.2.1 e.2 (honestCoin K R sliceCtx xR.1.2 x.1)).2.1 k) :=
      fun k => honestValue_after K R _ xR.1.2 allB _ _ fun i _ e' h => by
        obtain ⟨e, he, rfl⟩ := form i e' h
        exact ⟨e, he, by rw [hτ i e he]⟩
    rw [hττ] at heq
    simp only [e2, e3] at heq
    rw [e1] at heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact heq
  by_cases hpre : (∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome) ∧ AllLive R.D cR₀.1.2 ∧
      NoSplit cR₀.1.2 ∧ ∃ k g, deviation R.D cR₀.1.2 k g ≠ 0
  · obtain ⟨all, live, split, dev⟩ := hpre
    obtain ⟨i₀, hi₀⟩ : ∃ i, i ∉ R.D.1 := by
      by_contra none
      push Not at none
      obtain ⟨k, g, hd⟩ := dev
      exact hd (deviation_of_corrupt R.D cR₀.1.2 none k g)
    have allF : ∀ i, i ∉ R.D.1 → ((fstCut xR).1.2 i).isSome := fun i hi => by
      simpa [fstCut] using all i hi
    obtain ⟨τ, hτ⟩ := coinsR.2 allF
    have hτ' : ∀ i e, xR.1.2 i = some e → e.1.2.1 = τ := fun i e he =>
      hτ i e.1 (by simp [fstCut, he])
    have wrong := soundR allF live split dev τ hτ
    simp only [fstCut, Option.map_map, Function.comp_def] at wrong
    have hc : τ.getD (sliceBits - 1 - j) 0 ≠ 0 := by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (all i₀ hi₀)
      have := (coinsR.1 i₀ e.1 (by simp [fstCut, he])).2 (sliceBits - 1 - j) (by
        simp only [sliceBits] at hj ⊢; omega)
      rwa [hτ' i₀ e he] at this
    have hS := sliceNext_card K R N j (zero_lt_sliceWidth (check_counts R proper pre s path hsym
      hst).1) hj τ hc xR.1.2 (fun e => e.1.1.ctx) (fun e => e.1.2.2.1) (fun e => e.2) all hself wrong
    calc Pr{let b ← (cutPhase R.D (liftNet net₀) 1
          (sliceCoinAt (hiddenHash real R.D) K N j) xR)}[¬ SliceSound K R N (j + 1) cR₀ b]
        ≤ Pr{let x ← coinDraws K R real sliceCtx sliceLbl (sliceCoinPost K N j) xR.1.2 xR.2}[
          honestCoin K R sliceCtx xR.1.2 x.1 ∈ S τ] :=
          coinPhase_le_draws K R real net₀ xR sliceCtx sliceLbl (sliceCoinPost K N j) _
            (fun e => sliceCoinAt_oneRound K (hiddenHash real R.D) N j e) _ _
            (fun w h => h (sliceSound_none K R N (j + 1) cR₀ xR.1.1 w))
            fun x state' sent h' hb => (key x state' sent h' hb).2 τ hτ'
      _ ≤ Pr{let v ← $ᵗ E}[v ∈ S τ] :=
          uniform R proper xR.1.2 sliceCtx sliceLbl (sliceCoinPost K N j) ρ xR.2 window frame.freshR
            all keysR (· ∈ S τ)
      _ ≤ ((S τ).card : ℝ≥0∞) / Fintype.card E := by
          rw [SampleableType.prEvent_uniformSample]
          have hsub : (Finset.univ.filter fun v => v ∈ S τ).card ≤ (S τ).card :=
            Finset.card_le_card fun r hr => by simpa using hr
          exact ENNReal.div_le_div_right (by exact_mod_cast hsub) _
      _ ≤ 2 / Fintype.card E := ENNReal.div_le_div_right (by exact_mod_cast hS) _
      _ ≤ ENNReal.ofReal (2 / (Fintype.card E - 2)) := two_div_card_le hE
  · refine le_trans (coinPhase_le_draws K R real net₀ xR sliceCtx sliceLbl (sliceCoinPost K N j) _
      (fun e => sliceCoinAt_oneRound K (hiddenHash real R.D) N j e) _ (fun _ => False)
      (fun w h => h (sliceSound_none K R N (j + 1) cR₀ xR.1.1 w))
      fun x state' sent h' hb => hpre (key x state' sent h' hb).1) ?_
    simp

/-- `HalvingCoinBound` from the uniform law of the coin of the honest draws. -/
theorem halvingCoinBound_of_uniform (hE : 2 < Fintype.card E) (uniform : CoinUniform K real P) :
    HalvingCoinBound real K P := by
  intro R proper s pre path hsym hst net₀ j hj cL₀ cR₀ xL xR hmid
  obtain ⟨frame, -, -, -, soundR, -, -⟩ := hmid
  set N := s.tupleBits
  set ρ := R.label pre + 1 + 2 * (sliceBits + j) + 1 with hρ
  have window : R.window ρ := by
    have w := R.window_check proper hsym path (k := 2 * (sliceBits + j) + 2)
      (by have h2 : halvings s.tupleBits = halvings N := rfl; omega)
    rwa [show R.label pre + (2 * (sliceBits + j) + 2) = ρ by omega] at w
  have hself : ∀ i a, xR.1.2 i = some a → (halvingCtx a).self = i := fun i a ha => by
    show a.1.1.ctx.self = i
    rw [(frame.before.scheduleR i a.1.1 (frame.stateR i a ha)).1]
    rfl
  have keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      halvingCtx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧
        halvingLbl b = ρ :=
    fun i b _ hb => ⟨(frame.before.scheduleR i b.1.1 (frame.stateR i b hb)).1, (frame.runR i b hb).1⟩
  let S : Finset E := Finset.univ.filter fun r : E =>
    honestValue K R (fun i => (xR.1.2 i).map fun e =>
        (halvingNext K N e.1.1.ctx j e.1.2.1 e.2 r).2.2) =
      ∑ k ∈ Finset.range (halvedLength^[j + 1] (sliceWidth N)),
        honestValue K R (fun i => (xR.1.2 i).map fun e =>
          (halvingNext K N e.1.1.ctx j e.1.2.1 e.2 r).1 k) *
        honestValue K R (fun i => (xR.1.2 i).map fun e =>
          (halvingNext K N e.1.1.ctx j e.1.2.1 e.2 r).2.1 k)
  have key : ∀ (x : (C.Party → Option (PrssOutput C E)) × World hs C) state' sent h',
      ¬ HalvingSound K R N (j + 1) cR₀ ((state', roundState R.D
        (coinLoc K R real halvingCtx halvingLbl 1) (coinOut K halvingCtx 1) (halvingCoinPost K N j)
        xR.1.2 x.1 sent), (h', x.2.2)) →
      ((∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome) ∧ AllLive R.D cR₀.1.2 ∧ NoSplit cR₀.1.2 ∧
        ∃ k g, deviation R.D cR₀.1.2 k g ≠ 0) ∧
      honestCoin K R halvingCtx xR.1.2 x.1 ∈ S := by
    intro x state' sent h' hbad
    simp only [HalvingSound, not_imp, not_not] at hbad
    obtain ⟨allB, live, split, dev, heq⟩ := hbad
    have post := fun i e' (h : roundState R.D (coinLoc K R real halvingCtx halvingLbl 1)
        (coinOut K halvingCtx 1) (halvingCoinPost K N j) xR.1.2 x.1 sent i = some e') =>
      coinState_some K R real halvingCtx halvingLbl 1 (halvingCoinPost K N j) xR.1.2 x.1 sent i e' h
    have liveX : ∀ i, i ∉ R.D.1 → ∃ a r, xR.1.2 i = some a ∧ x.1 i = some r := fun i hi => by
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (allB i hi)
      obtain ⟨a, r, ha, hr, -⟩ := post i e' he'
      exact ⟨a, r, ha, hr⟩
    have form : ∀ i e', roundState R.D (coinLoc K R real halvingCtx halvingLbl 1)
        (coinOut K halvingCtx 1) (halvingCoinPost K N j) xR.1.2 x.1 sent i = some e' →
        ∃ e, xR.1.2 i = some e ∧ e' = (e.1.1,
          halvingNext K N e.1.1.ctx j e.1.2.1 e.2 (honestCoin K R halvingCtx xR.1.2 x.1),
          ({ e.1.2.2 with label := e.1.2.2.label + 1 } : RunState C)) := by
      intro i e' h
      obtain ⟨e, r, he, hr, hp⟩ := post i e' h
      refine ⟨e, he, ?_⟩
      rw [halvingCoinPost_some K N j e r _ e' hp, openedCoin_eq_honest K R real halvingCtx halvingLbl
        (halvingCoinPost K N j) xR.1.2 x.1 sent hself liveX i e r he hr
        (halvingCoinPost_ok K N j e r _ e' hp)]
    have allX : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by
      obtain ⟨a, r, ha, -⟩ := liveX i hi
      simp [ha]
    refine ⟨⟨allX, live, split, dev⟩, ?_⟩
    have e1 := honestValue_after K R _ xR.1.2 allB (fun e' : HeadEntry C P E => e'.2.1.2.2)
      (fun e => (halvingNext K N e.1.1.ctx j e.1.2.1 e.2 (honestCoin K R halvingCtx xR.1.2 x.1)).2.2)
      fun i _ e' h => by
        obtain ⟨e, he, rfl⟩ := form i e' h
        exact ⟨e, he, rfl⟩
    have e2 : ∀ k, honestValue K R (fun i => (roundState R.D
        (coinLoc K R real halvingCtx halvingLbl 1) (coinOut K halvingCtx 1) (halvingCoinPost K N j)
        xR.1.2 x.1 sent i).map fun e' => e'.2.1.1 k) =
        honestValue K R (fun i => (xR.1.2 i).map fun e =>
          (halvingNext K N e.1.1.ctx j e.1.2.1 e.2 (honestCoin K R halvingCtx xR.1.2 x.1)).1 k) :=
      fun k => honestValue_after K R _ xR.1.2 allB _ _ fun i _ e' h => by
        obtain ⟨e, he, rfl⟩ := form i e' h
        exact ⟨e, he, rfl⟩
    have e3 : ∀ k, honestValue K R (fun i => (roundState R.D
        (coinLoc K R real halvingCtx halvingLbl 1) (coinOut K halvingCtx 1) (halvingCoinPost K N j)
        xR.1.2 x.1 sent i).map fun e' => e'.2.1.2.1 k) =
        honestValue K R (fun i => (xR.1.2 i).map fun e =>
          (halvingNext K N e.1.1.ctx j e.1.2.1 e.2 (honestCoin K R halvingCtx xR.1.2 x.1)).2.1 k) :=
      fun k => honestValue_after K R _ xR.1.2 allB _ _ fun i _ e' h => by
        obtain ⟨e, he, rfl⟩ := form i e' h
        exact ⟨e, he, rfl⟩
    simp only [e2, e3] at heq
    rw [e1] at heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact heq
  by_cases hpre : (∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome) ∧ AllLive R.D cR₀.1.2 ∧
      NoSplit cR₀.1.2 ∧ ∃ k g, deviation R.D cR₀.1.2 k g ≠ 0
  · obtain ⟨all, live, split, dev⟩ := hpre
    have allF : ∀ i, i ∉ R.D.1 → ((fstCut xR).1.2 i).isSome := fun i hi => by
      simpa [fstCut] using all i hi
    have wrong := soundR allF live split dev
    simp only [fstCut, Option.map_map, Function.comp_def] at wrong
    have hS := halvingNext_card K R N j xR.1.2 (fun e => e.1.1.ctx) (fun e => e.1.2.1) (fun e => e.2)
      all wrong
    calc Pr{let b ← (cutPhase R.D (liftNet net₀) 1
          (halvingCoinAt (hiddenHash real R.D) K N j) xR)}[¬ HalvingSound K R N (j + 1) cR₀ b]
        ≤ Pr{let x ← coinDraws K R real halvingCtx halvingLbl (halvingCoinPost K N j) xR.1.2 xR.2}[
          honestCoin K R halvingCtx xR.1.2 x.1 ∈ S] :=
          coinPhase_le_draws K R real net₀ xR halvingCtx halvingLbl (halvingCoinPost K N j) _
            (fun e => halvingCoinAt_oneRound K (hiddenHash real R.D) N j e) _ _
            (fun w h => h (halvingSound_none K R N (j + 1) cR₀ xR.1.1 w))
            fun x state' sent h' hb => (key x state' sent h' hb).2
      _ ≤ Pr{let v ← $ᵗ E}[v ∈ S] :=
          uniform R proper xR.1.2 halvingCtx halvingLbl (halvingCoinPost K N j) ρ xR.2 window
            frame.freshR all keysR (· ∈ S)
      _ ≤ (S.card : ℝ≥0∞) / Fintype.card E := by
          rw [SampleableType.prEvent_uniformSample]
          have hsub : (Finset.univ.filter fun v => v ∈ S).card ≤ S.card :=
            Finset.card_le_card fun r hr => by simpa using hr
          exact ENNReal.div_le_div_right (by exact_mod_cast hsub) _
      _ ≤ 2 / Fintype.card E := ENNReal.div_le_div_right (by exact_mod_cast hS) _
      _ ≤ ENNReal.ofReal (2 / (Fintype.card E - 2)) := two_div_card_le hE
  · refine le_trans (coinPhase_le_draws K R real net₀ xR halvingCtx halvingLbl
      (halvingCoinPost K N j) _ (fun e => halvingCoinAt_oneRound K (hiddenHash real R.D) N j e) _
      (fun _ => False) (fun w h => h (halvingSound_none K R N (j + 1) cR₀ xR.1.1 w))
      fun x state' sent h' hb => hpre (key x state' sent h' hb).1) ?_
    simp

end Slice

end ThresholdLeanXmss.Mpc

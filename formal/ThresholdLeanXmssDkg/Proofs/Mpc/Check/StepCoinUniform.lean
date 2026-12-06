module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepCoinBound
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepFront
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepSliceCoin
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepHalvingCoin

/-!
# The uniform law of the coin of a step

The draws of a coin of one element in the emulated run, with a pad on the stream of one hidden term,
have the law of the draws with no pad, and the honest holders of the term draw the same value.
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

omit [Field E] [Algebra Bit E] in
/-- The coupling of the local steps of all operators with themselves, from the coupling of the
local steps of each live honest operator, for entries of any type. -/
private theorem entryLocals_transports_self {ρ₀ ρ α : Type} (st : C.Party → Option ρ₀) (w : World hs C)
    (ρ' idx : ℕ) (pad : KeyName C → ℕ → Bit)
    (start : DrawInv R.D R.keyL R.keyR ρ' idx pad w w w w)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ) (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (Q : C.Party → ρ → ρ → Prop)
    (hloc : ∀ i a, i ∉ R.D.1 → st i = some a → ∀ wL wR,
      DrawInv R.D R.keyL R.keyR ρ' idx pad w w wL wR →
      Transports 0 (fun x y : ρ × World hs C =>
          Q i x.1 y.1 ∧ DrawInv R.D R.keyL R.keyR ρ' idx pad w w x.2 y.2)
        ((simulateQ worldImpl (loc a)).run wL) ((simulateQ worldImpl (loc a)).run wR)) :
    Transports 0
      (fun x y : (C.Party → Option ρ) × World hs C =>
        (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ st i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
          ∀ rL rR, x.1 i = some rL → y.1 i = some rR → Q i rL rR) ∧
        DrawInv R.D R.keyL R.keyR ρ' idx pad w w x.2 y.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound loc out post st).1)).run w)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound loc out post st).1)).run w) := by
  refine transports_sequenceFin (DrawInv R.D R.keyL R.keyR ρ' idx pad w w) _ _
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

/-- The pad `u` on the bits of the first element of the stream of the term `T₀`. -/
private def coinPad (T₀ : C.Term) (u : Fin elementBits → Bit) : KeyName C → ℕ → Bit := fun n p =>
  if h : n = .term T₀ ∧ p < elementBits then u ⟨p, h.2⟩ else 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem elementPad_coinPad_ne (D : Coalition C) (T₀ : C.Term) (u : Fin elementBits → Bit)
    {n : KeyName C} (hn : n ≠ .term T₀) (count g : ℕ) :
    elementPad D (coinPad T₀ u) n count g = 0 := by
  funext b
  simp [elementPad, coinPad, hn]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem elementPad_coinPad_self (D : Coalition C) (T₀ : C.Term) (u : Fin elementBits → Bit)
    (hidden : Hidden D (.term T₀)) : elementPad D (coinPad T₀ u) (.term T₀) 1 0 = u := by
  funext b
  have hb := b.2
  unfold elementPad coinPad
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp, hidden⟩), dite_eq_left_of_eq_true (eq_true ⟨rfl, by simp⟩)]
  congr 1
  exact Fin.ext (by simp)

/-- The draws of a coin of one element in the emulated run, with the pad `coinPad` on a term, are
coupled with the draws with no pad. -/
private theorem coinDraws_padTransports {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀) (ρ : ℕ)
    (w : World hs C) (window : R.window ρ) (freshW : FreshFrom R ρ w)
    (keysR : ∀ i b, i ∉ R.D.1 → st i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ)
    (T₀ : C.Term) (u : Fin elementBits → Bit) :
    Transports 0
      (fun x y : (C.Party → Option (PrssOutput C E)) × World hs C =>
        ∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ st i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
          ∀ ra rb, x.1 i = some ra → y.1 i = some rb → ∀ T g, K.encode (ra.1 T g) =
            K.encode (rb.1 T g) +
              if i ∈ C.holders T then elementPad R.D (coinPad T₀ u) (.term T) 1 g else 0)
      (coinDraws K R real ctx lbl g st w) (coinDraws K R real ctx lbl g st w) := by
  have fresh : ∀ x : StreamInput C, x.2.1 = ρ → w.2 x = none := fun x hx => by
    by_contra no
    have := freshW x (Option.isSome_iff_ne_none.2 no) (hx ▸ window)
    omega
  have start : DrawInv R.emuRun.D R.emuRun.keyL R.emuRun.keyR ρ 1 (coinPad T₀ u) w w w w :=
    { hash := rfl
      leL := le_rfl
      leR := le_rfl
      newL := fun x hx => Or.inl hx
      newR := fun x hx => Or.inl hx
      cells := fun n pos _ => Or.inl ⟨fresh _ rfl, fresh _ rfl⟩ }
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun x y h => h.1)
    (entryLocals_transports_self R.emuRun st w ρ 1 (coinPad T₀ u) start
      (coinLoc K R real ctx lbl 1) (coinOut K ctx 1) (fun a rz inbox => pure (g a rz inbox))
      (fun i ra rb => ∀ T g, K.encode (ra.1 T g) = K.encode (rb.1 T g) +
        if i ∈ C.holders T then elementPad R.D (coinPad T₀ u) (.term T) 1 g else 0)
      fun i a hi ha wL wR inv => ?_)
  obtain ⟨ca, la⟩ := keysR i a hi ha
  simp only [coinLoc, ca, la]
  have h := elementDraws_transports real K R.emuRun ρ 1 (coinPad T₀ u) w w i 1 wL wR inv
  rw [Run.emuRun_emuSeeds, Run.emuRun_emuPairs] at h
  exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b hab => ⟨hab.1.1, hab.2⟩) h

/-- The honest holders of a hidden term draw the same element at a coin of the emulated run,
because they read the same stream inputs. -/
private theorem coinHolders_agree {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀) (ρ : ℕ)
    (w : World hs C)
    (keysR : ∀ i b, i ∉ R.D.1 → st i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ)
    (x : (C.Party → Option (PrssOutput C E)) × World hs C)
    (hx : x ∈ support (coinDraws K R real ctx lbl g st w)) (T : C.Term)
    (hid : Hidden R.D (.term T)) (i j : C.Party) (ri rj : PrssOutput C E) (hi : i ∉ R.D.1)
    (hj : j ∉ R.D.1) (hri : x.1 i = some ri) (hrj : x.1 j = some rj) (hiT : i ∈ C.holders T)
    (hjT : j ∈ C.holders T) : ri.1 T 0 = rj.1 T 0 := by
  have hall := (sequenceFin_record
    (fun (l : C.Party) (o : Option (PrssOutput C E)) (w' : World hs C) =>
      l ∉ R.D.1 → ∀ rz, o = some rz → ∀ T, l ∈ C.holders T → Hidden R.D (.term T) →
        ∀ g < 1, ∀ b : Fin elementBits,
          w'.2 (cell (.term T) (R.emuSeeds T) ρ (elementBits * g + b) 1) =
            some (K.encode (rz.1 T g) b))
    (fun l o w' w'' hq hw hl rz ho T hT hid g hg b => cached_mono hw (hq hl rz ho T hT hid g hg b))
    _ (fun l w' z' hz' => ?_) w x hx).1
  · refine K.encode.injective (funext fun b => Option.some.inj ?_)
    rw [← hall i hi ri hri T hiT hid 0 Nat.one_pos b, hall j hj rj hrj T hjT hid 0 Nat.one_pos b]
  · unfold roundLocal cutRound at hz'
    by_cases hl : l ∈ R.D.1
    · simp only [hl, ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨fun _ rz ho => (by cases ho), le_rfl⟩
    · simp only [hl, ite_false] at hz'
      cases ha : st l with
      | none =>
        simp only [ha, Option.map_none, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz'
        subst hz'
        exact ⟨fun _ rz ho => (by cases ho), le_rfl⟩
      | some a =>
        obtain ⟨ca, la⟩ := keysR l a hl ha
        simp only [ha, Option.map_some, worldRoles, StateT.run_map, support_map, Set.mem_image,
          coinLoc, ca, la] at hz'
        obtain ⟨r, hr, rfl⟩ := hz'
        obtain ⟨h1, h2⟩ := checkDraws_record real K R.D R.emuSeeds R.emuPairs l 1 1 ρ w' r hr
        refine ⟨fun _ rz ho => ?_, h2⟩
        obtain rfl : r.1 = rz := Option.some.inj ho
        exact h1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When the honest draws differ only by `δ` at the term `T₀`, the coin of the honest draws moves
by `δ`. -/
private theorem honestCoin_pad {ρ₀ : Type} (ctx : ρ₀ → Context C) (st : C.Party → Option ρ₀)
    (rsa rsb : C.Party → Option (PrssOutput C E)) (T₀ : C.Term) (δ : E)
    (hself : ∀ j a, j ∉ R.D.1 → st j = some a → (ctx a).self = j)
    (all : ∀ j, j ∉ R.D.1 → (st j).isSome)
    (rel : ∀ j, j ∉ R.D.1 → ∃ ra rb, rsa j = some ra ∧ rsb j = some rb ∧
      (∀ T, T ≠ T₀ → ra.1 T 0 = rb.1 T 0) ∧ (j ∈ C.holders T₀ → ra.1 T₀ 0 = rb.1 T₀ 0 + δ)) :
    honestCoin K R ctx st rsa = honestCoin K R ctx st rsb + δ := by
  unfold honestCoin
  rw [interpolate_honest_congr K R.D.1 _ (fun j => coinShare K ctx st rsb j 0 + psi K T₀ j * δ) 0
    fun j hj => ?_, interpolate_add_mul, interpolate_psi K R.D T₀, one_mul]
  obtain ⟨ra, rb, ha, hb, ho, hp⟩ := rel j hj
  obtain ⟨a, hst⟩ := Option.isSome_iff_exists.1 (all j hj)
  simp only [coinShare, hst, ha, hb]
  rw [conv_pad K (ctx a) ra.1 rb.1 T₀ δ 0 ho fun h => hp (hself j a hj hst ▸ h),
    hself j a hj hst]

/-- With fresh stream inputs and every honest operator live, padding a hidden term bounds each
event of the emulated coin by its probability under a uniform field element. -/
theorem coinUniform [Fintype E] [SampleableType E] : CoinUniform K real P := by
  intro R proper ρ₀ α st ctx lbl g ρ w window freshW all keysR F
  obtain ⟨T, hDT, hT⟩ := Finset.exists_superset_card_eq R.D.2
    (by have := C.one_le_t; simp [Committee.n]; omega)
  let T₀ : C.Term := ⟨T, hT⟩
  have hidden : Hidden R.D (.term T₀) := by
    rintro ⟨j, hj, hjh⟩
    exact (by simpa [Committee.holders, T₀] using hjh : j ∉ T) (hDT hj)
  obtain ⟨h₀, hh₀⟩ : (C.holders T₀).Nonempty := by
    rw [← Finset.card_pos]
    have := C.one_le_t
    simp [Committee.holders, T₀, Finset.card_compl, hT, Committee.n]
    omega
  have hon : h₀ ∉ R.D.1 := fun hd => hidden ⟨h₀, hd, hh₀⟩
  have hself : ∀ j a, j ∉ R.D.1 → st j = some a → (ctx a).self = j := fun j a hj ha => by
    rw [(keysR j a hj ha).1]
    rfl
  have someOf : ∀ (x : (C.Party → Option (PrssOutput C E)) × World hs C) j, j ∉ R.D.1 →
      (x.1 j = none ↔ (j ∈ R.D.1 ∨ st j = none)) → ∃ r, x.1 j = some r := fun x j hj h =>
    Option.ne_none_iff_exists'.1 fun e => (h.1 e).elim hj (Option.isSome_iff_ne_none.1 (all j hj))
  let padValue₀ : (C.Party → Option (PrssOutput C E)) → E := fun rs => padValue T₀ h₀ rs 0
  have pads : ∀ u : Fin elementBits → Bit, Transports 0 (fun a b :
      (C.Party → Option (PrssOutput C E)) × World hs C =>
        ∀ j, j ∉ R.D.1 → ∃ ra rb, a.1 j = some ra ∧ b.1 j = some rb ∧
          (∀ T, T ≠ T₀ → ra.1 T 0 = rb.1 T 0) ∧ (j ∈ C.holders T₀ →
            rb.1 T₀ 0 = padValue₀ b.1 ∧ K.encode (ra.1 T₀ 0) = K.encode (rb.1 T₀ 0) + u))
      (coinDraws K R real ctx lbl g st w) (coinDraws K R real ctx lbl g st w) := fun u => by
    refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
      (transports_support (coinDraws_padTransports K R real ctx lbl g st ρ w window freshW keysR
        T₀ u) (fun _ => True) (fun b => b ∈ support (coinDraws K R real ctx lbl g st w))
        (fun _ _ => trivial) fun _ hb => hb)
    rintro a b ⟨hab, -, hb⟩ j hj
    obtain ⟨na, nb, hrel⟩ := hab j
    obtain ⟨ra, hra⟩ := someOf a j hj na
    obtain ⟨rb, hrb⟩ := someOf b j hj (by rw [nb]; exact na)
    obtain ⟨rb₀, hrb₀⟩ := someOf b h₀ hon (by rw [(hab h₀).2.1]; exact (hab h₀).1)
    refine ⟨ra, rb, hra, hrb, fun T' hT' => ?_, fun hjT => ⟨?_, ?_⟩⟩
    · have e := hrel ra rb hra hrb T' 0
      rw [elementPad_coinPad_ne R.D T₀ u (fun h => hT' (by cases h; rfl))] at e
      exact K.encode.injective (by simpa using e)
    · simp only [padValue₀, padValue, hrb₀]
      exact coinHolders_agree K R real ctx lbl g st ρ w keysR b hb T₀ hidden j h₀ rb rb₀ hj hon
        hrb hrb₀ hjT hh₀
    · have e := hrel ra rb hra hrb T₀ 0
      simpa only [hjT, ↓reduceIte, elementPad_coinPad_self R.D T₀ u hidden] using e
  refine prEvent_le_uniform_of_pads (U := Fin elementBits → Bit) (Y := E)
    (coinDraws K R real ctx lbl g st w) (fun x => honestCoin K R ctx st x.1)
    (fun u y => honestCoin K R ctx st y.1 +
      (K.encode.symm (K.encode (padValue₀ y.1) + u) - padValue₀ y.1))
    F (fun u => (pads u _ _ fun a b hab hF => ?_).trans (add_zero _).le) fun y _ => ?_
  · convert hF using 1
    refine (honestCoin_pad K R ctx st a.1 b.1 T₀ _ hself all fun j hj => ?_).symm
    obtain ⟨ra, rb, ha, hb, ho, hp⟩ := hab j hj
    refine ⟨ra, rb, ha, hb, ho, fun hh => ?_⟩
    obtain ⟨hv, he⟩ := hp hh
    rw [← hv, ← he, Equiv.symm_apply_apply]
    ring
  · let e : (Fin elementBits → Bit) ≃ E :=
      ((Equiv.addLeft (K.encode (padValue₀ y.1))).trans K.encode.symm).trans
        (Equiv.addLeft (honestCoin K R ctx st y.1 - padValue₀ y.1))
    convert e.bijective using 1
    funext u
    simp only [e, Equiv.trans_apply, Equiv.coe_addLeft]
    ring

/-- `SliceSteps` from the reshare of the slice steps, for a field with more than two elements. -/
private theorem sliceSteps_of_reshare [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E)
    (reshare : SliceReshareStep real K P) : SliceSteps real K P :=
  sliceSteps_of real K reshare (sliceCoinBound_of_uniform K real hE (coinUniform K real))

/-- `HalvingSteps` from the reshare of the halving steps, for a field with more than two
elements. -/
private theorem halvingSteps_of_reshare [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E)
    (reshare : HalvingReshareStep real K P) : HalvingSteps real K P :=
  halvingSteps_of real K reshare (halvingCoinBound_of_uniform K real hE (coinUniform K real))

/-- The contract of `check` from the two reshare claims and the front, for a field with more than
two elements. -/
theorem checkContract_of_reshare [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E)
    (mode : ReshareMode) (slice : SliceReshareStep real K P)
    (halving : HalvingReshareStep real K P) (front : FrontStepRight real K P)
    (early : EarlySteps real K P) : CheckContract real K mode P :=
  checkContract_of real K mode (sliceSteps_of_reshare K real hE slice)
    (halvingSteps_of_reshare K real hE halving) (frontStep_of_right real K front) early

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepFrontFibers

/-!
# Agreement on the masked vector openings

The transport for each final challenge gives equal shares of the masked vectors in both runs.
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
  (real : Hash C (OracleComp (unifSpec + hs)))

/-- An operator that is live after the front saw each honest operator live before it. -/
theorem frontPhase_live (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (N : ℕ)
    (h : HeadCut C P E (World hs C) net.State)
    (z : FrontCut C P E (World hs C) net.State)
    (hz : z ∈ support (frontPhase (hiddenHash real D) K D net N h)) {j : C.Party}
    (live : (z.1.2 j).isSome) : ∀ k, k ∉ D.1 → (h.1.2 k).isSome := by
  rw [support_eq_of_evalDistEq (frontPhase_eq (hiddenHash real D) K N D net h), support_bind] at hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have liveY := cutPhase_oneRound_live D net 0 (frontCoinAt (hiddenHash real D) K N) _ _ _
    (fun e => frontCoinAt_eq (hiddenHash real D) K N e) y z hz live
  intro k hk
  exact cutPhase_oneRound_live D net 0 (frontReshareAt (hiddenHash real D) K) _ _ _
    (fun e => frontReshareAt_eq (hiddenHash real D) K e) h y hy (liveY k hk) k hk

/-- The challenge of the first live operator of a cut after the front. -/
def firstChallenge {σ : Type} (a : FrontCut C P E (World hs C) σ) : Option E :=
  C.parties.findSome? fun i => (a.1.2 i).map fun e => e.2.1.2.getD 0 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- When the live operators have one coin, the first challenge is the challenge of each live
operator. -/
theorem firstChallenge_eq {σ : Type} (a : FrontCut C P E (World hs C) σ)
    (agree : ∀ i i' ea ea', a.1.2 i = some ea → a.1.2 i' = some ea' → ea.2.1.2 = ea'.2.1.2)
    (i : C.Party) (ea : FrontEntry C P E) (ha : a.1.2 i = some ea) :
    firstChallenge a = some (ea.2.1.2.getD 0 0) := by
  have hsome : (firstChallenge a).isSome := by
    unfold firstChallenge
    rw [List.findSome?_isSome_iff]
    exact ⟨i, by simp [Committee.parties], by simp [ha]⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨i', -, hi'⟩ := List.exists_of_findSome?_eq_some hv
  obtain ⟨ea', ha', rfl⟩ := Option.map_eq_some_iff.1 hi'
  rw [hv, agree i' i ea' ea ha' ha]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `1 + k` is nonzero for a challenge `k ≠ 1`, because `E` has characteristic 2. -/
theorem one_add_ne_zero_of_ne_one {k : E} (hk : k ≠ 1) : 1 + k ≠ 0 := by
  intro h
  have two : (1 : E) + 1 = 0 := by
    rw [← map_one (algebraMap Bit E), ← map_add, show (1 + 1 : Bit) = 0 from rfl, map_zero]
  apply hk
  calc k = (1 + k) + 1 - (1 + 1) := by ring
    _ = 1 := by rw [h, two]; ring

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The second component of the frame gives agreement on the second masked opening. -/
private theorem front_openedShare_one (R : Run C P) {σ : Type}
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ : ℕ) (δ : KeyName C → ℕ → E)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (mid : FrontMid K R xL xR ρ δ ε x y) (aL aR : C.Party → Option (FrontEntry C P E))
    (linkL : ∀ i ea, aL i = some ea → ∃ e p, xL.1.2 i = some e ∧ x.1 i = some p ∧ ea.1 = e ∧
      ea.2.1.1.1 = conv K e.1.ctx p.1.1 0 ∧ ea.2.1.1.2.1 = conv K e.1.ctx p.1.1 1)
    (linkR : ∀ i eb, aR i = some eb → ∃ e p, xR.1.2 i = some e ∧ y.1 i = some p ∧ eb.1 = e ∧
      eb.2.1.1.1 = conv K e.1.ctx p.1.1 0 ∧ eb.2.1.1.2.1 = conv K e.1.ctx p.1.1 1)
    (i : C.Party) (hi : i ∉ R.D.1) (ea eb : FrontEntry C P E) (ha : aL i = some ea)
    (hb : aR i = some eb) (selfL : ea.1.1.ctx.self = i) (selfR : eb.1.1.ctx.self = i)
    (u u' : Shares C E) (k : E) (hk : 1 + k ≠ 0) (g₀ : ℕ)
    (hδ : ∀ T, i ∈ C.holders T → δ (.term T) 1 = k / (1 + k) * (u' T g₀ - u T g₀)) :
    ea.2.1.1.2.1 + k * (ea.2.1.1.2.1 + conv K ea.1.1.ctx u g₀) =
      eb.2.1.1.2.1 + k * (eb.2.1.1.2.1 + conv K eb.1.1.ctx u' g₀) := by
  obtain ⟨e, p, he, hp, rfl, -, h₁⟩ := linkL i ea ha
  obtain ⟨e', p', he', hp', rfl, -, h₁'⟩ := linkR i eb hb
  have shift := (mid.2.1 i ea.1 eb.1 p p' hi he he' hp hp').1
  have hc : ∀ z : Shares C E, conv K eb.1.1.ctx z = conv K ea.1.1.ctx z := fun z => by
    funext g
    simp only [conv, selfL, selfR]
  rw [h₁, h₁', hc, hc]
  exact drawShift_openedShare K i ea.1.1.ctx selfL δ p.1 p'.1 shift u u' k hk 1 g₀ (by omega)
    fun T hT => hδ T (selfL ▸ hT)

/-- **Mask shift.** At a term that the coalition lacks, scale the difference between runs in the
conversion preimages of a holder by `k / (1 + k)`. Each mask component uses its corresponding
preimage. -/
def frontMaskShift (D : Coalition C) (U V U' V' : C.Party → Shares C E) (k : E) :
    C.Term → ℕ → E := fun T g =>
  if KnownTo D.1 T then 0 else
    if hT : ∃ i, i ∈ C.holders T then
      if g = 0 then k / (1 + k) * (U' hT.choose T 0 - U hT.choose T 0)
      else if g = 1 then k / (1 + k) * (V' hT.choose T 0 - V hT.choose T 0) else 0
    else 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- At each term that an operator `i` holds, the mask shift is `k / (1 + k)` times the difference
of the preimages of `i`, when the preimages are equal at the known terms and agree at the holders
of the lacked terms. -/
private theorem frontMaskShift_holder (D : Coalition C) (U V U' V' : C.Party → Shares C E) (k : E)
    (i : C.Party)
    (known : ∀ T, KnownTo D.1 T → U i T = U' i T ∧ V i T = V' i T)
    (agree : ∀ i j T, ¬ KnownTo D.1 T → i ∈ C.holders T → j ∈ C.holders T →
      U i T = U j T ∧ V i T = V j T ∧ U' i T = U' j T ∧ V' i T = V' j T)
    (T : C.Term) (hT : i ∈ C.holders T) :
    frontMaskShift D U V U' V' k T 0 = k / (1 + k) * (U' i T 0 - U i T 0) ∧
      frontMaskShift D U V U' V' k T 1 = k / (1 + k) * (V' i T 0 - V i T 0) := by
  unfold frontMaskShift
  by_cases hk : KnownTo D.1 T
  · rw [ite_eq_left hk, ite_eq_left hk, (known T hk).1, (known T hk).2]
    simp only [sub_self, mul_zero, and_self]
  · have ex : ∃ j, j ∈ C.holders T := ⟨i, hT⟩
    obtain ⟨a1, a2, a3, a4⟩ := agree ex.choose i T hk ex.choose_spec hT
    rw [ite_eq_right hk, ite_eq_right hk, dite_eq_left ex, dite_eq_left ex, ite_eq_left rfl,
      ite_eq_right one_ne_zero, ite_eq_left rfl, a1, a2, a3, a4]
    exact ⟨rfl, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- At a challenge other than one, `frontMaskShift` applied to the conversion preimages of the
last halving invariant gives each live honest operator equal shares of both masked openings across
runs. -/
theorem front_opened01_at (R : Run C P) {σ : Type}
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ : ℕ)
    (U V U' V' : C.Party → Shares C E) (k : E) (hk : k ≠ 1)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (mid : FrontMid K R xL xR ρ (maskShift (frontMaskShift R.D U V U' V' k)) ε x y)
    (aL aR : C.Party → Option (FrontEntry C P E))
    (linkL : ∀ i ea, aL i = some ea → ∃ e p, xL.1.2 i = some e ∧ x.1 i = some p ∧ ea.1 = e ∧
      ea.2.1.1.1 = conv K e.1.ctx p.1.1 0 ∧ ea.2.1.1.2.1 = conv K e.1.ctx p.1.1 1)
    (linkR : ∀ i eb, aR i = some eb → ∃ e p, xR.1.2 i = some e ∧ y.1 i = some p ∧ eb.1 = e ∧
      eb.2.1.1.1 = conv K e.1.ctx p.1.1 0 ∧ eb.2.1.1.2.1 = conv K e.1.ctx p.1.1 1)
    (agree : ∀ i j T, ¬ KnownTo R.D.1 T → i ∈ C.holders T → j ∈ C.holders T →
      U i T = U j T ∧ V i T = V j T ∧ U' i T = U' j T ∧ V' i T = V' j T)
    (convs : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b →
      a.2.1.1 = conv K a.1.ctx (U i) ∧ a.2.1.2.1 = conv K a.1.ctx (V i) ∧
        b.2.1.1 = conv K b.1.ctx (U' i) ∧ b.2.1.2.1 = conv K b.1.ctx (V' i) ∧
          ∀ T, KnownTo R.D.1 T → U i T = U' i T ∧ V i T = V' i T)
    (i : C.Party) (hi : i ∉ R.D.1) (ea eb : FrontEntry C P E) (ha : aL i = some ea)
    (hb : aR i = some eb) (selfA : ea.1.1.ctx.self = i) (selfB : eb.1.1.ctx.self = i)
    (hka : ea.2.1.2.getD 0 0 = k) (hkb : eb.2.1.2.getD 0 0 = k) :
    tailOpened ea 0 = tailOpened eb 0 ∧ tailOpened ea 1 = tailOpened eb 1 := by
  have hk1 : 1 + k ≠ 0 := one_add_ne_zero_of_ne_one hk
  obtain ⟨e, p, he, hp, hea, -, -⟩ := linkL i ea ha
  obtain ⟨e', p', he', hp', heb, -, -⟩ := linkR i eb hb
  obtain ⟨cu, cv, cu', cv', known⟩ := convs i e e' he he'
  have shiftAt := fun T (hT : i ∈ C.holders T) =>
    frontMaskShift_holder R.D U V U' V' k i known agree T hT
  have o0 := front_openedShare K R xL xR ρ _ ε x y mid aL aR linkL linkR i hi ea eb ha hb selfA selfB
    (U i) (U' i) k hk1 0 fun T hT => by
      simp only [maskShift]
      exact (shiftAt T hT).1
  have o1 := front_openedShare_one K R xL xR ρ _ ε x y mid aL aR linkL linkR i hi ea eb ha hb selfA
    selfB (V i) (V' i) k hk1 0 fun T hT => by
      simp only [maskShift]
      exact (shiftAt T hT).2
  have vL : ea.1.2.1 = (conv K ea.1.1.ctx (U i), conv K ea.1.1.ctx (V i), ea.1.2.1.2.2) := by
    rw [hea, ← cu, ← cv]
  have vR : eb.1.2.1 = (conv K eb.1.1.ctx (U' i), conv K eb.1.1.ctx (V' i), eb.1.2.1.2.2) := by
    rw [heb, ← cu', ← cv']
  refine ⟨?_, ?_⟩
  · show ea.2.1.1.1 + ea.2.1.2.getD 0 0 * (ea.2.1.1.1 + ea.1.2.1.1 0) =
      eb.2.1.1.1 + eb.2.1.2.getD 0 0 * (eb.2.1.1.1 + eb.1.2.1.1 0)
    rw [hka, hkb, vL, vR]
    exact o0
  · show ea.2.1.1.2.1 + ea.2.1.2.getD 0 0 * (ea.2.1.1.2.1 + ea.1.2.1.2.1 0) =
      eb.2.1.1.2.1 + eb.2.1.2.getD 0 0 * (eb.2.1.1.2.1 + eb.1.2.1.2.1 0)
    rw [hka, hkb, vL, vR]
    exact o1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- When the live operators of one run have one coin and the coins of an operator are equal in
the two runs, both runs have `FrontCoins`. -/
theorem frontCoins_of_agree (R : Run C P) {σ : Type} (a b : FrontCut C P E (World hs C) σ)
    (live : ∀ i, (a.1.2 i).isSome = (b.1.2 i).isSome)
    (coins : ∀ i ea eb, a.1.2 i = some ea → b.1.2 i = some eb → ea.2.1.2 = eb.2.1.2)
    (agree : ∀ i i' ea ea', a.1.2 i = some ea → a.1.2 i' = some ea' → ea.2.1.2 = ea'.2.1.2) :
    FrontCoins R a ∧ FrontCoins R b := by
  by_cases ex : ∃ i ea, a.1.2 i = some ea
  · obtain ⟨i₀, e₀, h₀⟩ := ex
    refine ⟨fun _ => ⟨e₀.2.1.2, fun i e he => agree i i₀ e e₀ he h₀⟩,
      fun _ => ⟨e₀.2.1.2, fun i e he => ?_⟩⟩
    obtain ⟨ea, ha⟩ := Option.isSome_iff_exists.1 ((live i).trans (by rw [he]; rfl))
    rw [← coins i ea e ha he]
    exact agree i i₀ ea e₀ ha h₀
  · have none : ∀ i, a.1.2 i = none := fun i => by
      cases h : a.1.2 i with
      | none => rfl
      | some ea => exact absurd ⟨i, ea, h⟩ ex
    refine ⟨fun _ => ⟨[], fun i e he => by rw [none i] at he; cases he⟩,
      fun _ => ⟨[], fun i e he => ?_⟩⟩
    have hl := live i
    rw [none i, he] at hl
    cases hl

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.FrontOpened
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepCoinVector

/-!
# Error of the final challenge

Goyal and Song's final product test gives a quadratic root bound. Applying it to the uniform coin
in the emulated run bounds the error of the front by `tailError`.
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

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest value is additive in the entries. -/
private theorem honestValue_add_mul (R : Run C P) {ρ : Type} (y : C.Party → Option ρ) (f g : ρ → E)
    (c : E) :
    honestValue K R (fun i => (y i).map fun e => f e + g e * c) =
      honestValue K R (fun i => (y i).map f) + honestValue K R (fun i => (y i).map g) * c := by
  unfold honestValue
  rw [← interpolate_add_mul]
  congr 1
  funext i
  cases h : y i <;> simp [h]

/-- After the front reshare fixes a wrong claim in the emulated run, the product test can pass
only at a root of a nonzero quadratic. A uniform challenge hits those roots with probability at
most `2 / |E|`. -/
private theorem frontCoin_bad_le [Fintype E] [SampleableType E] (R : Run C P) (net₀ : NetAdversary hs C E)
    (N ρ : ℕ) (c₀ : Cut C P (World hs C) net₀.State)
    (y : (net₀.State × (C.Party → Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C))) ×
      World hs C)
    (window : R.window ρ) (fresh : FreshFrom R ρ y.2)
    (keys : ∀ i b, i ∉ R.D.1 → y.1.2 i = some b →
      b.1.1.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ b.2.2.label = ρ)
    (honest : ∀ i b, y.1.2 i = some b → i ∉ R.D.1)
    (wrong : (∀ i, i ∉ R.D.1 → (y.1.2 i).isSome) → AllLive R.D c₀.1.2 → NoSplit c₀.1.2 →
      (∃ k g, deviation R.D c₀.1.2 k g ≠ 0) →
      honestValue K R (fun i => (y.1.2 i).map (·.1.2.1.2.2)) ≠
        honestValue K R (fun i => (y.1.2 i).map (·.1.2.1.1 0)) *
          honestValue K R (fun i => (y.1.2 i).map (·.1.2.1.2.1 0))) :
    Pr{let z ← cutPhase R.D (liftNet net₀) 1 (frontCoinAt (hiddenHash real R.D) K N) y}[
      ¬ FrontSound K R c₀ z] ≤ 2 / Fintype.card E := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap Bit E).injective 2
  have hself : ∀ i a, y.1.2 i = some a → a.1.1.ctx.self = i := fun i a ha => by
    rw [(keys i a (honest i a ha) ha).1]
    rfl
  let after : (C.Party → Option (PrssOutput C E)) × World hs C → net₀.State →
      (C.Party → C.Party → Option (Msg E)) → _ → FrontCut C P E (World hs C) net₀.State :=
    fun x state' sent h' => ((state', roundState R.D (coinLoc K R real
      (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
      (fun e => e.2.2.label) 1) (coinOut K
      (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx) 1)
      (frontCoinPost K N) y.1.2 x.1 sent), (h', x.2.2))
  have toY : ∀ x state' sent h' i e', (after x state' sent h').1.2 i = some e' →
      ∃ e, y.1.2 i = some e ∧ e'.1 = e.1 ∧
        e'.2.2 = ({ e.2.2 with label := e.2.2.label + 1 } : RunState C) ∧
        e'.2.1.1 = (conv K e.1.1.ctx e.2.1.1 0, conv K e.1.1.ctx e.2.1.1 1, conv K e.1.1.ctx e.2.1.2 0,
          conv K e.1.1.ctx e.2.1.2 1) := fun x state' sent h' i e' h => by
    obtain ⟨e, -, he, -, h1, -, h3, h4⟩ := frontCoinState_some K real R N sent y.1.2 x.1 i e' h
    exact ⟨e, he, h1, h3, h4⟩
  by_cases all : ∀ i, i ∉ R.D.1 → (y.1.2 i).isSome
  swap
  · -- An honest operator has no entry, so no operator is live after the round.
    refine le_trans (coinPhase_le_draws K R real net₀ y (fun e => e.1.1.ctx) (fun e => e.2.2.label)
      (frontCoinPost K N) _ (fun e => frontCoinAt_eq (hiddenHash real R.D) K N e) _ (fun _ => False)
      (fun w h => h fun allZ => ?_) fun x state' sent h' bad => all ?_) ?_
    · push Not at all
      obtain ⟨i₀, hi₀, -⟩ := all
      exact absurd (allZ i₀ hi₀) (by simp)
    · have allZ : ∀ i, i ∉ R.D.1 → ((after x state' sent h').1.2 i).isSome := by
        by_contra no
        exact bad fun h => absurd h no
      intro i hi
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (allZ i hi)
      obtain ⟨e, he, -⟩ := toY x state' sent h' i e' he'
      simp [he]
    · simp
  obtain ⟨wa, hwa⟩ : ∃ v, honestValue K R (fun i => (y.1.2 i).map fun e =>
      conv K e.1.1.ctx e.2.1.1 0) = v := ⟨_, rfl⟩
  obtain ⟨wb, hwb⟩ : ∃ v, honestValue K R (fun i => (y.1.2 i).map fun e =>
      conv K e.1.1.ctx e.2.1.1 1) = v := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ v, honestValue K R (fun i => (y.1.2 i).map fun e => e.1.2.1.1 0) = v := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ v, honestValue K R (fun i => (y.1.2 i).map fun e => e.1.2.1.2.1 0) = v :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v, honestValue K R (fun i => (y.1.2 i).map fun e => e.1.2.1.2.2) = v := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ v, honestValue K R (fun i => (y.1.2 i).map fun e =>
      conv K e.1.1.ctx e.2.1.2 0) = v := ⟨_, rfl⟩
  obtain ⟨M₃, hM₃⟩ : ∃ v, honestValue K R (fun i => (y.1.2 i).map fun e =>
      conv K e.1.1.ctx e.2.1.2 1) = v := ⟨_, rfl⟩
  let coin : (C.Party → Option (PrssOutput C E)) × World hs C → ℕ → E := fun x =>
    honestCoinAt K R (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
      y.1.2 x.1
  let Pre : Prop := AllLive R.D c₀.1.2 ∧ NoSplit c₀.1.2 ∧ ∃ k g, deviation R.D c₀.1.2 k g ≠ 0
  let TailEv : (C.Party → Option (PrssOutput C E)) × World hs C → Prop := fun x =>
    Pre ∧ (wa + coin x 0 * (wa + A)) * (wb + coin x 0 * (wb + B)) =
      (wa * wb + (M₂ - wa * wb)) + (D + (wa * wb + (M₂ - wa * wb)) +
        ((wa + A) * (wb + B) + (M₃ - (wa + A) * (wb + B)))) * coin x 0 +
        ((wa + A) * (wb + B) + (M₃ - (wa + A) * (wb + B))) * coin x 0 ^ 2
  have hrs : ∀ (x : (C.Party → Option (PrssOutput C E)) × World hs C) k r, k ∉ R.D.1 → x.1 k = some r →
      (y.1.2 k).isSome := fun _ k _ hk _ => all k hk
  have lastOf : ∀ x state' sent h' i e', (after x state' sent h').1.2 i = some e' →
      e'.2.1.2 = vector 1 (coin x) := fun x state' sent h' i e' h =>
    frontCoinState_honest K real R N sent y.1.2 x.1 hself (hrs x) i e' h
  refine le_trans (coinPhase_le_draws K R real net₀ y (fun e => e.1.1.ctx) (fun e => e.2.2.label)
    (frontCoinPost K N) _ (fun e => frontCoinAt_eq (hiddenHash real R.D) K N e) _
    TailEv (fun w h => h fun allZ live split dev => ?_) fun x state' sent h' bad => ?_) ?_
  · obtain ⟨k, g, hdev⟩ := dev
    by_cases none : ∀ i, i ∈ R.D.1
    · exact absurd (deviation_of_corrupt R.D c₀.1.2 none k g) hdev
    · push Not at none
      obtain ⟨i₀, hi₀⟩ := none
      exact absurd (allZ i₀ hi₀) (by simp)
  · -- The bad event after the round is an event of the draws.
    have entry : ∀ i a, (after x state' sent h').1.2 i = some a → ∃ b, y.1.2 i = some b ∧ a.1 = b.1 ∧
        a.2.1.1 = (conv K b.1.1.ctx b.2.1.1 0, conv K b.1.1.ctx b.2.1.1 1, conv K b.1.1.ctx b.2.1.2 0,
          conv K b.1.1.ctx b.2.1.2 1) ∧ a.2.1.2.getD 0 0 = coin x 0 ∧
        a.2.2.history = b.2.2.history := fun i a ha => by
      obtain ⟨b, hb, h1, h3, h4⟩ := toY x state' sent h' i a ha
      refine ⟨b, hb, h1, h4, ?_, by rw [h3]⟩
      rw [lastOf x state' sent h' i a ha]
      exact vector_getD (by omega) _
    · have nf := bad
      simp only [FrontSound, not_imp, not_forall, not_not] at nf
      obtain ⟨allZ, live, split, dev, -, -, -, -, eq⟩ := nf
      refine ⟨⟨live, split, dev⟩, ?_⟩
      have hv : ∀ (m : ℕ) (f : HeadEntry C P E × (Shares C E × Shares C E) × RunState C → E),
          (∀ i a b, (after x state' sent h').1.2 i = some a → y.1.2 i = some b → a.1 = b.1 →
            a.2.1.1 = (conv K b.1.1.ctx b.2.1.1 0, conv K b.1.1.ctx b.2.1.1 1, conv K b.1.1.ctx b.2.1.2 0,
              conv K b.1.1.ctx b.2.1.2 1) → a.2.1.2.getD 0 0 = coin x 0 → tailOpened a m = f b) →
          honestValue K R (fun i => ((after x state' sent h').1.2 i).map (tailOpened · m)) =
            honestValue K R (fun i => (y.1.2 i).map f) := fun m f hf =>
        honestValue_after K R _ _ allZ _ _ fun i _ a ha => by
          obtain ⟨b, hb, h1, h4, hk, -⟩ := entry i a ha
          exact ⟨b, hb, hf i a b ha hb h1 h4 hk⟩
      have v0 := hv 0 (fun b => conv K b.1.1.ctx b.2.1.1 0 +
          (conv K b.1.1.ctx b.2.1.1 0 + b.1.2.1.1 0 * 1) * coin x 0) fun i a b _ _ h1 h4 hk => by
        simp only [tailOpened, h4, hk, h1]
        ring
      have v1 := hv 1 (fun b => conv K b.1.1.ctx b.2.1.1 1 +
          (conv K b.1.1.ctx b.2.1.1 1 + b.1.2.1.2.1 0 * 1) * coin x 0) fun i a b _ _ h1 h4 hk => by
        simp only [tailOpened, h4, hk, h1]
        ring
      have v2 := hv 2 (fun b => conv K b.1.1.ctx b.2.1.2 0 + (((b.1.2.1.2.2 + conv K b.1.1.ctx b.2.1.2 0 * 1) +
          conv K b.1.1.ctx b.2.1.2 1 * 1) + conv K b.1.1.ctx b.2.1.2 1 * coin x 0) * coin x 0)
          fun i a b _ _ h1 h4 hk => by
        simp only [tailOpened, h4, hk, h1]
        ring
      rw [v0, v1, v2] at eq
      simp only [honestValue_add_mul] at eq
      rw [hwa, hwb, hA, hB, hD, hM₂, hM₃] at eq
      linear_combination eq
  ·
    by_cases pre : Pre
    · obtain ⟨live, split, dev⟩ := pre
      have bad := wrong all live split dev
      rw [hD, hA, hB] at bad
      exact (prEvent_mono _ _ _ fun x hx => hx.2).trans
        (coinTailClaim_le K R real 0 y.1.2 (fun e => e.1.1.ctx) (fun e => e.2.2.label)
          (frontCoinPost K N) ρ y.2 window fresh all keys wa wb A B D (M₂ - wa * wb)
          (M₃ - (wa + A) * (wb + B)) bad)
    · rw [(prEvent_eq_zero_iff _ _).2 fun x _ hx => pre hx.1]
      exact zero_le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each result of the right computation of a transport with no error has a partner. -/
private theorem transports_zero_right {α β : Type} {Rel : α → β → Prop} {x : ProbComp α} {y : ProbComp β}
    (h : Transports 0 Rel x y) : ∀ b ∈ support y, ∃ a ∈ support x, Rel a b := by
  have key := h (fun a => a ∈ support x) (fun b => ∃ a ∈ support x, Rel a b)
    fun a b hab ha => ⟨a, ha, hab⟩
  rw [prEvent_eq_one_of_forall_mem_support x _ fun a ha => ha, add_zero] at key
  have total := prEvent_add_prEvent_not_eq_prEvent_true y (fun b => ∃ a ∈ support x, Rel a b)
  rw [prEvent_eq_one_of_forall_mem_support y (fun _ => True) fun _ _ => trivial] at total
  have zero : Pr{let b ← y}[¬ ∃ a ∈ support x, Rel a b] = 0 := by
    by_contra hne
    have top : Pr{let b ← y}[∃ a ∈ support x, Rel a b] ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (total ▸ le_self_add)
    exact absurd ((ENNReal.lt_add_right top hne).trans_le (total.trans_le key)) (lt_irrefl _)
  intro b hb
  by_contra no
  exact (prEvent_eq_zero_iff _ _).1 zero b hb no

/-- **The bad event of the front.** From the frame and the soundness of the last halving step in
the emulated run, the front breaks `FrontSound` of the emulated run with probability at most
`tailError`. -/
theorem front_bad_le [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E) (R : Run C P)
    (proper : R.Proper) (s : Sym) (pre : Program P) (path : pre ++ [.check] <+: R.program)
    (hsym : pre.symFrom Sym.start = some s) (stage : s.stage = .rerandomized)
    (net₀ : NetAdversary hs C E) {cL₀ cR₀ : Cut C P (World hs C) net₀.State}
    (hL hR : HeadCut C P E (World hs C) net₀.State)
    (frame : CheckFrame real R pre s (·.1) (·.2.2)
      (R.label pre + 1 + 2 * (sliceBits + (halvings s.tupleBits - sliceBits)))
      (s.tupleCounts.sum + elementBits * (2 * (sliceBits + (halvings s.tupleBits - sliceBits))))
      cL₀ cR₀ hL hR)
    (soundR : HalvingSound K R s.tupleBits (halvings s.tupleBits - sliceBits) cR₀ hR) :
    Pr{let z ← frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hR}[
      ¬ FrontSound K R cR₀ z] ≤ tailError (E := E) := by
  set N := s.tupleBits with hN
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
  have length : halvedLength^[halvings N - sliceBits] (sliceWidth N) = 1 := by
    rw [show halvings N - sliceBits = halvingSteps (sliceWidth N) by simp [halvings]]
    exact halvedLength_iterate_halvingSteps _ (zero_lt_sliceWidth (check_counts R proper pre s path hsym
      stage).1)
  have partner := transports_zero_right (frontRound_frame K real R net₀ hL hR frame
    (by simpa using win 0 (by omega))
    (win 1 (by omega)) keysL keysR (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ _ _ => 0)
    fun _ _ _ => Finset.sum_const_zero)
  rw [(frontPhase_eq (hiddenHash real R.D) K N R.D (liftNet net₀) hR).prEvent_eq]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun _ => False) _
    (ε := 2 / Fintype.card E)
    fun y hy _ => ?_).trans ?_
  · obtain ⟨a, -, ⟨xm, ym, -, -, linkR, -⟩, fr⟩ := partner y hy
    refine frontCoin_bad_le K real R net₀ N (ρ + 2) cR₀ y (win 2 (by omega)) fr.freshR
      (fun i b _ hb => ⟨(fr.before.scheduleR i b.1.1 (fr.stateR i b hb)).1, (fr.runR i b hb).1⟩)
      (fun i b hb hi => by
        have st := fr.stateR i b hb
        rw [(fr.before.corrupt i hi).2] at st
        cases st) ?_
    · intro allY live split dev
      have allR : ∀ i, i ∉ R.D.1 → (hR.1.2 i).isSome := fun i hi => by
        obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 (allY i hi)
        obtain ⟨e, -, he, -⟩ := linkR i eb heb
        simp [he]
      have wrongR := soundR allR live split dev
      rw [length, Finset.sum_range_one] at wrongR
      have move : ∀ f : HeadEntry C P E → E,
          honestValue K R (fun i => (y.1.2 i).map fun eb => f eb.1) =
            honestValue K R (fun i => (hR.1.2 i).map f) := fun f =>
        honestValue_after K R _ _ allY _ _ fun i _ eb heb => by
          obtain ⟨e, -, he, -, h1, -⟩ := linkR i eb heb
          exact ⟨e, he, by rw [h1]⟩
      rw [move (·.2.1.2.2), move (·.2.1.1 0), move (·.2.1.2.1 0)]
      exact wrongR
  · rw [(prEvent_eq_zero_iff _ _).2 fun _ _ h => h, zero_add]
    unfold tailError
    exact two_div_card_le hE

end ThresholdLeanXmss.Mpc

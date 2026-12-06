module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepFrontStages

/-!
# A transport split over the value of a key

A transport with no error follows from one transport for each value of a key of the results, with a
finite type of keys (`transports_of_fibers`).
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

/-- An event is the sum over the values of a key of the event at that value. -/
private theorem prEvent_eq_sum_key {γ κ : Type} [Fintype κ] (z : ProbComp γ) (key : γ → κ) (r : γ → Prop) :
    Pr{let c ← z}[r c] = ∑ k, Pr{let c ← z}[r c ∧ key c = k] := by
  rw [prEvent_eq_tsum_ite]
  simp_rw [prEvent_eq_tsum_ite z (fun c => r c ∧ key c = _)]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun c => ?_
  by_cases hr : r c <;> simp [hr]

/-- **A transport split over a key.** When for each value `k` of the key a transport relates each
result with the key `k` to a result with the key `k` by `Rel`, the computations transport `Rel`. -/
theorem transports_of_fibers {α β κ : Type} [Fintype κ] {Rel : α → β → Prop} {x : ProbComp α}
    {y : ProbComp β} (key : α → κ) (key' : β → κ)
    (h : ∀ k, Transports 0 (fun a b => key a = k → key' b = k ∧ Rel a b) x y) :
    Transports 0 Rel x y := by
  intro p q hpq
  rw [add_zero, prEvent_eq_sum_key x key p, prEvent_eq_sum_key y key' q]
  refine Finset.sum_le_sum fun k _ => ?_
  have e := h k (fun a => p a ∧ key a = k) (fun b => q b ∧ key' b = k) fun a b hab hp => by
    obtain ⟨e, hr⟩ := hab hp.2
    exact ⟨hpq a b hr hp.1, e⟩
  rwa [add_zero] at e

/-- **The mask shift of the opened values of the front.** When each held mask term of the real run
is the emulated one plus `k / (1 + k)` times the difference of the `Conv` preimages `u'`, `u`, the
share `w + k (w + A)` of the opened value is equal in the two runs, for `1 + k ≠ 0`. -/
private theorem openedShare_shift {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)
    (ctx : Context C) (u u' w w' : Shares C E) (k : E) (hk : 1 + k ≠ 0) (g g₀ : ℕ)
    (hw : ∀ T, ctx.self ∈ C.holders T → w T g = w' T g + k / (1 + k) * (u' T g₀ - u T g₀)) :
    conv K ctx w g + k * (conv K ctx w g + conv K ctx u g₀) =
      conv K ctx w' g + k * (conv K ctx w' g + conv K ctx u' g₀) := by
  have e : conv K ctx w g =
      conv K ctx w' g + k / (1 + k) * (conv K ctx u' g₀ - conv K ctx u g₀) := by
    unfold conv
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [hw T (Finset.mem_filter.1 hT).2]
    ring
  rw [e]
  field_simp
  ring

section Front

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (real : Hash C (OracleComp (unifSpec + hs)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- **The mask shift of the front makes the opened shares equal.** When the mask draws of operator
`i` are shifted by `δ` and the shift of each term at the index `g` is `k / (1 + k)` times the
difference of the `Conv` preimages `u'`, `u` at `g₀`, the opened share is equal in the two runs. -/
theorem drawShift_openedShare (i : C.Party) (ctx : Context C) (hself : ctx.self = i)
    (δ : KeyName C → ℕ → E) (rL rR : PrssOutput C E) (shift : DrawShift i δ 2 rL rR)
    (u u' : Shares C E) (k : E) (hk : 1 + k ≠ 0) (g g₀ : ℕ) (hg : g < 2)
    (hδ : ∀ T, ctx.self ∈ C.holders T → δ (.term T) g = k / (1 + k) * (u' T g₀ - u T g₀)) :
    conv K ctx rL.1 g + k * (conv K ctx rL.1 g + conv K ctx u g₀) =
      conv K ctx rR.1 g + k * (conv K ctx rR.1 g + conv K ctx u' g₀) := by
  refine openedShare_shift K ctx u u' rL.1 rR.1 k hk g g₀ fun T hT => ?_
  have hi : i ∈ C.holders T := hself ▸ hT
  rw [shift.1 T g hg, ite_eq_left_of_eq_true _ _ (eq_true hi), hδ T hT]

/-- The shift of the mask draws from a shift `t` of the terms, zero at the pairs and the
parameter. -/
def maskShift (t : C.Term → ℕ → E) : KeyName C → ℕ → E
  | .term T => t T
  | _ => fun _ => 0

omit [Algebra Bit E] in
/-- The shift `maskShift t` is zero at each known key when `t` is zero at each known term. -/
theorem maskShift_known (D : Coalition C) (t : C.Term → ℕ → E)
    (known : ∀ T, KnownTo D.1 T → t T = fun _ => 0) (n : KeyName C) (hn : ¬ Hidden D n) :
    maskShift t n = fun _ => 0 := by
  cases n with
  | parameter => rfl
  | term T => exact known T (by simpa [Hidden] using hn)
  | pair p => rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- **The opened share of the front from `FrontMid`.** For the entries after the front with the
links of `front_frame`, a mask shift `δ` of the value `k / (1 + k) · (u' - u)` at the index `0`
makes the opened share `w + k (w + A)` of each honest live operator equal in the two runs. -/
theorem front_openedShare (R : Run C P) {σ : Type}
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
    (hδ : ∀ T, i ∈ C.holders T → δ (.term T) 0 = k / (1 + k) * (u' T g₀ - u T g₀)) :
    ea.2.1.1.1 + k * (ea.2.1.1.1 + conv K ea.1.1.ctx u g₀) =
      eb.2.1.1.1 + k * (eb.2.1.1.1 + conv K eb.1.1.ctx u' g₀) := by
  obtain ⟨e, p, he, hp, rfl, h₀, -⟩ := linkL i ea ha
  obtain ⟨e', p', he', hp', rfl, h₀', -⟩ := linkR i eb hb
  have shift := (mid.2.1 i ea.1 eb.1 p p' hi he he' hp hp').1
  have hc : ∀ z : Shares C E, conv K eb.1.1.ctx z = conv K ea.1.1.ctx z := fun z => by
    funext g
    simp only [conv, selfL, selfR]
  rw [h₀, h₀', hc, hc]
  exact drawShift_openedShare K i ea.1.1.ctx selfL δ p.1 p'.1 shift u u' k hk 0 g₀ (by omega)
    fun T hT => hδ T (selfL ▸ hT)

end Front

end ThresholdLeanXmss.Mpc

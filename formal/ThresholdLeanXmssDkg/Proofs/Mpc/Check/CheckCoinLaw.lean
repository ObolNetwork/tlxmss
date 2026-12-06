module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckCoin

/-!
# The first coin is uniform

A pad on the stream of a hidden term is a coupling of the draws of the first coin with themselves.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

/-- When each pad `u` moves the value `coin x` of a draw to `Φ u y` of a coupled draw, and `Φ · y`
is a bijection at each draw `y`, the value of the draw is at most as likely in an event as a
uniform value. -/
theorem prEvent_le_uniform_of_pads {X Y U : Type} [SampleableType U] [SampleableType Y]
    (D : ProbComp X) (coin : X → Y) (Φ : U → X → Y) (F : Y → Prop)
    (couple : ∀ u, Pr{let x ← D}[F (coin x)] ≤ Pr{let y ← D}[F (Φ u y)])
    (bij : ∀ y ∈ support D, Function.Bijective fun u => Φ u y) :
    Pr{let x ← D}[F (coin x)] ≤ Pr{let v ← $ᵗ Y}[F v] := by
  calc Pr{let x ← D}[F (coin x)]
      = Pr{let u ← $ᵗ U; let x ← D}[F (coin x)] := (OracleComp.prEvent_bind_const _ _).symm
    _ ≤ Pr{let u ← $ᵗ U; let y ← D}[F (Φ u y)] :=
        OracleComp.prEvent_bind_mono_of_support _ _ _ fun u _ => couple u
    _ = Pr{let y ← D; let u ← $ᵗ U}[F (Φ u y)] := prEvent_bind_map_swap _ _ _
    _ ≤ Pr{let y ← D; let v ← $ᵗ Y}[F v] :=
        OracleComp.prEvent_bind_mono_of_support _ _ _ fun y hy =>
          (SampleableType.prEvent_uniformSample_comp_of_bijective (bij y hy) F).le
    _ = Pr{let v ← $ᵗ Y}[F v] := OracleComp.prEvent_bind_const _ _

section Coin

variable {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P)

/-- The weight `psi` of a term is `0` at an operator that does not hold the term. -/
private theorem psi_eq_zero_of_not_holder {T : C.Term} {i : C.Party} (h : i ∉ C.holders T) :
    psi K T i = 0 := by
  have hi : i ∈ T.1 := by simpa [Committee.holders] using h
  refine Finset.prod_eq_zero hi ?_
  have h11 : (1 : E) + 1 = 0 := by
    rw [← map_one (algebraMap Bit E), ← map_add, CharTwo.add_self_eq_zero, map_zero]
  have h2 : K.point i + K.point i = 0 := by
    calc K.point i + K.point i = (1 + 1) * K.point i := by ring
      _ = 0 := by rw [h11, zero_mul]
  rw [h2, zero_div]

/-- Interpolating the weights of a term recovers the constant coefficient of its sharing
polynomial, which is one. -/
theorem interpolate_psi (D : Coalition C) (T : C.Term) : interpolate K D.1 (psi K T) 0 = 1 := by
  let Q : Polynomial E :=
    ∏ j ∈ T.1, (Polynomial.C (K.point j)⁻¹ * Polynomial.X + Polynomial.C 1)
  have hQ : Q.natDegree ≤ C.t - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul T.1 _ 1
      fun j _ => Polynomial.natDegree_linear_le).trans ?_)
    simp [T.2]
  rw [interpolate_honest_polynomial K D Q hQ (psi K T) fun i _ => ?_]
  · simp [Q, Polynomial.eval_prod]
  · simp only [Q, Polynomial.eval_prod, psi]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := K.point_ne_zero j
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp

/-- A shift `δ` of the values of one term `T₀` moves `Conv` by `psi` of `T₀` times `δ`. -/
theorem conv_pad (ctx : Context C) (x y : Shares C E) (T₀ : C.Term) (δ : E) (g : ℕ)
    (other : ∀ T, T ≠ T₀ → x T g = y T g)
    (pad : ctx.self ∈ C.holders T₀ → x T₀ g = y T₀ g + δ) :
    conv K ctx x g = conv K ctx y g + psi K T₀ ctx.self * δ := by
  unfold conv
  have step : ∀ T ∈ Finset.univ.filter (ctx.self ∈ C.holders ·),
      psi K T ctx.self * x T g = psi K T ctx.self * y T g + if T₀ = T then psi K T₀ ctx.self * δ else 0 := by
    intro T hT
    by_cases e : T₀ = T
    · subst e
      rw [pad (Finset.mem_filter.1 hT).2]
      simp [mul_add]
    · rw [other T (Ne.symm e)]
      simp [e]
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [psi_eq_zero_of_not_holder K (by simpa using h), zero_mul]

/-- The interpolation is additive in its shares. -/
theorem interpolate_add_mul (D : Finset C.Party) (f h : C.Party → E) (c x : E) :
    interpolate K D (fun j => f j + h j * c) x = interpolate K D f x + interpolate K D h x * c := by
  unfold interpolate
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The entry `g` of the coin `firstCoin` of the draws `rs`. -/
private def firstCoinValue (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C E))
    (g : ℕ) : E :=
  interpolate K R.D.1 (fun j => (match st j, rs j with
    | some a, some r => conv K a.ctx r.1
    | _, _ => 0) g) 0

private theorem firstCoin_eq_ofFn (N : ℕ) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C E)) :
    firstCoin K R N st rs = List.ofFn fun g : Fin ((coins N + Nat.clog 2 (viewBitsOf N))) => firstCoinValue K R st rs g := by
  apply List.ext_getElem <;> simp [firstCoin, firstCoinValue, vector]
  exact fun _ _ => rfl

/-- When the honest draws differ only by `δ` at the term `T₀`, the coin moves by `δ`. -/
private theorem firstCoinValue_pad (st : C.Party → Option (ExecState C P))
    (rsa rsb : C.Party → Option (PrssOutput C E)) (T₀ : C.Term) (δ : E) (g : ℕ)
    (hself : ∀ j a, st j = some a → a.ctx.self = j) (live : AllLive R.D st)
    (rel : ∀ j, j ∉ R.D.1 → ∃ ra rb, rsa j = some ra ∧ rsb j = some rb ∧
      (∀ T, T ≠ T₀ → ra.1 T g = rb.1 T g) ∧ (j ∈ C.holders T₀ → ra.1 T₀ g = rb.1 T₀ g + δ)) :
    firstCoinValue K R st rsa g = firstCoinValue K R st rsb g + δ := by
  let f (rs : C.Party → Option (PrssOutput C E)) (j : C.Party) :=
    (match st j, rs j with
     | some a, some r => conv K a.ctx r.1
     | _, _ => 0) g
  change interpolate K R.D.1 (f rsa) 0 = interpolate K R.D.1 (f rsb) 0 + δ
  rw [interpolate_honest_congr K R.D.1 (f rsa) (fun j => f rsb j + psi K T₀ j * δ)
    0 (fun j hj => ?_), interpolate_add_mul, interpolate_psi K R.D T₀, one_mul]
  dsimp only [f]
  obtain ⟨ra, rb, ha, hb, ho, hp⟩ := rel j hj
  obtain ⟨a, hst⟩ := Option.isSome_iff_exists.1 (live j hj)
  simp only [hst, ha, hb]
  rw [conv_pad K a.ctx ra.1 rb.1 T₀ δ g ho fun h => hp (hself j a hst ▸ h), hself j a hst]

end Coin

section Pads

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P)

/-- The value of the term `T₀` in the draw of the operator `h₀`. -/
def padValue (T₀ : C.Term) (h₀ : C.Party) (rs : C.Party → Option (PrssOutput C E)) (g : ℕ) : E :=
  match rs h₀ with
  | some r => r.1 T₀ g
  | none => 0

/-- The pad relation of two draws of the first coin. Each honest operator has a draw in both. The
draws are equal at each term other than `T₀`. At `T₀`, the holders of the second draw have the value
of `h₀`, and the bits of the first draw are the bits of the second draw plus the pad `u`. -/
def FirstPadRel (N : ℕ) (T₀ : C.Term) (h₀ : C.Party) (u : Fin ((coins N + Nat.clog 2 (viewBitsOf N))) → Fin elementBits → Bit)
    (a b : (C.Party → Option (PrssOutput C E)) × World hs C) : Prop :=
  ∀ j, j ∉ R.D.1 → ∃ ra rb, a.1 j = some ra ∧ b.1 j = some rb ∧ ∀ g : Fin ((coins N + Nat.clog 2 (viewBitsOf N))),
    (∀ T, T ≠ T₀ → ra.1 T g = rb.1 T g) ∧ (j ∈ C.holders T₀ →
      rb.1 T₀ g = padValue T₀ h₀ b.1 g ∧ K.encode (ra.1 T₀ g) = K.encode (rb.1 T₀ g) + u g)

/-- Each pad `u` on one term `T₀` gives a coupling of the draws of the first coin with themselves. -/
def FirstPadCoupling (real : Hash C (OracleComp (unifSpec + hs))) (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ {σ : Type} (cL cR : Cut C P (World hs C) σ),
      Related real R pre s cL cR → AllLive R.D cR.1.2 → ∃ T₀ h₀, ∀ u,
        Transports 0 (FirstPadRel (hs := hs) K R s.tupleBits T₀ h₀ u)
          (firstDraws K R real s.tupleBits cR) (firstDraws K R real s.tupleBits cR)

/-- `FirstCoinUniform` from the pad coupling of the draws of the first coin. -/
theorem firstCoinUniform_of_padCoupling [Fintype E] [SampleableType E]
    (real : Hash C (OracleComp (unifSpec + hs))) (coupling : FirstPadCoupling K real P) :
    FirstCoinUniform K real P := by
  intro R proper s pre path hsym hst σ cL cR rel live F
  obtain ⟨T₀, h₀, pads⟩ := coupling R proper s pre path hsym hst cL cR rel live
  have hself : ∀ i a, cR.1.2 i = some a → a.ctx.self = i := fun i a ha => by
    rw [(rel.scheduleR i a ha).1]
    rfl
  simp only [firstCoin_eq_ofFn]
  refine prEvent_le_uniform_of_pads (U := Fin ((coins s.tupleBits + Nat.clog 2 (viewBitsOf s.tupleBits))) → Fin elementBits → Bit)
    (Y := Fin ((coins s.tupleBits + Nat.clog 2 (viewBitsOf s.tupleBits))) → E) (firstDraws K R real s.tupleBits cR)
    (fun x g => firstCoinValue K R cR.1.2 x.1 g)
    (fun u y g => firstCoinValue K R cR.1.2 y.1 g +
      (K.encode.symm (K.encode (padValue T₀ h₀ y.1 g) + u g) - padValue T₀ h₀ y.1 g))
    (fun v => F (List.ofFn v)) (fun u => (pads u _ _ fun a b hab hF => ?_).trans (add_zero _).le) fun y _ => ?_
  · convert hF using 2
    funext g
    refine (firstCoinValue_pad K R cR.1.2 a.1 b.1 T₀ _ g hself live fun j hj => ?_).symm
    obtain ⟨ra, rb, ha, hb, hg⟩ := hab j hj
    refine ⟨ra, rb, ha, hb, (hg g).1, fun hh => ?_⟩
    obtain ⟨hv, he⟩ := (hg g).2 hh
    rw [← hv, ← he, Equiv.symm_apply_apply]
    ring
  · let e : (Fin ((coins s.tupleBits + Nat.clog 2 (viewBitsOf s.tupleBits))) → Fin elementBits → Bit) ≃ (Fin ((coins s.tupleBits + Nat.clog 2 (viewBitsOf s.tupleBits))) → E) :=
      Equiv.piCongrRight fun g => ((Equiv.addLeft (K.encode (padValue T₀ h₀ y.1 g))).trans
        K.encode.symm).trans (Equiv.addLeft (firstCoinValue K R cR.1.2 y.1 g -
          padValue T₀ h₀ y.1 g))
    convert e.bijective using 1
    funext u g
    simp only [e, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.trans_apply, Equiv.coe_addLeft]
    ring

end Pads

end ThresholdLeanXmss.Mpc

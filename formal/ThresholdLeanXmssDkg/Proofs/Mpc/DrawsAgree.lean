module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndPads

/-!
# The draws of `and`

Two holders of one term have the same PRSS values of the term in the draws of `and`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- Two holders of one term have the same PRSS values of the term below the count. -/
def HoldersAgree (count : ℕ) (rs : C.Party → Option (PrssOutput C Bit)) : Prop :=
  ∀ i j rz rz', rs i = some rz → rs j = some rz' → ∀ T, i ∈ C.holders T →
    j ∈ C.holders T → ∀ g < count, rz.1 T g = rz'.1 T g

section Draws

variable {E P : Type} [Field E] [Algebra Bit E]

/-- The draws of `and` give equal values of each term below the count of the gates. -/
theorem andLocals_agree (real : Hash C (OracleComp (unifSpec + hs)))
    (streams : StreamsSettle hs C real) (K : Constants C E) (D : Coalition C)
    {param : PublicParam} (seeds : C.Term → Seed) (pair : C.Pair → Seed) (ρ count : ℕ)
    (st : C.Party → Option (ExecState C P))
    (hsched : ∀ i x, st i = some x →
      x.ctx = contextOf i (keysOn param seeds pair i) ∧ x.run.label = ρ ∧ andCount x = count)
    (w : World hs C) (z : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (h : z ∈ support ((andLocals (E := E) real K D st).run w)) : HoldersAgree count z.1 :=
  drawLocals_agree (E := E) real streams D seeds pair ρ count andCount st hsched w z h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- At positions the collector does not fill, the sharing uses the PRSS bit within the gate
count and the default zero bit beyond it. -/
theorem andZ_unrecorded (K : Constants C E) {x y : ExecState C P} {rx ry : PrssOutput C Bit}
    (inx inx2 iny iny2 : Mail C E) {T : C.Term} (hx : x.ctx.self ∈ C.holders T)
    (hy : y.ctx.self ∈ C.holders T) (count : andCount x = andCount y)
    (draws : ∀ g < andCount x, rx.1 T g = ry.1 T g) (g : ℕ)
    (hg : ¬ (g < andCount x ∧ (filler K .collector T g).isSome = true)) :
    andZ K x rx inx inx2 T g = andZ K y ry iny iny2 T g := by
  unfold andZ
  by_cases hc : andCount x ≤ g
  · have hc' : andCount y ≤ g := count ▸ hc
    simp [hc, hc']
  · have hT : ¬ T = (K.collector g).1 := fun e =>
      hg ⟨Nat.lt_of_not_le hc, by simp [filler, e]⟩
    have a : ¬ (x.ctx.self ∉ C.holders T ∨ andCount x ≤ g) := by simp [hx, hc]
    have b : ¬ (y.ctx.self ∉ C.holders T ∨ andCount y ≤ g) := by simp [hy, ← count, hc]
    rw [ite_eq_right a, ite_eq_right b, ite_eq_right hT, ite_eq_right hT]
    exact draws g (Nat.lt_of_not_le hc)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- At positions peers do not fill, the sharing uses the PRSS bit within the gate count and the
default zero bit beyond it. -/
theorem peerZ_unrecorded (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (K : Constants C E) {x y : ExecState C P} {rx ry : PrssOutput C Bit} (inx iny : Mail C E)
    {T : C.Term} (hx : x.ctx.self ∈ C.holders T) (hy : y.ctx.self ∈ C.holders T)
    (count : andCount x = andCount y) (draws : ∀ g < andCount x, rx.1 T g = ry.1 T g) (g : ℕ)
    (hg : ¬ (g < andCount x ∧ (filler K .peer T g).isSome = true)) :
    peerZ hash K x rx inx T g = peerZ hash K y ry iny T g := by
  unfold peerZ
  by_cases hc : andCount x ≤ g
  · have hc' : andCount y ≤ g := count ▸ hc
    simp [hc, hc']
  · have hf : T ∉ filledTerms K := fun hf => hg ⟨Nat.lt_of_not_le hc, by
      obtain ⟨k₀, _, hk₀⟩ := Finset.mem_map.1 hf
      exact List.find?_isSome.2 ⟨k₀, by simp [Committee.parties], by simpa using hk₀⟩⟩
    have a : ¬ (x.ctx.self ∉ C.holders T ∨ andCount x ≤ g) := by simp [hx, hc]
    have b : ¬ (y.ctx.self ∉ C.holders T ∨ andCount y ≤ g) := by simp [hy, ← count, hc]
    rw [ite_eq_right a, ite_eq_right b, ite_eq_right hf, ite_eq_right hf]
    exact draws g (Nat.lt_of_not_le hc)

end Draws

end ThresholdLeanXmss.Mpc

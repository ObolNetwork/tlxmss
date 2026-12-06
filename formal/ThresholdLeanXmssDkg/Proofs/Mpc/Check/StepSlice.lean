module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepCoin
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepClaims
public import ThresholdLeanXmssDkg.Proofs.Mpc.RunWindow

/-!
# The slice step

A slice step is the reshare of the two inner products and then the coin (Goyal and Song, Lemma 7).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open Finset

section

variable {C : Committee} {E : Type} [Field E]

section Conv

variable [Algebra Bit E] (K : Constants C E) (ctx : Context C)

/-- The fold of a halving step of the check commutes with `Conv`. -/
theorem conv_fold (r : E) (length half : ℕ) (x : Shares C E) (k : ℕ) :
    conv K ctx x k + r * (conv K ctx x k +
        if k + half < length then conv K ctx x (k + half) else 0) =
      conv K ctx (fun T k => x T k + r * (x T k +
        if k + half < length then x T (k + half) else 0)) k := by
  by_cases h : k + half < length <;>
    simp only [h, ↓reduceIte, conv, mul_add, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    exact sum_congr rfl fun T _ => by ring

/-- The update of `D` in a halving step of the check commutes with `Conv`. -/
private theorem conv_halvingClaim (r : E) (p d : Shares C E) (k : ℕ) :
    conv K ctx p 0 + (conv K ctx d k + conv K ctx p 1) * r + conv K ctx p 1 * r ^ 2 =
      conv K ctx (fun T _ => p T 0 + (d T k + p T 1) * r + p T 1 * r ^ 2) k := by
  simp only [conv, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun T _ => by ring

end Conv

end

section

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)

/-- The preimage of the claim after slice step `j`, from the preimage `W` of the claim and the
reshared shares `t`. -/
def sliceClaimPre (τ : List E) (j : ℕ) (r : E) (W t : Shares C E) : Shares C E := fun T _ =>
  (1 + r) * t T 0 + r * ((W T 0 + t T 0) / τ.getD (sliceBits - 1 - j) 0) + r * (1 + r) * t T 1

/-- The preimage of the claim after halving step `j`, from the preimage `W` of the claim and the
reshared shares `p`. -/
def halvingClaimPre (r : E) (W p : Shares C E) : Shares C E := fun T _ =>
  p T 0 + (W T 0 + p T 1) * r + p T 1 * r ^ 2

/-- Slice step `j` maps a preimage of the claim to the preimage `sliceClaimPre`. -/
theorem sliceNext_claimPre (N : ℕ) (ctx : Context C) (τ : List E) (j : ℕ)
    (acc : Shares C E × Shares C E × E) (t : Shares C E) (r : E) (W : Shares C E)
    (hW : acc.2.2 = conv K ctx W 0) :
    (sliceNext K N ctx τ j acc t r).2.2 = conv K ctx (sliceClaimPre τ j r W t) 0 := by
  simp only [sliceNext, sliceClaimPre, hW, conv, mul_add, add_mul, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun T _ => by ring

/-- Halving step `j` maps a preimage of the claim to the preimage `halvingClaimPre`. -/
theorem halvingNext_claimPre (N : ℕ) (ctx : Context C) (j : ℕ) (acc : (ℕ → E) × (ℕ → E) × E)
    (p : Shares C E) (r : E) (W : Shares C E) (hW : acc.2.2 = conv K ctx W 0) :
    (halvingNext K N ctx j acc p r).2.2 = conv K ctx (halvingClaimPre r W p) 0 := by
  simp only [halvingNext, hW]
  exact conv_halvingClaim K ctx r p W 0

omit [Algebra Bit E] in
/-- The slice preimage at a term reads only the preimage and the two reshared values at that
term. -/
theorem sliceClaimPre_congr (τ : List E) (j : ℕ) (r : E) (W t W' t' : Shares C E) (T : C.Term)
    (hW : W T = W' T) (ht : ∀ k < 2, t T k = t' T k) :
    sliceClaimPre τ j r W t T = sliceClaimPre τ j r W' t' T := by
  funext g
  simp only [sliceClaimPre, hW, ht 0 (by omega), ht 1 (by omega)]

omit [Algebra Bit E] in
/-- The halving preimage at a term reads only the preimage and the two reshared values at that
term. -/
theorem halvingClaimPre_congr (r : E) (W p W' p' : Shares C E) (T : C.Term) (hW : W T = W' T)
    (hp : ∀ k < 2, p T k = p' T k) : halvingClaimPre r W p T = halvingClaimPre r W' p' T := by
  funext g
  simp only [halvingClaimPre, hW, hp 0 (by omega), hp 1 (by omega)]

end

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each label inside `check` is a label of the session. -/
theorem Run.window_check (R : Run C P) (proper : R.Proper) {pre : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) (path : pre ++ [.check] <+: R.program) {k : ℕ}
    (hk : k < 2 * halvings s.tupleBits + 4) : R.window (R.label pre + k) := by
  have label : R.label (pre ++ [.check]) = R.label pre + (2 * halvings s.tupleBits + 4) := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels, add_assoc]
  refine R.window_of_prefix proper path ?_ (by omega)
  unfold Run.label
  omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The stream inputs from the next label on stay new when each new stream input has the label
`ρ`. -/
theorem freshFrom_succ (R : Run C P) (ρ : ℕ) (c w : World hs C) (hc : FreshFrom R ρ c)
    (hnew : ∀ z, (w.2 z).isSome → (c.2 z).isSome ∨ z.2.1 = ρ) : FreshFrom R (ρ + 1) w :=
  fun z hz hwin => by
    rcases hnew z hz with h | h
    · have := hc z h hwin
      omega
    · omega

/-- The entries of a cut with the first component of each entry. -/
def fstCut {σ α β : Type} (x : (σ × (C.Party → Option (α × β))) × World hs C) :
    (σ × (C.Party → Option α)) × World hs C :=
  ((x.1.1, fun i => (x.1.2 i).map Prod.fst), x.2)

section Coin

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The context of an entry of a slice coin. -/
abbrev sliceCtx (e : SliceEntry C P E × Shares C E) : Context C := e.1.1.ctx

/-- The round label of an entry of a slice coin. -/
abbrev sliceLbl (e : SliceEntry C P E × Shares C E) : ℕ := e.1.2.2.2.label

/-- The opened coin of a coin of one element. -/
def openedCoin (ctx : Context C) (rz : PrssOutput C E) (inbox : Mail C E) : E :=
  (vector 1 (openShValue K ctx (conv K ctx rz.1) inbox)).getD 0 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The coin and its test read the context only through the operator. -/
theorem openedCoin_self {ctx ctx' : Context C} (h : ctx.self = ctx'.self) (rz : PrssOutput C E)
    (inbox : Mail C E) : openedCoin K ctx rz inbox = openedCoin K ctx' rz inbox ∧
      (openShOk K ctx (conv K ctx rz.1) 1 inbox ↔ openShOk K ctx' (conv K ctx' rz.1) 1 inbox) := by
  have e1 : conv K ctx rz.1 = conv K ctx' rz.1 := by
    funext g
    simp only [conv, h]
  have e2 : openShShare (E := E) ctx = openShShare ctx' := by
    funext v inbox j g
    unfold openShShare
    rw [h]
  have e3 : openShValue K ctx = openShValue K ctx' := by
    funext v inbox g
    unfold openShValue
    rw [e2]
  have e4 : openShOk K ctx = openShOk K ctx' := by
    funext v count inbox
    unfold openShOk
    rw [e2]
  refine ⟨?_, ?_⟩
  · unfold openedCoin
    rw [e1, e3]
  · rw [e1, e4]

/-- After a successful opening, fold the slice vectors, update the claim and advance the label. -/
def sliceCoinPost (N j : ℕ) (x : SliceEntry C P E × Shares C E) (rz : PrssOutput C E)
    (inbox : Mail C E) : Option (SliceEntry C P E) :=
  if openShOk K x.1.1.ctx (conv K x.1.1.ctx rz.1) 1 inbox then
    some (x.1.1, x.1.2.1,
      sliceNext K N x.1.1.ctx x.1.2.1 j x.1.2.2.1 x.2 (openedCoin K x.1.1.ctx rz inbox),
      ({ x.1.2.2.2 with label := x.1.2.2.2.label + 1 } : RunState C))
  else none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The coin of slice step `j` is a coin round. -/
theorem sliceCoinAt_oneRound (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (N j : ℕ)
    (x : SliceEntry C P E × Shares C E) :
    sliceCoinAt hash K N j x =
      oneRound (checkDraws hash K x.1.1.ctx 1 1 x.1.2.2.2.label)
        (fun rz => openShOut x.1.1.ctx (conv K x.1.1.ctx rz.1) 1)
        (fun rz inbox => pure (sliceCoinPost K N j x rz inbox)) := by
  unfold sliceCoinAt
  rw [coin_run, map_oneRound]
  congr 1
  funext rz inbox
  unfold sliceCoinPost openedCoin
  split_ifs <;> simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A successful opening folds the slice entry at the opened challenge and advances the label. -/
theorem sliceCoinPost_some (N j : ℕ) (x : SliceEntry C P E × Shares C E) (rz : PrssOutput C E)
    (inbox : Mail C E) (e : SliceEntry C P E) (h : sliceCoinPost K N j x rz inbox = some e) :
    e = (x.1.1, x.1.2.1,
      sliceNext K N x.1.1.ctx x.1.2.1 j x.1.2.2.1 x.2 (openedCoin K x.1.1.ctx rz inbox),
      ({ x.1.2.2.2 with label := x.1.2.2.2.label + 1 } : RunState C)) := by
  unfold sliceCoinPost at h
  split_ifs at h
  exact (Option.some.inj h).symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An operator keeps its slice entry only if the opening passes. -/
theorem sliceCoinPost_ok (N j : ℕ) (x : SliceEntry C P E × Shares C E) (rz : PrssOutput C E)
    (inbox : Mail C E) (e : SliceEntry C P E) (h : sliceCoinPost K N j x rz inbox = some e) :
    openShOk K x.1.1.ctx (conv K x.1.1.ctx rz.1) 1 inbox := by
  unfold sliceCoinPost at h
  split_ifs at h with hok
  exact hok

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An accepted coin of one element is element `0` of the coin of the honest draws, when each
honest operator has an entry and a draw. -/
theorem openedCoin_eq_honestCoinAt (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P)
    {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (hself : ∀ i a, st i = some a → (ctx a).self = i)
    (live : ∀ j, j ∉ R.D.1 → ∃ a r, st j = some a ∧ rs j = some r)
    (i : C.Party) (e : ρ₀) (r : PrssOutput C E) (he : st i = some e) (hr : rs i = some r)
    (ok : openShOk K (ctx e) (conv K (ctx e) r.1) 1
      (coinInbox K R real ctx lbl 1 g st rs sent i)) :
    openedCoin K (ctx e) r (coinInbox K R real ctx lbl 1 g st rs sent i) =
      honestCoinAt K R ctx st rs 0 := by
  unfold openedCoin
  rw [← openShValue_eq_honestCoinAt K R real 1 ctx lbl g st rs sent hself live i e r he hr ok 0
    Nat.one_pos]
  simp [vector]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the same draws and inbox, entries of the same operator agree on whether the slice coin
passes. -/
theorem sliceCoinPost_self (N j : ℕ) (a b : SliceEntry C P E × Shares C E)
    (h : a.1.1.ctx.self = b.1.1.ctx.self) (rz : PrssOutput C E) (inbox : Mail C E) :
    (sliceCoinPost K N j a rz inbox).isSome = (sliceCoinPost K N j b rz inbox).isSome := by
  unfold sliceCoinPost
  simp only [(openedCoin_self K h rz inbox).2]
  split_ifs <;> rfl

end Coin

section Mid

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (R : Run C P) (pre : Program P) (s : Sym) {σ : Type}

/-- The reshared values agree across runs on known terms. Honest holders of each remaining term
agree within each run. -/
def ReshareOuts {ρ : Type} (out : ρ → Shares C E) (stL stR : C.Party → Option ρ) : Prop :=
  (∀ i a b, stL i = some a → stR i = some b → ∀ T, KnownTo R.D.1 T → ∀ k < 2,
      out a T k = out b T k) ∧
    (∀ i i' a b, stL i = some a → stL i' = some b → ∀ T, ¬ KnownTo R.D.1 T → i ∈ C.holders T →
      i' ∈ C.holders T → ∀ k < 2, out a T k = out b T k) ∧
    ∀ i i' a b, stR i = some a → stR i' = some b → ∀ T, ¬ KnownTo R.D.1 T → i ∈ C.holders T →
      i' ∈ C.holders T → ∀ k < 2, out a T k = out b T k

/-- **Slice reshare invariant.** The frame advances with the reshare views. The runs agree on the
first coin and the vectors of known terms, and the emulated run satisfies slice soundness. -/
def SliceMidAt (N j : ℕ) (cL₀ cR₀ : Cut C P (World hs C) σ)
    (xL xR : (σ × (C.Party → Option (SliceEntry C P E × Shares C E))) × World hs C) : Prop :=
  CheckFrame real R pre s (·.1.1) (·.1.2.2.2) (R.label pre + 1 + 2 * j + 1)
      (s.tupleCounts.sum + elementBits * (2 * j + 2)) cL₀ cR₀ xL xR ∧
    (∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.1.2.1 = b.1.2.1) ∧
    SliceCoins R N (fstCut xL) ∧ SliceCoins R N (fstCut xR) ∧
    SliceAgree R (fstCut xL) ∧ SliceAgree R (fstCut xR) ∧
    (∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → ∀ T, KnownTo R.D.1 T →
      a.1.2.2.1.1 T = b.1.2.2.1.1 T ∧ a.1.2.2.1.2.1 T = b.1.2.2.1.2.1 T) ∧
    ClaimPre K R (·.1.1.ctx) (·.1.2.2.1.2.2) xL.1.2 xR.1.2 ∧ ReshareOuts R (·.2) xL.1.2 xR.1.2 ∧
    SliceSound K R N j cR₀ (fstCut xR) ∧
    SliceErrEq K R N j cL₀ (fstCut xL) (fstCut xR) ∧
    ∀ τ : List E, (∀ i a, xL.1.2 i = some a → a.1.2.1 = τ) →
      ReshareErrEq K R (fun a => a.1.1.ctx) (·.2)
        (sliceProd N j τ
          (fun k => honestValue K R fun i => (xL.1.2 i).map fun a => conv K a.1.1.ctx a.1.2.2.1.1 k)
          (fun k => honestValue K R fun i => (xL.1.2 i).map fun a => conv K a.1.1.ctx a.1.2.2.1.2.1 k))
        (sliceProd N j τ
          (fun k => honestValue K R fun i => (xR.1.2 i).map fun a => conv K a.1.1.ctx a.1.2.2.1.1 k)
          (fun k => honestValue K R fun i => (xR.1.2 i).map fun a => conv K a.1.1.ctx a.1.2.2.1.2.1 k))
        cL₀ xL.1.2 xR.1.2

/-- The relation after the reshare of slice step `j`. -/
def SliceMid (N j : ℕ)
    (xL xR : (σ × (C.Party → Option (SliceEntry C P E × Shares C E))) × World hs C) : Prop :=
  ∃ cL₀ cR₀ : Cut C P (World hs C) σ, SliceMidAt real K R pre s N j cL₀ cR₀ xL xR

end Mid

section Agree

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (R : Run C P)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When every honest operator survives the slice coin, all fold at the honest challenge. This
preserves agreement among holders of a term that the coalition lacks. -/
theorem sliceAgree_coin (N j : ℕ) {σ : Type} (st : C.Party → Option (SliceEntry C P E × Shares C E))
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (state state' : σ) (w w' : World hs C) (hself : ∀ i a, st i = some a → a.1.1.ctx.self = i)
    (agree : SliceAgree R ((state, fun i => (st i).map Prod.fst), w)) :
    SliceAgree R ((state', roundState R.D (coinLoc K R real sliceCtx sliceLbl 1)
      (coinOut K sliceCtx 1) (sliceCoinPost K N j) st rs sent), w') := by
  intro all i i' a b ha hb T hT hi hi'
  have entry : ∀ k e', roundState R.D (coinLoc K R real sliceCtx sliceLbl 1)
      (coinOut K sliceCtx 1) (sliceCoinPost K N j) st rs sent k = some e' →
      ∃ e r, st k = some e ∧ rs k = some r ∧
        openShOk K e.1.1.ctx (conv K e.1.1.ctx r.1) 1
          (coinInbox K R real sliceCtx sliceLbl 1 (sliceCoinPost K N j) st rs sent k) ∧
        e'.2.2.1 = sliceNext K N e.1.1.ctx e.1.2.1 j e.1.2.2.1 e.2
          (openedCoin K e.1.1.ctx r
            (coinInbox K R real sliceCtx sliceLbl 1 (sliceCoinPost K N j) st rs sent k)) := by
    intro k e' h
    obtain ⟨e, r, he, hr, hp⟩ := coinState_some K R real sliceCtx sliceLbl 1
      (sliceCoinPost K N j) st rs sent k e' h
    refine ⟨e, r, he, hr, sliceCoinPost_ok K N j e r _ e' hp, ?_⟩
    obtain rfl := sliceCoinPost_some K N j e r _ e' hp
    rfl
  have live : ∀ k, k ∉ R.D.1 → ∃ e r, st k = some e ∧ rs k = some r := fun k hk => by
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all k hk)
    obtain ⟨e, r, he, hr, -⟩ := entry k e' he'
    exact ⟨e, r, he, hr⟩
  obtain ⟨ea, ra, hea, hra, oka, ha3⟩ := entry i a ha
  obtain ⟨eb, rb, heb, hrb, okb, hb3⟩ := entry i' b hb
  have ca := openedCoin_eq_honestCoinAt K real R sliceCtx sliceLbl (sliceCoinPost K N j) st rs sent
    hself live i ea ra hea hra oka
  have cb := openedCoin_eq_honestCoinAt K real R sliceCtx sliceLbl (sliceCoinPost K N j) st rs sent
    hself live i' eb rb heb hrb okb
  have hag := agree (fun k hk => by
      obtain ⟨e, r, he, -⟩ := live k hk
      simp [he]) i i' ea.1 eb.1 (by simp [hea]) (by simp [heb]) T hT hi hi'
  rw [ha3, hb3, ca, cb]
  unfold sliceNext
  dsimp only
  rw [hag.1, hag.2]
  exact ⟨rfl, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When each honest operator has an entry after the coin of slice step `j`, each honest operator
had an entry and a draw, and its coin is the coin of the honest draws. -/
theorem sliceCoin_honest (N j : ℕ) (st : C.Party → Option (SliceEntry C P E × Shares C E))
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (hself : ∀ i a, st i = some a → a.1.1.ctx.self = i)
    (all : ∀ k, k ∉ R.D.1 → (roundState R.D (coinLoc K R real sliceCtx sliceLbl 1)
      (coinOut K sliceCtx 1) (sliceCoinPost K N j) st rs sent k).isSome) :
    ∀ k, k ∉ R.D.1 → ∃ e r, st k = some e ∧ rs k = some r ∧
      openedCoin K e.1.1.ctx r
          (coinInbox K R real sliceCtx sliceLbl 1 (sliceCoinPost K N j) st rs sent k) =
        honestCoinAt K R sliceCtx st rs 0 := by
  have entry : ∀ k, k ∉ R.D.1 → ∃ e r, st k = some e ∧ rs k = some r ∧
      openShOk K e.1.1.ctx (conv K e.1.1.ctx r.1) 1
        (coinInbox K R real sliceCtx sliceLbl 1 (sliceCoinPost K N j) st rs sent k) := by
    intro k hk
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all k hk)
    obtain ⟨e, r, he, hr, hp⟩ := coinState_some K R real sliceCtx sliceLbl 1
      (sliceCoinPost K N j) st rs sent k e' he'
    exact ⟨e, r, he, hr, sliceCoinPost_ok K N j e r _ e' hp⟩
  have live : ∀ k, k ∉ R.D.1 → ∃ e r, st k = some e ∧ rs k = some r := fun k hk => by
    obtain ⟨e, r, he, hr, -⟩ := entry k hk
    exact ⟨e, r, he, hr⟩
  intro k hk
  obtain ⟨e, r, he, hr, ok⟩ := entry k hk
  exact ⟨e, r, he, hr, openedCoin_eq_honestCoinAt K real R sliceCtx sliceLbl
    (sliceCoinPost K N j) st rs sent hself live k e r he hr ok⟩

end Agree

section Steps

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) [Fintype E]

/-- The reshare of each slice step transports `SliceInv j` to `SliceMid j` with no error. -/
def SliceReshareStep (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ j < sliceBits, ∀ x y, SliceInv real K R pre s s.tupleBits j x y →
        Transports 0 (SliceMid real K R pre s s.tupleBits j)
          (cutPhase R.D (liftNet net₀) 1 (sliceReshareAt (hiddenHash real R.D) K s.tupleBits j) x)
          (cutPhase R.D (liftNet net₀) 1 (sliceReshareAt (hiddenHash real R.D) K s.tupleBits j) y)

/-- The bad event of the coin of each slice step in the emulated run, the soundness of step
`j + 1` fails, has probability at most the error of one challenge. -/
def SliceCoinBound (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ j < sliceBits, ∀ (cL₀ cR₀ : Cut C P (World hs C) net₀.State) xL xR,
        SliceMidAt real K R pre s s.tupleBits j cL₀ cR₀ xL xR →
        Pr{let b ← (cutPhase R.D (liftNet net₀) 1
            (sliceCoinAt (hiddenHash real R.D) K s.tupleBits j) xR)}[
          ¬ SliceSound K R s.tupleBits (j + 1) cR₀ b] ≤
          ENNReal.ofReal (2 / (Fintype.card E - 2))

end Steps

end ThresholdLeanXmss.Mpc

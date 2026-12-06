module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepSlice

/-!
# The halving step

A halving step is the reshare of the two halves and then the coin (Goyal and Song, Lemma 9).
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

section Coin

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The context of an entry of a halving coin. -/
abbrev halvingCtx (e : HeadEntry C P E × Shares C E) : Context C := e.1.1.ctx

/-- The round label of an entry of a halving coin. -/
abbrev halvingLbl (e : HeadEntry C P E × Shares C E) : ℕ := e.1.2.2.label

/-- The fold of halving step `j` on the shares of the terms. -/
def halvingFold (N j : ℕ) (r : E) (x : Shares C E) : Shares C E := fun T k =>
  x T k + r * (x T k + if k + halvedLength (halvedLength^[j] (sliceWidth N)) <
      halvedLength^[j] (sliceWidth N) then x T (k + halvedLength (halvedLength^[j] (sliceWidth N)))
    else 0)

/-- After a successful opening, fold the halving vectors, update the claim and advance the label.
-/
def halvingCoinPost (N j : ℕ) (x : HeadEntry C P E × Shares C E) (rz : PrssOutput C E)
    (inbox : Mail C E) : Option (HeadEntry C P E) :=
  if openShOk K x.1.1.ctx (conv K x.1.1.ctx rz.1) 1 inbox then
    some (x.1.1, halvingNext K N x.1.1.ctx j x.1.2.1 x.2 (openedCoin K x.1.1.ctx rz inbox),
      ({ x.1.2.2 with label := x.1.2.2.label + 1 } : RunState C))
  else none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The coin of halving step `j` is a coin round. -/
theorem halvingCoinAt_oneRound (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (N j : ℕ)
    (x : HeadEntry C P E × Shares C E) :
    halvingCoinAt hash K N j x =
      oneRound (checkDraws hash K x.1.1.ctx 1 1 x.1.2.2.label)
        (fun rz => openShOut x.1.1.ctx (conv K x.1.1.ctx rz.1) 1)
        (fun rz inbox => pure (halvingCoinPost K N j x rz inbox)) := by
  unfold halvingCoinAt
  rw [coin_run, map_oneRound]
  congr 1
  funext rz inbox
  unfold halvingCoinPost openedCoin
  split_ifs <;> simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A successful opening folds the halving entry at the opened challenge and advances the label.
-/
theorem halvingCoinPost_some (N j : ℕ) (x : HeadEntry C P E × Shares C E) (rz : PrssOutput C E)
    (inbox : Mail C E) (e : HeadEntry C P E) (h : halvingCoinPost K N j x rz inbox = some e) :
    e = (x.1.1, halvingNext K N x.1.1.ctx j x.1.2.1 x.2 (openedCoin K x.1.1.ctx rz inbox),
      ({ x.1.2.2 with label := x.1.2.2.label + 1 } : RunState C)) := by
  unfold halvingCoinPost at h
  split_ifs at h
  exact (Option.some.inj h).symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An operator keeps its halving entry only if the opening passes. -/
theorem halvingCoinPost_ok (N j : ℕ) (x : HeadEntry C P E × Shares C E) (rz : PrssOutput C E)
    (inbox : Mail C E) (e : HeadEntry C P E) (h : halvingCoinPost K N j x rz inbox = some e) :
    openShOk K x.1.1.ctx (conv K x.1.1.ctx rz.1) 1 inbox := by
  unfold halvingCoinPost at h
  split_ifs at h with hok
  exact hok

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When each honest operator has an entry after the coin of halving step `j`, each honest
operator had an entry and a draw, and its coin is the coin of the honest draws. -/
theorem halvingCoin_honest (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P) (N j : ℕ)
    (st : C.Party → Option (HeadEntry C P E × Shares C E)) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (hself : ∀ i a, st i = some a → a.1.1.ctx.self = i)
    (all : ∀ k, k ∉ R.D.1 → (roundState R.D (coinLoc K R real halvingCtx halvingLbl 1)
      (coinOut K halvingCtx 1) (halvingCoinPost K N j) st rs sent k).isSome) :
    ∀ k, k ∉ R.D.1 → ∃ e r, st k = some e ∧ rs k = some r ∧
      openedCoin K e.1.1.ctx r
          (coinInbox K R real halvingCtx halvingLbl 1 (halvingCoinPost K N j) st rs sent k) =
        honestCoinAt K R halvingCtx st rs 0 := by
  have entry : ∀ k, k ∉ R.D.1 → ∃ e r, st k = some e ∧ rs k = some r ∧
      openShOk K e.1.1.ctx (conv K e.1.1.ctx r.1) 1
        (coinInbox K R real halvingCtx halvingLbl 1 (halvingCoinPost K N j) st rs sent k) := by
    intro k hk
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all k hk)
    obtain ⟨e, r, he, hr, hp⟩ := coinState_some K R real halvingCtx halvingLbl 1
      (halvingCoinPost K N j) st rs sent k e' he'
    exact ⟨e, r, he, hr, halvingCoinPost_ok K N j e r _ e' hp⟩
  have live : ∀ k, k ∉ R.D.1 → ∃ e r, st k = some e ∧ rs k = some r := fun k hk => by
    obtain ⟨e, r, he, hr, -⟩ := entry k hk
    exact ⟨e, r, he, hr⟩
  intro k hk
  obtain ⟨e, r, he, hr, ok⟩ := entry k hk
  exact ⟨e, r, he, hr, openedCoin_eq_honestCoinAt K real R halvingCtx halvingLbl
    (halvingCoinPost K N j) st rs sent hself live k e r he hr ok⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- Equal shares of a term give equal folded shares of that term. -/
theorem halvingFold_congr (N j : ℕ) (r : E) (x y : Shares C E) (T : C.Term) (h : x T = y T) :
    halvingFold N j r x T = halvingFold N j r y T := by
  funext k
  show x T k + r * (x T k + _) = y T k + r * (y T k + _)
  rw [h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the same draws and inbox, entries of the same operator agree on whether the halving coin
passes. -/
theorem halvingCoinPost_self (N j : ℕ) (a b : HeadEntry C P E × Shares C E)
    (h : a.1.1.ctx.self = b.1.1.ctx.self) (rz : PrssOutput C E) (inbox : Mail C E) :
    (halvingCoinPost K N j a rz inbox).isSome = (halvingCoinPost K N j b rz inbox).isSome := by
  unfold halvingCoinPost
  simp only [(openedCoin_self K h rz inbox).2]
  split_ifs <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The vector of halving step `j + 1` is `Conv` of the fold of the shares. -/
theorem halvingNext_conv (N j : ℕ) (ctx : Context C) (acc : (ℕ → E) × (ℕ → E) × E)
    (p : Shares C E) (r : E) (u v : Shares C E) (hu : acc.1 = conv K ctx u)
    (hv : acc.2.1 = conv K ctx v) :
    (halvingNext K N ctx j acc p r).1 = conv K ctx (halvingFold N j r u) ∧
      (halvingNext K N ctx j acc p r).2.1 = conv K ctx (halvingFold N j r v) := by
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · show acc.1 k + r * (acc.1 k + _) = _
    rw [hu]
    exact conv_fold K ctx r _ _ u k
  · show acc.2.1 k + r * (acc.2.1 k + _) = _
    rw [hv]
    exact conv_fold K ctx r _ _ v k

end Coin

section Mid

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (R : Run C P) (pre : Program P) (s : Sym) {σ : Type}

/-- **Halving reshare invariant.** The frame advances with the reshare views. The converted shares
agree on known terms, and the emulated run satisfies halving soundness. -/
def HalvingMidAt (N j : ℕ) (cL₀ cR₀ : Cut C P (World hs C) σ)
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E × Shares C E))) × World hs C) : Prop :=
  CheckFrame real R pre s (·.1.1) (·.1.2.2) (R.label pre + 1 + 2 * (sliceBits + j) + 1)
      (s.tupleCounts.sum + elementBits * (2 * (sliceBits + j) + 2)) cL₀ cR₀ xL xR ∧
    (∃ U V U' V' : C.Party → Shares C E,
      ((∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome) → ∀ i j T, ¬ KnownTo R.D.1 T → i ∈ C.holders T →
        j ∈ C.holders T → U i T = U j T ∧ V i T = V j T ∧ U' i T = U' j T ∧ V' i T = V' j T) ∧
      ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b →
        a.1.2.1.1 = conv K a.1.1.ctx (U i) ∧ a.1.2.1.2.1 = conv K a.1.1.ctx (V i) ∧
          b.1.2.1.1 = conv K b.1.1.ctx (U' i) ∧ b.1.2.1.2.1 = conv K b.1.1.ctx (V' i) ∧
            ∀ T, KnownTo R.D.1 T → U i T = U' i T ∧ V i T = V' i T) ∧
    ClaimPre K R (·.1.1.ctx) (·.1.2.1.2.2) xL.1.2 xR.1.2 ∧ ReshareOuts R (·.2) xL.1.2 xR.1.2 ∧
    HalvingSound K R N j cR₀ (fstCut xR) ∧ HalvingErrEq K R N j cL₀ (fstCut xL) (fstCut xR) ∧
    ReshareErrEq K R (fun a => a.1.1.ctx) (·.2)
      (halvingProd N j (fun k => honestValue K R fun i => (xL.1.2 i).map fun a => a.1.2.1.1 k)
        (fun k => honestValue K R fun i => (xL.1.2 i).map fun a => a.1.2.1.2.1 k))
      (halvingProd N j (fun k => honestValue K R fun i => (xR.1.2 i).map fun a => a.1.2.1.1 k)
        (fun k => honestValue K R fun i => (xR.1.2 i).map fun a => a.1.2.1.2.1 k)) cL₀ xL.1.2 xR.1.2

/-- The relation after the reshare of halving step `j`. -/
def HalvingMid (N j : ℕ)
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E × Shares C E))) × World hs C) : Prop :=
  ∃ cL₀ cR₀ : Cut C P (World hs C) σ, HalvingMidAt real K R pre s N j cL₀ cR₀ xL xR

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Halving soundness holds when every operator has no entry. -/
theorem halvingSound_none (N j : ℕ) (c₀ : Cut C P (World hs C) σ) (state : σ)
    (w : World hs C) : HalvingSound K R N j c₀ ((state, fun _ => none), w) := by
  intro all _ _ ⟨k, g, hdev⟩
  exact absurd (deviation_of_corrupt R.D c₀.1.2
    (fun i => by_contra fun hi => by simpa using all i hi) k g) hdev

end Mid

section Steps

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) [Fintype E]

/-- The reshare of each halving step transports `HalvingInv j` to `HalvingMid j` with no error. -/
def HalvingReshareStep (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ j < halvings s.tupleBits - sliceBits, ∀ x y, HalvingInv real K R pre s s.tupleBits j x y →
        Transports 0 (HalvingMid real K R pre s s.tupleBits j)
          (cutPhase R.D (liftNet net₀) 1
            (halvingReshareAt (hiddenHash real R.D) K s.tupleBits j) x)
          (cutPhase R.D (liftNet net₀) 1
            (halvingReshareAt (hiddenHash real R.D) K s.tupleBits j) y)

/-- The bad event of the coin of each halving step in the emulated run, the soundness of step
`j + 1` fails, has probability at most the error of one challenge. -/
def HalvingCoinBound (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ j < halvings s.tupleBits - sliceBits, ∀ (cL₀ cR₀ : Cut C P (World hs C) net₀.State) xL xR,
        HalvingMidAt real K R pre s s.tupleBits j cL₀ cR₀ xL xR →
        Pr{let b ← (cutPhase R.D (liftNet net₀) 1
            (halvingCoinAt (hiddenHash real R.D) K s.tupleBits j) xR)}[
          ¬ HalvingSound K R s.tupleBits (j + 1) cR₀ b] ≤
          ENNReal.ofReal (2 / (Fintype.card E - 2))

end Steps

end ThresholdLeanXmss.Mpc

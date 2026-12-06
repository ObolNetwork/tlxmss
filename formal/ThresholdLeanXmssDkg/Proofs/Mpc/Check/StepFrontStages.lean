module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepShiftDraws
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.FrontCoin
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepLackedShift

/-!
# Mask and reshare draws at the front of the tail

The first round draws masks and reshare randomness at successive labels. Their joint coupling
supplies the states for the final coin round.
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

section Draws

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (real : Hash C (OracleComp (unifSpec + hs)))

/-- **Draw shift.** The real draws `rL` of operator `i` are the emulated draws `rR` plus the shift
`δ` of each held term and of each pair of `i`. -/
def DrawShift (i : C.Party) (δ : KeyName C → ℕ → E) (count : ℕ) (rL rR : PrssOutput C E) : Prop :=
  (∀ T, ∀ g < count, rL.1 T g = rR.1 T g + if i ∈ C.holders T then δ (.term T) g else 0) ∧
    ∀ j (h : i ≠ j), ∀ g < count, rL.2 j g = rR.2 j g + δ (.pair (C.pairOf i j h)) g

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A stream input with another label than `ρ` has the same value before and after the draws of
the label `ρ`. -/
private theorem BlockInv.off_label {D : Coalition C} {keyL keyR : KeyName C → Seed} {ρ idx : ℕ}
    {δ : KeyName C → ℕ → E} {cL cR wL wR : World hs C}
    (inv : BlockInv K D keyL keyR ρ idx δ cL cR wL wR) (x : StreamInput C) (hx : x.2.1 ≠ ρ) :
    wL.2 x = cL.2 x ∧ wR.2 x = cR.2 x := by
  have one : ∀ c w : World hs C, c ≤ w →
      (∀ x, (w.2 x).isSome → (c.2 x).isSome ∨ x.2.1 = ρ) → w.2 x = c.2 x := by
    intro c w le new
    cases h : c.2 x with
    | some u => exact le.2 h
    | none =>
      cases h' : w.2 x with
      | none => rfl
      | some u =>
        rcases new x (by rw [h']; rfl) with h'' | h''
        · rw [h] at h''
          cases h''
        · exact absurd h'' hx
  exact ⟨one _ _ inv.leL inv.newL, one _ _ inv.leR inv.newR⟩

/-- The worlds of the two runs inside the draws of a round with the two labels `ρ₁` and `ρ₂`. The
caches of the hash oracles are equal. The caches grow, each new stream input has the label `ρ₁` or
`ρ₂`, and the hidden blocks of each label are `BlockCells` with the shift of that label. -/
structure PairBlockInv (D : Coalition C) (keyL keyR : KeyName C → Seed) (ρ₁ idx₁ : ℕ)
    (δ₁ : KeyName C → ℕ → E) (ρ₂ idx₂ : ℕ) (δ₂ : KeyName C → ℕ → E) (cL cR wL wR : World hs C) :
    Prop where
  hash : wL.1 = wR.1
  leL : cL ≤ wL
  leR : cR ≤ wR
  newL : ∀ x, (wL.2 x).isSome → (cL.2 x).isSome ∨ x.2.1 = ρ₁ ∨ x.2.1 = ρ₂
  newR : ∀ x, (wR.2 x).isSome → (cR.2 x).isSome ∨ x.2.1 = ρ₁ ∨ x.2.1 = ρ₂
  blocks₁ : BlockCells K D keyL keyR ρ₁ idx₁ δ₁ wL wR
  blocks₂ : BlockCells K D keyL keyR ρ₂ idx₂ δ₂ wL wR

section Pair

variable {D : Coalition C} {keyL keyR : KeyName C → Seed} {ρ₁ idx₁ ρ₂ idx₂ : ℕ}
  {δ₁ δ₂ : KeyName C → ℕ → E} {cL cR wL wR : World hs C}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- The hidden blocks of a label `ρ'` stay through the draws of another label `ρ`. -/
private theorem BlockCells.of_off {ρ' idx' : ℕ} {δ' : KeyName C → ℕ → E} {ρ idx : ℕ}
    {δ : KeyName C → ℕ → E} {wL' wR' : World hs C} (ne : ρ' ≠ ρ)
    (cells : BlockCells K D keyL keyR ρ' idx' δ' wL wR)
    (h : BlockInv K D keyL keyR ρ idx δ wL wR wL' wR') :
    BlockCells K D keyL keyR ρ' idx' δ' wL' wR' := fun n g hn => by
  have eL := fun b : Fin elementBits =>
    (h.off_label K (cell n (keyL n) ρ' (elementBits * g + b) idx') ne).1
  have eR := fun b : Fin elementBits =>
    (h.off_label K (cell n (keyR n) ρ' (elementBits * g + b) idx') ne).2
  simp only [eL, eR]
  exact cells n g hn

/-- `PairBlockInv` after the draws of the second label. -/
private theorem PairBlockInv.of_second {wL' wR' : World hs C} (ne : ρ₁ ≠ ρ₂)
    (inv : PairBlockInv K D keyL keyR ρ₁ idx₁ δ₁ ρ₂ idx₂ δ₂ cL cR wL wR)
    (h : BlockInv K D keyL keyR ρ₂ idx₂ δ₂ wL wR wL' wR') :
    PairBlockInv K D keyL keyR ρ₁ idx₁ δ₁ ρ₂ idx₂ δ₂ cL cR wL' wR' :=
  { hash := h.hash
    leL := inv.leL.trans h.leL
    leR := inv.leR.trans h.leR
    newL := fun x hx => (h.newL x hx).elim (inv.newL x) fun e => Or.inr (Or.inr e)
    newR := fun x hx => (h.newR x hx).elim (inv.newR x) fun e => Or.inr (Or.inr e)
    blocks₁ := BlockCells.of_off K ne inv.blocks₁ h
    blocks₂ := h.blocks }

end Pair

end Draws

section Reorder

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E P : Type} [Field E] [Algebra Bit E]
  (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E)
  (D : Coalition C) (st : C.Party → Option (HeadEntry C P E))

/-- The first stage of the first round of the front at operator `i`, the draws of the masks. -/
private def frontMaskStep (i : C.Party) : OracleComp (unifSpec + StreamWorld hs C) (Option (PrssOutput C E)) :=
  if i ∈ D.1 then pure none else
    match st i with
    | some x => some <$> checkDraws hash K x.1.ctx 1 2 x.2.2.label
    | none => pure none

/-- The second stage of the first round of the front at operator `i`, the draws of the reshare
after the masks `m`. -/
private def frontReshareStep (i : C.Party) (m : Option (PrssOutput C E)) :
    OracleComp (unifSpec + StreamWorld hs C) (Option (PrssOutput C E)) :=
  match m, st i with
  | some _, some x => some <$> checkDraws hash K x.1.ctx 0 2 (x.2.2.label + 1)
  | _, _ => pure none

omit [Field E] [Algebra Bit E] in
/-- The draws of the two stages of one operator as one entry. -/
private def pairDraws (m r : Option (PrssOutput C E)) : Option (PrssOutput C E × PrssOutput C E) :=
  match m, r with
  | some a, some b => some (a, b)
  | _, _ => none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The simulation of the steps of `n` operators is the steps of their simulations. -/
private theorem simulateQ_sequenceFin {κ : Type} {spec : OracleSpec κ} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) {α : Type} :
    ∀ {n : ℕ} (X : Fin n → OracleComp spec α),
      simulateQ impl (OverPermutation.sequenceFin X) =
        OverPermutation.sequenceFin fun i => simulateQ impl (X i)
  | 0, X => by simp only [OverPermutation.sequenceFin, simulateQ_pure]
  | n + 1, X => by
    simp only [OverPermutation.sequenceFin, simulateQ_bind, simulateQ_pure,
      simulateQ_sequenceFin impl fun i : Fin n => X i.succ]

/-- The local step of the first round of the front at one operator is its two stages. -/
private theorem roundLocal_front (i : C.Party) :
    roundLocal worldRoles D (fun i => (st i).map (frontLoc hash K)) i =
      simulateQ worldImpl (frontMaskStep hash K D st i >>= fun m =>
        frontReshareStep hash K st i m >>= fun r => pure (pairDraws m r)) := by
  unfold roundLocal frontMaskStep
  by_cases hi : i ∈ D.1
  · simp [hi, frontReshareStep, pairDraws]
  · cases hx : st i with
    | none => simp [hi, hx, frontReshareStep, pairDraws]
    | some x =>
      simp [hi, hx, frontReshareStep, pairDraws, frontLoc, worldRoles, map_bind, bind_map_left,
        simulateQ_bind, simulateQ_map]

/-- **The reorder of the first round of the front.** The local steps of the first round of the
front have the law of the draws of the masks of all operators and then the draws of the reshare
of all operators. -/
private theorem frontLocals_reorder (w : World hs C) :
    (OverPermutation.sequenceFin (roundLocal worldRoles D fun i =>
        (st i).map (frontLoc hash K))).run w =ᵈ
      (simulateQ worldImpl (OverPermutation.sequenceFin (frontMaskStep hash K D st) >>= fun ms =>
        OverPermutation.sequenceFin (fun i => frontReshareStep hash K st i (ms i)) >>= fun rs =>
          pure fun i => pairDraws (ms i) (rs i))).run w := by
  have e : (OverPermutation.sequenceFin (roundLocal worldRoles D fun i =>
      (st i).map (frontLoc hash K)) : StateT (World hs C) ProbComp _) =
      simulateQ worldImpl (OverPermutation.sequenceFin fun i =>
        frontMaskStep hash K D st i >>= fun m =>
          frontReshareStep hash K st i m >>= fun r => pure (pairDraws m r)) := by
    rw [simulateQ_sequenceFin]
    exact congrArg OverPermutation.sequenceFin (funext fun i => roundLocal_front hash K D st i)
  rw [e]
  exact worldRun_sequenceFin_dep (frontMaskStep hash K D st) (fun i m => frontReshareStep hash K st i m)
    (fun _ m r => pairDraws m r) w

end Reorder

section Stages

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (real : Hash C (OracleComp (unifSpec + hs)))

/-- The draws of one operator with the context `o`, or no draws when `o` is `none`. -/
private def optDraws (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (o : Option (Context C))
    (idx count ρ : ℕ) : OracleComp (unifSpec + StreamWorld hs C) (Option (PrssOutput C E)) :=
  match o with
  | some c => some <$> checkDraws hash K c idx count ρ
  | none => pure none

omit [Field E] [Algebra Bit E] in
/-- The draws of a pair are none when one of the two draws is none. -/
private theorem pairDraws_eq_none {m r : Option (PrssOutput C E)} :
    pairDraws m r = none ↔ m = none ∨ r = none := by
  cases m <;> cases r <;> simp [pairDraws]

omit [Field E] [Algebra Bit E] in
/-- A pair of draws that is some has its two draws. -/
private theorem pairDraws_eq_some {m r : Option (PrssOutput C E)} {z : PrssOutput C E × PrssOutput C E}
    (h : pairDraws m r = some z) : m = some z.1 ∧ r = some z.2 := by
  cases m <;> cases r <;> simp only [pairDraws, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact ⟨rfl, rfl⟩

omit [Field E] [Algebra Bit E] in
/-- The first draws of a pair are the first draws when the two are none together. -/
private theorem pairDraws_map_fst {m r : Option (PrssOutput C E)} (h : r = none ↔ m = none) :
    (pairDraws m r).map Prod.fst = m := by
  cases m <;> cases r <;> simp_all [pairDraws]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A cell at a label from `ρ` on in the window is new in a world that is fresh from `ρ`. -/
private theorem FreshFrom.cell_none {R : Run C P} {ρ ρ' : ℕ} {w : World hs C} (fresh : FreshFrom R ρ w)
    (window : R.window ρ') (le : ρ ≤ ρ') (n : KeyName C) (k : Seed) (pos idx : ℕ) :
    w.2 (cell n k ρ' pos idx) = none := by
  by_contra no
  have h := fresh _ (Option.isSome_iff_ne_none.2 no) window
  simp only [cell] at h
  omega

/-- The draws of the operators of a round at one label, each with its context or no draws. Each
real draw is the emulated draw plus the shift `δ`, for a shift that is zero at the known keys. -/
private theorem optLocals_shift (R : Run C P) (ρ idx count : ℕ) (δ : KeyName C → ℕ → E)
    (hδ : ∀ n, ¬ Hidden R.D n → δ n = fun _ => 0) (cL cR : World hs C)
    (oL oR : C.Party → Option (Context C))
    (keysL : ∀ i c, oL i = some c → c = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i))
    (keysR : ∀ i c, oR i = some c → c = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i))
    (live : ∀ i, (oL i).isSome = (oR i).isSome) (wL wR : World hs C)
    (inv : BlockInv K R.D R.keyL R.keyR ρ idx δ cL cR wL wR) :
    Transports 0
      (fun a b : (C.Party → Option (PrssOutput C E)) × World hs C =>
        (∀ i, (a.1 i = none ↔ oL i = none) ∧ (b.1 i = none ↔ oL i = none) ∧
          ∀ rL rR, a.1 i = some rL → b.1 i = some rR → DrawShift i δ count rL rR) ∧
        BlockInv K R.D R.keyL R.keyR ρ idx δ cL cR a.2 b.2)
      ((simulateQ worldImpl (OverPermutation.sequenceFin fun i =>
        optDraws K (hiddenHash real R.D) (oL i) idx count ρ)).run wL)
      ((simulateQ worldImpl (OverPermutation.sequenceFin fun i =>
        optDraws K (hiddenHash real R.D) (oR i) idx count ρ)).run wR) := by
  rw [simulateQ_sequenceFin, simulateQ_sequenceFin]
  refine transports_sequenceFin (BlockInv K R.D R.keyL R.keyR ρ idx δ cL cR) _ _
    (fun i (x y : Option (PrssOutput C E)) => (x = none ↔ oL i = none) ∧ (y = none ↔ oL i = none) ∧
      ∀ rL rR, x = some rL → y = some rR → DrawShift i δ count rL rR)
    (fun i wL wR inv => ?_) wL wR inv
  have hlive := live i
  cases ha : oL i with
  | none =>
    rw [ha] at hlive
    cases hb : oR i with
    | none =>
      simp only [optDraws, simulateQ_pure, StateT.run_pure]
      exact transports_pure _ _ _ ⟨⟨by simp, by simp, fun _ _ h => by simp at h⟩, inv⟩
    | some b => rw [hb] at hlive; cases hlive
  | some a =>
    rw [ha] at hlive
    cases hb : oR i with
    | none => rw [hb] at hlive; cases hlive
    | some b =>
      obtain rfl := keysL i a ha
      obtain rfl := keysR i b hb
      simp only [optDraws, simulateQ_map, StateT.run_map]
      refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
        (transports_map_map (checkDraws_shift K real R ρ idx δ hδ cL cR i count wL wR inv) _ _)
      rintro x y ⟨x₀, y₀, ⟨h1, h2⟩, rfl, rfl⟩
      refine ⟨⟨by simp, by simp, fun rL rR hL hR => ?_⟩, h2⟩
      obtain rfl : x₀.1 = rL := Option.some.inj hL
      obtain rfl : y₀.1 = rR := Option.some.inj hR
      exact h1

/-- The context of the mask draws of operator `i` in the first round of the front. -/
private def maskCtx (D : Coalition C) (st : C.Party → Option (HeadEntry C P E)) (i : C.Party) :
    Option (Context C) :=
  if i ∈ D.1 then none else (st i).map fun x => x.1.ctx

omit [Field E] [Algebra Bit E] in
/-- Operator `i` draws no masks when it is corrupt or has no state. -/
private theorem maskCtx_eq_none (D : Coalition C) (st : C.Party → Option (HeadEntry C P E)) (i : C.Party) :
    maskCtx D st i = none ↔ i ∈ D.1 ∨ st i = none := by
  unfold maskCtx
  by_cases hi : i ∈ D.1 <;> simp [hi]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The mask draws of the first round of the front, with the label `ρ` at each honest operator. -/
private theorem frontMaskStep_eq (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (D : Coalition C) (st : C.Party → Option (HeadEntry C P E)) (ρ : ℕ)
    (lbl : ∀ i x, i ∉ D.1 → st i = some x → x.2.2.label = ρ) (i : C.Party) :
    frontMaskStep hash K D st i = optDraws K hash (maskCtx D st i) 1 2 ρ := by
  unfold frontMaskStep maskCtx
  by_cases hi : i ∈ D.1
  · simp [hi, optDraws]
  · cases hx : st i with
    | none => simp [hi, optDraws]
    | some x => simp [hi, optDraws, lbl i x hi hx]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The reshare draws of the first round of the front after the masks `m`, with the label `ρ`. -/
private theorem frontReshareStep_eq (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (st : C.Party → Option (HeadEntry C P E)) (ρ : ℕ) (i : C.Party) (m : Option (PrssOutput C E))
    (lbl : ∀ x, m ≠ none → st i = some x → x.2.2.label = ρ) :
    frontReshareStep hash K st i m =
      optDraws K hash (m.bind fun _ => (st i).map fun x => x.1.ctx) 0 2 (ρ + 1) := by
  unfold frontReshareStep
  cases m with
  | none => cases st i <;> simp [optDraws]
  | some a =>
    cases hx : st i with
    | none => simp [optDraws]
    | some x => simp [optDraws, lbl x (by simp) hx]

/-- **The shift of the first round of the front, with the reshare shift after the masks.** The
local steps of the first round of the front couple with each hidden mask draw shifted by `δ₁` and
each hidden reshare draw shifted by `Δ` of the drawn masks of the two runs, with error `0`, for
shifts that are zero at the known keys. -/
private theorem frontLocals_shiftAfter (R : Run C P) {σ : Type}
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ : ℕ)
    (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (hash : xL.2.1 = xR.2.1) (freshL : FreshFrom R ρ xL.2) (freshR : FreshFrom R ρ xR.2)
    (window : R.window ρ) (window' : R.window (ρ + 1))
    (keysL : ∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      a.1.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ a.2.2.label = ρ)
    (keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      b.1.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ b.2.2.label = ρ)
    (δ₁ : KeyName C → ℕ → E) (hδ₁ : ∀ n, ¬ Hidden R.D n → δ₁ n = fun _ => 0)
    (Δ : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) →
      KeyName C → ℕ → E)
    (hΔ : ∀ mL mR n, ¬ Hidden R.D n → Δ mL mR n = fun _ => 0) :
    Transports 0
      (fun x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C =>
        (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ xL.1.2 i = none)) ∧ (y.1 i = none ↔ x.1 i = none)) ∧
        (∀ i rL rR, i ∉ R.D.1 → x.1 i = some rL → y.1 i = some rR →
          DrawShift i δ₁ 2 rL.1 rR.1 ∧
            DrawShift i (Δ (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst)) 2
              rL.2 rR.2) ∧
        PairBlockInv K R.D R.keyL R.keyR ρ 1 δ₁ (ρ + 1) 0
          (Δ (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst)) xL.2 xR.2 x.2 y.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
          (xL.1.2 i).map (frontLoc (hiddenHash real R.D) K))) :
          StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E × PrssOutput C E))).run
        xL.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
          (xR.1.2 i).map (frontLoc (hiddenHash real R.D) K))) :
          StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E × PrssOutput C E))).run
        xR.2) := by
  refine transports_of_evalDistEq (frontLocals_reorder (hiddenHash real R.D) K R.D xL.1.2 xL.2)
    (frontLocals_reorder (hiddenHash real R.D) K R.D xR.1.2 xR.2) ?_
  have maskL : frontMaskStep (hiddenHash real R.D) K R.D xL.1.2 =
      fun i => optDraws K (hiddenHash real R.D) (maskCtx R.D xL.1.2 i) 1 2 ρ :=
    funext (frontMaskStep_eq K _ R.D xL.1.2 ρ fun i x hi hx => (keysL i x hi hx).2)
  have maskR : frontMaskStep (hiddenHash real R.D) K R.D xR.1.2 =
      fun i => optDraws K (hiddenHash real R.D) (maskCtx R.D xR.1.2 i) 1 2 ρ :=
    funext (frontMaskStep_eq K _ R.D xR.1.2 ρ fun i x hi hx => (keysR i x hi hx).2)
  have start : BlockInv K R.D R.keyL R.keyR ρ 1 δ₁ xL.2 xR.2 xL.2 xR.2 :=
    { hash := hash, leL := le_rfl, leR := le_rfl, newL := fun _ hx => Or.inl hx,
      newR := fun _ hx => Or.inl hx,
      blocks := fun n g _ => Or.inl fun b =>
        ⟨freshL.cell_none window le_rfl _ _ _ _, freshR.cell_none window le_rfl _ _ _ _⟩ }
  rw [simulateQ_bind, simulateQ_bind, maskL, maskR, ← zero_add (0 : ℝ≥0∞)]
  refine transports_bind_run
    (optLocals_shift K real R ρ 1 2 δ₁ hδ₁ xL.2 xR.2 (maskCtx R.D xL.1.2) (maskCtx R.D xR.1.2)
      (fun i c h => ?_) (fun i c h => ?_) (fun i => ?_) xL.2 xR.2 start) fun a b hab => ?_
  · unfold maskCtx at h
    by_cases hi : i ∈ R.D.1
    · simp [hi] at h
    · simp only [hi, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact (keysL i x hi hx).1
  · unfold maskCtx at h
    by_cases hi : i ∈ R.D.1
    · simp [hi] at h
    · simp only [hi, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact (keysR i x hi hx).1
  · unfold maskCtx
    by_cases hi : i ∈ R.D.1 <;> simp [hi, live i]
  obtain ⟨hQ, inv₁⟩ := hab
  have hA : ∀ i, a.1 i = none ↔ i ∈ R.D.1 ∨ xL.1.2 i = none := fun i =>
    (hQ i).1.trans (maskCtx_eq_none R.D xL.1.2 i)
  have hB : ∀ i, b.1 i = none ↔ a.1 i = none := fun i => (hQ i).2.1.trans (hQ i).1.symm
  have someA : ∀ i, a.1 i ≠ none → i ∉ R.D.1 ∧ ∃ x, xL.1.2 i = some x := fun i h => by
    rw [Ne, hA, not_or, ← Ne, Option.ne_none_iff_exists'] at h
    exact h
  have someB : ∀ i, b.1 i ≠ none → i ∉ R.D.1 ∧ ∃ x, xR.1.2 i = some x := fun i h => by
    rw [Ne, hB] at h
    obtain ⟨hi, x, hx⟩ := someA i h
    refine ⟨hi, Option.ne_none_iff_exists'.1 fun hn => ?_⟩
    have hl := live i
    rw [hx, hn] at hl
    cases hl
  have reshareL : (fun i => frontReshareStep (hiddenHash real R.D) K xL.1.2 i (a.1 i)) =
      fun i => optDraws K (hiddenHash real R.D)
        ((a.1 i).bind fun _ => (xL.1.2 i).map fun x => x.1.ctx) 0 2 (ρ + 1) :=
    funext fun i => frontReshareStep_eq K _ xL.1.2 ρ i (a.1 i) fun x h hx =>
      (keysL i x (someA i h).1 hx).2
  have reshareR : (fun i => frontReshareStep (hiddenHash real R.D) K xR.1.2 i (b.1 i)) =
      fun i => optDraws K (hiddenHash real R.D)
        ((b.1 i).bind fun _ => (xR.1.2 i).map fun x => x.1.ctx) 0 2 (ρ + 1) :=
    funext fun i => frontReshareStep_eq K _ xR.1.2 ρ i (b.1 i) fun x h hx =>
      (keysR i x (someB i h).1 hx).2
  have cells₂ : BlockCells K R.D R.keyL R.keyR (ρ + 1) 0 (Δ a.1 b.1) a.2 b.2 :=
    fun n g _ => Or.inl fun k =>
      ⟨((inv₁.off_label K _ (by simp [cell])).1).trans
          (freshL.cell_none window' (Nat.le_succ ρ) _ _ _ _),
        ((inv₁.off_label K _ (by simp [cell])).2).trans
          (freshR.cell_none window' (Nat.le_succ ρ) _ _ _ _)⟩
  have start₂ : BlockInv K R.D R.keyL R.keyR (ρ + 1) 0 (Δ a.1 b.1) a.2 b.2 a.2 b.2 :=
    { hash := inv₁.hash, leL := le_rfl, leR := le_rfl, newL := fun _ hx => Or.inl hx,
      newR := fun _ hx => Or.inl hx, blocks := cells₂ }
  have pair₁ : PairBlockInv K R.D R.keyL R.keyR ρ 1 δ₁ (ρ + 1) 0 (Δ a.1 b.1) xL.2 xR.2 a.2 b.2 :=
    { hash := inv₁.hash, leL := inv₁.leL, leR := inv₁.leR,
      newL := fun x hx => (inv₁.newL x hx).imp_right Or.inl,
      newR := fun x hx => (inv₁.newR x hx).imp_right Or.inl,
      blocks₁ := inv₁.blocks, blocks₂ := cells₂ }
  rw [simulateQ_bind, simulateQ_bind, reshareL, reshareR, ← zero_add (0 : ℝ≥0∞)]
  refine transports_bind_run
    (optLocals_shift K real R (ρ + 1) 0 2 (Δ a.1 b.1) (hΔ a.1 b.1) a.2 b.2 _ _
      (fun i c h => ?_) (fun i c h => ?_) (fun i => ?_) a.2 b.2 start₂) fun c d hcd => ?_
  · obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (keysL i x (someA i (by simp [hm])).1 hx).1
  · obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (keysR i x (someB i (by simp [hm])).1 hx).1
  · by_cases ha : a.1 i = none
    · rw [ha, (hB i).2 ha]
      rfl
    · obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ha
      obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 (fun hb => ha ((hB i).1 hb))
      simp [hm, hm', live i]
  obtain ⟨hS, inv₂⟩ := hcd
  have hC : ∀ i, c.1 i = none ↔ a.1 i = none := fun i => by
    rw [(hS i).1]
    by_cases ha : a.1 i = none
    · simp [ha]
    · obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ha
      obtain ⟨x, hx⟩ := (someA i ha).2
      simp [hm, hx]
  have hD : ∀ i, d.1 i = none ↔ a.1 i = none := fun i => (hS i).2.1.trans
    (by rw [← (hS i).1]; exact hC i)
  have fstL : (fun j => (pairDraws (a.1 j) (c.1 j)).map Prod.fst) = a.1 :=
    funext fun j => pairDraws_map_fst (hC j)
  have fstR : (fun j => (pairDraws (b.1 j) (d.1 j)).map Prod.fst) = b.1 :=
    funext fun j => pairDraws_map_fst ((hD j).trans (hB j).symm)
  simp only [simulateQ_pure, StateT.run_pure]
  refine transports_pure _ _ _ ⟨fun i => ⟨?_, ?_⟩, fun i rL rR hi hL hR => ?_, ?_⟩
  · rw [pairDraws_eq_none, hC, or_self, hA]
  · rw [pairDraws_eq_none, pairDraws_eq_none, hD, hB, hC]
  · rw [fstL, fstR]
    obtain ⟨hmL, hrL⟩ := pairDraws_eq_some hL
    obtain ⟨hmR, hrR⟩ := pairDraws_eq_some hR
    exact ⟨(hQ i).2.2 _ _ hmL hmR, (hS i).2.2 _ _ hrL hrR⟩
  · rw [fstL, fstR]
    exact pair₁.of_second K (by omega) inv₂

/-- The entries of the last reshare of the front, with the entry and the masks of each operator. -/
def frontEntries (st : C.Party → Option (HeadEntry C P E)) (m : C.Party → Option (PrssOutput C E)) :
    C.Party → Option (HeadEntry C P E × PrssOutput C E) :=
  fun i => (st i).bind fun x => (m i).map fun w => (x, w)

/-- The shift of the reshare draws of the front is `reshareShift` of the values of the last
reshare with the drawn masks. -/
def frontShift (R : Run C P) (stL stR : C.Party → Option (HeadEntry C P E))
    (mL mR : C.Party → Option (PrssOutput C E)) : KeyName C → ℕ → E :=
  reshareShift K R (frontEntries stL mL) (frontEntries stR mR) fun z => frontValues K z.1 z.2.1

/-- **Reshare shift of the front.** Combine `frontShift` with the shift of the terms that the
coalition lacks, using the displacements of the drawn masks. -/
def frontShiftWith (R : Run C P)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (stL stR : C.Party → Option (HeadEntry C P E)) (mL mR : C.Party → Option (PrssOutput C E)) :
    KeyName C → ℕ → E := fun n g =>
  frontShift K R stL stR mL mR n g + lackedShift K R (shiftTerm R) (ε mL mR) n g

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The shift of the reshare draws of the front is zero at each known key. -/
theorem frontShiftWith_known (R : Run C P)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (stL stR : C.Party → Option (HeadEntry C P E)) (mL mR : C.Party → Option (PrssOutput C E))
    (n : KeyName C) (hn : ¬ Hidden R.D n) : frontShiftWith K R ε stL stR mL mR n = fun _ => 0 := by
  funext g
  have h := congrFun (lackedShift_known K R (shiftTerm R) (exists_lacked R).choose_spec (ε mL mR) n hn) g
  simp only [frontShiftWith, frontShift, reshareShift_known K R _ _ _ n hn, h, add_zero]

/-- The relation after the local steps of the first round of the front. The same honest operators
draw, the masks are shifted by `δ₁`, the values `u_i` of a known filled term and the reshare draws
of a known term are equal, the reshare draws are shifted by `frontShiftWith ε`, and the worlds keep
`PairBlockInv` with that reshare shift. -/
def FrontMid (R : Run C P) {σ : Type}
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ : ℕ)
    (δ₁ : KeyName C → ℕ → E)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C) :
    Prop :=
  (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ xL.1.2 i = none)) ∧ (y.1 i = none ↔ x.1 i = none)) ∧
  (∀ i a b rL rR, i ∉ R.D.1 → xL.1.2 i = some a → xR.1.2 i = some b → x.1 i = some rL →
    y.1 i = some rR → DrawShift i δ₁ 2 rL.1 rR.1 ∧
      (KnownTo R.D.1 (K.filled i) → ∀ g < 2,
        reshareU K a.1.ctx (frontValues K a rL.1.1) rL.2 g =
          reshareU K b.1.ctx (frontValues K b rR.1.1) rR.2 g) ∧
      (∀ T, KnownTo R.D.1 T → ∀ g < 2, rL.2.1 T g = rR.2.1 T g) ∧
      DrawShift i (frontShiftWith K R ε xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
        (fun j => (y.1 j).map Prod.fst)) 2 rL.2 rR.2) ∧
  PairBlockInv K R.D R.keyL R.keyR ρ 1 δ₁ (ρ + 1) 0
    (frontShiftWith K R ε xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst) (fun j => (y.1 j).map Prod.fst))
    xL.2 xR.2 x.2 y.2

/-- **The values of the last reshare of the front are equal in the two runs.** With the reshare
shift `frontShift` after the masks, the value `u_i` of each honest operator whose filled term the
coalition holds is equal in the two runs, and so is each reshare draw of a known term. -/
private theorem frontLocals_reshareU (R : Run C P) {σ : Type}
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ : ℕ)
    (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (hash : xL.2.1 = xR.2.1) (freshL : FreshFrom R ρ xL.2) (freshR : FreshFrom R ρ xR.2)
    (window : R.window ρ) (window' : R.window (ρ + 1))
    (keysL : ∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      a.1.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ a.2.2.label = ρ)
    (keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      b.1.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ b.2.2.label = ρ)
    (δ₁ : KeyName C → ℕ → E) (hδ₁ : ∀ n, ¬ Hidden R.D n → δ₁ n = fun _ => 0)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (hε : ∀ mL mR g, ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), ε mL mR T g = 0) :
    Transports 0 (FrontMid K R xL xR ρ δ₁ ε)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
          (xL.1.2 i).map (frontLoc (hiddenHash real R.D) K))) :
          StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E × PrssOutput C E))).run
        xL.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
          (xR.1.2 i).map (frontLoc (hiddenHash real R.D) K))) :
          StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E × PrssOutput C E))).run
        xR.2) := by
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (frontLocals_shiftAfter K real R xL xR ρ live hash freshL freshR window window' keysL keysR δ₁ hδ₁
      (frontShiftWith K R ε xL.1.2 xR.1.2) fun mL mR n hn => frontShiftWith_known K R ε _ _ _ _ n hn)
  rintro x y ⟨hnone, hshift, inv⟩
  unfold FrontMid
  refine ⟨hnone, fun i a b rL rR hi ha hb hL hR => ?_, inv⟩
  obtain ⟨s₁, s₂⟩ := hshift i rL rR hi hL hR
  have hT := s₂.1
  have hP := s₂.2
  have eL : frontEntries xL.1.2 (fun j => (x.1 j).map Prod.fst) i = some (a, rL.1) := by
    simp only [frontEntries, ha, hL, Option.map_some, Option.bind_some]
  have eR : frontEntries xR.1.2 (fun j => (y.1 j).map Prod.fst) i = some (b, rR.1) := by
    simp only [frontEntries, hb, hR, Option.map_some, Option.bind_some]
  have sa : a.1.ctx.self = i := by rw [(keysL i a hi ha).1]; rfl
  refine ⟨s₁, fun hK g hg => ?_, fun T hT' g hg => ?_, s₂⟩
  · let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
    rw [reshareU_add_lackedShift K R (shiftTerm R) (ε (fun j => (x.1 j).map Prod.fst)
      (fun j => (y.1 j).map Prod.fst)) (frontShift K R xL.1.2 xR.1.2 (fun j => (x.1 j).map Prod.fst)
      (fun j => (y.1 j).map Prod.fst)) a.1.ctx _ rL.2 rR.2 g (hε _ _ g) (sa ▸ hK)
      (fun T => by rw [sa]; exact hT T g hg) (fun j h => by subst sa; exact hP j h g hg)]
    unfold frontShift at *
    refine reshareU_shift K R (frontEntries xL.1.2 (fun j => (x.1 j).map Prod.fst))
      (frontEntries xR.1.2 (fun j => (y.1 j).map Prod.fst)) (fun z => z.1.1.ctx)
      (fun z => frontValues K z.1 z.2.1) i (a, rL.1) (b, rR.1) _ rR.2 eL eR
      sa (by rw [(keysR i b hi hb).1]; rfl) hi hK g
      (fun T => by simp only [sa]) (fun j h => by simp only [sa, dite_eq_right h])
  · rw [hT T g hg, frontShiftWith_known K R _ _ _ _ _ (.term T) (fun hid => hid hT')]
    simp

/-- In one run, the honest holders of a hidden term draw the same reshare elements in the first
round of the front, because they read the same stream inputs. -/
private theorem frontHolders_agree (R : Run C P) (seeds : C.Term → Seed) (pairs : C.Pair → Seed) (ρ : ℕ)
    (st : C.Party → Option (HeadEntry C P E)) (w : World hs C)
    (keys : ∀ i b, i ∉ R.D.1 → st i = some b →
      b.1.ctx = contextOf i (keysOn R.param seeds pairs i) ∧ b.2.2.label = ρ)
    (x : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (hx : x ∈ support ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
      (st i).map (frontLoc (hiddenHash real R.D) K))) :
        StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E × PrssOutput C E))).run w)) :
    ReshareAgree K R 2 fun i => (x.1 i).map Prod.snd := by
  have hall := (sequenceFin_record
    (fun (l : C.Party) (o : Option (PrssOutput C E × PrssOutput C E)) (w' : World hs C) =>
      l ∉ R.D.1 → ∀ rz, o = some rz → ∀ T, l ∈ C.holders T → Hidden R.D (.term T) →
        ∀ g < 2, ∀ b : Fin elementBits,
          w'.2 (cell (.term T) (seeds T) (ρ + 1) (elementBits * g + b) 0) =
            some (K.encode (rz.2.1 T g) b))
    (fun l o w' w'' hq hw hl rz ho T hT hid g hg b => cached_mono hw (hq hl rz ho T hT hid g hg b))
    _ (fun l w' z' hz' => ?_) w x hx).1
  · intro i j ri rj hi hj hri hrj T hid _ hiT hjT g hg
    obtain ⟨zi, hzi, rfl⟩ := Option.map_eq_some_iff.1 hri
    obtain ⟨zj, hzj, rfl⟩ := Option.map_eq_some_iff.1 hrj
    refine K.encode.injective (funext fun b => Option.some.inj ?_)
    rw [← hall i hi zi hzi T hiT hid g hg b, hall j hj zj hzj T hjT hid g hg b]
  · unfold roundLocal at hz'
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
        obtain ⟨ca, la⟩ := keys l a hl ha
        simp only [ha, Option.map_some, worldRoles, StateT.run_map, support_map, Set.mem_image,
          frontLoc, ca, la, simulateQ_bind, simulateQ_map, StateT.run_bind, support_bind,
          Set.mem_iUnion] at hz'
        obtain ⟨r, ⟨p, hp, hr⟩, rfl⟩ := hz'
        obtain ⟨q, hq, rfl⟩ := hr
        have h₁ := checkDraws_record real K R.D seeds pairs l 1 2 ρ w' p hp
        have h₂ := checkDraws_record real K R.D seeds pairs l 0 2 (ρ + 1) p.2 q hq
        refine ⟨fun _ rz ho => ?_, h₁.2.trans h₂.2⟩
        obtain rfl : (p.1, q.1) = rz := Option.some.inj ho
        exact h₂.1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The messages of the last reshare of the front from an honest operator `i` to a corrupt operator
are equal in the two runs when the values `u_i` of a known filled term are equal. -/
private theorem frontOut_eq (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (D : Coalition C)
    (a b : HeadEntry C P E) (rL rR : PrssOutput C E × PrssOutput C E) (i c : C.Party)
    (hc : c ∈ D.1) (sa : a.1.ctx.self = i) (sb : b.1.ctx.self = i)
    (hu : KnownTo D.1 (K.filled i) → ∀ g < 2,
      reshareU K a.1.ctx (frontValues K a rL.1.1) rL.2 g =
        reshareU K b.1.ctx (frontValues K b rR.1.1) rR.2 g) :
    frontOut hash K a rL c = frontOut hash K b rR c := by
  unfold frontOut reshareOut
  rw [sa, sb]
  by_cases hci : c ≠ i ∧ c ∈ C.holders (K.filled i)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hci), ite_eq_left_of_eq_true _ _ (eq_true hci)]
    congr 2
    unfold vector
    exact List.map_congr_left fun g hg => hu ⟨c, hc, hci.2⟩ g (List.mem_range.1 hg)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hci), ite_eq_right_of_eq_false _ _ (eq_false hci)]

/-- The last step of the first round of the front, with no oracle call. -/
def frontG (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (x : HeadEntry C P E)
    (p : PrssOutput C E × PrssOutput C E) (inbox : Mail C E) :
    Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C) :=
  some (x, (p.1.1, reshareZ hash K x.1.ctx (frontValues K x p.1.1) 2 p.2 inbox),
    reshareRun hash K x.1.ctx 2 (reshareZ hash K x.1.ctx (frontValues K x p.1.1) 2 p.2 inbox)
      ({ x.2.2 with label := x.2.2.label + 1 } : RunState C))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `FrontMid`, the messages of the first round of the front to the coalition are equal in
the two runs. -/
private theorem frontMessages_eq (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (R : Run C P)
    {σ : Type} (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ : ℕ)
    (δ₁ : KeyName C → ℕ → E) (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (selfL : ∀ i a, xL.1.2 i = some a → a.1.ctx.self = i)
    (selfR : ∀ i b, xR.1.2 i = some b → b.1.ctx.self = i)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (mid : FrontMid K R xL xR ρ δ₁ ε x y) :
    roundMessages R.D (frontLoc hash K) (frontOut hash K)
        (fun e p inbox => pure (frontG K hash e p inbox)) xL.1.2 x.1 =
      roundMessages R.D (frontLoc hash K) (frontOut hash K)
        (fun e p inbox => pure (frontG K hash e p inbox)) xR.1.2 y.1 := by
  funext c i
  unfold roundMessages
  by_cases h : c ∈ R.D.1 ∧ i ∉ R.D.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    obtain ⟨hx, hy⟩ := mid.1 i
    cases hr : x.1 i with
    | none => rw [hy.2 hr]; rfl
    | some rL =>
      obtain ⟨rR, hrR⟩ := Option.ne_none_iff_exists'.1 fun e => by
        rw [hy.1 e] at hr; cases hr
      rw [hrR]
      have hl : xL.1.2 i ≠ none := fun e => by
        rw [hx.2 (Or.inr e)] at hr; cases hr
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
      have hlive := live i
      rw [ha] at hlive
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
      show (cutRound _ _ _ xL.1.2).2.1 i rL c = (cutRound _ _ _ xR.1.2).2.1 i rR c
      simp only [cutRound, ha, hb]
      exact frontOut_eq K hash R.D a b rL rR i c h.1 (selfL i a ha) (selfR i b hb)
        (mid.2.1 i a b rL rR h.2 ha hb hr hrR).2.1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **The first round of the front.** The phase of the first round of the front couples the local
steps by `FrontMid`, with the agreement of the holders in each run, and then runs the network
round with equal messages to the coalition, with error `0`. -/
private theorem frontRound_transports (R : Run C P) (net₀ : NetAdversary hs C E)
    (xL xR : (net₀.State × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ : ℕ)
    (adversary : xL.1.1 = xR.1.1) (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (hash : xL.2.1 = xR.2.1) (freshL : FreshFrom R ρ xL.2) (freshR : FreshFrom R ρ xR.2)
    (window : R.window ρ) (window' : R.window (ρ + 1))
    (keysL : ∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      a.1.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ a.2.2.label = ρ)
    (keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      b.1.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ b.2.2.label = ρ)
    (selfL : ∀ i a, xL.1.2 i = some a → a.1.ctx.self = i)
    (selfR : ∀ i b, xR.1.2 i = some b → b.1.ctx.self = i)
    (δ₁ : KeyName C → ℕ → E) (hδ₁ : ∀ n, ¬ Hidden R.D n → δ₁ n = fun _ => 0)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (hε : ∀ mL mR g, ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), ε mL mR T g = 0) :
    Transports 0
      (fun a b => ∃ x y, FrontMid K R xL xR ρ δ₁ ε x y ∧
        ReshareAgree K R 2 (fun i => (x.1 i).map Prod.snd) ∧
        ReshareAgree K R 2 (fun i => (y.1 i).map Prod.snd) ∧
        (((∀ i, i ∉ R.D.1 → x.1 i = none) ∧ a = ((xL.1.1, fun _ => none), x.2) ∧
            b = ((xL.1.1, fun _ => none), y.2)) ∨
          ∃ state' sent h', x.2.1 ≤ h' ∧
            a = ((state', roundState R.D (frontLoc (hiddenHash real R.D) K)
              (frontOut (hiddenHash real R.D) K) (frontG K (hiddenHash real R.D)) xL.1.2 x.1 sent),
              (h', x.2.2)) ∧
            b = ((state', roundState R.D (frontLoc (hiddenHash real R.D) K)
              (frontOut (hiddenHash real R.D) K) (frontG K (hiddenHash real R.D)) xR.1.2 y.1 sent),
              (h', y.2.2))))
      (cutPhase R.D (liftNet net₀) 1 (frontReshareAt (hiddenHash real R.D) K) xL)
      (cutPhase R.D (liftNet net₀) 1 (frontReshareAt (hiddenHash real R.D) K) xR) := by
  have hx : ∀ e : HeadEntry C P E, frontReshareAt (hiddenHash real R.D) K e =
      oneRound (frontLoc (hiddenHash real R.D) K e) (frontOut (hiddenHash real R.D) K e)
        (fun p inbox => pure (frontG K (hiddenHash real R.D) e p inbox)) := fun e =>
    frontReshareAt_eq (hiddenHash real R.D) K e
  rw [cutPhase_oneRound R.D (liftNet net₀) 0 _ _ _ _ hx xL,
    cutPhase_oneRound R.D (liftNet net₀) 0 _ _ _ _ hx xR, ← adversary, ← zero_add (0 : ℝ≥0∞)]
  refine transports_bind_run
    (transports_support
      (frontLocals_reshareU K real R xL xR ρ live hash freshL freshR window window' keysL keysR δ₁ hδ₁ ε hε)
      (fun x => ReshareAgree K R 2 fun i => (x.1 i).map Prod.snd)
      (fun y => ReshareAgree K R 2 fun i => (y.1 i).map Prod.snd)
      (fun x hx => frontHolders_agree K real R R.dealing.seed R.dealing.pair ρ xL.1.2 xL.2 keysL x hx)
      (fun y hy => frontHolders_agree K real R R.emuSeeds R.emuPairs ρ xR.1.2 xR.2 keysR y hy))
    fun x y ⟨mid, agreeL, agreeR⟩ => ?_
  exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b h => ⟨x, y, mid, agreeL, agreeR, h⟩)
    (roundRest_transports R.D net₀ (frontLoc (hiddenHash real R.D) K)
      (frontOut (hiddenHash real R.D) K) (frontG K (hiddenHash real R.D)) xL.1.1 xL.1.2 xR.1.2
      x.1 y.1 x.2 y.2
      ⟨fun h i hi => ((mid.1 i).2).2 (h i hi), fun h i hi => ((mid.1 i).2).1 (h i hi)⟩
      (frontMessages_eq K (hiddenHash real R.D) R xL xR ρ δ₁ ε live selfL selfR x y mid)
      mid.2.2.hash)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The state after the first round of the front is the state after a reshare round of the entries
`frontEntries` (the entry and the masks), with the reshare draws as results. So the lemmas of the
reshare round apply to the front. -/
theorem frontRoundState_eq (R : Run C P) (st : C.Party → Option (HeadEntry C P E))
    (xs : C.Party → Option (PrssOutput C E × PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) :
    roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
        (frontG K (hiddenHash real R.D)) st xs sent j =
      roundState R.D (reshareLoc K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
          (fun e => e.1.2.2.label + 1) 2)
        (reshareMsg K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
          (fun e => frontValues K e.1 e.2.1) 2)
        (fun e r inbox => frontG K (hiddenHash real R.D) e.1 (e.2, r) inbox)
        (frontEntries st fun k => (xs k).map Prod.fst) (fun k => (xs k).map Prod.snd) sent j := by
  have steps : (fun k => roundStep ((cutRound (frontLoc (hiddenHash real R.D) K)
      (frontOut (hiddenHash real R.D) K)
      (fun s r inbox => pure (frontG K (hiddenHash real R.D) s r inbox)) st).2.1 k)
      ((cutRound (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
        (fun s r inbox => pure (frontG K (hiddenHash real R.D) s r inbox)) st).2.2 k) (xs k)) =
      fun k => roundStep ((cutRound (reshareLoc K R real
          (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx) (fun e => e.1.2.2.label + 1) 2)
        (reshareMsg K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
          (fun e => frontValues K e.1 e.2.1) 2)
        (fun s r inbox => pure (frontG K (hiddenHash real R.D) s.1 (s.2, r) inbox))
        (frontEntries st fun k => (xs k).map Prod.fst)).2.1 k)
        ((cutRound (reshareLoc K R real
          (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx) (fun e => e.1.2.2.label + 1) 2)
        (reshareMsg K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
          (fun e => frontValues K e.1 e.2.1) 2)
        (fun s r inbox => pure (frontG K (hiddenHash real R.D) s.1 (s.2, r) inbox))
        (frontEntries st fun k => (xs k).map Prod.fst)).2.2 k) ((xs k).map Prod.snd) := by
    funext k
    cases hx : xs k with
    | none => rfl
    | some p =>
      cases hs : st k with
      | none => simp [cutRound, frontEntries, hs, hx, roundStep]
      | some a => simp [cutRound, frontEntries, hs, hx, roundStep, frontOut, reshareMsg]
  unfold roundState
  rw [steps]
  cases hx : xs j with
  | none => simp [hx]
  | some p =>
    cases hs : st j with
    | none => simp [frontEntries, hs, hx]
    | some a => simp [frontEntries, hs, hx]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `FrontMid` and the agreement of the holders in each run give `ReshareMid` of the reshare round
of the entries `frontEntries`, with the worlds after the draws as the start worlds. -/
theorem frontReshareMid (R : Run C P) {σ : Type}
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ ρ' : ℕ)
    (δ₁ : KeyName C → ℕ → E) (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (mid : FrontMid K R xL xR ρ δ₁ ε x y)
    (agreeL : ReshareAgree K R 2 fun i => (x.1 i).map Prod.snd)
    (agreeR : ReshareAgree K R 2 fun i => (y.1 i).map Prod.snd) :
    ReshareMid K R (frontEntries xL.1.2 fun k => (x.1 k).map Prod.fst)
      (frontEntries xR.1.2 fun k => (y.1 k).map Prod.fst)
      (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx) (fun e => frontValues K e.1 e.2.1) 2 ρ'
      x.2 y.2 ((fun k => (x.1 k).map Prod.snd), x.2) ((fun k => (y.1 k).map Prod.snd), y.2) := by
  have entries : ∀ (st : C.Party → Option (HeadEntry C P E))
      (xs : C.Party → Option (PrssOutput C E × PrssOutput C E)) i,
      frontEntries st (fun k => (xs k).map Prod.fst) i = none ↔ st i = none ∨ xs i = none :=
    fun st xs i => by
      unfold frontEntries
      cases st i with
      | none => simp
      | some a => cases h₂ : xs i <;> simp [h₂]
  refine ⟨fun i => ⟨?_, ?_⟩, fun i a' b' rL rR ha hb hrL hrR => ?_, agreeL, agreeR,
    mid.2.2.hash, le_rfl, le_rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  · have h1 := (mid.1 i).1
    rw [Option.map_eq_none_iff, entries]
    constructor
    · intro h
      exact (h1.1 h).elim Or.inl fun h' => Or.inr (Or.inl h')
    · rintro (hD | hn | hn)
      · exact h1.2 (Or.inl hD)
      · exact h1.2 (Or.inr hn)
      · exact hn
  · rw [Option.map_eq_none_iff, Option.map_eq_none_iff]
    exact (mid.1 i).2
  · obtain ⟨a, ha₁, ha₂⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ha₂
    obtain ⟨b, hb₁, hb₂⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.1 hb₂
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hrL
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 hrR
    have hi : i ∉ R.D.1 := fun hD => by
      rw [(mid.1 i).1.2 (Or.inl hD)] at hz
      cases hz
    simp only [hz, Option.map_some] at hw
    simp only [hz', Option.map_some] at hw'
    obtain rfl := Option.some.inj hw
    obtain rfl := Option.some.inj hw'
    obtain ⟨-, hu, hk, -⟩ := mid.2.1 i a b z z' hi ha₁ hb₁ hz hz'
    exact ⟨hu, hk⟩

/-- A frame at the label `label` is a frame at `label + 1` for the run states with the next label.
The first round of the front moves the label two times. -/
private theorem CheckFrame.relabel {pre : Program P} {s : Sym} {R : Run C P} {σ ρ₀ : Type}
    {st₀ : ρ₀ → ExecState C P} {run₀ : ρ₀ → RunState C} {label bound : ℕ}
    {cL₀ cR₀ : Cut C P (World hs C) σ} {xL xR : (σ × (C.Party → Option ρ₀)) × World hs C}
    (frame : CheckFrame real R pre s st₀ run₀ label bound cL₀ cR₀ xL xR) :
    CheckFrame real R pre s st₀ (fun e => ({ run₀ e with label := (run₀ e).label + 1 } : RunState C))
      (label + 1) bound cL₀ cR₀ xL xR := by
  obtain ⟨before, growsL, growsR, stateL, stateR, adversary, live, hash, freshL, freshR, runL, runR,
    knownViews, lackedViewsL, lackedViewsR, views⟩ := frame
  exact ⟨before, growsL, growsR, stateL, stateR, adversary, live, hash,
    fun z hz hw => Nat.lt_succ_of_lt (freshL z hz hw), fun z hz hw => Nat.lt_succ_of_lt (freshR z hz hw),
    fun i e he => ⟨congrArg (· + 1) (runL i e he).1, (runL i e he).2⟩,
    fun i e he => ⟨congrArg (· + 1) (runR i e he).1, (runR i e he).2⟩,
    knownViews, lackedViewsL, lackedViewsR, views⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A live entry of the front has a live state and drawn masks. -/
theorem frontEntries_some {st : C.Party → Option (HeadEntry C P E)}
    {m : C.Party → Option (PrssOutput C E)} {i : C.Party} {e : HeadEntry C P E × PrssOutput C E}
    (h : frontEntries st m i = some e) : st i = some e.1 ∧ m i = some e.2 := by
  unfold frontEntries at h
  cases hs : st i with
  | none => simp [hs] at h
  | some a =>
    cases hm : m i with
    | none => simp [hs, hm] at h
    | some w =>
      simp only [hs, hm, Option.bind_some, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `FrontMid`, the same honest operators have entries of the front in the two runs. -/
theorem frontEntries_live (R : Run C P) {σ : Type}
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C) (ρ : ℕ)
    (δ₁ : KeyName C → ℕ → E) (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome) (mid : FrontMid K R xL xR ρ δ₁ ε x y) (i : C.Party) :
    (frontEntries xL.1.2 (fun k => (x.1 k).map Prod.fst) i).isSome =
      (frontEntries xR.1.2 (fun k => (y.1 k).map Prod.fst) i).isSome := by
  have hl := live i
  obtain ⟨h₁, h₂⟩ := mid.1 i
  unfold frontEntries
  cases hxL : xL.1.2 i <;> cases hxR : xR.1.2 i <;> rw [hxL, hxR] at hl
  · rfl
  · cases hl
  · cases hl
  · cases hx : x.1 i <;> cases hy : y.1 i <;> simp [hx, hy] at h₂ ⊢

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A live entry after the first round of the front, read as a reshare round, keeps the head
entry, and its shares and run state are those of the reshare. -/
theorem frontReshareState_some (R : Run C P) (sent : C.Party → C.Party → Option (Msg E))
    (st : C.Party → Option (HeadEntry C P E × PrssOutput C E)) (rs : C.Party → Option (PrssOutput C E))
    (i : C.Party) (e' : HeadEntry C P E × (Shares C E × Shares C E) × RunState C)
    (h : roundState R.D (reshareLoc K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
        (fun e => e.1.2.2.label + 1) 2)
      (reshareMsg K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
        (fun e => frontValues K e.1 e.2.1) 2)
      (fun e r inbox => frontG K (hiddenHash real R.D) e.1 (e.2, r) inbox) st rs sent i = some e') :
    ∃ e r, st i = some e ∧ rs i = some r ∧ i ∉ R.D.1 ∧
      (∀ k, Msg.isAbort (reshareInbox K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
        (fun e => e.1.2.2.label + 1) (fun e => frontValues K e.1 e.2.1) 2
        (fun e r inbox => frontG K (hiddenHash real R.D) e.1 (e.2, r) inbox) st rs sent i k) = false) ∧
      e'.1 = e.1 ∧
      e'.2.1.2 = reshareZ (hiddenHash real R.D) K e.1.1.ctx (frontValues K e.1 e.2.1) 2 r
        (reshareInbox K R real (fun e : HeadEntry C P E × PrssOutput C E => e.1.1.ctx)
          (fun e => e.1.2.2.label + 1) (fun e => frontValues K e.1 e.2.1) 2
          (fun e r inbox => frontG K (hiddenHash real R.D) e.1 (e.2, r) inbox) st rs sent i) ∧
      e'.2.2 = reshareRun (hiddenHash real R.D) K e.1.1.ctx 2 e'.2.1.2
        ({ e.1.2.2 with label := e.1.2.2.label + 1 } : RunState C) ∧
      e'.2.1.1 = e.2.1 := by
  obtain ⟨e, r, he, hr, hi, ab, hp⟩ := reshareState_some K R real _ _ _ 2 _ st rs sent i e' h
  obtain rfl := (Option.some.inj hp).symm
  exact ⟨e, r, he, hr, hi, ab, rfl, rfl, rfl, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A live entry after the first round of the front has the head entry and the mask draws of its
operator. -/
theorem frontRoundState_link (R : Run C P) (st : C.Party → Option (HeadEntry C P E))
    (xs : C.Party → Option (PrssOutput C E × PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (i : C.Party)
    (ea : HeadEntry C P E × (Shares C E × Shares C E) × RunState C)
    (h : roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
      (frontG K (hiddenHash real R.D)) st xs sent i = some ea) :
    ∃ e p, st i = some e ∧ xs i = some p ∧ ea.1 = e ∧ ea.2.1.1 = p.1.1 := by
  rw [frontRoundState_eq K real R st xs sent i] at h
  obtain ⟨e, r, he, -, -, -, h1, -, -, h4⟩ := frontReshareState_some K real R sent _ _ i ea h
  obtain ⟨hxe, hm⟩ := frontEntries_some he
  obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 hm
  exact ⟨e.1, p, hxe, hp, h1, by rw [h4, ← hpe]⟩

/-- Treating the mask entries as reshare entries shows that the front round preserves the check
frame and records the reshare views. The mask and reshare draws each advance the label. -/
private theorem frontFrame_next {pre : Program P} {s : Sym} (R : Run C P) {σ : Type} {ρ bound : ℕ}
    {cL₀ cR₀ : Cut C P (World hs C) σ}
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C)
    (frame : CheckFrame real R pre s (·.1) (·.2.2) ρ bound cL₀ cR₀ xL xR)
    (δ₁ : KeyName C → ℕ → E) (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (mid : FrontMid K R xL xR ρ δ₁ ε x y)
    (agreeL : ReshareAgree K R 2 fun i => (x.1 i).map Prod.snd)
    (agreeR : ReshareAgree K R 2 fun i => (y.1 i).map Prod.snd)
    (state' : σ) (sent : C.Party → C.Party → Option (Msg E)) (h' : hs.QueryCache)
    (hle : x.2.1 ≤ h') :
    CheckFrame real R pre s (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1)
      (fun e => e.2.2) (ρ + 2) (bound + 2 * elementBits) cL₀ cR₀
      ((state', roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
        (frontG K (hiddenHash real R.D)) xL.1.2 x.1 sent), (h', x.2.2))
      ((state', roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
        (frontG K (hiddenHash real R.D)) xR.1.2 y.1 sent), (h', y.2.2)) := by
  set H := hiddenHash real R.D
  rw [show roundState R.D (frontLoc H K) (frontOut H K) (frontG K H) xL.1.2 x.1 sent = _ from
      funext (frontRoundState_eq K real R xL.1.2 x.1 sent),
    show roundState R.D (frontLoc H K) (frontOut H K) (frontG K H) xR.1.2 y.1 sent = _ from
      funext (frontRoundState_eq K real R xR.1.2 y.1 sent)]
  have m := frontReshareMid K R xL xR ρ (ρ + 1) δ₁ ε x y mid agreeL agreeR
  have grows : ∀ (c w : World hs C), c ≤ w → w.1 ≤ h' → c ≤ (h', w.2) := fun c w hcw hw =>
    Prod.le_def.2 ⟨(Prod.le_def.1 hcw).1.trans hw, (Prod.le_def.1 hcw).2⟩
  have fresh : ∀ (w₀ w : World hs C), FreshFrom R ρ w₀ →
      (∀ z, (w.2 z).isSome → (w₀.2 z).isSome ∨ z.2.1 = ρ ∨ z.2.1 = ρ + 1) →
      FreshFrom R (ρ + 2) (h', w.2) := fun w₀ w f new z hz hw => by
    rcases new z hz with h | h | h
    · exact (f z h hw).trans (by omega)
    · omega
    · omega
  have entryL : ∀ i e, frontEntries xL.1.2 (fun k => (x.1 k).map Prod.fst) i = some e →
      xL.1.2 i = some e.1 := fun i e h => (frontEntries_some h).1
  have entryR : ∀ i e, frontEntries xR.1.2 (fun k => (y.1 k).map Prod.fst) i = some e →
      xR.1.2 i = some e.1 := fun i e h => (frontEntries_some h).1
  have selfL : ∀ i (e : HeadEntry C P E × PrssOutput C E),
      frontEntries xL.1.2 (fun k => (x.1 k).map Prod.fst) i = some e → e.1.1.ctx.self = i :=
    fun i e h => by
      rw [(frame.before.scheduleL i e.1.1 (frame.stateL i e.1 (entryL i e h))).1]
      rfl
  have selfR : ∀ i (e : HeadEntry C P E × PrssOutput C E),
      frontEntries xR.1.2 (fun k => (y.1 k).map Prod.fst) i = some e → e.1.1.ctx.self = i :=
    fun i e h => by
      rw [(frame.before.scheduleR i e.1.1 (frame.stateR i e.1 (entryR i e h))).1]
      rfl
  have live := frontEntries_live K R xL xR ρ δ₁ ε x y frame.live mid
  have shapeL := frontReshareState_some K real R sent
    (frontEntries xL.1.2 fun k => (x.1 k).map Prod.fst) (fun k => (x.1 k).map Prod.snd)
  have shapeR := frontReshareState_some K real R sent
    (frontEntries xR.1.2 fun k => (y.1 k).map Prod.fst) (fun k => (y.1 k).map Prod.snd)
  have hrsL : ∀ k r, (x.1 k).map Prod.snd = some r →
      ∃ a, frontEntries xL.1.2 (fun k => (x.1 k).map Prod.fst) k = some a := fun k r hr => by
    obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 hr
    cases ha : xL.1.2 k with
    | none => rw [(mid.1 k).1.2 (Or.inr ha)] at hz; cases hz
    | some a => exact ⟨(a, z.1), by simp [frontEntries, ha, hz]⟩
  have hrsR : ∀ k r, (y.1 k).map Prod.snd = some r →
      ∃ b, frontEntries xR.1.2 (fun k => (y.1 k).map Prod.fst) k = some b := fun k r hr => by
    obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 hr
    have hx : x.1 k ≠ none := fun e => by rw [(mid.1 k).2.2 e] at hz; cases hz
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨a, ha⟩ := hrsL k z'.2 (by rw [hz']; rfl)
    have hl := live k
    rw [ha] at hl
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hl.symm
    exact ⟨b, hb⟩
  refine reshareFrame_next K R real (ρ + 2) (bound + 2 * elementBits) 2
    (frame.relabel real) _ _ (fun e => e.2.1.2) rfl (by omega) rfl
    (reshareState_live K R real _ _ _ _ _ 2 (ρ + 1) _ x.2 y.2 live _ _ m sent (fun _ _ _ => rfl))
    rfl (grows xL.2 x.2 mid.2.2.leL hle) (grows xR.2 y.2 mid.2.2.leR (mid.2.2.hash ▸ hle))
    (fresh xL.2 x.2 frame.freshL mid.2.2.newL) (fresh xR.2 y.2 frame.freshR mid.2.2.newR)
    (fun i e' h => ?_) (fun i e' h => ?_) ?_ ?_ ?_
  · obtain ⟨e, -, he, -, -, -, h1, -, h3, -⟩ := shapeL i e' h
    exact ⟨e.1, entryL i e he, by rw [h1], h3⟩
  · obtain ⟨e, -, he, -, -, -, h1, -, h3, -⟩ := shapeR i e' h
    exact ⟨e.1, entryR i e he, by rw [h1], h3⟩
  · intro i a b ha hb T hT _ k hk
    obtain ⟨ea, ra, hea, hra, -, -, -, ha2, -⟩ := shapeL i a ha
    obtain ⟨eb, rb, heb, hrb, -, -, -, hb2, -⟩ := shapeR i b hb
    rw [ha2, hb2]
    exact reshareZ_known K R real _ _ _ _ _ 2 (ρ + 1) _ x.2 y.2 selfL selfR live _ _ m sent i ea eb
      ra rb hea heb hra hrb T hT k hk
  · intro i i' a b ha hb T hT hi hi' k hk
    obtain ⟨ea, ra, hea, hra, hiD, ab, -, ha2, -⟩ := shapeL i a ha
    obtain ⟨eb, rb, heb, hrb, hiD', ab', -, hb2, -⟩ := shapeL i' b hb
    rw [ha2, hb2]
    exact reshareZ_lacked K R real _ _ _ _ 2 _ selfL _ hrsL agreeL sent i i' ea eb ra rb
      hea heb hra hrb hiD hiD' ab ab' T hT hi hi' k hk
  · intro i i' a b ha hb T hT hi hi' k hk
    obtain ⟨ea, ra, hea, hra, hiD, ab, -, ha2, -⟩ := shapeR i a ha
    obtain ⟨eb, rb, heb, hrb, hiD', ab', -, hb2, -⟩ := shapeR i' b hb
    rw [ha2, hb2]
    exact reshareZ_lacked K R real _ _ _ _ 2 _ selfR _ hrsR agreeR sent i i' ea eb ra rb
      hea heb hra hrb hiD hiD' ab ab' T hT hi hi' k hk

/-- Even when every entry stops, the frame holds at the label after the mask and reshare draws. -/
private theorem frontFrame_dead {pre : Program P} {s : Sym} (R : Run C P) {σ : Type} {ρ bound : ℕ}
    {cL₀ cR₀ : Cut C P (World hs C) σ}
    (xL xR : (σ × (C.Party → Option (HeadEntry C P E))) × World hs C)
    (frame : CheckFrame real R pre s (·.1) (·.2.2) ρ bound cL₀ cR₀ xL xR)
    (δ₁ : KeyName C → ℕ → E) (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (x y : (C.Party → Option (PrssOutput C E × PrssOutput C E)) × World hs C)
    (mid : FrontMid K R xL xR ρ δ₁ ε x y) :
    CheckFrame real R pre s (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1)
      (fun e => e.2.2) (ρ + 2) (bound + 2 * elementBits) cL₀ cR₀
      ((xL.1.1, fun _ => none), x.2) ((xL.1.1, fun _ => none), y.2) := by
  have fresh : ∀ (w₀ w : World hs C), FreshFrom R ρ w₀ →
      (∀ z, (w.2 z).isSome → (w₀.2 z).isSome ∨ z.2.1 = ρ ∨ z.2.1 = ρ + 1) →
      FreshFrom R (ρ + 2) w := fun w₀ w f new z hz hw => by
    rcases new z hz with h | h | h
    · exact (f z h hw).trans (by omega)
    · omega
    · omega
  exact reshareFrame_next K R real (ρ + 2) (bound + 2 * elementBits) 2 (frame.relabel real) _ _
    (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.2.1.2) rfl le_rfl rfl
    (fun _ => rfl) mid.2.2.hash mid.2.2.leL mid.2.2.leR
    (fresh xL.2 x.2 frame.freshL mid.2.2.newL) (fresh xR.2 y.2 frame.freshR mid.2.2.newR)
    (fun i e h => by simp at h) (fun i e h => by simp at h)
    (fun i a b h => by simp at h) (fun i i' a b h => by simp at h) (fun i i' a b h => by simp at h)

/-- The first round preserves the frame in the coupling of `frontRound_transports`. The mask and
reshare draws advance the label. -/
theorem frontRound_frame {pre : Program P} {s : Sym} (R : Run C P) (net₀ : NetAdversary hs C E)
    {ρ bound : ℕ} {cL₀ cR₀ : Cut C P (World hs C) net₀.State}
    (xL xR : (net₀.State × (C.Party → Option (HeadEntry C P E))) × World hs C)
    (frame : CheckFrame real R pre s (·.1) (·.2.2) ρ bound cL₀ cR₀ xL xR)
    (window : R.window ρ) (window' : R.window (ρ + 1))
    (keysL : ∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      a.1.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ a.2.2.label = ρ)
    (keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      b.1.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ b.2.2.label = ρ)
    (δ₁ : KeyName C → ℕ → E) (hδ₁ : ∀ n, ¬ Hidden R.D n → δ₁ n = fun _ => 0)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (hε : ∀ mL mR g, ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), ε mL mR T g = 0) :
    Transports 0
      (fun a b => (∃ x y, FrontMid K R xL xR ρ δ₁ ε x y ∧
          (∀ i ea, a.1.2 i = some ea → ∃ e p, xL.1.2 i = some e ∧ x.1 i = some p ∧ ea.1 = e ∧
            ea.2.1.1 = p.1.1) ∧
          (∀ i eb, b.1.2 i = some eb → ∃ e p, xR.1.2 i = some e ∧ y.1 i = some p ∧ eb.1 = e ∧
            eb.2.1.1 = p.1.1) ∧
          ReshareAgree K R 2 (fun i => (x.1 i).map Prod.snd) ∧
          ReshareAgree K R 2 (fun i => (y.1 i).map Prod.snd) ∧
          ∃ sent, (∀ i ea, a.1.2 i = some ea →
              roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
              (frontG K (hiddenHash real R.D)) xL.1.2 x.1 sent i = some ea) ∧
            ∀ i eb, b.1.2 i = some eb →
              roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
              (frontG K (hiddenHash real R.D)) xR.1.2 y.1 sent i = some eb) ∧
        CheckFrame real R pre s
          (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1)
          (fun e => e.2.2) (ρ + 2) (bound + 2 * elementBits) cL₀ cR₀ a b)
      (cutPhase R.D (liftNet net₀) 1 (frontReshareAt (hiddenHash real R.D) K) xL)
      (cutPhase R.D (liftNet net₀) 1 (frontReshareAt (hiddenHash real R.D) K) xR) := by
  have selfL : ∀ i a, xL.1.2 i = some a → a.1.ctx.self = i := fun i a h => by
    rw [(frame.before.scheduleL i a.1 (frame.stateL i a h)).1]
    rfl
  have selfR : ∀ i b, xR.1.2 i = some b → b.1.ctx.self = i := fun i b h => by
    rw [(frame.before.scheduleR i b.1 (frame.stateR i b h)).1]
    rfl
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b h => ?_)
    (frontRound_transports K real R net₀ xL xR ρ frame.adversary frame.live frame.hash frame.freshL
      frame.freshR window window' keysL keysR selfL selfR δ₁ hδ₁ ε hε)
  obtain ⟨x, y, mid, agreeL, agreeR, dead | ⟨state', sent, h', hle, rfl, rfl⟩⟩ := h
  · obtain ⟨-, rfl, rfl⟩ := dead
    exact ⟨⟨x, y, mid, fun i ea h => by simp at h, fun i eb h => by simp at h, agreeL, agreeR,
        fun _ _ => none, fun i ea h => by simp at h, fun i eb h => by simp at h⟩,
      frame.adversary ▸ frontFrame_dead K real R xL xR frame δ₁ ε x y mid⟩
  · exact ⟨⟨x, y, mid, frontRoundState_link K real R xL.1.2 x.1 sent,
        frontRoundState_link K real R xR.1.2 y.1 sent, agreeL, agreeR, sent, fun _ _ h => h,
        fun _ _ h => h⟩,
      frontFrame_next K real R xL xR frame δ₁ ε x y mid agreeL agreeR state' sent h' hle⟩

/-- The last step of the coin of the front, with no oracle call. -/
def frontCoinPost (_N : ℕ) (y : HeadEntry C P E × (Shares C E × Shares C E) × RunState C)
    (rz : PrssOutput C E) (inbox : Mail C E) : Option (FrontEntry C P E) :=
  if openShOk K y.1.1.ctx (conv K y.1.1.ctx rz.1) 1 inbox then
    (fun τ => some (y.1, ((conv K y.1.1.ctx y.2.1.1 0, conv K y.1.1.ctx y.2.1.1 1,
      conv K y.1.1.ctx y.2.1.2 0, conv K y.1.1.ctx y.2.1.2 1), τ),
      ({ y.2.2 with label := y.2.2.label + 1 } : RunState C)))
      (vector 1 (openShValue K y.1.1.ctx (conv K y.1.1.ctx rz.1) inbox))
  else none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A live entry after the coin of the front keeps the head entry, has the opened coin and the
next label. -/
private theorem frontCoinPost_some (N : ℕ) {y : HeadEntry C P E × (Shares C E × Shares C E) × RunState C}
    {rz : PrssOutput C E} {inbox : Mail C E} {e' : FrontEntry C P E}
    (h : frontCoinPost K N y rz inbox = some e') :
    e' = (y.1, ((conv K y.1.1.ctx y.2.1.1 0, conv K y.1.1.ctx y.2.1.1 1,
      conv K y.1.1.ctx y.2.1.2 0, conv K y.1.1.ctx y.2.1.2 1),
      vector 1 (openShValue K y.1.1.ctx (conv K y.1.1.ctx rz.1) inbox)),
      ({ y.2.2 with label := y.2.2.label + 1 } : RunState C)) := by
  unfold frontCoinPost at h
  split_ifs at h
  exact (Option.some.inj h).symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The coin of the front reads the context only through the operator. -/
private theorem frontCoinPost_self (N : ℕ) {a b : HeadEntry C P E × (Shares C E × Shares C E) × RunState C}
    (h : a.1.1.ctx.self = b.1.1.ctx.self) (rz : PrssOutput C E) (inbox : Mail C E) :
    (frontCoinPost K N a rz inbox).isSome = (frontCoinPost K N b rz inbox).isSome ∧
      vector 1 (openShValue K a.1.1.ctx (conv K a.1.1.ctx rz.1) inbox) =
        vector 1 (openShValue K b.1.1.ctx (conv K b.1.1.ctx rz.1) inbox) := by
  have e1 : conv K a.1.1.ctx rz.1 = conv K b.1.1.ctx rz.1 := by
    funext g
    simp only [conv, h]
  have e2 : openShShare (E := E) a.1.1.ctx = openShShare b.1.1.ctx := by
    funext v inbox j g
    unfold openShShare
    rw [h]
  have e3 : openShValue K a.1.1.ctx = openShValue K b.1.1.ctx := by
    funext v inbox g
    unfold openShValue
    rw [e2]
  have e4 : openShOk K a.1.1.ctx = openShOk K b.1.1.ctx := by
    funext v count inbox
    unfold openShOk
    rw [e2]
  refine ⟨?_, by rw [e1, e3]⟩
  unfold frontCoinPost
  rw [e1, e4]
  split_ifs <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A live entry after the coin round of the front keeps the head entry, has the opened coin and
the next label. -/
theorem frontCoinState_some (R : Run C P) (N : ℕ) (sent : C.Party → C.Party → Option (Msg E))
    (st : C.Party → Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C))
    (rs : C.Party → Option (PrssOutput C E)) (i : C.Party) (e' : FrontEntry C P E)
    (h : roundState R.D (coinLoc K R real
        (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
        (fun e => e.2.2.label) 1)
      (coinOut K (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
        1) (frontCoinPost K N) st rs sent i = some e') :
    ∃ e r, st i = some e ∧ rs i = some r ∧ e'.1 = e.1 ∧
      e'.2.1.2 = vector 1
        (openShValue K e.1.1.ctx (conv K e.1.1.ctx r.1)
          (coinInbox K R real
            (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
            (fun e => e.2.2.label) 1 (frontCoinPost K N) st rs sent i)) ∧
      e'.2.2 = ({ e.2.2 with label := e.2.2.label + 1 } : RunState C) ∧
      e'.2.1.1 = (conv K e.1.1.ctx e.2.1.1 0, conv K e.1.1.ctx e.2.1.1 1, conv K e.1.1.ctx e.2.1.2 0,
        conv K e.1.1.ctx e.2.1.2 1) := by
  obtain ⟨e, r, he, hr, hp⟩ := coinState_some K R real
    (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
    (fun e => e.2.2.label) 1 (frontCoinPost K N) st rs sent i e' h
  have he' := frontCoinPost_some K N hp
  refine ⟨e, r, he, hr, ?_, ?_, ?_, ?_⟩
  · rw [he']
  · rw [he']
  · rw [he']
  · rw [he']

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem vector_eq_of_lt {α : Type} (count : ℕ) (f g : ℕ → α) (h : ∀ m < count, f m = g m) :
    vector count f = vector count g := by
  unfold vector
  exact List.map_congr_left fun m hm => h m (List.mem_range.1 hm)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem frontCoinPost_ok (N : ℕ) {y : HeadEntry C P E × (Shares C E × Shares C E) × RunState C}
    {rz : PrssOutput C E} {inbox : Mail C E} {e' : FrontEntry C P E}
    (h : frontCoinPost K N y rz inbox = some e') :
    openShOk K y.1.1.ctx (conv K y.1.1.ctx rz.1) 1 inbox := by
  unfold frontCoinPost at h
  split_ifs at h with ok
  exact ok

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A live entry after the front coin round has the coin of the honest draws because every honest
operator drew and the opening interpolates the honest shares. -/
theorem frontCoinState_honest (R : Run C P) (N : ℕ) (sent : C.Party → C.Party → Option (Msg E))
    (st : C.Party → Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C))
    (rs : C.Party → Option (PrssOutput C E)) (hself : ∀ i a, st i = some a → a.1.1.ctx.self = i)
    (hrs : ∀ k r, k ∉ R.D.1 → rs k = some r → (st k).isSome) (i : C.Party) (e' : FrontEntry C P E)
    (h : roundState R.D (coinLoc K R real (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
        (fun e => e.2.2.label) 1)
      (coinOut K (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx) 1) (frontCoinPost K N) st rs sent i = some e') :
    e'.2.1.2 = vector 1 (honestCoinAt K R (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx) st rs) := by
  have all := roundState_all R.D _ _ _ st rs sent i e' h
  have live : ∀ k, k ∉ R.D.1 → ∃ a r, st k = some a ∧ rs k = some r := fun k hk => by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (all k hk)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hrs k r hk hr)
    exact ⟨a, r, ha, hr⟩
  obtain ⟨e, r, he, hr, hp⟩ := coinState_some K R real (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx) (fun e => e.2.2.label)
    1 (frontCoinPost K N) st rs sent i e' h
  obtain ⟨e₂, r₂, he₂, hr₂, -, h2, -, -⟩ := frontCoinState_some K real R N sent st rs i e' h
  rw [he] at he₂
  rw [hr] at hr₂
  cases he₂
  cases hr₂
  rw [h2]
  exact vector_eq_of_lt _ _ _ fun m hm =>
    openShValue_eq_honestCoinAt K R real _ (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx) (fun e => e.2.2.label) (frontCoinPost K N) st
      rs sent hself live i e r he hr (frontCoinPost_ok K N hp) m hm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two live entries after the coin round of the front have the same coin. -/
private theorem frontCoinState_agree (R : Run C P) (N : ℕ) (sent : C.Party → C.Party → Option (Msg E))
    (st : C.Party → Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C))
    (rs : C.Party → Option (PrssOutput C E)) (hself : ∀ i a, st i = some a → a.1.1.ctx.self = i)
    (hrs : ∀ k r, k ∉ R.D.1 → rs k = some r → (st k).isSome) (i i' : C.Party) (ea ea' : FrontEntry C P E)
    (ha : roundState R.D (coinLoc K R real (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
        (fun e => e.2.2.label) 1)
      (coinOut K (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx) 1) (frontCoinPost K N) st rs sent i = some ea)
    (ha' : roundState R.D (coinLoc K R real (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
        (fun e => e.2.2.label) 1)
      (coinOut K (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx) 1) (frontCoinPost K N) st rs sent i' = some ea') :
    ea.2.1.2 = ea'.2.1.2 := by
  rw [frontCoinState_honest K real R N sent st rs hself hrs i ea ha,
    frontCoinState_honest K real R N sent st rs hself hrs i' ea' ha']

/-- **The coin of the front keeps the frame.** The coin round of the front transports the frame of
the check at the next label, and each honest operator opens the same coin in the two runs. -/
private theorem frontCoin_frame {pre : Program P} {s : Sym} (R : Run C P) (net₀ : NetAdversary hs C E)
    (N : ℕ) {ρ bound : ℕ} {cL₀ cR₀ : Cut C P (World hs C) net₀.State}
    (xL xR : (net₀.State × (C.Party → Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C))) ×
      World hs C)
    (frame : CheckFrame real R pre s (fun e => e.1.1) (fun e => e.2.2) ρ bound cL₀ cR₀ xL xR)
    (window : R.window ρ) :
    Transports 0
      (fun a b => CheckFrame real R pre s (fun e : FrontEntry C P E => e.1.1) (fun e => e.2.2) (ρ + 1)
          bound cL₀ cR₀ a b ∧
        (∀ i ea eb, a.1.2 i = some ea → b.1.2 i = some eb → ea.2.1.2 = eb.2.1.2) ∧
        (∀ i i' ea ea', a.1.2 i = some ea → a.1.2 i' = some ea' → ea.2.1.2 = ea'.2.1.2) ∧
        (∀ i ea, a.1.2 i = some ea → ∃ e, xL.1.2 i = some e ∧ ea.1 = e.1 ∧
          ea.2.1.1 = (conv K e.1.1.ctx e.2.1.1 0, conv K e.1.1.ctx e.2.1.1 1, conv K e.1.1.ctx e.2.1.2 0,
            conv K e.1.1.ctx e.2.1.2 1)) ∧
        ∀ i eb, b.1.2 i = some eb → ∃ e, xR.1.2 i = some e ∧ eb.1 = e.1 ∧
          eb.2.1.1 = (conv K e.1.1.ctx e.2.1.1 0, conv K e.1.1.ctx e.2.1.1 1, conv K e.1.1.ctx e.2.1.2 0,
            conv K e.1.1.ctx e.2.1.2 1))
      (cutPhase R.D (liftNet net₀) 1 (frontCoinAt (hiddenHash real R.D) K N) xL)
      (cutPhase R.D (liftNet net₀) 1 (frontCoinAt (hiddenHash real R.D) K N) xR) := by
  have self : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b →
      a.1.1.ctx.self = b.1.1.ctx.self := fun i a b ha hb => by
    rw [(frame.before.scheduleL i a.1.1 (frame.stateL i a ha)).1,
      (frame.before.scheduleR i b.1.1 (frame.stateR i b hb)).1]
    rfl
  refine coinRound_of_frame K R real net₀ xL xR ρ 1 frame window
    (frontCoinPost K N) (frontCoinAt (hiddenHash real R.D) K N)
    (fun e => frontCoinAt_eq (hiddenHash real R.D) K N e) 0 _ (fun _ => False)
    (le_of_eq ((prEvent_eq_zero_iff _ _).2 fun _ _ h => h)) ?_ ?_
  · intro x y m _ _
    exact ⟨coinFrame_next R real _ _ frame _ _ rfl le_rfl rfl (fun _ => rfl) m.2.hash m.2.leL m.2.leR
        (freshFrom_succ R ρ xL.2 x.2 frame.freshL m.2.newL)
        (freshFrom_succ R ρ xR.2 y.2 frame.freshR m.2.newR)
        (fun i e h => by simp at h) (fun i e h => by simp at h),
      fun i a b h => by simp at h, fun i i' a b h => by simp at h, fun i e h => by simp at h,
      fun i e h => by simp at h⟩
  · intro x y m state' sent h' hle' _
    have inbox := coinInbox_eq K R real xL.1.2 xR.1.2
      (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
      (fun e => e.2.2.label) ρ 1
      (frontCoinPost K N) xL.2 xR.2 self frame.live x y m sent
    have liveNew := coinState_live K R real xL.1.2 xR.1.2
      (fun e : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => e.1.1.ctx)
      (fun e => e.2.2.label) ρ 1
      (frontCoinPost K N) xL.2 xR.2 self frame.live
      (fun a b r inbox h => (frontCoinPost_self K N h r inbox).1) x y m sent
    have grows : ∀ (c w : World hs C), c ≤ w → w.1 ≤ h' → c ≤ (h', w.2) := fun c w hcw hw =>
      Prod.le_def.2 ⟨(Prod.le_def.1 hcw).1.trans hw, (Prod.le_def.1 hcw).2⟩
    have shape := frontCoinState_some K real R N sent
    refine ⟨coinFrame_next R real _ _ frame _ _ rfl le_rfl rfl liveNew rfl
        (grows xL.2 x.2 m.2.leL hle') (grows xR.2 y.2 m.2.leR (m.2.hash ▸ hle'))
        (freshFrom_succ R ρ xL.2 (h', x.2.2) frame.freshL m.2.newL)
        (freshFrom_succ R ρ xR.2 (h', y.2.2) frame.freshR m.2.newR)
        (fun i e' h => by
          obtain ⟨e, -, he, -, h1, -, h3, -⟩ := shape _ _ i e' h
          exact ⟨e, he, by rw [h1], h3⟩)
        (fun i e' h => by
          obtain ⟨e, -, he, -, h1, -, h3, -⟩ := shape _ _ i e' h
          exact ⟨e, he, by rw [h1], h3⟩), ?_, fun i i' ea ea' ha ha' => ?_, fun i e' h => ?_,
        fun i e' h => ?_⟩
    · intro i a b ha hb
      obtain ⟨ea, ra, hea, hra, -, ha2, -⟩ := shape _ _ i a ha
      obtain ⟨eb, rb, heb, hrb, -, hb2, -⟩ := shape _ _ i b hb
      obtain rfl : ra = rb := (m.1 i).2.2 ra rb hra hrb
      rw [ha2, hb2, inbox i]
      exact (frontCoinPost_self K N (self i ea eb hea heb) ra _).2
    · refine frontCoinState_agree K real R N sent xL.1.2 x.1 (fun i a ha =>
        (frame.before.scheduleL i a.1.1 (frame.stateL i a ha)).1 ▸ rfl) (fun k r _ hr => ?_)
        i i' ea ea' ha ha'
      cases hk : xL.1.2 k with
      | none => rw [(m.1 k).1.2 (Or.inr hk)] at hr; cases hr
      | some e => rfl
    · obtain ⟨e, -, he, -, h1, -, -, h4⟩ := shape _ _ i e' h
      exact ⟨e, he, h1, h4⟩
    · obtain ⟨e, -, he, -, h1, -, -, h4⟩ := shape _ _ i e' h
      exact ⟨e, he, h1, h4⟩

/-- The mask, reshare and coin draws advance the frame to the next label after the front. Each
surviving honest operator has the same last coin in both runs and the converted mask values from
`FrontMid`. -/
theorem front_frame {pre : Program P} {s : Sym} (R : Run C P) (net₀ : NetAdversary hs C E) (N : ℕ)
    {ρ bound : ℕ} {cL₀ cR₀ : Cut C P (World hs C) net₀.State}
    (xL xR : (net₀.State × (C.Party → Option (HeadEntry C P E))) × World hs C)
    (frame : CheckFrame real R pre s (·.1) (·.2.2) ρ bound cL₀ cR₀ xL xR)
    (window : R.window ρ) (window' : R.window (ρ + 1)) (window'' : R.window (ρ + 2))
    (keysL : ∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      a.1.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ a.2.2.label = ρ)
    (keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      b.1.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ b.2.2.label = ρ)
    (δ₁ : KeyName C → ℕ → E) (hδ₁ : ∀ n, ¬ Hidden R.D n → δ₁ n = fun _ => 0)
    (ε : (C.Party → Option (PrssOutput C E)) → (C.Party → Option (PrssOutput C E)) → C.Term → ℕ → E)
    (hε : ∀ mL mR g, ∑ T ∈ Finset.univ.filter (fun T => ¬ KnownTo R.D.1 T), ε mL mR T g = 0) :
    Transports 0
      (fun a b => (∃ x y, FrontMid K R xL xR ρ δ₁ ε x y ∧
          (∀ i ea, a.1.2 i = some ea → ∃ e p, xL.1.2 i = some e ∧ x.1 i = some p ∧ ea.1 = e ∧
            ea.2.1.1.1 = conv K e.1.ctx p.1.1 0 ∧ ea.2.1.1.2.1 = conv K e.1.ctx p.1.1 1) ∧
          (∀ i eb, b.1.2 i = some eb → ∃ e p, xR.1.2 i = some e ∧ y.1 i = some p ∧ eb.1 = e ∧
            eb.2.1.1.1 = conv K e.1.ctx p.1.1 0 ∧ eb.2.1.1.2.1 = conv K e.1.ctx p.1.1 1) ∧
          ReshareAgree K R 2 (fun i => (x.1 i).map Prod.snd) ∧
          ReshareAgree K R 2 (fun i => (y.1 i).map Prod.snd) ∧
          ∃ sent, (∀ i ea, a.1.2 i = some ea → ∃ e₀,
              roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
                (frontG K (hiddenHash real R.D)) xL.1.2 x.1 sent i = some e₀ ∧ ea.1 = e₀.1 ∧
                ea.2.1.1 = (conv K e₀.1.1.ctx e₀.2.1.1 0, conv K e₀.1.1.ctx e₀.2.1.1 1,
                  conv K e₀.1.1.ctx e₀.2.1.2 0, conv K e₀.1.1.ctx e₀.2.1.2 1)) ∧
            (∀ i eb, b.1.2 i = some eb → ∃ e₀,
              roundState R.D (frontLoc (hiddenHash real R.D) K) (frontOut (hiddenHash real R.D) K)
                (frontG K (hiddenHash real R.D)) xR.1.2 y.1 sent i = some e₀ ∧ eb.1 = e₀.1 ∧
                eb.2.1.1 = (conv K e₀.1.1.ctx e₀.2.1.1 0, conv K e₀.1.1.ctx e₀.2.1.1 1,
                  conv K e₀.1.1.ctx e₀.2.1.2 0, conv K e₀.1.1.ctx e₀.2.1.2 1)) ∧
            (∀ j, (a.1.2 j).isSome → ∀ k, k ∉ R.D.1 → (roundState R.D (frontLoc (hiddenHash real R.D) K)
              (frontOut (hiddenHash real R.D) K) (frontG K (hiddenHash real R.D)) xL.1.2 x.1 sent
                k).isSome) ∧
            ∀ j, (b.1.2 j).isSome → ∀ k, k ∉ R.D.1 → (roundState R.D (frontLoc (hiddenHash real R.D) K)
              (frontOut (hiddenHash real R.D) K) (frontG K (hiddenHash real R.D)) xR.1.2 y.1 sent
                k).isSome) ∧
        CheckFrame real R pre s (fun e : FrontEntry C P E => e.1.1) (fun e => e.2.2) (ρ + 3)
          (bound + 2 * elementBits) cL₀ cR₀ a b ∧
        (∀ i ea eb, a.1.2 i = some ea → b.1.2 i = some eb → ea.2.1.2 = eb.2.1.2) ∧
        ∀ i i' ea ea', a.1.2 i = some ea → a.1.2 i' = some ea' → ea.2.1.2 = ea'.2.1.2)
      (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) N xL)
      (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) N xR) := by
  refine transports_of_evalDistEq (frontPhase_eq (hiddenHash real R.D) K N R.D (liftNet net₀) xL)
    (frontPhase_eq (hiddenHash real R.D) K N R.D (liftNet net₀) xR)
    (ThresholdLeanXmss.Mpc.transports_mono (by simp) (fun _ _ h => h)
      (ThresholdLeanXmss.Mpc.transports_bind 0 0 _ _ _ _ _ _
        (frontRound_frame K real R net₀ xL xR frame window window' keysL keysR δ₁ hδ₁ ε hε)
        fun a b h => ?_))
  obtain ⟨⟨x, y, mid, linkL, linkR, agreeL, agreeR, sent, stL, stR⟩, frame'⟩ := h
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a' b' h' => ?_)
    (transports_support (frontCoin_frame K real R net₀ N a b frame' window'')
      (fun a' => ∀ j, (a'.1.2 j).isSome → ∀ k, k ∉ R.D.1 → (a.1.2 k).isSome)
      (fun b' => ∀ j, (b'.1.2 j).isSome → ∀ k, k ∉ R.D.1 → (b.1.2 k).isSome)
      (fun a' ha' j hj => cutPhase_oneRound_live R.D (liftNet net₀) 0
        (frontCoinAt (hiddenHash real R.D) K N) _ _ _ (fun e => frontCoinAt_eq (hiddenHash real R.D) K N e)
        a a' ha' hj)
      (fun b' hb' j hj => cutPhase_oneRound_live R.D (liftNet net₀) 0
        (frontCoinAt (hiddenHash real R.D) K N) _ _ _ (fun e => frontCoinAt_eq (hiddenHash real R.D) K N e)
        b b' hb' hj))
  obtain ⟨⟨fr, coin, agree, coinL, coinR⟩, liveA, liveB⟩ := h'
  refine ⟨⟨x, y, mid, fun i ea h => ?_, fun i eb h => ?_, agreeL, agreeR, sent,
    fun i ea h => ?_, fun i eb h => ?_, fun j hj k hk => ?_, fun j hj k hk => ?_⟩, fr, coin, agree⟩
  rotate_left 4
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (liveA j hj k hk)
    rw [stL k e he]
    rfl
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (liveB j hj k hk)
    rw [stR k e he]
    rfl
  rotate_left 2
  · obtain ⟨e₀, h₀, h₁, h₄⟩ := coinL i ea h
    exact ⟨e₀, stL i e₀ h₀, h₁, h₄⟩
  · obtain ⟨e₀, h₀, h₁, h₄⟩ := coinR i eb h
    exact ⟨e₀, stR i e₀ h₀, h₁, h₄⟩
  · obtain ⟨e₀, h₀, h₁, h₄⟩ := coinL i ea h
    obtain ⟨e, p, he, hp, he₀, hp₀⟩ := linkL i e₀ h₀
    refine ⟨e, p, he, hp, h₁.trans he₀, ?_, ?_⟩ <;> rw [h₄, hp₀, he₀]
  · obtain ⟨e₀, h₀, h₁, h₄⟩ := coinR i eb h
    obtain ⟨e, p, he, hp, he₀, hp₀⟩ := linkR i e₀ h₀
    refine ⟨e, p, he, hp, h₁.trans he₀, ?_, ?_⟩ <;> rw [h₄, hp₀, he₀]

end Stages

end ThresholdLeanXmss.Mpc

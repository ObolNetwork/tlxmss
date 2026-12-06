module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepSliceCoin
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepReshareSlice
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckCompare

/-!
# The first slice step and the view comparison

The first reshare compares views in the same frame, in the early order of BGIN20. A surviving
entry continues with the usual slice coin.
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

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E)

section Round

variable (R : Run C P)

/-- The reshare outbox includes an extra component in each frame. -/
private abbrev reshareExtraMsg {ρ₀ : Type} (ctx : ρ₀ → Context C) (val : ρ₀ → ℕ → E)
    (extra : ρ₀ → Mail C E) (count : ℕ) (e : ρ₀) (rz : PrssOutput C E) : Mail C E :=
  reshareExtraOut (hiddenHash real R.D) K (ctx e) (val e) count (extra e) rz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `ReshareMid`, the same operator at each live entry and equal extra parts to the
coalition, the frames of a reshare with an extra part to the coalition are equal in the two runs. -/
private theorem reshareExtraMessages_eq {ρ₀ α : Type} (stL stR : C.Party → Option ρ₀)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E) (extra : ρ₀ → Mail C E)
    (count ρ : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (cL cR : World hs C)
    (selfL : ∀ i a, stL i = some a → (ctx a).self = i)
    (selfR : ∀ i b, stR i = some b → (ctx b).self = i)
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (extraEq : ∀ i a b c', i ∉ R.D.1 → c' ∈ R.D.1 → stL i = some a → stR i = some b →
      extra a c' = extra b c')
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : ReshareMid K R stL stR ctx val count ρ cL cR x y) :
    roundMessages R.D (reshareLoc K R real ctx lbl count)
        (reshareExtraMsg real K R ctx val extra count)
        (fun e rz inbox => pure (g e rz inbox)) stL x.1 =
      roundMessages R.D (reshareLoc K R real ctx lbl count)
        (reshareExtraMsg real K R ctx val extra count)
        (fun e rz inbox => pure (g e rz inbox)) stR y.1 := by
  have plain := reshareMessages_eq K R real stL stR ctx lbl val count ρ g cL cR selfL selfR live x y
    mid
  funext c' i
  have p := congrFun (congrFun plain c') i
  unfold roundMessages at p ⊢
  by_cases h : c' ∈ R.D.1 ∧ i ∉ R.D.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)] at p
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    obtain ⟨hx, hy⟩ := mid.1 i
    cases hr : x.1 i with
    | none => rw [hy.2 hr]; rfl
    | some rL =>
      obtain ⟨rR, hrR⟩ := Option.ne_none_iff_exists'.1 fun e => by
        rw [hy.1 e] at hr; cases hr
      rw [hrR]
      rw [hr, hrR] at p
      have hl : stL i ≠ none := fun e => by
        rw [hx.2 (Or.inr e)] at hr; cases hr
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
      have hlive := live i
      rw [ha] at hlive
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
      have q : (cutRound (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count)
          (fun e rz inbox => pure (g e rz inbox)) stL).2.1 i rL c' =
          (cutRound (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count)
            (fun e rz inbox => pure (g e rz inbox)) stR).2.1 i rR c' := p
      simp only [cutRound, ha, hb, reshareMsg] at q
      show (cutRound _ _ _ stL).2.1 i rL c' = (cutRound _ _ _ stR).2.1 i rR c'
      simp only [cutRound, ha, hb, reshareExtraMsg, reshareExtraOut]
      rw [extraEq i a b c' h.2 h.1 ha hb, q]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- To couple reshares with an extra frame component, couple the draws, preserve `ReshareMid` and
send equal extra components to the coalition. The network round then uses the resulting relation.
-/
private theorem reshareExtraRound_of_mid (net₀ : NetAdversary hs C E) {ρ₀ α : Type}
    (xL xR : (net₀.State × (C.Party → Option ρ₀)) × World hs C)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E) (extra : ρ₀ → Mail C E)
    (ρ count : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (reshareLoc K R real ctx lbl count e)
      (reshareExtraMsg real K R ctx val extra count e) (fun rz inbox => pure (g e rz inbox)))
    (adversary : xL.1.1 = xR.1.1) (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (selfL : ∀ i a, xL.1.2 i = some a → (ctx a).self = i)
    (selfR : ∀ i b, xR.1.2 i = some b → (ctx b).self = i)
    (extraEq : ∀ i a b c', i ∉ R.D.1 → c' ∈ R.D.1 → xL.1.2 i = some a → xR.1.2 i = some b →
      extra a c' = extra b c')
    (Mid : (C.Party → Option (PrssOutput C E)) × World hs C →
      (C.Party → Option (PrssOutput C E)) × World hs C → Prop)
    (toMid : ∀ x y, Mid x y → ReshareMid K R xL.1.2 xR.1.2 ctx val count ρ xL.2 xR.2 x y)
    (draws : Transports 0 Mid
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
        (xL.1.2 i).map (reshareLoc K R real ctx lbl count))) :
          StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xL.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
        (xR.1.2 i).map (reshareLoc K R real ctx lbl count))) :
          StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xR.2))
    (Inv : (net₀.State × (C.Party → Option α)) × World hs C →
      (net₀.State × (C.Party → Option α)) × World hs C → Prop)
    (dead : ∀ x y, Mid x y →
      (∀ i, i ∉ R.D.1 → x.1 i = none) →
        Inv ((xL.1.1, fun _ => none), x.2) ((xL.1.1, fun _ => none), y.2))
    (after : ∀ x y, Mid x y →
      ∀ state' sent h', x.2.1 ≤ h' →
        Inv ((state', roundState R.D (reshareLoc K R real ctx lbl count)
            (reshareExtraMsg real K R ctx val extra count) g xL.1.2 x.1 sent), (h', x.2.2))
          ((state', roundState R.D (reshareLoc K R real ctx lbl count)
            (reshareExtraMsg real K R ctx val extra count) g xR.1.2 y.1 sent), (h', y.2.2))) :
    Transports 0 Inv (cutPhase R.D (liftNet net₀) 1 prog xL)
      (cutPhase R.D (liftNet net₀) 1 prog xR) := by
  have form : ∀ c : (net₀.State × (C.Party → Option ρ₀)) × World hs C,
      cutPhase R.D (liftNet net₀) 1 prog c =
        (OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound
          (reshareLoc K R real ctx lbl count) (reshareExtraMsg real K R ctx val extra count)
          (fun e rz inbox => pure (g e rz inbox)) c.1.2).1) >>=
            roundRest R.D (liftNet net₀) (reshareLoc K R real ctx lbl count)
              (reshareExtraMsg real K R ctx val extra count)
              (fun e rz inbox => pure (g e rz inbox)) c.1.1 c.1.2).run c.2 :=
    fun c => cutPhase_oneRound R.D (liftNet net₀) 0 _ _ _ _ hx c
  rw [form, form, ← adversary]
  have key : Transports 0 (fun a b => ∃ x y, Mid x y ∧
      (((∀ i, i ∉ R.D.1 → x.1 i = none) ∧ a = ((xL.1.1, fun _ => none), x.2) ∧
          b = ((xL.1.1, fun _ => none), y.2)) ∨
        ∃ state' sent h', x.2.1 ≤ h' ∧
          a = ((state', roundState R.D (reshareLoc K R real ctx lbl count)
            (reshareExtraMsg real K R ctx val extra count) g xL.1.2 x.1 sent), (h', x.2.2)) ∧
          b = ((state', roundState R.D (reshareLoc K R real ctx lbl count)
            (reshareExtraMsg real K R ctx val extra count) g xR.1.2 y.1 sent), (h', y.2.2))))
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound
          (reshareLoc K R real ctx lbl count) (reshareExtraMsg real K R ctx val extra count)
          (fun e rz inbox => pure (g e rz inbox)) xL.1.2).1) >>=
            roundRest R.D (liftNet net₀) (reshareLoc K R real ctx lbl count)
              (reshareExtraMsg real K R ctx val extra count)
              (fun e rz inbox => pure (g e rz inbox)) xL.1.1 xL.1.2).run xL.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound
          (reshareLoc K R real ctx lbl count) (reshareExtraMsg real K R ctx val extra count)
          (fun e rz inbox => pure (g e rz inbox)) xR.1.2).1) >>=
            roundRest R.D (liftNet net₀) (reshareLoc K R real ctx lbl count)
              (reshareExtraMsg real K R ctx val extra count)
              (fun e rz inbox => pure (g e rz inbox)) xL.1.1 xR.1.2).run xR.2) := by
    refine ThresholdLeanXmss.Mpc.transports_mono (zero_add (0 : ℝ≥0∞)).le (fun _ _ h => h)
      (transports_bind_run draws fun x y m => ?_)
    have mid := toMid x y m
    exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b h => ⟨x, y, m, h⟩)
      (roundRest_transports R.D net₀ (reshareLoc K R real ctx lbl count)
        (reshareExtraMsg real K R ctx val extra count) g xL.1.1 xL.1.2 xR.1.2 x.1 y.1 x.2 y.2
        ⟨fun h i hi => ((mid.1 i).2).2 (h i hi), fun h i hi => ((mid.1 i).2).1 (h i hi)⟩
        (reshareExtraMessages_eq real K R xL.1.2 xR.1.2 ctx lbl val extra count ρ g xL.2 xR.2
          selfL selfR live extraEq x y mid)
        mid.2.2.2.2.1)
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_ key
  rintro a b ⟨x, y, mid, ⟨hd, rfl, rfl⟩ | ⟨state', sent, h', hle, rfl, rfl⟩⟩
  · exact dead x y mid hd
  · exact after x y mid state' sent h' hle

/-- The inbox of an operator in a reshare round that carries an extra frame component. -/
private abbrev extraInbox {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E)
    (extra : ρ₀ → Mail C E) (count : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (st : C.Party → Option ρ₀) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  roundInbox R.D sent (fun k => roundStep ((cutRound (reshareLoc K R real ctx lbl count)
    (reshareExtraMsg real K R ctx val extra count) (fun e rz inbox => pure (g e rz inbox)) st).2.1 k)
    ((cutRound (reshareLoc K R real ctx lbl count) (reshareExtraMsg real K R ctx val extra count)
      (fun e rz inbox => pure (g e rz inbox)) st).2.2 k) (rs k)) j

/-- Keep an outer abort frame. Otherwise extract the reshare component, treating an abort inside
that component as a missing message. -/
private def framePart (sent : C.Party → C.Party → Option (Msg E)) : C.Party → C.Party → Option (Msg E) :=
  fun k j => if Msg.isAbort (sent k j) then some .abort
    else if Msg.isAbort (Msg.part (sent k j) 1) then none else Msg.part (sent k j) 1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem elementAt_framePart [Zero E] (sent : C.Party → C.Party → Option (Msg E)) (k j : C.Party)
    (g : ℕ) :
    Msg.isAbort (framePart sent k j) = Msg.isAbort (sent k j) ∧
      Msg.elementAt (framePart sent k j) g = Msg.elementAt (Msg.part (sent k j) 1) g := by
  unfold framePart
  rcases sent k j with _ | m
  · simp [Msg.isAbort, Msg.part, Msg.elementAt]
  cases m with
  | abort => simp [Msg.isAbort, Msg.part, Msg.elementAt]
  | bundle parts =>
    simp only [Msg.isAbort, Bool.false_eq_true, ↓reduceIte]
    rcases (Msg.part (some (Msg.bundle parts)) 1) with _ | m'
    · simp 
    · cases m' <;> simp [Msg.elementAt]
  | bits v => simp [Msg.isAbort, Msg.part, Msg.elementAt]
  | elements v => simp [Msg.isAbort, Msg.part, Msg.elementAt]
  | hashes v => simp [Msg.isAbort, Msg.part, Msg.elementAt]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The inbox of a plain reshare with the frames `framePart sent` has the abort frames of the inbox
with the extra parts, and its elements are the elements of part 1. -/
private theorem extraInbox_rel {ρ₀ α β : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E)
    (extra : ρ₀ → Mail C E) (count : ℕ)
    (extraNone : ∀ e r j, extra e j = none →
      reshareOut (hiddenHash real R.D) K (ctx e) (val e) count r j = none)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (g₀ : ρ₀ → PrssOutput C E → Mail C E → Option β)
    (st : C.Party → Option ρ₀) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (j k : C.Party) :
    Msg.isAbort (reshareInbox K R real ctx lbl val count g₀ st rs (framePart sent) j k) =
        Msg.isAbort (extraInbox real K R ctx lbl val extra count g st rs sent j k) ∧
      ∀ n, Msg.elementAt (reshareInbox K R real ctx lbl val count g₀ st rs (framePart sent) j k) n =
        Msg.elementAt (Msg.part (extraInbox real K R ctx lbl val extra count g st rs sent j k) 1) n := by
  by_cases hk : k ∈ R.D.1
  · rw [reshareInbox_corrupt K R real hk]
    have e : extraInbox real K R ctx lbl val extra count g st rs sent j k = sent k j := by
      simp [extraInbox, roundInbox, hk]
    rw [e]
    exact ⟨(elementAt_framePart sent k j 0).1, fun n => (elementAt_framePart sent k j n).2⟩
  cases hr : rs k with
  | none =>
    rw [reshareInbox_dead K R real hk hr]
    have e : extraInbox real K R ctx lbl val extra count g st rs sent j k = some .abort := by
      simp [extraInbox, roundInbox, hk, hr, roundStep, Step.delivered]
    rw [e]
    simp [Msg.isAbort, Msg.part, Msg.elementAt]
  | some r =>
    cases hs : st k with
    | none =>
      have e1 : reshareInbox K R real ctx lbl val count g₀ st rs (framePart sent) j k = none := by
        simp [reshareInbox, roundInbox, hk, hr, roundStep, Step.delivered, cutRound, hs]
      have e2 : extraInbox real K R ctx lbl val extra count g st rs sent j k = none := by
        simp [extraInbox, roundInbox, hk, hr, roundStep, Step.delivered, cutRound, hs]
      rw [e1, e2]
      simp [Msg.part]
    | some a =>
      rw [reshareInbox_honest K R real hk hs hr]
      have e2 : extraInbox real K R ctx lbl val extra count g st rs sent j k =
          reshareExtraOut (hiddenHash real R.D) K (ctx a) (val a) count (extra a) r j := by
        simp [extraInbox, roundInbox, hk, hr, roundStep, Step.delivered, cutRound, hs]
      rw [e2]
      unfold reshareExtraOut
      cases he : extra a j with
      | none =>
        rw [extraNone a r j he]
        simp [Msg.part]
      | some m =>
        simp only [Option.map_some]
        refine ⟨?_, fun n => ?_⟩
        · rw [reshareOut_isAbort K]
          rfl
        · cases reshareOut (hiddenHash real R.D) K (ctx a) (val a) count r j <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- If the extra component passes its test, removing it with `framePart` gives the same operator
state as a plain reshare. -/
private theorem extraState_eq {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E)
    (extra : ρ₀ → Mail C E) (count : ℕ)
    (extraNone : ∀ e r j, extra e j = none →
      reshareOut (hiddenHash real R.D) K (ctx e) (val e) count r j = none)
    (ok : ρ₀ → Mail C E → Prop) (g₀ : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (gcongr : ∀ e r (in₁ in₂ : Mail C E), (∀ j n, Msg.elementAt (in₁ j) n = Msg.elementAt (in₂ j) n) →
      g₀ e r in₁ = g₀ e r in₂)
    (st : C.Party → Option ρ₀) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (i : C.Party) :
    roundState R.D (reshareLoc K R real ctx lbl count) (reshareExtraMsg real K R ctx val extra count)
        (fun e r inbox => if ok e (fun j => Msg.part (inbox j) 0) then
          g₀ e r (fun j => Msg.part (inbox j) 1) else none) st rs sent i =
      if ∀ e, st i = some e → ok e (fun j => Msg.part (extraInbox real K R ctx lbl val extra count
          (fun e r inbox => if ok e (fun j => Msg.part (inbox j) 0) then
            g₀ e r (fun j => Msg.part (inbox j) 1) else none) st rs sent i j) 0) then
        roundState R.D (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count) g₀
          st rs (framePart sent) i
      else none := by
  have rel := fun k => extraInbox_rel real K R ctx lbl val extra count extraNone
    (fun e r inbox => if ok e (fun j => Msg.part (inbox j) 0) then
      g₀ e r (fun j => Msg.part (inbox j) 1) else none) g₀ st rs sent i k
  have anyEq : (C.parties.any fun k => Msg.isAbort
      (reshareInbox K R real ctx lbl val count g₀ st rs (framePart sent) i k)) =
      (C.parties.any fun k => Msg.isAbort (extraInbox real K R ctx lbl val extra count
        (fun e r inbox => if ok e (fun j => Msg.part (inbox j) 0) then
          g₀ e r (fun j => Msg.part (inbox j) 1) else none) st rs sent i k)) := by
    congr 1
    funext k
    exact (rel k).1
  have gEq : ∀ e r, g₀ e r (reshareInbox K R real ctx lbl val count g₀ st rs (framePart sent) i) =
      g₀ e r (fun j => Msg.part (extraInbox real K R ctx lbl val extra count
        (fun e r inbox => if ok e (fun j => Msg.part (inbox j) 0) then
          g₀ e r (fun j => Msg.part (inbox j) 1) else none) st rs sent i j) 1) :=
    fun e r => gcongr e r _ _ fun j n => (rel j).2 n
  by_cases hok : ∀ e, st i = some e → ok e (fun j => Msg.part (extraInbox real K R ctx lbl val extra
      count (fun e r inbox => if ok e (fun j => Msg.part (inbox j) 0) then
        g₀ e r (fun j => Msg.part (inbox j) 1) else none) st rs sent i j) 0)
  · rw [ite_eq_left hok]
    simp only [reshareInbox, extraInbox] at anyEq gEq hok
    unfold roundState
    rcases hr : rs i with _ | r <;> rcases hs : st i with _ | e
    · rfl
    · rfl
    · rfl
    · dsimp only
      rw [anyEq]
      split_ifs <;> first | rfl | exact absurd (hok e hs) ‹_› | exact (gEq e r).symm
  · rw [ite_eq_right hok]
    push Not at hok
    obtain ⟨e, hs, hn⟩ := hok
    simp only [extraInbox] at hn
    unfold roundState
    rcases hr : rs i with _ | r
    · rfl
    · rw [hs]
      dsimp only
      split_ifs <;> rfl

end Round

section Slice

variable (R : Run C P)

/-- The first slice reshare uses the reshare component of the frame only if the view comparison
passes. -/
private def sliceComparePost (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (N : ℕ)
    (e : SliceEntry C P E) (rz : PrssOutput C E) (inbox : Mail C E) :
    Option (SliceEntry C P E × Shares C E) :=
  if compareOk e.1.ctx (viewWeights N e.2.1) e.2.2.2.history (fun j => Msg.part (inbox j) 0) then
    sliceReshareRest K hash N 0 e rz (fun j => Msg.part (inbox j) 1)
  else none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The reshare of the first slice step with the comparison is a reshare round with an extra part. -/
private theorem sliceCompareAt_oneRound (N : ℕ) (e : SliceEntry C P E) :
    sliceCompareAt (hiddenHash real R.D) K N e =
      oneRound (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2 e)
        (reshareExtraMsg real K R (fun e => e.1.ctx) (sliceVal K N 0) (compareOutAt N) 2 e)
        (fun rz inbox => pure (sliceComparePost K (hiddenHash real R.D) N e rz inbox)) := by
  unfold sliceCompareAt
  rw [compareMult_run, map_oneRound]
  congr 1
  funext rz inbox
  unfold sliceComparePost
  split_ifs <;> first | rfl | (exfalso; rename_i a b; exact b a) | (exfalso; rename_i a b; exact a b)

/-- The inbox of operator `i` in the reshare of the first slice step with the comparison. -/
private abbrev sliceCompareInbox (N : ℕ) (st : C.Party → Option (SliceEntry C P E))
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (i : C.Party) : Mail C E :=
  extraInbox real K R (fun e : SliceEntry C P E => e.1.ctx) (fun e => e.2.2.2.label)
    (sliceVal K N 0) (compareOutAt N) 2 (sliceComparePost K (hiddenHash real R.D) N) st rs sent i

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem sliceCompareInbox_honest (N : ℕ) {st : C.Party → Option (SliceEntry C P E)}
    {rs : C.Party → Option (PrssOutput C E)} (sent : C.Party → C.Party → Option (Msg E))
    {i k : C.Party} {a : SliceEntry C P E} {r : PrssOutput C E} (hk : k ∉ R.D.1)
    (ha : st k = some a) (hr : rs k = some r) :
    Msg.part (sliceCompareInbox real K R N st rs sent i k) 0 = compareOutAt N a i := by
  have e : sliceCompareInbox real K R N st rs sent i k =
      reshareExtraOut (hiddenHash real R.D) K a.1.ctx (sliceVal K N 0 a) 2 (compareOutAt N a) r i := by
    simp [sliceCompareInbox, extraInbox, roundInbox, hk, hr, roundStep, Step.delivered, cutRound, ha]
  rw [e]
  unfold reshareExtraOut
  cases compareOutAt N a i <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem sliceCompareInbox_corrupt (N : ℕ) {st : C.Party → Option (SliceEntry C P E)}
    {rs : C.Party → Option (PrssOutput C E)} (sent : C.Party → C.Party → Option (Msg E))
    {i k : C.Party} (hk : k ∈ R.D.1) : sliceCompareInbox real K R N st rs sent i k = sent k i := by
  simp [sliceCompareInbox, extraInbox, roundInbox, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The state after the reshare of the first slice step with the comparison is the state after the plain
reshare with the frames `framePart sent`, when the comparison passes. -/
private theorem sliceCompareState_eq (N : ℕ) (st : C.Party → Option (SliceEntry C P E))
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (i : C.Party) :
    roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
        (reshareExtraMsg real K R (fun e => e.1.ctx) (sliceVal K N 0) (compareOutAt N) 2)
        (sliceComparePost K (hiddenHash real R.D) N) st rs sent i =
      if ∀ e, st i = some e → compareOk e.1.ctx (viewWeights N e.2.1) e.2.2.2.history
          (fun j => Msg.part (sliceCompareInbox real K R N st rs sent i j) 0) then
        roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
          (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N 0) 2)
          (sliceReshareRest K (hiddenHash real R.D) N 0) st rs (framePart sent) i
      else none := by
  refine extraState_eq real K R (fun e : SliceEntry C P E => e.1.ctx) (fun e => e.2.2.2.label)
    (sliceVal K N 0) (compareOutAt N) 2 (fun e r j h => ?_)
    (fun e inbox => compareOk e.1.ctx (viewWeights N e.2.1) e.2.2.2.history inbox)
    (sliceReshareRest K (hiddenHash real R.D) N 0) (fun e r in₁ in₂ h => ?_) st rs sent i
  · unfold compareOutAt compareOut at h
    split_ifs at h with hj
    unfold reshareOut
    simp [hj]
  · have hz : reshareZ (hiddenHash real R.D) K e.1.ctx (sliceVal K N 0 e) 2 r in₁ =
        reshareZ (hiddenHash real R.D) K e.1.ctx (sliceVal K N 0 e) 2 r in₂ := by
      funext T n
      unfold reshareZ
      split_ifs
      · rfl
      · refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rfl
        · exact h k n
      · rfl
    simp only [sliceReshareRest, hz]

end Slice

section Restrict

variable {σ : Type} (R : Run C P) (pre : Program P) (s : Sym)

omit [Field E] [Algebra Bit E] in
/-- A round that only removes entries, with equal live operators, equal states of the adversary,
equal caches that grow and the same streams, keeps `CheckFrame`. -/
private theorem checkFrame_restrict {ρ : Type} {st : ρ → ExecState C P} {run : ρ → RunState C}
    {label bound : ℕ} {cL₀ cR₀ : Cut C P (World hs C) σ}
    {x y x' y' : (σ × (C.Party → Option ρ)) × World hs C}
    (fr : CheckFrame real R pre s st run label bound cL₀ cR₀ x y)
    (subL : ∀ i e, x'.1.2 i = some e → x.1.2 i = some e)
    (subR : ∀ i e, y'.1.2 i = some e → y.1.2 i = some e)
    (live : ∀ i, (x'.1.2 i).isSome = (y'.1.2 i).isSome) (adversary : x'.1.1 = y'.1.1)
    (hash : x'.2.1 = y'.2.1) (wL : x.2 ≤ x'.2) (wR : y.2 ≤ y'.2) (streamL : x'.2.2 = x.2.2)
    (streamR : y'.2.2 = y.2.2) :
    CheckFrame real R pre s st run label bound cL₀ cR₀ x' y' := by
  obtain ⟨len, hb, hL, hR⟩ := fr.views
  exact ⟨fr.before, fr.growsL.trans wL, fr.growsR.trans wR,
    fun i e he => fr.stateL i e (subL i e he), fun i e he => fr.stateR i e (subR i e he),
    adversary, live, hash, fun z hz hw => fr.freshL z (by rwa [← streamL]) hw,
    fun z hz hw => fr.freshR z (by rwa [← streamR]) hw,
    fun i e he => fr.runL i e (subL i e he), fun i e he => fr.runR i e (subR i e he),
    fun i a b ha hb => fr.knownViews i a b (subL i a ha) (subR i b hb),
    fun i j a b ha hb => fr.lackedViewsL i j a b (subL i a ha) (subL j b hb),
    fun i j a b ha hb => fr.lackedViewsR i j a b (subR i a ha) (subR j b hb),
    len, hb, fun i a ha => hL i a (subL i a ha), fun i a ha => hR i a (subR i a ha)⟩

/-- A round that only removes entries, with equal live operators, equal states of the adversary,
equal caches that grow and the same streams, keeps `SliceMidAt`. -/
private theorem sliceMidAt_restrict (N j : ℕ) {cL₀ cR₀ : Cut C P (World hs C) σ}
    {x y x' y' : (σ × (C.Party → Option (SliceEntry C P E × Shares C E))) × World hs C}
    (mid : SliceMidAt real K R pre s N j cL₀ cR₀ x y)
    (subL : ∀ i e, x'.1.2 i = some e → x.1.2 i = some e)
    (subR : ∀ i e, y'.1.2 i = some e → y.1.2 i = some e)
    (live : ∀ i, (x'.1.2 i).isSome = (y'.1.2 i).isSome) (adversary : x'.1.1 = y'.1.1)
    (hash : x'.2.1 = y'.2.1) (wL : x.2 ≤ x'.2) (wR : y.2 ≤ y'.2) (streamL : x'.2.2 = x.2.2)
    (streamR : y'.2.2 = y.2.2) :
    SliceMidAt real K R pre s N j cL₀ cR₀ x' y' := by
  obtain ⟨fr, coinEq, coinsL, coinsR, agreeL, agreeR, knownVec, claim, outs, sound, errEq,
    resh⟩ := mid
  obtain ⟨corruptL, corruptR⟩ := checkFrame_corrupt real R pre s fr
  have fsubL : ∀ i e, (fstCut x').1.2 i = some e → (fstCut x).1.2 i = some e := fun i e he => by
    simp only [fstCut, Option.map_eq_some_iff] at he ⊢
    obtain ⟨a, ha, rfl⟩ := he
    exact ⟨a, subL i a ha, rfl⟩
  have fsubR : ∀ i e, (fstCut y').1.2 i = some e → (fstCut y).1.2 i = some e := fun i e he => by
    simp only [fstCut, Option.map_eq_some_iff] at he ⊢
    obtain ⟨a, ha, rfl⟩ := he
    exact ⟨a, subR i a ha, rfl⟩
  have liveF : ∀ (z : (σ × (C.Party → Option (SliceEntry C P E × Shares C E))) × World hs C) i,
      ((fstCut z).1.2 i).isSome = (z.1.2 i).isSome := fun z i => by
    simp [fstCut]
  have oldL : (∀ i, i ∉ R.D.1 → (x'.1.2 i).isSome) → ∀ i, i ∉ R.D.1 → (x.1.2 i).isSome :=
    fun all i hi => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (all i hi)
      rw [subL i e he]; rfl
  have oldR : (∀ i, i ∉ R.D.1 → (y'.1.2 i).isSome) → ∀ i, i ∉ R.D.1 → (y.1.2 i).isSome :=
    fun all i hi => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (all i hi)
      rw [subR i e he]; rfl
  have eqL : (∀ i, i ∉ R.D.1 → (x'.1.2 i).isSome) → x'.1.2 = x.1.2 :=
    entries_eq_of_sub R.D _ _ corruptL subL
  have allR : (∀ i, i ∉ R.D.1 → (x'.1.2 i).isSome) → ∀ i, i ∉ R.D.1 → (y'.1.2 i).isSome :=
    fun all i hi => by rw [← live i]; exact all i hi
  have eqR : (∀ i, i ∉ R.D.1 → (y'.1.2 i).isSome) → y'.1.2 = y.1.2 :=
    entries_eq_of_sub R.D _ _ corruptR subR
  refine ⟨checkFrame_restrict real R pre s fr subL subR live adversary hash wL wR streamL streamR,
    fun i a b ha hb => coinEq i a b (subL i a ha) (subR i b hb),
    ⟨fun i e he => coinsL.1 i e (fsubL i e he), fun all => (coinsL.2 fun i hi => by
        rw [liveF]; exact oldL (fun i hi => by rw [← liveF]; exact all i hi) i hi).imp
      fun _ h i e he => h i e (fsubL i e he)⟩,
    ⟨fun i e he => coinsR.1 i e (fsubR i e he), fun all => (coinsR.2 fun i hi => by
        rw [liveF]; exact oldR (fun i hi => by rw [← liveF]; exact all i hi) i hi).imp
      fun _ h i e he => h i e (fsubR i e he)⟩,
    fun all i j a b ha hb => agreeL (fun i hi => by
        rw [liveF]; exact oldL (fun i hi => by rw [← liveF]; exact all i hi) i hi) i j a b
      (fsubL i a ha) (fsubL j b hb),
    fun all i j a b ha hb => agreeR (fun i hi => by
        rw [liveF]; exact oldR (fun i hi => by rw [← liveF]; exact all i hi) i hi) i j a b
      (fsubR i a ha) (fsubR j b hb),
    fun i a b ha hb => knownVec i a b (subL i a ha) (subR i b hb), ?_,
    ⟨fun i a b ha hb => outs.1 i a b (subL i a ha) (subR i b hb),
      fun i i' a b ha hb => outs.2.1 i i' a b (subL i a ha) (subL i' b hb),
      fun i i' a b ha hb => outs.2.2 i i' a b (subR i a ha) (subR i' b hb)⟩, ?_, ?_, ?_⟩
  · obtain ⟨W, W', h1, h2⟩ := claim
    exact ⟨W, W', fun all => h1 (oldL all), fun i a b ha hb => h2 i a b (subL i a ha) (subR i b hb)⟩
  · intro all
    have all' : ∀ i, i ∉ R.D.1 → (y'.1.2 i).isSome := fun i hi => by rw [← liveF]; exact all i hi
    have e := eqR all'
    unfold SliceSound at sound
    simp only [fstCut] at sound ⊢
    rw [e]
    exact sound fun i hi => by rw [← e]; simpa using all' i hi
  · intro all
    have all' : ∀ i, i ∉ R.D.1 → (x'.1.2 i).isSome := fun i hi => by rw [← liveF]; exact all i hi
    have e := eqL all'
    have e' := eqR (allR all')
    unfold SliceErrEq at errEq
    simp only [fstCut] at errEq ⊢
    rw [e, e']
    exact errEq fun i hi => by rw [← e]; simpa using all' i hi
  · intro τ hτ all
    have e := eqL all
    have e' := eqR (allR all)
    rw [e] at hτ
    have r := resh τ hτ
    unfold ReshareErrEq at r
    rw [e, e']
    exact r (by rw [← e]; exact all)

end Restrict

/-- **First slice reshare.** Comparing views in the reshare frame preserves the slice invariant
through the reshare and establishes `SplitFree` in the real run without an error. -/
def SliceCompareStep (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E, ∀ x y,
      SliceInv real K R pre s s.tupleBits 0 x y → ViewSound R s.tupleBits y →
      Transports 0 (fun a b => SliceMid real K R pre s s.tupleBits 0 a b ∧
          SplitFree R (fun e : SliceEntry C P E × Shares C E => e.1.1) a)
        (cutPhase R.D (liftNet net₀) 1 (sliceCompareAt (hiddenHash real R.D) K s.tupleBits) x)
        (cutPhase R.D (liftNet net₀) 1 (sliceCompareAt (hiddenHash real R.D) K s.tupleBits) y)

/-- The coupling of the ordinary reshare draws also preserves the first slice reshare invariant
with view comparison. The comparison gives `SplitFree` as in BGIN20 and the weighted view test of
Goyal and Song. -/
theorem sliceCompareStep_of_draws [Fintype E] (draws : SliceReshareDraws K real P) :
    SliceCompareStep real K P := by
  intro R proper s pre path hsym hst net₀ xL xR inv sound
  have h0 : 0 < sliceBits := by unfold sliceBits; omega
  have hdraws := draws R proper s pre path hsym hst net₀ 0 h0 xL xR inv
  obtain ⟨cL₀, cR₀, fr, coinEq, coinsL, coinsR, -, -, -, -, -, -⟩ := id inv
  set N := s.tupleBits
  have rel := fr.before
  obtain ⟨corruptL, corruptR⟩ := checkFrame_corrupt real R pre s fr
  have selfL : ∀ i e, xL.1.2 i = some e → e.1.ctx.self = i := fun i e he => by
    rw [(rel.scheduleL i _ (fr.stateL i e he)).1]
    rfl
  have selfR : ∀ i e, xR.1.2 i = some e → e.1.ctx.self = i := fun i e he => by
    rw [(rel.scheduleR i _ (fr.stateR i e he)).1]
    rfl
  have messages : ∀ i a b c', i ∉ R.D.1 → c' ∈ R.D.1 → xL.1.2 i = some a → xR.1.2 i = some b →
      compareOutAt N a c' = compareOutAt N b c' := by
    intro i a b c' _ hc ha hb
    unfold compareOutAt compareOut
    rw [selfL i a ha, selfR i b hb, coinEq i a b ha hb]
    split_ifs
    · rfl
    · congr 2
      refine List.map_congr_left fun T hT => ?_
      have hT' := (List.mem_filter.1 hT).2
      simp only [decide_eq_true_eq] at hT'
      rw [show a.2.2.2.history T = b.2.2.2.history T from
        fr.knownViews i a b ha hb T ⟨c', hc, hT'.2⟩]
  have common : (∀ k, k ∉ R.D.1 → (xL.1.2 k).isSome) → ∀ k k' a a', xL.1.2 k = some a →
      xL.1.2 k' = some a' → a.2.1 = a'.2.1 := by
    intro all k k' a a' ha ha'
    obtain ⟨τ, hτ⟩ := coinsL.2 all
    rw [hτ k a ha, hτ k' a' ha']
  refine reshareExtraRound_of_mid real K R net₀ xL xR (fun e => e.1.ctx) (fun e => e.2.2.2.label)
    (sliceVal K N 0) (compareOutAt N) (R.label pre + 1 + 2 * 0) 2
    (sliceComparePost K (hiddenHash real R.D) N) (sliceCompareAt (hiddenHash real R.D) K N)
    (sliceCompareAt_oneRound real K R N) fr.adversary fr.live selfL selfR messages _
    (fun _ _ h => h.1) hdraws _ ?_ ?_
  · intro x y m _
    obtain ⟨m', δ, hδ, shiftD⟩ := m
    obtain ⟨c₀, c₁, midAt⟩ := sliceReshare_after K real R s pre net₀ 0 xL xR inv x y m' δ hδ shiftD
      xL.1.1 (fun _ _ => none) x.2.1 le_rfl
    exact ⟨⟨c₀, c₁, sliceMidAt_restrict real K R pre s N 0 midAt (fun _ _ h => by simp at h)
      (fun _ _ h => by simp at h) (fun _ => rfl) rfl m'.2.2.2.2.1 le_rfl
      (le_of_eq (Prod.ext m'.2.2.2.2.1 rfl)) rfl rfl⟩,
      fun _ i j a b ha => by simp at ha⟩
  intro x y m state' sent h' hle
  obtain ⟨m', δ, hδ, shiftD⟩ := m
  obtain ⟨c₀, c₁, midAt⟩ := sliceReshare_after K real R s pre net₀ 0 xL xR inv x y m' δ hδ shiftD
    state' (framePart sent) h' hle
  have eqL := fun i => sliceCompareState_eq real K R N xL.1.2 x.1 sent i
  have eqR := fun i => sliceCompareState_eq real K R N xR.1.2 y.1 sent i
  have liveP := fun i => reshareState_live K R real xL.1.2 xR.1.2 (fun e => e.1.ctx)
    (fun e => e.2.2.2.label) (sliceVal K N 0) 2 _ (sliceReshareRest K (hiddenHash real R.D) N 0)
    xL.2 xR.2 fr.live x y m' (framePart sent) (fun _ _ _ => rfl) i
  set ML := roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
    (reshareExtraMsg real K R (fun e => e.1.ctx) (sliceVal K N 0) (compareOutAt N) 2)
    (sliceComparePost K (hiddenHash real R.D) N) xL.1.2 x.1 sent with hML
  set MR := roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
    (reshareExtraMsg real K R (fun e => e.1.ctx) (sliceVal K N 0) (compareOutAt N) 2)
    (sliceComparePost K (hiddenHash real R.D) N) xR.1.2 y.1 sent with hMR
  set PL := roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
    (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N 0) 2)
    (sliceReshareRest K (hiddenHash real R.D) N 0) xL.1.2 x.1 (framePart sent) with hPL
  set PR := roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
    (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N 0) 2)
    (sliceReshareRest K (hiddenHash real R.D) N 0) xR.1.2 y.1 (framePart sent) with hPR
  have xLive : (∀ k, k ∉ R.D.1 → (x.1 k).isSome) → ∀ k, k ∉ R.D.1 → (xL.1.2 k).isSome :=
    fun all k hk => by
      cases h : xL.1.2 k with
      | none =>
        have := all k hk
        rw [(m'.1 k).1.2 (Or.inr h)] at this
        cases this
      | some _ => rfl
  have yLive : (∀ k, k ∉ R.D.1 → (x.1 k).isSome) → ∀ k, k ∉ R.D.1 → (y.1 k).isSome :=
    fun all k hk => by
      cases h : y.1 k with
      | none =>
        have := all k hk
        rw [(m'.1 k).2.1 h] at this
        cases this
      | some _ => rfl
  have compareIff : (∀ k, k ∉ R.D.1 → (x.1 k).isSome) → ∀ j eL eR, xL.1.2 j = some eL →
      xR.1.2 j = some eR →
      (compareOk eL.1.ctx (viewWeights N eL.2.1) eL.2.2.2.history
          (fun l => Msg.part (sliceCompareInbox real K R N xL.1.2 x.1 sent j l) 0) ↔
        compareOk eR.1.ctx (viewWeights N eR.2.1) eR.2.2.2.history
          (fun l => Msg.part (sliceCompareInbox real K R N xR.1.2 y.1 sent j l) 0)) := by
    intro allx j eL eR heL heR
    have all := xLive allx
    unfold compareOk
    rw [selfL j eL heL, selfR j eR heR, ← coinEq j eL eR heL heR]
    refine forall_congr' fun T => imp_congr_right fun hjT => forall_congr' fun j' =>
      imp_congr_right fun hj'T => imp_congr_right fun ne => ?_
    beta_reduce
    by_cases hD : j' ∈ R.D.1
    · have known : KnownTo R.D.1 T := ⟨j', hD, hj'T⟩
      rw [sliceCompareInbox_corrupt real K R N sent hD, sliceCompareInbox_corrupt real K R N sent hD]
      rw [show eL.2.2.2.history T = eR.2.2.2.history T from fr.knownViews j eL eR heL heR T known]
    · obtain ⟨aL, haL⟩ := Option.isSome_iff_exists.1 (all j' hD)
      have hl := fr.live j'
      rw [haL] at hl
      obtain ⟨aR, haR⟩ := Option.isSome_iff_exists.1 hl.symm
      obtain ⟨rL, hrL⟩ := Option.isSome_iff_exists.1 (allx j' hD)
      obtain ⟨rR, hrR⟩ := Option.isSome_iff_exists.1 (yLive allx j' hD)
      rw [sliceCompareInbox_honest real K R N sent hD haL hrL,
        sliceCompareInbox_honest real K R N sent hD haR hrR]
      have neL : aL.1.ctx.self ≠ j := by rw [selfL j' aL haL]; exact ne
      have neR : aR.1.ctx.self ≠ j := by rw [selfR j' aR haR]; exact ne
      simp only [compareOutAt]
      have eL' := compareOut_elementAt (viewWeights N aL.2.1) aL.2.2.2.history neL hjT
        (by rw [selfL j' aL haL]; exact hj'T)
      have eR' := compareOut_elementAt (viewWeights N aR.2.1) aR.2.2.2.history neR hjT
        (by rw [selfR j' aR haR]; exact hj'T)
      rw [selfL j' aL haL] at eL'
      rw [selfR j' aR haR] at eR'
      rw [eL', eR', ← coinEq j' aL aR haL haR, common all j' j aL eL haL heL]
      by_cases hT : KnownTo R.D.1 T
      · rw [show aL.2.2.2.history T = aR.2.2.2.history T from fr.knownViews j' aL aR haL haR T hT,
          show eL.2.2.2.history T = eR.2.2.2.history T from fr.knownViews j eL eR heL heR T hT]
      · rw [show aL.2.2.2.history T = eL.2.2.2.history T from
            fr.lackedViewsL j' j aL eL haL heL T hT hj'T hjT,
          show aR.2.2.2.history T = eR.2.2.2.history T from
            fr.lackedViewsR j' j aR eR haR heR T hT hj'T hjT]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
  have liveAfter : ∀ i, (ML i).isSome = (MR i).isSome := by
    intro i
    rw [eqL i, eqR i]
    cases hp : PL i with
    | none =>
      have hq : PR i = none := by
        have := liveP i
        rw [hp] at this
        exact Option.not_isSome_iff_eq_none.1 (by rw [← this]; simp)
      rw [hq]
      split_ifs <;> rfl
    | some z =>
      obtain ⟨aL, rL, haL, hrL, hiD, -⟩ := reshareState_some K R real _ _ _ 2 _ xL.1.2 x.1
        (framePart sent) i z hp
      have hl := fr.live i
      rw [haL] at hl
      obtain ⟨aR, haR⟩ := Option.isSome_iff_exists.1 hl.symm
      have allx := roundState_all R.D _ _ _ _ _ _ i z hp
      have iff := compareIff allx i aL aR haL haR
      have hq : (PR i).isSome := by rw [← liveP i, hp]; rfl
      by_cases okL : compareOk aL.1.ctx (viewWeights N aL.2.1) aL.2.2.2.history
          (fun l => Msg.part (sliceCompareInbox real K R N xL.1.2 x.1 sent i l) 0)
      · rw [ite_eq_left (fun e he => by rw [haL] at he; cases he; exact okL),
          ite_eq_left (fun e he => by rw [haR] at he; cases he; exact iff.1 okL)]
        simp [hq]
      · rw [ite_eq_right (fun h => okL (h aL haL)), ite_eq_right (fun h => okL (iff.2 (h aR haR)))]
  have subL : ∀ i e, ML i = some e → PL i = some e := fun i e h => by
    rw [eqL i] at h
    split_ifs at h
    exact h
  have subR : ∀ i e, MR i = some e → PR i = some e := fun i e h => by
    rw [eqR i] at h
    split_ifs at h
    exact h
  refine ⟨⟨c₀, c₁, sliceMidAt_restrict real K R pre s N 0 midAt subL subR liveAfter rfl rfl le_rfl
    le_rfl rfl rfl⟩, ?_⟩
  intro allA
  have allA' : ∀ i, i ∉ R.D.1 → (ML i).isSome := allA
  have allB : ∀ i, i ∉ R.D.1 → (MR i).isSome := fun i hi => by
    rw [← liveAfter i]
    exact allA' i hi
  have entryL : ∀ i z, ML i = some z → ∃ e, xL.1.2 i = some e ∧ z.1.1 = e.1 := fun i z h => by
    obtain ⟨e, r, he, -, -, -, hg⟩ := reshareState_some K R real _ _ _ 2 _ xL.1.2 x.1
      (framePart sent) i z (subL i z h)
    obtain rfl := Option.some.inj hg
    exact ⟨e, he, rfl⟩
  have liveR : ∀ i z, MR i = some z → (∃ e, xR.1.2 i = some e) ∧ ∀ k, k ∉ R.D.1 → (y.1 k).isSome :=
    fun i z h => by
      obtain ⟨e, r, he, -, -, -, -⟩ := reshareState_some K R real _ _ _ 2 _ xR.1.2 y.1
        (framePart sent) i z (subR i z h)
      exact ⟨⟨e, he⟩, roundState_all R.D _ _ _ _ _ _ i z (subR i z h)⟩
  have allX : ∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome := fun i hi => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allA' i hi)
    obtain ⟨e, he, -⟩ := entryL i z hz
    rw [he]
    rfl
  have allY : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allB i hi)
    obtain ⟨⟨e, he⟩, -⟩ := liveR i z hz
    rw [he]
    rfl
  have allYr : ∀ k, k ∉ R.D.1 → (y.1 k).isSome := fun k hk => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allB k hk)
    exact (liveR k z hz).2 k hk
  have okR : ∀ k ek, k ∉ R.D.1 → xR.1.2 k = some ek →
      compareOk ek.1.ctx (viewWeights N ek.2.1) ek.2.2.2.history
        (fun l => Msg.part (sliceCompareInbox real K R N xR.1.2 y.1 sent k l) 0) := by
    intro k ek hk hek
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allB k hk)
    rw [eqR k] at hz
    split_ifs at hz with h
    exact h ek hek
  obtain ⟨τ, hτ⟩ := coinsR.2 allY
  have honestY : ∀ k ek, xR.1.2 k = some ek → k ∉ R.D.1 := fun k ek h hk => by
    rw [corruptR k hk] at h
    cases h
  have valEq : ∀ k k' ek ek', xR.1.2 k = some ek → xR.1.2 k' = some ek' → ∀ T, k ∈ C.holders T →
      k' ∈ C.holders T → viewValue (viewWeights N τ) (ek.2.2.2.history T) =
        viewValue (viewWeights N τ) (ek'.2.2.2.history T) := by
    intro k k' ek ek' hek hek' T hkT hk'T
    by_cases hkk : k' = k
    · subst hkk
      rw [hek] at hek'
      cases hek'
      rfl
    have msg : (fun l => Msg.part (sliceCompareInbox real K R N xR.1.2 y.1 sent k l) 0)
        ek'.1.ctx.self =
        compareOut ek'.1.ctx (viewWeights N ek.2.1) ek'.2.2.2.history ek.1.ctx.self := by
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (allYr k' (honestY k' ek' hek'))
      rw [selfR k' ek' hek', selfR k ek hek]
      show Msg.part (sliceCompareInbox real K R N xR.1.2 y.1 sent k k') 0 = _
      rw [sliceCompareInbox_honest real K R N sent (honestY k' ek' hek') hek' hr']
      unfold compareOutAt
      rw [hτ k' ek' hek', hτ k ek hek]
    have h := viewValue_eq_of_compareOk (viewWeights N ek.2.1) ek.2.2.2.history ek'.2.2.2.history _
      (by rw [selfR k' ek' hek', selfR k ek hek]; exact hkk) msg (okR k ek (honestY k ek hek) hek) T
      (by rw [selfR k ek hek]; exact hkT) (by rw [selfR k' ek' hek']; exact hk'T)
    rw [hτ k ek hek] at h
    exact h.symm
  have sameR : ∀ k k' ek ek', xR.1.2 k = some ek → xR.1.2 k' = some ek' → ∀ T, k ∈ C.holders T →
      k' ∈ C.holders T → ek.2.2.2.history T = ek'.2.2.2.history T := by
    intro k k' ek ek' hek hek' T hkT hk'T
    by_contra hne
    obtain ⟨i, j, a, b, T', ha, hb, hiT, hjT, hv⟩ :=
      sound allY τ hτ ⟨k, k', ek, ek', T, hek, hek', hkT, hk'T, hne⟩
    exact hv (valEq i j a b ha hb T' hiT hjT)
  have partner : ∀ k ak, xL.1.2 k = some ak → ∃ ek, xR.1.2 k = some ek := fun k ak hak => by
    have hl := fr.live k
    rw [hak] at hl
    exact Option.isSome_iff_exists.1 hl.symm
  have sameL : ∀ k k' ak ak', xL.1.2 k = some ak → xL.1.2 k' = some ak' → ∀ T, k ∈ C.holders T →
      k' ∈ C.holders T → ak.2.2.2.history T = ak'.2.2.2.history T := by
    intro k k' ak ak' hak hak' T hkT hk'T
    by_cases hT : KnownTo R.D.1 T
    · obtain ⟨ek, hek⟩ := partner k ak hak
      obtain ⟨ek', hek'⟩ := partner k' ak' hak'
      rw [show ak.2.2.2.history T = ek.2.2.2.history T from fr.knownViews k ak ek hak hek T hT,
        show ak'.2.2.2.history T = ek'.2.2.2.history T from fr.knownViews k' ak' ek' hak' hek' T hT]
      exact sameR k k' ek ek' hek hek' T hkT hk'T
    · exact fr.lackedViewsL k k' ak ak' hak hak' T hT hkT hk'T
  have stEq : cL₀.1.2 = fun i => (xL.1.2 i).map fun e : SliceEntry C P E => e.1 :=
    states_eq_of_live R (fun e : SliceEntry C P E => e.1) cL₀ xL (fun i hi => (rel.corrupt i hi).1)
      fr.stateL allX
  have mapEq : (fun i => (ML i).map fun e : SliceEntry C P E × Shares C E => e.1.1) =
      fun i => (xL.1.2 i).map fun e : SliceEntry C P E => e.1 := by
    funext i
    by_cases hi : i ∈ R.D.1
    · rw [corruptL i hi]
      cases h : ML i with
      | none => rfl
      | some z =>
        obtain ⟨e, he, -⟩ := entryL i z h
        rw [corruptL i hi] at he
        cases he
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allA' i hi)
      obtain ⟨e, he, h1⟩ := entryL i z hz
      rw [hz, he]
      simp only [Option.map_some, h1]
  show NoSplit fun i => (ML i).map fun e : SliceEntry C P E × Shares C E => e.1.1
  rw [mapEq, ← stEq]
  obtain ⟨len, -, lenL, -⟩ := rel.views
  intro i k a b ha hb T hiT hkT
  have ha' := ha
  have hb' := hb
  rw [stEq] at ha' hb'
  obtain ⟨ai, hai, rfl⟩ := Option.map_eq_some_iff.1 ha'
  obtain ⟨bk, hbk, rfl⟩ := Option.map_eq_some_iff.1 hb'
  have pi : ai.1.run.history T <+: ai.2.2.2.history T := (fr.runL i ai hai).2.2 T
  have pk : bk.1.run.history T <+: ai.2.2.2.history T := by
    rw [sameL i k ai bk hai hbk T hiT hkT]
    exact (fr.runL k bk hbk).2.2 T
  exact rel.recordedL i k _ _ ha hb T hiT hkT
    (prefix_eq_of_length pi pk ((lenL i _ ha T hiT).trans (lenL k _ hb T hkT).symm))

/-- `SliceZeroStep` from the round of the reshare with the comparison and the bound of the coin. -/
theorem sliceZeroStep_of_compare [Fintype E] (compare : SliceCompareStep real K P)
    (bound : SliceCoinBound real K P) : SliceZeroStep real K P := by
  intro R proper s pre path hsym hst net₀ x y h sound
  have h0 : 0 < sliceBits := by unfold sliceBits; omega
  refine transports_of_evalDistEq
    (cutPhase_sliceStepAt_zero (hiddenHash real R.D) K s.tupleBits R.D (liftNet net₀) x)
    (cutPhase_sliceStepAt_zero (hiddenHash real R.D) K s.tupleBits R.D (liftNet net₀) y) ?_
  rw [← zero_add (ENNReal.ofReal (2 / (Fintype.card E - 2)))]
  refine ThresholdLeanXmss.Mpc.transports_bind _ _ _ _ _ _ _ _
    (compare R proper s pre path hsym hst net₀ x y h sound) fun x' y' h' => ?_
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b hab => ⟨hab.1, hab.2.1⟩)
    (transports_support (sliceCoin_rel real K bound R proper s pre path hsym hst net₀ 0 h0 x' y' h'.1)
      (fun a => SplitFree R (fun e : SliceEntry C P E => e.1) a) (fun _ => True) (fun a ha => ?_)
      fun _ _ => trivial)
  refine splitFree_of_out R _ _ x' a (cutPhase_out R.D (liftNet net₀) 1 _ x' _
    (fun j' e _ he o ho a hoa => ?_) a ha) h'.2
  obtain ⟨z, rfl⟩ := out_map _ _ o ho a hoa
  exact ⟨e, he, rfl⟩

end ThresholdLeanXmss.Mpc

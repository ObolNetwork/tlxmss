module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckInv

/-!
# A coin round on a cut

Operators draw the PRSS elements, convert their shares and open them. Each surviving entry
advances using its inbox.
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

/-- The draws of a coin of `count` elements at an entry with the context `ctx e` and the round
label `lbl e`. -/
abbrev coinLoc {ρ₀ : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (count : ℕ) (e : ρ₀) :
    OracleComp (unifSpec + StreamWorld hs C) (PrssOutput C E) :=
  checkDraws (hiddenHash real R.D) K (ctx e) 1 count (lbl e)

/-- The coin message opens the converted shares of the draws. -/
abbrev coinOut {ρ₀ : Type} (ctx : ρ₀ → Context C) (count : ℕ) (e : ρ₀) (rz : PrssOutput C E) :
    Mail C E :=
  openShOut (ctx e) (conv K (ctx e) rz.1) count

/-- **Coin draw relation.** The same honest operators draw equal values in both runs, and the
worlds satisfy `DrawInv` at the coin label without a pad. -/
def CoinMid {ρ₀ : Type} (stL : C.Party → Option ρ₀) (ρ : ℕ) (cL₂ cR₂ : World hs C)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C) : Prop :=
  (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ stL i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
    ∀ rL rR, x.1 i = some rL → y.1 i = some rR → rL = rR) ∧
  DrawInv R.D R.keyL R.keyR ρ 1 (fun _ _ => 0) cL₂ cR₂ x.2 y.2

/-- The draws of a coin of all operators are equal in the two runs, for entries of any type. -/
private theorem coinLocals_transports {σ ρ₀ α : Type} (xL xR : (σ × (C.Party → Option ρ₀)) × World hs C)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (ρ count : ℕ)
    (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome) (hash : xL.2.1 = xR.2.1)
    (freshL : FreshFrom R ρ xL.2) (freshR : FreshFrom R ρ xR.2) (window : R.window ρ)
    (keysL : ∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      ctx a = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ lbl a = ρ)
    (keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ)
    (out : ρ₀ → PrssOutput C E → Mail C E)
    (post : ρ₀ → PrssOutput C E → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α)) :
    Transports 0 (CoinMid (E := E) R xL.1.2 ρ xL.2 xR.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound (coinLoc K R real ctx lbl count) out post xL.1.2).1)).run xL.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound (coinLoc K R real ctx lbl count) out post xR.1.2).1)).run xR.2) := by
  have start : DrawInv R.D R.keyL R.keyR ρ 1 (fun _ _ => 0) xL.2 xR.2 xL.2 xR.2 :=
    { hash := hash
      leL := le_rfl
      leR := le_rfl
      newL := fun x hx => Or.inl hx
      newR := fun x hx => Or.inl hx
      cells := fun n pos _ => by
        refine Or.inl ⟨?_, ?_⟩
        · by_contra no
          exact lt_irrefl _ (freshL _ (Option.isSome_iff_ne_none.2 no) window)
        · by_contra no
          exact lt_irrefl _ (freshR _ (Option.isSome_iff_ne_none.2 no) window) }
  refine transports_sequenceFin (DrawInv R.D R.keyL R.keyR ρ 1 (fun _ _ => 0) xL.2 xR.2) _ _
    (fun i (x y : Option (PrssOutput C E)) =>
      (x = none ↔ (i ∈ R.D.1 ∨ xL.1.2 i = none)) ∧ (y = none ↔ x = none) ∧
        ∀ rL rR, x = some rL → y = some rR → rL = rR)
    (fun i wL wR inv => ?_) xL.2 xR.2 start
  unfold roundLocal cutRound
  by_cases hi : i ∈ R.D.1
  · simp only [hi, ite_true, StateT.run_pure]
    exact transports_pure _ _ _ ⟨⟨by simp, Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
  · simp only [hi, ite_false]
    have hlive := live i
    cases ha : xL.1.2 i with
    | none =>
      rw [ha] at hlive
      cases hb : xR.1.2 i with
      | none =>
        simp only [Option.map_none, StateT.run_pure]
        exact transports_pure _ _ _ ⟨⟨by simp, Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
      | some b => rw [hb] at hlive; cases hlive
    | some a =>
      rw [ha] at hlive
      cases hb : xR.1.2 i with
      | none => rw [hb] at hlive; cases hlive
      | some b =>
        simp only [Option.map_some, worldRoles, StateT.run_map]
        obtain ⟨ca, la⟩ := keysL i a hi ha
        obtain ⟨cb, lb⟩ := keysR i b hi hb
        dsimp only [coinLoc]
        rw [ca, la, cb, lb]
        refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
          (transports_map_map (checkDraws_transports K R real ρ 1 xL.2 xR.2 i count wL wR inv) _ _)
        rintro x y ⟨x₀, y₀, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨⟨by simp, by simp, fun rL rR hL hR => by
          obtain rfl : x₀.1 = rL := Option.some.inj hL
          obtain rfl : y₀.1 = rR := Option.some.inj hR
          exact h1⟩, h2⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With equal draws and the same operator at each live entry, the messages of a coin to the
coalition are equal in the two runs. -/
private theorem coinMessages_eq {ρ₀ α : Type} (stL stR : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (lbl : ρ₀ → ℕ) (ρ count : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (cL₂ cR₂ : World hs C)
    (self : ∀ i a b, stL i = some a → stR i = some b → (ctx a).self = (ctx b).self)
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : CoinMid (E := E) R stL ρ cL₂ cR₂ x y) :
    roundMessages R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count)
        (fun e rz inbox => pure (g e rz inbox)) stL x.1 =
      roundMessages R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count)
        (fun e rz inbox => pure (g e rz inbox)) stR y.1 := by
  funext c' i
  unfold roundMessages
  by_cases h : c' ∈ R.D.1 ∧ i ∉ R.D.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    obtain ⟨hx, hy, heq⟩ := mid.1 i
    cases hr : x.1 i with
    | none => rw [hy.2 hr]; rfl
    | some r =>
      obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 fun e => by
        rw [hy.1 e] at hr; cases hr
      obtain rfl := heq r r' hr hr'
      rw [hr']
      have hl : stL i ≠ none := fun e => by
        rw [hx.2 (Or.inr e)] at hr; cases hr
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
      have hlive := live i
      rw [ha] at hlive
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
      have hs := self i a b ha hb
      have hconv : conv K (ctx a) = conv K (ctx b) := by
        funext v g'
        simp only [conv, hs]
      show (cutRound _ _ _ stL).2.1 i r c' = (cutRound _ _ _ stR).2.1 i r c'
      simp only [cutRound, ha, hb, coinOut, openShOut, hconv, hs]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- A coin round from two cuts of entries of any type, by the coupling with equal draws, the
network round, and a bad event of the emulated run with probability at most `ε`. The premises are
the relation `Inv` after the round outside the bad event (`dead`, `after`) and the bound of the bad
event (`hbad`). -/
private theorem coinRound_of_after (net₀ : NetAdversary hs C E) {ρ₀ α : Type}
    (xL xR : (net₀.State × (C.Party → Option ρ₀)) × World hs C)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (ρ count : ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (coinLoc K R real ctx lbl count e) (coinOut K ctx count e)
      (fun rz inbox => pure (g e rz inbox)))
    (adversary : xL.1.1 = xR.1.1) (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (hash : xL.2.1 = xR.2.1) (freshL : FreshFrom R ρ xL.2) (freshR : FreshFrom R ρ xR.2)
    (window : R.window ρ)
    (keysL : ∀ i a, i ∉ R.D.1 → xL.1.2 i = some a →
      ctx a = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧ lbl a = ρ)
    (keysR : ∀ i b, i ∉ R.D.1 → xR.1.2 i = some b →
      ctx b = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧ lbl b = ρ)
    (corrupt : ∀ i ∈ R.D.1, xL.1.2 i = none) (ε : ℝ≥0∞)
    (Inv : (net₀.State × (C.Party → Option α)) × World hs C →
      (net₀.State × (C.Party → Option α)) × World hs C → Prop)
    (Bad : (net₀.State × (C.Party → Option α)) × World hs C → Prop)
    (hbad : Pr{let b ← (cutPhase R.D (liftNet net₀) 1 prog xR)}[Bad b] ≤ ε)
    (dead : ∀ x y, CoinMid (E := E) R xL.1.2 ρ xL.2 xR.2 x y → (∀ i, i ∉ R.D.1 → x.1 i = none) →
      ¬ Bad ((xL.1.1, fun _ => none), y.2) →
        Inv ((xL.1.1, fun _ => none), x.2) ((xL.1.1, fun _ => none), y.2))
    (after : ∀ x y, CoinMid (E := E) R xL.1.2 ρ xL.2 xR.2 x y → ∀ state' sent h', x.2.1 ≤ h' →
      ¬ Bad ((state', roundState R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count) g
          xR.1.2 y.1 sent), (h', y.2.2)) →
        Inv ((state', roundState R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count) g
            xL.1.2 x.1 sent), (h', x.2.2))
          ((state', roundState R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count) g
            xR.1.2 y.1 sent), (h', y.2.2))) :
    Transports ε Inv (cutPhase R.D (liftNet net₀) 1 prog xL)
      (cutPhase R.D (liftNet net₀) 1 prog xR) := by
  have self : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → (ctx a).self = (ctx b).self :=
    fun i a b ha hb => by
      have hi : i ∉ R.D.1 := fun m => by rw [corrupt i m] at ha; cases ha
      rw [(keysL i a hi ha).1, (keysR i b hi hb).1]
      rfl
  have form : ∀ c : (net₀.State × (C.Party → Option ρ₀)) × World hs C,
      cutPhase R.D (liftNet net₀) 1 prog c =
        (OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound
          (coinLoc K R real ctx lbl count) (coinOut K ctx count)
          (fun e rz inbox => pure (g e rz inbox)) c.1.2).1) >>=
            roundRest R.D (liftNet net₀) (coinLoc K R real ctx lbl count) (coinOut K ctx count)
              (fun e rz inbox => pure (g e rz inbox)) c.1.1 c.1.2).run c.2 :=
    fun c => cutPhase_oneRound R.D (liftNet net₀) 0 _ _ _ _ hx c
  rw [form, ← adversary] at hbad
  rw [form, form, ← adversary]
  refine transports_of_bad Bad ?_ hbad (Rel' := fun a b => ∃ x y,
    CoinMid (E := E) R xL.1.2 ρ xL.2 xR.2 x y ∧
    (((∀ i, i ∉ R.D.1 → x.1 i = none) ∧ a = ((xL.1.1, fun _ => none), x.2) ∧
        b = ((xL.1.1, fun _ => none), y.2)) ∨
      ∃ state' sent h', x.2.1 ≤ h' ∧
        a = ((state', roundState R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count) g
          xL.1.2 x.1 sent), (h', x.2.2)) ∧
        b = ((state', roundState R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count) g
          xR.1.2 y.1 sent), (h', y.2.2)))) ?_
  · refine ThresholdLeanXmss.Mpc.transports_mono (zero_add (0 : ℝ≥0∞)).le (fun _ _ h => h)
      (transports_bind_run (coinLocals_transports K R real xL xR ctx lbl ρ count live hash freshL
        freshR window keysL keysR (coinOut K ctx count)
        (fun e rz inbox => pure (g e rz inbox))) fun x y mid => ?_)
    exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b h => ⟨x, y, mid, h⟩)
      (roundRest_transports R.D net₀ (coinLoc K R real ctx lbl count) (coinOut K ctx count) g
        xL.1.1 xL.1.2 xR.1.2 x.1 y.1 x.2 y.2
        ⟨fun h i hi => ((mid.1 i).2.1).2 (h i hi), fun h i hi => ((mid.1 i).2.1).1 (h i hi)⟩
        (coinMessages_eq K R real xL.1.2 xR.1.2 ctx lbl ρ count g xL.2 xR.2 self live x y mid)
        mid.2.hash)
  · rintro a b ⟨x, y, mid, ⟨hd, rfl, rfl⟩ | ⟨state', sent, h', hle, rfl, rfl⟩⟩ hb
    · exact dead x y mid hd hb
    · exact after x y mid state' sent h' hle hb

/-- The inbox of operator `j` in a coin round. -/
abbrev coinInbox {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (count : ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (j : C.Party) : Mail C E :=
  roundInbox R.D sent (fun k => roundStep ((cutRound (coinLoc K R real ctx lbl count)
    (coinOut K ctx count) (fun e rz inbox => pure (g e rz inbox)) st).2.1 k)
    ((cutRound (coinLoc K R real ctx lbl count) (coinOut K ctx count)
      (fun e rz inbox => pure (g e rz inbox)) st).2.2 k) (rs k)) j

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With equal draws and the same operator at each live entry, each inbox of a coin round is the
same in the two runs. -/
theorem coinInbox_eq {ρ₀ α : Type} (stL stR : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (lbl : ρ₀ → ℕ) (ρ count : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (cL₂ cR₂ : World hs C)
    (self : ∀ i a b, stL i = some a → stR i = some b → (ctx a).self = (ctx b).self)
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : CoinMid (E := E) R stL ρ cL₂ cR₂ x y) (sent : C.Party → C.Party → Option (Msg E))
    (j : C.Party) :
    coinInbox K R real ctx lbl count g stL x.1 sent j =
      coinInbox K R real ctx lbl count g stR y.1 sent j := by
  funext k
  unfold coinInbox roundInbox
  by_cases hk : k ∈ R.D.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_left_of_eq_true _ _ (eq_true hk)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_right_of_eq_false _ _ (eq_false hk)]
    dsimp only
    obtain ⟨hx, hy, heq⟩ := mid.1 k
    cases hr : x.1 k with
    | none => rw [hy.2 hr]; rfl
    | some r =>
      obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 fun e => by
        rw [hy.1 e] at hr; cases hr
      obtain rfl := heq r r' hr hr'
      rw [hr']
      have hl : stL k ≠ none := fun e => by
        rw [hx.2 (Or.inr e)] at hr; cases hr
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
      have hlive := live k
      rw [ha] at hlive
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
      have hs := self k a b ha hb
      have hconv : conv K (ctx a) = conv K (ctx b) := by
        funext v g'
        simp only [conv, hs]
      show (cutRound _ _ _ stL).2.1 k r j = (cutRound _ _ _ stR).2.1 k r j
      simp only [cutRound, ha, hb, coinOut, openShOut, hconv, hs]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- An operator with an entry after a round saw no abort frame, so each honest operator had a
local result in the round. -/
theorem roundState_all {ρ₀ ρ α : Type} (D : Coalition C)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ) (out : ρ₀ → ρ → Mail C E)
    (g : ρ₀ → ρ → Mail C E → Option α) (st : C.Party → Option ρ₀) (rs : C.Party → Option ρ)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) (z : α)
    (h : roundState D loc out g st rs sent j = some z) : ∀ k, k ∉ D.1 → (rs k).isSome := by
  intro k hk
  by_contra dead
  rw [Option.not_isSome_iff_eq_none] at dead
  have ab : (C.parties.any fun k' => Msg.isAbort (roundInbox D sent (fun k' => roundStep
      ((cutRound loc out (fun s r inbox => pure (g s r inbox)) st).2.1 k')
      ((cutRound loc out (fun s r inbox => pure (g s r inbox)) st).2.2 k') (rs k')) j k')) = true :=
    List.any_eq_true.2 ⟨k, by simp [Committee.parties], by
      simp [roundInbox, hk, dead, roundStep, Step.delivered, Msg.isAbort]⟩
  unfold roundState at h
  revert h
  cases rs j <;> cases st j <;> simp [ab]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An entry after a coin round comes from an entry and a draw of an honest operator. -/
theorem coinState_some {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (count : ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (j : C.Party) (z : α)
    (h : roundState R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count) g st rs sent j =
      some z) :
    ∃ e r, st j = some e ∧ rs j = some r ∧
      g e r (coinInbox K R real ctx lbl count g st rs sent j) = some z := by
  unfold roundState at h
  cases hr : rs j with
  | none => rw [hr] at h; cases h
  | some r =>
    cases hs' : st j with
    | none => rw [hr, hs'] at h; cases h
    | some a =>
      rw [hr, hs'] at h
      dsimp only at h
      split_ifs at h
      exact ⟨a, r, rfl, rfl, h⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With equal draws, the same operator at each live entry, and last steps that are defined
together for the same operator, the same operators have an entry after a coin round in the two
runs. -/
theorem coinState_live {ρ₀ α : Type} (stL stR : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (lbl : ρ₀ → ℕ) (ρ count : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (cL₂ cR₂ : World hs C)
    (self : ∀ i a b, stL i = some a → stR i = some b → (ctx a).self = (ctx b).self)
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (hg : ∀ a b r inbox, (ctx a).self = (ctx b).self → (g a r inbox).isSome = (g b r inbox).isSome)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : CoinMid (E := E) R stL ρ cL₂ cR₂ x y) (sent : C.Party → C.Party → Option (Msg E))
    (j : C.Party) :
    (roundState R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count) g stL x.1 sent j).isSome =
      (roundState R.D (coinLoc K R real ctx lbl count) (coinOut K ctx count) g stR y.1 sent j).isSome := by
  have inbox := coinInbox_eq K R real stL stR ctx lbl ρ count g cL₂ cR₂ self live x y mid sent j
  unfold coinInbox at inbox
  unfold roundState
  rw [inbox]
  obtain ⟨hx, hy, heq⟩ := mid.1 j
  cases hr : x.1 j with
  | none => rw [hy.2 hr]
  | some r =>
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 fun e => by
      rw [hy.1 e] at hr; cases hr
    obtain rfl := heq r r' hr hr'
    rw [hr']
    have hl : stL j ≠ none := fun e => by
      rw [hx.2 (Or.inr e)] at hr; cases hr
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
    have hlive := live j
    rw [ha] at hlive
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
    rw [ha, hb]
    dsimp only
    split_ifs
    · rfl
    · rfl
    · exact hg a b r _ (self j a b ha hb)

/-- A coin round preserves the state before the check and the views. Each surviving entry advances
to the next label. -/
theorem coinFrame_next {pre : Program P} {s : Sym} {σ ρ₀ α : Type} {st₀ : ρ₀ → ExecState C P}
    {run₀ : ρ₀ → RunState C} {st : α → ExecState C P} {run : α → RunState C}
    {label bound : ℕ} (label' bound' : ℕ) {cL₀ cR₀ : Cut C P (World hs C) σ}
    {xL xR : (σ × (C.Party → Option ρ₀)) × World hs C}
    (frame : CheckFrame real R pre s st₀ run₀ label bound cL₀ cR₀ xL xR)
    (yL yR : (σ × (C.Party → Option α)) × World hs C) (hlabel : label' = label + 1)
    (hbound : bound ≤ bound') (adversary : yL.1.1 = yR.1.1)
    (live : ∀ i, (yL.1.2 i).isSome = (yR.1.2 i).isSome) (hash : yL.2.1 = yR.2.1)
    (growsL : xL.2 ≤ yL.2) (growsR : xR.2 ≤ yR.2)
    (freshL : FreshFrom R label' yL.2) (freshR : FreshFrom R label' yR.2)
    (shapeL : ∀ i e', yL.1.2 i = some e' → ∃ e, xL.1.2 i = some e ∧ st e' = st₀ e ∧
      run e' = { run₀ e with label := (run₀ e).label + 1 })
    (shapeR : ∀ i e', yR.1.2 i = some e' → ∃ e, xR.1.2 i = some e ∧ st e' = st₀ e ∧
      run e' = { run₀ e with label := (run₀ e).label + 1 }) :
    CheckFrame real R pre s st run label' bound' cL₀ cR₀ yL yR := by
  subst hlabel
  obtain ⟨len, hlen, hlenL, hlenR⟩ := frame.views
  refine
    { before := frame.before
      growsL := frame.growsL.trans growsL
      growsR := frame.growsR.trans growsR
      stateL := fun i e' h => ?_
      stateR := fun i e' h => ?_
      adversary := adversary
      live := live
      hash := hash
      freshL := freshL
      freshR := freshR
      runL := fun i e' h => ?_
      runR := fun i e' h => ?_
      knownViews := fun i a b ha hb T hT => ?_
      lackedViewsL := fun i i' a b ha hb T hT hi hi' => ?_
      lackedViewsR := fun i i' a b ha hb T hT hi hi' => ?_
      views := ⟨len, fun T => (hlen T).trans hbound, fun i a ha T hT => ?_,
        fun i a ha T hT => ?_⟩ }
  · obtain ⟨e, he, h1, -⟩ := shapeL i e' h
    rw [h1]
    exact frame.stateL i e he
  · obtain ⟨e, he, h1, -⟩ := shapeR i e' h
    rw [h1]
    exact frame.stateR i e he
  · obtain ⟨e, he, h1, h2⟩ := shapeL i e' h
    obtain ⟨r1, r2, r3⟩ := frame.runL i e he
    rw [h1, h2]
    exact ⟨by rw [r1], r2, r3⟩
  · obtain ⟨e, he, h1, h2⟩ := shapeR i e' h
    obtain ⟨r1, r2, r3⟩ := frame.runR i e he
    rw [h1, h2]
    exact ⟨by rw [r1], r2, r3⟩
  · obtain ⟨ea, hea, -, ha2⟩ := shapeL i a ha
    obtain ⟨eb, heb, -, hb2⟩ := shapeR i b hb
    rw [ha2, hb2]
    exact frame.knownViews i ea eb hea heb T hT
  · obtain ⟨ea, hea, -, ha2⟩ := shapeL i a ha
    obtain ⟨eb, heb, -, hb2⟩ := shapeL i' b hb
    rw [ha2, hb2]
    exact frame.lackedViewsL i i' ea eb hea heb T hT hi hi'
  · obtain ⟨ea, hea, -, ha2⟩ := shapeR i a ha
    obtain ⟨eb, heb, -, hb2⟩ := shapeR i' b hb
    rw [ha2, hb2]
    exact frame.lackedViewsR i i' ea eb hea heb T hT hi hi'
  · obtain ⟨e, he, -, h2⟩ := shapeL i a ha
    rw [h2]
    exact hlenL i e he T hT
  · obtain ⟨e, he, -, h2⟩ := shapeR i a ha
    rw [h2]
    exact hlenR i e he T hT

/-- At the coin label, the frame supplies the keys, labels and live operators for
`coinRound_of_after`. -/
theorem coinRound_of_frame {pre : Program P} {s : Sym} (net₀ : NetAdversary hs C E)
    {ρ₀ α : Type} {st₀ : ρ₀ → ExecState C P} {run₀ : ρ₀ → RunState C} {bound : ℕ}
    {cL₀ cR₀ : Cut C P (World hs C) net₀.State}
    (xL xR : (net₀.State × (C.Party → Option ρ₀)) × World hs C) (ρ count : ℕ)
    (frame : CheckFrame real R pre s st₀ run₀ ρ bound cL₀ cR₀ xL xR) (window : R.window ρ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (coinLoc K R real (fun e => (st₀ e).ctx) (fun e => (run₀ e).label)
      count e) (coinOut K (fun e => (st₀ e).ctx) count e) (fun rz inbox => pure (g e rz inbox)))
    (ε : ℝ≥0∞)
    (Inv : (net₀.State × (C.Party → Option α)) × World hs C →
      (net₀.State × (C.Party → Option α)) × World hs C → Prop)
    (Bad : (net₀.State × (C.Party → Option α)) × World hs C → Prop)
    (hbad : Pr{let b ← (cutPhase R.D (liftNet net₀) 1 prog xR)}[Bad b] ≤ ε)
    (dead : ∀ x y, CoinMid (E := E) R xL.1.2 ρ xL.2 xR.2 x y → (∀ i, i ∉ R.D.1 → x.1 i = none) →
      ¬ Bad ((xL.1.1, fun _ => none), y.2) →
        Inv ((xL.1.1, fun _ => none), x.2) ((xL.1.1, fun _ => none), y.2))
    (after : ∀ x y, CoinMid (E := E) R xL.1.2 ρ xL.2 xR.2 x y → ∀ state' sent h', x.2.1 ≤ h' →
      ¬ Bad ((state', roundState R.D (coinLoc K R real (fun e => (st₀ e).ctx)
          (fun e => (run₀ e).label) count) (coinOut K (fun e => (st₀ e).ctx) count) g
          xR.1.2 y.1 sent), (h', y.2.2)) →
        Inv ((state', roundState R.D (coinLoc K R real (fun e => (st₀ e).ctx)
            (fun e => (run₀ e).label) count) (coinOut K (fun e => (st₀ e).ctx) count) g
            xL.1.2 x.1 sent), (h', x.2.2))
          ((state', roundState R.D (coinLoc K R real (fun e => (st₀ e).ctx)
            (fun e => (run₀ e).label) count) (coinOut K (fun e => (st₀ e).ctx) count) g
            xR.1.2 y.1 sent), (h', y.2.2))) :
    Transports ε Inv (cutPhase R.D (liftNet net₀) 1 prog xL)
      (cutPhase R.D (liftNet net₀) 1 prog xR) :=
  coinRound_of_after K R real net₀ xL xR (fun e => (st₀ e).ctx) (fun e => (run₀ e).label) ρ count g
    prog hx frame.adversary frame.live frame.hash frame.freshL frame.freshR window
    (fun i a _ ha => ⟨(frame.before.scheduleL i (st₀ a) (frame.stateL i a ha)).1,
      (frame.runL i a ha).1⟩)
    (fun i b _ hb => ⟨(frame.before.scheduleR i (st₀ b) (frame.stateR i b hb)).1,
      (frame.runR i b hb).1⟩)
    (frame.corruptL real R pre s (liftNet net₀)) ε Inv Bad hbad dead after

omit R in
/-- The `Conv` share of the draw of operator `j`. -/
def coinShare {ρ₀ : Type} (ctx : ρ₀ → Context C) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option (PrssOutput C E)) (j : C.Party) : ℕ → E :=
  match st j, rs j with
  | some a, some r => conv K (ctx a) r.1
  | _, _ => 0

/-- Element `k` of the coin of the honest draws, the interpolation of the honest `Conv` shares of
element `k`. -/
def honestCoinAt {ρ₀ : Type} (ctx : ρ₀ → Context C) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option (PrssOutput C E)) (k : ℕ) : E :=
  interpolate K R.D.1 (fun j => coinShare K ctx st rs j k) 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An accepted coin of `count` elements at an honest operator has element `k` of the coin of the
honest draws at each `k < count`, when each honest operator has an entry and a draw. -/
theorem openShValue_eq_honestCoinAt {ρ₀ α : Type} (count : ℕ) (ctx : ρ₀ → Context C)
    (lbl : ρ₀ → ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (hself : ∀ i a, st i = some a → (ctx a).self = i)
    (live : ∀ j, j ∉ R.D.1 → ∃ a r, st j = some a ∧ rs j = some r)
    (i : C.Party) (e : ρ₀) (r : PrssOutput C E) (he : st i = some e) (hr : rs i = some r)
    (ok : openShOk K (ctx e) (conv K (ctx e) r.1) count
      (coinInbox K R real ctx lbl count g st rs sent i)) (k : ℕ) (hk : k < count) :
    openShValue K (ctx e) (conv K (ctx e) r.1) (coinInbox K R real ctx lbl count g st rs sent i) k =
      honestCoinAt K R ctx st rs k := by
  let v := coinShare K ctx st rs
  have hvi : v (ctx e).self = conv K (ctx e) r.1 := by
    simp only [v, coinShare, hself i e he, he, hr]
  have hin : ∀ j, j ∉ R.D.1 → j ≠ (ctx e).self →
      coinInbox K R real ctx lbl count g st rs sent i j = some (.elements (vector count (v j))) := by
    intro j hj hne
    obtain ⟨b, rb, hb, hrb⟩ := live j hj
    have hvj : v j = conv K (ctx b) rb.1 := by
      simp only [v, coinShare, hb, hrb]
    have hji : i ≠ (ctx b).self := by
      rw [hself j b hb, ← hself i e he]
      exact Ne.symm hne
    show (if j ∈ R.D.1 then _ else _) = _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
    simp only [hrb, roundStep, cutRound, hb, coinOut, hvj]
    show openShOut (ctx b) (conv K (ctx b) rb.1) count i = _
    simp [openShOut, hji]
  have h := openShValue_eq_interpolate K R (ctx e) v count _ hin (hvi ▸ ok) k hk
  rw [hvi] at h
  exact h

end ThresholdLeanXmss.Mpc

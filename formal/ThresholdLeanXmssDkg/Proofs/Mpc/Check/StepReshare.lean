module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepHalving

/-!
# A reshare round of the check on entries of any type

A reshare of the check (`extendMult`) is one round.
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

/-- The draws of a reshare of `count` elements at an entry. -/
abbrev reshareLoc {ρ₀ : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (count : ℕ) (e : ρ₀) :
    OracleComp (unifSpec + StreamWorld hs C) (PrssOutput C E) :=
  checkDraws (hiddenHash real R.D) K (ctx e) 0 count (lbl e)

/-- The outbox of a reshare of the values `val e` at an entry. -/
abbrev reshareMsg {ρ₀ : Type} (ctx : ρ₀ → Context C) (val : ρ₀ → ℕ → E) (count : ℕ) (e : ρ₀)
    (rz : PrssOutput C E) : Mail C E :=
  reshareOut (hiddenHash real R.D) K (ctx e) (val e) count rz

/-- The honest holders of a hidden term that no operator fills draw the same values. -/
def ReshareAgree (count : ℕ) (rs : C.Party → Option (PrssOutput C E)) : Prop :=
  ∀ i i' r r', i ∉ R.D.1 → i' ∉ R.D.1 → rs i = some r → rs i' = some r' → ∀ T,
    ¬ KnownTo R.D.1 T → T ∉ filledTerms K → i ∈ C.holders T → i' ∈ C.holders T →
      ∀ g < count, r.1 T g = r'.1 T g

/-- The relation after the draws of a reshare from the entries `stL`, `stR`. The same honest
operators draw, the values `u_i` of a known filled term and the draws of the known terms are
equal, the holders of a hidden term agree in each run, and the worlds grow with new stream inputs
only at the label `ρ`. -/
def ReshareMid {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (val : ρ₀ → ℕ → E) (count ρ : ℕ) (cL cR : World hs C)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C) : Prop :=
  (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ stL i = none)) ∧ (y.1 i = none ↔ x.1 i = none)) ∧
  (∀ i a b rL rR, stL i = some a → stR i = some b → x.1 i = some rL → y.1 i = some rR →
    (KnownTo R.D.1 (K.filled i) → ∀ g < count,
      reshareU K (ctx a) (val a) rL g = reshareU K (ctx b) (val b) rR g) ∧
    ∀ T, KnownTo R.D.1 T → ∀ g < count, rL.1 T g = rR.1 T g) ∧
  ReshareAgree K R count x.1 ∧ ReshareAgree K R count y.1 ∧
  x.2.1 = y.2.1 ∧ cL ≤ x.2 ∧ cR ≤ y.2 ∧
  (∀ z, (x.2.2 z).isSome → (cL.2 z).isSome ∨ z.2.1 = ρ) ∧
  (∀ z, (y.2.2 z).isSome → (cR.2 z).isSome ∨ z.2.1 = ρ)

/-- The hidden draws of the real run are the draws of the emulated run plus a shift `δ` that is zero
at the known keys. -/
def ReshareShift (δ : KeyName C → ℕ → E) (count : ℕ)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C) : Prop :=
  (∀ n, ¬ Hidden R.D n → δ n = fun _ => 0) ∧
  ∀ i rL rR, i ∉ R.D.1 → x.1 i = some rL → y.1 i = some rR →
    (∀ T, ∀ g < count, rL.1 T g = rR.1 T g + if i ∈ C.holders T then δ (.term T) g else 0) ∧
    ∀ j (h : i ≠ j), ∀ g < count, rL.2 j g = rR.2 j g + δ (.pair (C.pairOf i j h)) g

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `ReshareMid` and the same operator at each live entry, the messages of a reshare to the
coalition are equal in the two runs. -/
theorem reshareMessages_eq {ρ₀ α : Type} (stL stR : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E) (count ρ : ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (cL cR : World hs C)
    (selfL : ∀ i a, stL i = some a → (ctx a).self = i)
    (selfR : ∀ i b, stR i = some b → (ctx b).self = i)
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : ReshareMid K R stL stR ctx val count ρ cL cR x y) :
    roundMessages R.D (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count)
        (fun e rz inbox => pure (g e rz inbox)) stL x.1 =
      roundMessages R.D (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count)
        (fun e rz inbox => pure (g e rz inbox)) stR y.1 := by
  funext c' i
  unfold roundMessages
  by_cases h : c' ∈ R.D.1 ∧ i ∉ R.D.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    obtain ⟨hx, hy⟩ := mid.1 i
    cases hr : x.1 i with
    | none => rw [hy.2 hr]; rfl
    | some rL =>
      obtain ⟨rR, hrR⟩ := Option.ne_none_iff_exists'.1 fun e => by
        rw [hy.1 e] at hr; cases hr
      rw [hrR]
      have hl : stL i ≠ none := fun e => by
        rw [hx.2 (Or.inr e)] at hr; cases hr
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
      have hlive := live i
      rw [ha] at hlive
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
      have sa := selfL i a ha
      have sb := selfR i b hb
      have hu := ((mid.2.1 i a b rL rR ha hb hr hrR).1)
      show (cutRound _ _ _ stL).2.1 i rL c' = (cutRound _ _ _ stR).2.1 i rR c'
      simp only [cutRound, ha, hb, reshareMsg, reshareOut, sa, sb]
      by_cases hc : c' ≠ i ∧ c' ∈ C.holders (K.filled i)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        have e := hu ⟨c', h.1, hc.2⟩
        congr 2
        unfold vector
        exact List.map_congr_left fun g hg => by
          exact e g (List.mem_range.1 hg)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- A reshare round from two cuts of entries of any type, by a coupling of the draws that keeps a
relation `Mid` with `ReshareMid` (`draws`, `toMid`), the network round, and a bad event of the
emulated run with probability at most `ε`. The premises `dead` and `after` read `Mid`. -/
theorem reshareRound_of_mid (net₀ : NetAdversary hs C E) {ρ₀ α : Type}
    (xL xR : (net₀.State × (C.Party → Option ρ₀)) × World hs C)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E) (ρ count : ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (reshareLoc K R real ctx lbl count e)
      (reshareMsg K R real ctx val count e) (fun rz inbox => pure (g e rz inbox)))
    (adversary : xL.1.1 = xR.1.1) (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (selfL : ∀ i a, xL.1.2 i = some a → (ctx a).self = i)
    (selfR : ∀ i b, xR.1.2 i = some b → (ctx b).self = i)
    (Mid : (C.Party → Option (PrssOutput C E)) × World hs C →
      (C.Party → Option (PrssOutput C E)) × World hs C → Prop)
    (toMid : ∀ x y, Mid x y → ReshareMid K R xL.1.2 xR.1.2 ctx val count ρ xL.2 xR.2 x y)
    (draws : Transports 0 Mid
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count)
          (fun e rz inbox => pure (g e rz inbox)) xL.1.2).1)).run xL.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count)
          (fun e rz inbox => pure (g e rz inbox)) xR.1.2).1)).run xR.2))
    (ε : ℝ≥0∞)
    (Inv : (net₀.State × (C.Party → Option α)) × World hs C →
      (net₀.State × (C.Party → Option α)) × World hs C → Prop)
    (Bad : (net₀.State × (C.Party → Option α)) × World hs C → Prop)
    (hbad : Pr{let b ← (cutPhase R.D (liftNet net₀) 1 prog xR)}[Bad b] ≤ ε)
    (dead : ∀ x y, Mid x y →
      (∀ i, i ∉ R.D.1 → x.1 i = none) → ¬ Bad ((xL.1.1, fun _ => none), y.2) →
        Inv ((xL.1.1, fun _ => none), x.2) ((xL.1.1, fun _ => none), y.2))
    (after : ∀ x y, Mid x y →
      ∀ state' sent h', x.2.1 ≤ h' →
      ¬ Bad ((state', roundState R.D (reshareLoc K R real ctx lbl count)
          (reshareMsg K R real ctx val count) g xR.1.2 y.1 sent), (h', y.2.2)) →
        Inv ((state', roundState R.D (reshareLoc K R real ctx lbl count)
            (reshareMsg K R real ctx val count) g xL.1.2 x.1 sent), (h', x.2.2))
          ((state', roundState R.D (reshareLoc K R real ctx lbl count)
            (reshareMsg K R real ctx val count) g xR.1.2 y.1 sent), (h', y.2.2))) :
    Transports ε Inv (cutPhase R.D (liftNet net₀) 1 prog xL)
      (cutPhase R.D (liftNet net₀) 1 prog xR) := by
  have form : ∀ c : (net₀.State × (C.Party → Option ρ₀)) × World hs C,
      cutPhase R.D (liftNet net₀) 1 prog c =
        (OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound
          (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count)
          (fun e rz inbox => pure (g e rz inbox)) c.1.2).1) >>=
            roundRest R.D (liftNet net₀) (reshareLoc K R real ctx lbl count)
              (reshareMsg K R real ctx val count)
              (fun e rz inbox => pure (g e rz inbox)) c.1.1 c.1.2).run c.2 :=
    fun c => cutPhase_oneRound R.D (liftNet net₀) 0 _ _ _ _ hx c
  rw [form, ← adversary] at hbad
  rw [form, form, ← adversary]
  refine transports_of_bad Bad ?_ hbad (Rel' := fun a b => ∃ x y, Mid x y ∧
    (((∀ i, i ∉ R.D.1 → x.1 i = none) ∧ a = ((xL.1.1, fun _ => none), x.2) ∧
        b = ((xL.1.1, fun _ => none), y.2)) ∨
      ∃ state' sent h', x.2.1 ≤ h' ∧
        a = ((state', roundState R.D (reshareLoc K R real ctx lbl count)
          (reshareMsg K R real ctx val count) g xL.1.2 x.1 sent), (h', x.2.2)) ∧
        b = ((state', roundState R.D (reshareLoc K R real ctx lbl count)
          (reshareMsg K R real ctx val count) g xR.1.2 y.1 sent), (h', y.2.2)))) ?_
  · refine ThresholdLeanXmss.Mpc.transports_mono (zero_add (0 : ℝ≥0∞)).le (fun _ _ h => h)
      (transports_bind_run draws fun x y m => ?_)
    have mid := toMid x y m
    exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b h => ⟨x, y, m, h⟩)
      (roundRest_transports R.D net₀ (reshareLoc K R real ctx lbl count)
        (reshareMsg K R real ctx val count) g xL.1.1 xL.1.2 xR.1.2 x.1 y.1 x.2 y.2
        ⟨fun h i hi => ((mid.1 i).2).2 (h i hi), fun h i hi => ((mid.1 i).2).1 (h i hi)⟩
        (reshareMessages_eq K R real xL.1.2 xR.1.2 ctx lbl val count ρ g xL.2 xR.2 selfL selfR
          live x y mid)
        mid.2.2.2.2.1)
  · rintro a b ⟨x, y, mid, ⟨hd, rfl, rfl⟩ | ⟨state', sent, h', hle, rfl, rfl⟩⟩ hb
    · exact dead x y mid hd hb
    · exact after x y mid state' sent h' hle hb

/-- The inbox of operator `j` in a reshare round. -/
abbrev reshareInbox {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E)
    (count : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option (PrssOutput C E)) (sent : C.Party → C.Party → Option (Msg E))
    (j : C.Party) : Mail C E :=
  roundInbox R.D sent (fun k => roundStep ((cutRound (reshareLoc K R real ctx lbl count)
    (reshareMsg K R real ctx val count) (fun e rz inbox => pure (g e rz inbox)) st).2.1 k)
    ((cutRound (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count)
      (fun e rz inbox => pure (g e rz inbox)) st).2.2 k) (rs k)) j

section Inbox

variable {ρ₀ α : Type} {ctx : ρ₀ → Context C} {lbl : ρ₀ → ℕ} {val : ρ₀ → ℕ → E} {count : ℕ}
  {g : ρ₀ → PrssOutput C E → Mail C E → Option α} {st : C.Party → Option ρ₀}
  {rs : C.Party → Option (PrssOutput C E)} {sent : C.Party → C.Party → Option (Msg E)}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The inbox receives the message that a coalition member chooses. -/
theorem reshareInbox_corrupt {j k : C.Party} (hk : k ∈ R.D.1) :
    reshareInbox K R real ctx lbl val count g st rs sent j k = sent k j := by
  simp [reshareInbox, roundInbox, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An honest operator without draws sends an abort frame. -/
theorem reshareInbox_dead {j k : C.Party} (hk : k ∉ R.D.1) (hr : rs k = none) :
    reshareInbox K R real ctx lbl val count g st rs sent j k = some .abort := by
  simp [reshareInbox, roundInbox, hk, hr, roundStep, Step.delivered]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The inbox receives the honest reshare message from an operator with an entry and draws. -/
theorem reshareInbox_honest {j k : C.Party} {a : ρ₀} {r : PrssOutput C E} (hk : k ∉ R.D.1)
    (ha : st k = some a) (hr : rs k = some r) :
    reshareInbox K R real ctx lbl val count g st rs sent j k =
      reshareOut (hiddenHash real R.D) K (ctx a) (val a) count r j := by
  simp [reshareInbox, roundInbox, hk, hr, roundStep, Step.delivered, cutRound, ha]

end Inbox

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An outgoing reshare message carries no abort. -/
theorem reshareOut_isAbort (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (ctx : Context C) (v : ℕ → E) (count : ℕ) (rz : PrssOutput C E) (j : C.Party) :
    Msg.isAbort (reshareOut hash K ctx v count rz j) = false := by
  unfold reshareOut
  split_ifs <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An entry after a reshare round comes from an entry and a draw of an honest operator with no
abort frame in its inbox. -/
theorem reshareState_some {ρ₀ α : Type} (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
    (val : ρ₀ → ℕ → E) (count : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (st : C.Party → Option ρ₀) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) (z : α)
    (h : roundState R.D (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count) g
      st rs sent j = some z) :
    ∃ e r, st j = some e ∧ rs j = some r ∧ j ∉ R.D.1 ∧
      (∀ k, Msg.isAbort (reshareInbox K R real ctx lbl val count g st rs sent j k) = false) ∧
      g e r (reshareInbox K R real ctx lbl val count g st rs sent j) = some z := by
  unfold roundState at h
  cases hr : rs j with
  | none => rw [hr] at h; cases h
  | some r =>
    cases hs' : st j with
    | none => rw [hr, hs'] at h; cases h
    | some a =>
      rw [hr, hs'] at h
      dsimp only at h
      split_ifs at h with h1 h2
      refine ⟨a, r, rfl, rfl, h1, fun k => ?_, h⟩
      have := List.any_eq_false.1 (Bool.eq_false_iff.2 h2) k (by simp [Committee.parties])
      simpa using this

section Known

variable {ρ₀ α : Type} (stL stR : C.Party → Option ρ₀) (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ)
  (val : ρ₀ → ℕ → E) (count ρ : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
  (cL cR : World hs C) (selfL : ∀ i a, stL i = some a → (ctx a).self = i)
  (selfR : ∀ i b, stR i = some b → (ctx b).self = i)
  (live : ∀ i, (stL i).isSome = (stR i).isSome)
  (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
  (mid : ReshareMid K R stL stR ctx val count ρ cL cR x y)
  (sent : C.Party → C.Party → Option (Msg E))
include selfL selfR live mid

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The message from an operator that fills a known term is the same in the two runs. -/
private theorem reshareInbox_known (i j : C.Party) (hj : KnownTo R.D.1 (K.filled j)) :
    reshareInbox K R real ctx lbl val count g stL x.1 sent i j =
      reshareInbox K R real ctx lbl val count g stR y.1 sent i j := by
  by_cases hD : j ∈ R.D.1
  · rw [reshareInbox_corrupt K R real hD, reshareInbox_corrupt K R real hD]
  · obtain ⟨hx, hy⟩ := mid.1 j
    cases hr : x.1 j with
    | none => rw [reshareInbox_dead K R real hD hr, reshareInbox_dead K R real hD (hy.2 hr)]
    | some rL =>
      obtain ⟨rR, hrR⟩ := Option.ne_none_iff_exists'.1 fun e => by
        rw [hy.1 e] at hr; cases hr
      have hl : stL j ≠ none := fun e => by
        rw [hx.2 (Or.inr e)] at hr; cases hr
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
      have hlive := live j
      rw [ha] at hlive
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
      rw [reshareInbox_honest K R real hD ha hr, reshareInbox_honest K R real hD hb hrR]
      have hu := (mid.2.1 j a b rL rR ha hb hr hrR).1 hj
      unfold reshareOut
      rw [selfL j a ha, selfR j b hb]
      by_cases hc : i ≠ j ∧ i ∈ C.holders (K.filled j)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        congr 2
        unfold vector
        exact List.map_congr_left fun g hg => hu g (List.mem_range.1 hg)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The new share of a known term is the same in the two runs. -/
theorem reshareZ_known (i : C.Party) (a b : ρ₀) (rL rR : PrssOutput C E) (ha : stL i = some a)
    (hb : stR i = some b) (hrL : x.1 i = some rL) (hrR : y.1 i = some rR) (T : C.Term)
    (hT : KnownTo R.D.1 T) (k : ℕ) (hk : k < count) :
    reshareZ (hiddenHash real R.D) K (ctx a) (val a) count rL
        (reshareInbox K R real ctx lbl val count g stL x.1 sent i) T k =
      reshareZ (hiddenHash real R.D) K (ctx b) (val b) count rR
        (reshareInbox K R real ctx lbl val count g stR y.1 sent i) T k := by
  have hm := mid.2.1 i a b rL rR ha hb hrL hrR
  unfold reshareZ
  rw [selfL i a ha, selfR i b hb]
  split_ifs with h1 h2
  · rfl
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjT : K.filled j = T := (Finset.mem_filter.1 hj).2
    split_ifs with h3
    · subst h3
      exact hm.1 (hjT ▸ hT) k hk
    · rw [reshareInbox_known K R real stL stR ctx lbl val count ρ g cL cR selfL selfR live x y mid
        sent i j (hjT ▸ hT)]
  · exact hm.2 T hT k hk

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] selfL selfR in
/-- With last steps that always give a value, the same operators have an entry after a reshare
round in the two runs. -/
theorem reshareState_live (hg : ∀ e r inbox, (g e r inbox).isSome) (j : C.Party) :
    (roundState R.D (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count) g
        stL x.1 sent j).isSome =
      (roundState R.D (reshareLoc K R real ctx lbl count) (reshareMsg K R real ctx val count) g
        stR y.1 sent j).isSome := by
  have hab : (C.parties.any fun k =>
      Msg.isAbort (reshareInbox K R real ctx lbl val count g stL x.1 sent j k)) =
      (C.parties.any fun k =>
        Msg.isAbort (reshareInbox K R real ctx lbl val count g stR y.1 sent j k)) := by
    congr 1
    funext k
    by_cases hD : k ∈ R.D.1
    · rw [reshareInbox_corrupt K R real hD, reshareInbox_corrupt K R real hD]
    · obtain ⟨hx, hy⟩ := mid.1 k
      cases hr : x.1 k with
      | none => rw [reshareInbox_dead K R real hD hr, reshareInbox_dead K R real hD (hy.2 hr)]
      | some rL =>
        obtain ⟨rR, hrR⟩ := Option.ne_none_iff_exists'.1 fun e => by
          rw [hy.1 e] at hr; cases hr
        have hl : stL k ≠ none := fun e => by
          rw [hx.2 (Or.inr e)] at hr; cases hr
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
        have hlive := live k
        rw [ha] at hlive
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
        rw [reshareInbox_honest K R real hD ha hr, reshareInbox_honest K R real hD hb hrR,
          reshareOut_isAbort, reshareOut_isAbort]
  unfold roundState
  obtain ⟨hx, hy⟩ := mid.1 j
  cases hr : x.1 j with
  | none => rw [hy.2 hr]
  | some r =>
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 fun e => by
      rw [hy.1 e] at hr; cases hr
    rw [hr']
    have hl : stL j ≠ none := fun e => by
      rw [hx.2 (Or.inr e)] at hr; cases hr
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
    have hlive := live j
    rw [ha] at hlive
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
    rw [ha, hb]
    dsimp only
    split_ifs with h1 h2 h3 h3 <;> first
      | rfl
      | rw [hg, hg]
      | exact absurd (h2.symm.trans hab).symm h3
      | exact absurd (h3.symm.trans hab.symm).symm h2

end Known

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A holder of the term that an operator fills reads the value `u` of that operator. -/
theorem unpack_reshareOut (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (ctx : Context C) (v : ℕ → E) (count : ℕ) (rz : PrssOutput C E) (c : C.Party)
    (hc : c ≠ ctx.self) (held : c ∈ C.holders (K.filled ctx.self)) (k : ℕ) (hk : k < count) :
    (elementCodec hash K).unpack (reshareOut hash K ctx v count rz c) k = reshareU K ctx v rz k := by
  unfold reshareOut
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hc, held⟩)]
  simp [elementCodec, Msg.elementAt, vector, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In one run, two honest operators with an entry after a reshare round have the same new share of
a term that the coalition lacks. -/
theorem reshareZ_lacked {ρ₀ α : Type} (st : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E) (count : ℕ) (g : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (self : ∀ i a, st i = some a → (ctx a).self = i) (rs : C.Party → Option (PrssOutput C E))
    (hrs : ∀ j r, rs j = some r → ∃ a, st j = some a) (agree : ReshareAgree K R count rs)
    (sent : C.Party → C.Party → Option (Msg E)) (i i' : C.Party) (a a' : ρ₀)
    (r r' : PrssOutput C E) (ha : st i = some a) (ha' : st i' = some a') (hr : rs i = some r)
    (hr' : rs i' = some r') (hi : i ∉ R.D.1) (hi' : i' ∉ R.D.1)
    (abort : ∀ k, Msg.isAbort (reshareInbox K R real ctx lbl val count g st rs sent i k) = false)
    (abort' : ∀ k, Msg.isAbort (reshareInbox K R real ctx lbl val count g st rs sent i' k) = false)
    (T : C.Term) (hT : ¬ KnownTo R.D.1 T) (hold : i ∈ C.holders T) (hold' : i' ∈ C.holders T)
    (k : ℕ) (hk : k < count) :
    reshareZ (hiddenHash real R.D) K (ctx a) (val a) count r
        (reshareInbox K R real ctx lbl val count g st rs sent i) T k =
      reshareZ (hiddenHash real R.D) K (ctx a') (val a') count r'
        (reshareInbox K R real ctx lbl val count g st rs sent i') T k := by
  have sa := self i a ha
  have sa' := self i' a' ha'
  have live : ∀ j, j ∉ R.D.1 → ∃ b rb, st j = some b ∧ rs j = some rb := fun j hj => by
    cases hrj : rs j with
    | none =>
      have := abort j
      rw [reshareInbox_dead K R real hj hrj] at this
      cases this
    | some rb =>
      obtain ⟨b, hb⟩ := hrs j rb hrj
      exact ⟨b, rb, hb, rfl⟩
  unfold reshareZ
  have c : ¬ (i ∉ C.holders T ∨ count ≤ k) := by simp [hold, hk]
  have c' : ¬ (i' ∉ C.holders T ∨ count ≤ k) := by simp [hold', hk]
  rw [sa, sa', ite_eq_right_of_eq_false _ _ (eq_false c), ite_eq_right_of_eq_false _ _ (eq_false c')]
  split_ifs with hF
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjT : K.filled j = T := (Finset.mem_filter.1 hj).2
    have hjD : j ∉ R.D.1 := fun m => hT ⟨j, m, hjT ▸ K.filled_held j⟩
    obtain ⟨b, rb, hb, hrb⟩ := live j hjD
    have sb := self j b hb
    have read : ∀ c (hc : c ≠ j) (hct : c ∈ C.holders T) (inbox : Mail C E)
        (h : inbox j = reshareOut (hiddenHash real R.D) K (ctx b) (val b) count rb c),
        (elementCodec (hiddenHash real R.D) K).unpack (inbox j) k =
          reshareU K (ctx b) (val b) rb k := fun c hc hct inbox h => by
      rw [h]
      exact unpack_reshareOut K _ (ctx b) (val b) count rb c (sb ▸ hc) (by rw [sb, hjT]; exact hct)
        k hk
    by_cases h1 : j = i <;> by_cases h2 : j = i'
    · subst h1
      subst h2
      rw [ha] at ha'
      rw [hr] at hr'
      obtain rfl := Option.some.inj ha'
      obtain rfl := Option.some.inj hr'
      rfl
    · subst h1
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false h2), read i' (Ne.symm h2) hold' _ (reshareInbox_honest K R real hjD hb hrb)]
      rw [ha] at hb
      rw [hr] at hrb
      obtain rfl := Option.some.inj hb
      obtain rfl := Option.some.inj hrb
      rfl
    · subst h2
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true rfl), read i (Ne.symm h1) hold _ (reshareInbox_honest K R real hjD hb hrb)]
      rw [ha'] at hb
      rw [hr'] at hrb
      obtain rfl := Option.some.inj hb
      obtain rfl := Option.some.inj hrb
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2), read i (Ne.symm h1) hold _ (reshareInbox_honest K R real hjD hb hrb),
        read i' (Ne.symm h2) hold' _ (reshareInbox_honest K R real hjD hb hrb)]
  · exact agree i i' r r' hi hi' hr hr' T hT hF hold hold' k hk

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The new part of a view after a reshare has `elementBits` bits for each filled position. -/
private theorem length_flatMap_elementBits (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (f : ℕ → E) (l : List ℕ) :
    (l.flatMap ((elementCodec hash K).toBits ∘ f)).length = l.length * elementBits := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [elementCodec]
    ring

/-- The frame after a reshare round. Each new entry keeps the state before the check, and its run
state is the run state of the reshare with the new shares `zs`. The new shares of a known term are
equal in the two runs (`knownZ`), and the holders of a lacked term agree in each run. -/
theorem reshareFrame_next {pre : Program P} {s : Sym} {σ ρ₀ α : Type} {st₀ : ρ₀ → ExecState C P}
    {run₀ : ρ₀ → RunState C} {st : α → ExecState C P} {run : α → RunState C}
    {label bound : ℕ} (label' bound' count : ℕ) {cL₀ cR₀ : Cut C P (World hs C) σ}
    {xL xR : (σ × (C.Party → Option ρ₀)) × World hs C}
    (frame : CheckFrame real R pre s st₀ run₀ label bound cL₀ cR₀ xL xR)
    (yL yR : (σ × (C.Party → Option α)) × World hs C) (zs : α → Shares C E)
    (hlabel : label' = label + 1) (hbound : bound + count * elementBits ≤ bound')
    (adversary : yL.1.1 = yR.1.1)
    (live : ∀ i, (yL.1.2 i).isSome = (yR.1.2 i).isSome) (hash : yL.2.1 = yR.2.1)
    (growsL : xL.2 ≤ yL.2) (growsR : xR.2 ≤ yR.2)
    (freshL : FreshFrom R label' yL.2) (freshR : FreshFrom R label' yR.2)
    (shapeL : ∀ i e', yL.1.2 i = some e' → ∃ e, xL.1.2 i = some e ∧ st e' = st₀ e ∧
      run e' = reshareRun (hiddenHash real R.D) K (st₀ e).ctx count (zs e') (run₀ e))
    (shapeR : ∀ i e', yR.1.2 i = some e' → ∃ e, xR.1.2 i = some e ∧ st e' = st₀ e ∧
      run e' = reshareRun (hiddenHash real R.D) K (st₀ e).ctx count (zs e') (run₀ e))
    (knownZ : ∀ i a b, yL.1.2 i = some a → yR.1.2 i = some b → ∀ T, KnownTo R.D.1 T →
      i ∈ C.holders T → ∀ k < count, zs a T k = zs b T k)
    (lackedZL : ∀ i i' a b, yL.1.2 i = some a → yL.1.2 i' = some b → ∀ T, ¬ KnownTo R.D.1 T →
      i ∈ C.holders T → i' ∈ C.holders T → ∀ k < count, zs a T k = zs b T k)
    (lackedZR : ∀ i i' a b, yR.1.2 i = some a → yR.1.2 i' = some b → ∀ T, ¬ KnownTo R.D.1 T →
      i ∈ C.holders T → i' ∈ C.holders T → ∀ k < count, zs a T k = zs b T k) :
    CheckFrame real R pre s st run label' bound' cL₀ cR₀ yL yR := by
  subst hlabel
  obtain ⟨len, hlen, hlenL, hlenR⟩ := frame.views
  have selfL : ∀ i e, xL.1.2 i = some e → (st₀ e).ctx.self = i := fun i e he => by
    rw [(frame.before.scheduleL i (st₀ e) (frame.stateL i e he)).1]
    rfl
  have selfR : ∀ i e, xR.1.2 i = some e → (st₀ e).ctx.self = i := fun i e he => by
    rw [(frame.before.scheduleR i (st₀ e) (frame.stateR i e he)).1]
    rfl
  set H := hiddenHash real R.D
  set pos : C.Term → List ℕ := fun T =>
    (List.range count).filter fun g => (filler K .peer T g).isSome with hpos
  have tail : ∀ (z z' : Shares C E) T, (∀ k < count, z T k = z' T k) →
      (pos T).flatMap ((elementCodec H K).toBits ∘ z T) =
        (pos T).flatMap ((elementCodec H K).toBits ∘ z' T) := fun z z' T h =>
    List.flatMap_congr fun k hk => by
      rw [Function.comp_apply, Function.comp_apply,
        h k (List.mem_range.1 (List.mem_filter.1 hk).1)]
  have posLen : ∀ T, (pos T).length ≤ count := fun T =>
    (List.length_filter_le _ _).trans (List.length_range).le
  have history : ∀ (ctx : Context C) (z : Shares C E) (st' : RunState C) T,
      (reshareRun H K ctx count z st').history T = if ctx.self ∈ C.holders T then
        st'.history T ++ (pos T).flatMap ((elementCodec H K).toBits ∘ z T) else st'.history T :=
    fun _ _ _ _ => rfl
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
      views := ⟨fun T => len T + (pos T).length * elementBits, fun T => ?_,
        fun i a ha T hT => ?_, fun i a ha T hT => ?_⟩ }
  · obtain ⟨e, he, h1, -⟩ := shapeL i e' h
    rw [h1]
    exact frame.stateL i e he
  · obtain ⟨e, he, h1, -⟩ := shapeR i e' h
    rw [h1]
    exact frame.stateR i e he
  · obtain ⟨e, he, h1, h2⟩ := shapeL i e' h
    obtain ⟨r1, r2, r3⟩ := frame.runL i e he
    rw [h1, h2]
    refine ⟨by simp [reshareRun, r1], r2, fun T => (r3 T).trans ?_⟩
    rw [history]
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
  · obtain ⟨e, he, h1, h2⟩ := shapeR i e' h
    obtain ⟨r1, r2, r3⟩ := frame.runR i e he
    rw [h1, h2]
    refine ⟨by simp [reshareRun, r1], r2, fun T => (r3 T).trans ?_⟩
    rw [history]
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
  · obtain ⟨ea, hea, -, ha2⟩ := shapeL i a ha
    obtain ⟨eb, heb, -, hb2⟩ := shapeR i b hb
    rw [ha2, hb2, history, history, selfL i ea hea, selfR i eb heb,
      frame.knownViews i ea eb hea heb T hT]
    split_ifs with hi
    · rw [tail (zs a) (zs b) T (knownZ i a b ha hb T hT hi)]
    · rfl
  · obtain ⟨ea, hea, -, ha2⟩ := shapeL i a ha
    obtain ⟨eb, heb, -, hb2⟩ := shapeL i' b hb
    rw [ha2, hb2, history, history, selfL i ea hea, selfL i' eb heb,
      ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hi'),
      frame.lackedViewsL i i' ea eb hea heb T hT hi hi',
      tail (zs a) (zs b) T (lackedZL i i' a b ha hb T hT hi hi')]
  · obtain ⟨ea, hea, -, ha2⟩ := shapeR i a ha
    obtain ⟨eb, heb, -, hb2⟩ := shapeR i' b hb
    rw [ha2, hb2, history, history, selfR i ea hea, selfR i' eb heb,
      ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hi'),
      frame.lackedViewsR i i' ea eb hea heb T hT hi hi',
      tail (zs a) (zs b) T (lackedZR i i' a b ha hb T hT hi hi')]
  · show len T + (pos T).length * elementBits ≤ bound'
    have := hlen T
    have := Nat.mul_le_mul_right elementBits (posLen T)
    omega
  · obtain ⟨e, he, -, h2⟩ := shapeL i a ha
    rw [h2, history, selfL i e he, ite_eq_left_of_eq_true _ _ (eq_true hT), List.length_append,
      hlenL i e he T hT, length_flatMap_elementBits]
  · obtain ⟨e, he, -, h2⟩ := shapeR i a ha
    rw [h2, history, selfR i e he, ite_eq_left_of_eq_true _ _ (eq_true hT), List.length_append,
      hlenR i e he T hT, length_flatMap_elementBits]

end ThresholdLeanXmss.Mpc

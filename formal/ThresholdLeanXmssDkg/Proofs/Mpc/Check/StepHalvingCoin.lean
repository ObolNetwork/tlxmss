module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepErrEq

/-!
# The coin of the halving steps

The coin of halving step `j` transports `HalvingMid j` to `HalvingInv (j + 1)` with the error of one
challenge (`halvingCoin_rel`), and with the reshare it gives `HalvingSteps` (`halvingSteps_of`).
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

section Steps

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) [Fintype E]

/-- The coin of halving step `j` transports `HalvingMid j` to `HalvingInv (j + 1)` with the error
of one challenge, from the bound of its bad event in the emulated run. -/
private theorem halvingCoin_rel (bound : HalvingCoinBound real K P) (R : Run C P) (proper : R.Proper)
    (s : Sym) (pre : Program P) (path : pre ++ [.check] <+: R.program)
    (hsym : pre.symFrom Sym.start = some s) (hst : s.stage = .rerandomized)
    (net₀ : NetAdversary hs C E) (j : ℕ) (hj : j < halvings s.tupleBits - sliceBits)
    (xL xR : (net₀.State × (C.Party → Option (HeadEntry C P E × Shares C E))) × World hs C)
    (mid : HalvingMid real K R pre s s.tupleBits j xL xR) :
    Transports (ENNReal.ofReal (2 / (Fintype.card E - 2)))
      (HalvingInv real K R pre s s.tupleBits (j + 1))
      (cutPhase R.D (liftNet net₀) 1 (halvingCoinAt (hiddenHash real R.D) K s.tupleBits j) xL)
      (cutPhase R.D (liftNet net₀) 1 (halvingCoinAt (hiddenHash real R.D) K s.tupleBits j) xR) := by
  obtain ⟨cL₀, cR₀, hmid⟩ := mid
  have hb := bound R proper s pre path hsym hst net₀ j hj cL₀ cR₀ xL xR hmid
  obtain ⟨frame, convs, claimPre, outs, -, errEq, resh⟩ := hmid
  set N := s.tupleBits
  set ρ := R.label pre + 1 + 2 * (sliceBits + j) + 1 with hρ
  have window : R.window ρ := by
    have w := R.window_check proper hsym path (k := 2 * (sliceBits + j) + 2)
      (by have h2 : halvings s.tupleBits = halvings N := rfl; omega)
    rwa [show R.label pre + (2 * (sliceBits + j) + 2) = ρ by omega] at w
  have self : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b →
      a.1.1.ctx.self = b.1.1.ctx.self := fun i a b ha hb => by
    rw [(frame.before.scheduleL i a.1.1 (frame.stateL i a ha)).1,
      (frame.before.scheduleR i b.1.1 (frame.stateR i b hb)).1]
    rfl
  have label : R.label pre + 1 + 2 * (sliceBits + (j + 1)) = ρ + 1 := by omega
  have bnd : s.tupleCounts.sum + elementBits * (2 * (sliceBits + j) + 2) ≤
      s.tupleCounts.sum + elementBits * (2 * (sliceBits + (j + 1))) := le_of_eq (by ring)
  refine coinRound_of_frame K R real net₀ xL xR ρ 1 frame window (halvingCoinPost K N j)
    (halvingCoinAt (hiddenHash real R.D) K N j)
    (fun e => halvingCoinAt_oneRound K (hiddenHash real R.D) N j e)
    _ _ (fun b => ¬ HalvingSound K R N (j + 1) cR₀ b) hb ?_ ?_
  · intro x y m _ _
    exact ⟨cL₀, cR₀, coinFrame_next R real _ _ frame _ _ label bnd rfl (fun _ => rfl) m.2.hash
        m.2.leL m.2.leR (by rw [label]; exact freshFrom_succ R ρ xL.2 x.2 frame.freshL m.2.newL)
        (by rw [label]; exact freshFrom_succ R ρ xR.2 y.2 frame.freshR m.2.newR)
        (fun i e h => by simp at h) (fun i e h => by simp at h),
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun i a b h => by simp at h⟩,
      ⟨fun _ => 0, fun _ => 0, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun i a b h => by simp at h⟩,
      halvingSound_none K R N (j + 1) cR₀ xL.1.1 y.2,
      fun _ _ => ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun i a b h => by simp at h⟩, rfl⟩⟩
  · intro x y m state' sent h' hle' hbad
    have inbox := coinInbox_eq K R real xL.1.2 xR.1.2 halvingCtx
      halvingLbl ρ 1 (halvingCoinPost K N j) xL.2 xR.2 self frame.live x y m sent
    have liveNew := coinState_live K R real xL.1.2 xR.1.2 halvingCtx
      halvingLbl ρ 1 (halvingCoinPost K N j) xL.2 xR.2 self frame.live
      (fun a b r inbox h => halvingCoinPost_self K N j a b h r inbox) x y m sent
    have grows : ∀ (c w : World hs C), c ≤ w → w.1 ≤ h' → c ≤ (h', w.2) := fun c w hcw hw =>
      Prod.le_def.2 ⟨(Prod.le_def.1 hcw).1.trans hw, (Prod.le_def.1 hcw).2⟩
    have shape : ∀ (st : C.Party → Option (HeadEntry C P E × Shares C E))
        (rs : C.Party → Option (PrssOutput C E)) (i : C.Party) (e' : HeadEntry C P E),
        roundState R.D (coinLoc K R real halvingCtx halvingLbl 1)
          (coinOut K halvingCtx 1) (halvingCoinPost K N j) st rs sent i = some e' →
        ∃ e r, st i = some e ∧ rs i = some r ∧ e'.1 = e.1.1 ∧
          e'.2.1 = halvingNext K N e.1.1.ctx j e.1.2.1 e.2
            (openedCoin K e.1.1.ctx r (coinInbox K R real halvingCtx
              halvingLbl 1 (halvingCoinPost K N j) st rs sent i)) ∧
          e'.2.2 = ({ e.1.2.2 with label := e.1.2.2.label + 1 } : RunState C) := by
      intro st rs i e' h
      obtain ⟨e, r, he, hr, hp⟩ := coinState_some K R real halvingCtx halvingLbl 1
        (halvingCoinPost K N j) st rs sent i e' h
      obtain rfl := halvingCoinPost_some K N j e r _ e' hp
      exact ⟨e, r, he, hr, rfl, rfl, rfl⟩
    have selfL : ∀ i a, xL.1.2 i = some a → a.1.1.ctx.self = i := fun i a ha =>
      (frame.before.scheduleL i a.1.1 (frame.stateL i a ha)).1 ▸ rfl
    have selfR : ∀ i a, xR.1.2 i = some a → a.1.1.ctx.self = i := fun i a ha =>
      (frame.before.scheduleR i a.1.1 (frame.stateR i a ha)).1 ▸ rfl
    obtain ⟨rL, hrL⟩ : ∃ rL : C.Party → E, ∀ i e r, xL.1.2 i = some e → x.1 i = some r →
        rL i = openedCoin K e.1.1.ctx r (coinInbox K R real halvingCtx
          halvingLbl 1 (halvingCoinPost K N j) xL.1.2 x.1 sent i) :=
      ⟨fun i => match xL.1.2 i, x.1 i with
        | some e, some r => openedCoin K e.1.1.ctx r (coinInbox K R real halvingCtx
          halvingLbl 1 (halvingCoinPost K N j) xL.1.2 x.1 sent i)
        | _, _ => 0, fun i e r he hr => by simp only [he, hr]⟩
    obtain ⟨rR, hrR⟩ : ∃ rR : C.Party → E, ∀ i e r, xR.1.2 i = some e → y.1 i = some r →
        rR i = openedCoin K e.1.1.ctx r (coinInbox K R real halvingCtx
          halvingLbl 1 (halvingCoinPost K N j) xR.1.2 y.1 sent i) :=
      ⟨fun i => match xR.1.2 i, y.1 i with
        | some e, some r => openedCoin K e.1.1.ctx r (coinInbox K R real halvingCtx
          halvingLbl 1 (halvingCoinPost K N j) xR.1.2 y.1 sent i)
        | _, _ => 0, fun i e r he hr => by simp only [he, hr]⟩
    have hLR : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → ∀ ra rb, x.1 i = some ra →
        y.1 i = some rb → rL i = rR i := fun i ea eb hea heb ra rb hra hrb => by
      obtain rfl : ra = rb := (m.1 i).2.2 ra rb hra hrb
      rw [hrL i ea ra hea hra, hrR i eb ra heb hrb, inbox i]
      exact (openedCoin_self K (self i ea eb hea heb) ra _).1
    refine ⟨cL₀, cR₀, coinFrame_next R real _ _ frame _ _ label bnd rfl liveNew rfl
        (grows xL.2 x.2 m.2.leL hle') (grows xR.2 y.2 m.2.leR (m.2.hash ▸ hle'))
        (by rw [label]; exact freshFrom_succ R ρ xL.2 (h', x.2.2) frame.freshL m.2.newL)
        (by rw [label]; exact freshFrom_succ R ρ xR.2 (h', y.2.2) frame.freshR m.2.newR)
        (fun i e' h => by
          obtain ⟨e, -, he, -, h1, -, h3⟩ := shape _ _ i e' h
          exact ⟨e, he, h1, h3⟩)
        (fun i e' h => by
          obtain ⟨e, -, he, -, h1, -, h3⟩ := shape _ _ i e' h
          exact ⟨e, he, h1, h3⟩), ?_, ?_, not_not.1 hbad, ?_⟩
    swap
    · obtain ⟨W, W', agreeW, preW⟩ := claimPre
      obtain ⟨outsK, outsL, outsR⟩ := outs
      refine ⟨fun i => halvingClaimPre (rL i) (W i) (((xL.1.2 i).map (·.2)).getD 0),
        fun i => halvingClaimPre (rR i) (W' i) (((xR.1.2 i).map (·.2)).getD 0),
        fun all i i' T hT hi hi' => ?_, fun i a b ha hb => ?_⟩
      · have hon : ∀ k, k ∈ C.holders T → k ∉ R.D.1 := fun k hk hD => hT ⟨k, hD, hk⟩
        have cL := halvingCoin_honest K real R N j xL.1.2 x.1 sent selfL all
        have cR := halvingCoin_honest K real R N j xR.1.2 y.1 sent selfR fun k hk => by
          rw [← liveNew k]
          exact all k hk
        have liveL : ∀ k, k ∉ R.D.1 → (xL.1.2 k).isSome := fun k hk => by
          obtain ⟨e, -, he, -⟩ := cL k hk
          simp [he]
        obtain ⟨ea, ra, hea, hra, ca⟩ := cL i (hon i hi)
        obtain ⟨eb, rb, heb, hrb, cb⟩ := cL i' (hon i' hi')
        obtain ⟨ea', ra', hea', hra', ca'⟩ := cR i (hon i hi)
        obtain ⟨eb', rb', heb', hrb', cb'⟩ := cR i' (hon i' hi')
        have hW := agreeW liveL i i' T hT hi hi'
        simp only [hea, heb, hea', heb', Option.map_some, Option.getD_some]
        rw [hrL i ea ra hea hra, hrL i' eb rb heb hrb, hrR i ea' ra' hea' hra',
          hrR i' eb' rb' heb' hrb', ca, cb, ca', cb']
        exact ⟨halvingClaimPre_congr _ _ _ _ _ T hW.1 (outsL i i' ea eb hea heb T hT hi hi'),
          halvingClaimPre_congr _ _ _ _ _ T hW.2 (outsR i i' ea' eb' hea' heb' T hT hi hi')⟩
      · obtain ⟨ea, ra, hea, hra, ha1, ha2, -⟩ := shape _ _ i a ha
        obtain ⟨eb, rb, heb, hrb, hb1, hb2, -⟩ := shape _ _ i b hb
        obtain ⟨pa, pb, pk⟩ := preW i ea eb hea heb
        have e := hLR i ea eb hea heb ra rb hra hrb
        simp only [hea, heb, Option.map_some, Option.getD_some]
        refine ⟨?_, ?_, fun T hT => ?_⟩
        · show a.2.1.2.2 = conv K a.1.ctx _ 0
          rw [ha2, ha1, ← hrL i ea ra hea hra]
          exact halvingNext_claimPre K N ea.1.1.ctx j ea.1.2.1 ea.2 _ (W i) pa
        · show b.2.1.2.2 = conv K b.1.ctx _ 0
          rw [hb2, hb1, ← hrR i eb rb heb hrb]
          exact halvingNext_claimPre K N eb.1.1.ctx j eb.1.2.1 eb.2 _ (W' i) pb
        · rw [e]
          exact halvingClaimPre_congr _ _ _ _ _ T (pk T hT) (outsK i ea eb hea heb T hT)
    obtain ⟨U, V, U', V', agree, convs'⟩ := convs
    refine ⟨fun i => halvingFold N j (rL i) (U i), fun i => halvingFold N j (rL i) (V i),
      fun i => halvingFold N j (rR i) (U' i), fun i => halvingFold N j (rR i) (V' i), ?_, ?_⟩
    · intro all i i' T hT hi hi'
      have hon : ∀ k, k ∈ C.holders T → k ∉ R.D.1 := fun k hk hD => hT ⟨k, hD, hk⟩
      have cL := halvingCoin_honest K real R N j xL.1.2 x.1 sent selfL all
      have cR := halvingCoin_honest K real R N j xR.1.2 y.1 sent selfR fun k hk => by
        rw [← liveNew k]
        exact all k hk
      have liveL : ∀ k, k ∉ R.D.1 → (xL.1.2 k).isSome := fun k hk => by
        obtain ⟨e, -, he, -⟩ := cL k hk
        simp [he]
      have eqL : ∀ k, k ∉ R.D.1 → rL k = honestCoinAt K R halvingCtx xL.1.2 x.1 0 := fun k hk => by
        obtain ⟨e, r, he, hr, hc⟩ := cL k hk
        rw [hrL k e r he hr, hc]
      have eqR : ∀ k, k ∉ R.D.1 → rR k = honestCoinAt K R halvingCtx xR.1.2 y.1 0 := fun k hk => by
        obtain ⟨e, r, he, hr, hc⟩ := cR k hk
        rw [hrR k e r he hr, hc]
      obtain ⟨hU, hV, hU', hV'⟩ := agree liveL i i' T hT hi hi'
      dsimp only
      rw [eqL i (hon i hi), eqL i' (hon i' hi'), eqR i (hon i hi), eqR i' (hon i' hi')]
      exact ⟨halvingFold_congr N j _ _ _ T hU, halvingFold_congr N j _ _ _ T hV,
        halvingFold_congr N j _ _ _ T hU', halvingFold_congr N j _ _ _ T hV'⟩
    · intro i a b ha hb
      obtain ⟨ea, ra, hea, hra, ha1, ha2, -⟩ := shape _ _ i a ha
      obtain ⟨eb, rb, heb, hrb, hb1, hb2, -⟩ := shape _ _ i b hb
      have hra' := hrL i ea ra hea hra
      have hrb' := hrR i eb rb heb hrb
      obtain rfl : ra = rb := (m.1 i).2.2 ra rb hra hrb
      have hr : openedCoin K ea.1.1.ctx ra (coinInbox K R real halvingCtx
            halvingLbl 1 (halvingCoinPost K N j) xL.1.2 x.1 sent i) =
          openedCoin K eb.1.1.ctx ra (coinInbox K R real halvingCtx
            halvingLbl 1 (halvingCoinPost K N j) xR.1.2 y.1 sent i) := by
        rw [inbox i]
        exact (openedCoin_self K (self i ea eb hea heb) ra _).1
      have hLR : rL i = rR i := by rw [hra', hrb', hr]
      obtain ⟨hu, hv, hu', hv', hk⟩ := convs' i ea eb hea heb
      obtain ⟨cu, cv⟩ := halvingNext_conv K N j ea.1.1.ctx ea.1.2.1 ea.2 (rL i) (U i) (V i) hu hv
      obtain ⟨cu', cv'⟩ := halvingNext_conv K N j eb.1.1.ctx eb.1.2.1 eb.2 (rR i) (U' i) (V' i)
        hu' hv'
      refine ⟨?_, ?_, ?_, ?_, fun T hT => ?_⟩
      · rw [ha2, ha1, ← hra']
        exact cu
      · rw [ha2, ha1, ← hra']
        exact cv
      · rw [hb2, hb1, ← hrb']
        exact cu'
      · rw [hb2, hb1, ← hrb']
        exact cv'
      · dsimp only
        rw [hLR]
        exact ⟨halvingFold_congr N j _ _ _ T (hk T hT).1, halvingFold_congr N j _ _ _ T (hk T hT).2⟩
    · refine halvingErrEq_coin K R N j cL₀ xL xR _ _ (fun all => ?_) liveNew errEq resh
      have cL := halvingCoin_honest K real R N j xL.1.2 x.1 sent selfL all
      refine ⟨honestCoinAt K R halvingCtx xL.1.2 x.1 0, fun i e' h => ?_, fun i e' h => ?_⟩
      · obtain ⟨ea, ra, hea, hra, h1, h2, -⟩ := shape _ _ i e' h
        have hi : i ∉ R.D.1 := fun hD => by
          rw [frame.corruptL real R pre s (liftNet net₀) i hD] at hea
          cases hea
        obtain ⟨e, r, he, hr, hc⟩ := cL i hi
        rw [hea] at he
        cases he
        rw [hra] at hr
        cases hr
        exact ⟨ea, hea, h1, by rw [h2, hc]⟩
      · obtain ⟨eb, rb, heb, hrb, h1, h2, -⟩ := shape _ _ i e' h
        have hi : i ∉ R.D.1 := fun hD => by
          rw [frame.corruptR real R pre s (liftNet net₀) i hD] at heb
          cases heb
        obtain ⟨ea, ra, hea, hra, hc⟩ := cL i hi
        have e := hLR i ea eb hea heb ra rb hra hrb
        rw [hrL i ea ra hea hra, hrR i eb rb heb hrb, hc] at e
        exact ⟨eb, heb, h1, by rw [h2, ← e]⟩

/-- `HalvingSteps` from the reshare and the bound of the coin. -/
theorem halvingSteps_of (reshare : HalvingReshareStep real K P)
    (bound : HalvingCoinBound real K P) : HalvingSteps real K P := by
  intro R proper s pre path hsym hst net₀ j hj x y h
  refine transports_of_evalDistEq
    (cutPhase_halvingStepAt (hiddenHash real R.D) K s.tupleBits R.D (liftNet net₀) j x)
    (cutPhase_halvingStepAt (hiddenHash real R.D) K s.tupleBits R.D (liftNet net₀) j y) ?_
  rw [← zero_add (ENNReal.ofReal (2 / (Fintype.card E - 2)))]
  exact ThresholdLeanXmss.Mpc.transports_bind _ _ _ _ _ _ _ _
    (reshare R proper s pre path hsym hst net₀ j hj x y h)
    fun x' y' h' => halvingCoin_rel real K bound R proper s pre path hsym hst net₀ j hj x' y' h'

end Steps

end ThresholdLeanXmss.Mpc

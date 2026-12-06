module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepErrEq

/-!
# The coin of the slice steps

The coin of slice step `j` transports `SliceMid j` to `SliceInv (j + 1)` with the error of one
challenge (`sliceCoin_rel`), and with the reshare it gives `SliceSteps` (`sliceSteps_of`).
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

/-- The coin of slice step `j` transports `SliceMid j` to `SliceInv (j + 1)` with the error of one
challenge, from the bound of its bad event in the emulated run. -/
theorem sliceCoin_rel (bound : SliceCoinBound real K P) (R : Run C P) (proper : R.Proper)
    (s : Sym) (pre : Program P) (path : pre ++ [.check] <+: R.program)
    (hsym : pre.symFrom Sym.start = some s) (hst : s.stage = .rerandomized)
    (net₀ : NetAdversary hs C E) (j : ℕ) (hj : j < sliceBits)
    (xL xR : (net₀.State × (C.Party → Option (SliceEntry C P E × Shares C E))) × World hs C)
    (mid : SliceMid real K R pre s s.tupleBits j xL xR) :
    Transports (ENNReal.ofReal (2 / (Fintype.card E - 2)))
      (SliceInv real K R pre s s.tupleBits (j + 1))
      (cutPhase R.D (liftNet net₀) 1 (sliceCoinAt (hiddenHash real R.D) K s.tupleBits j) xL)
      (cutPhase R.D (liftNet net₀) 1 (sliceCoinAt (hiddenHash real R.D) K s.tupleBits j) xR) := by
  obtain ⟨cL₀, cR₀, hmid⟩ := mid
  have hb := bound R proper s pre path hsym hst net₀ j hj cL₀ cR₀ xL xR hmid
  obtain ⟨frame, coins, coinsL, coinsR, agreeL, agreeR, known, claimPre, outs, soundR, errEq,
    resh⟩ := hmid
  set N := s.tupleBits
  set ρ := R.label pre + 1 + 2 * j + 1 with hρ
  have hle : sliceBits ≤ halvings N := Nat.le_add_right _ _
  have window : R.window ρ := by
    have w := R.window_check proper hsym path (k := 2 * j + 2)
      (by have h2 : halvings s.tupleBits = halvings N := rfl; omega)
    rwa [show R.label pre + (2 * j + 2) = ρ by omega] at w
  have self : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b →
      a.1.1.ctx.self = b.1.1.ctx.self := fun i a b ha hb => by
    rw [(frame.before.scheduleL i a.1.1 (frame.stateL i a ha)).1,
      (frame.before.scheduleR i b.1.1 (frame.stateR i b hb)).1]
    rfl
  have label : R.label pre + 1 + 2 * (j + 1) = ρ + 1 := by omega
  have bnd : s.tupleCounts.sum + elementBits * (2 * j + 2) ≤
      s.tupleCounts.sum + elementBits * (2 * (j + 1)) := le_of_eq (by ring)
  refine coinRound_of_frame K R real net₀ xL xR ρ 1 frame window (sliceCoinPost K N j)
    (sliceCoinAt (hiddenHash real R.D) K N j) (fun e => sliceCoinAt_oneRound K (hiddenHash real R.D) N j e)
    _ _ (fun b => ¬ SliceSound K R N (j + 1) cR₀ b) hb ?_ ?_
  · intro x y m _ _
    refine ⟨cL₀, cR₀, coinFrame_next R real _ _ frame _ _ label bnd rfl (fun _ => rfl) m.2.hash
        m.2.leL m.2.leR (by rw [label]; exact freshFrom_succ R ρ xL.2 x.2 frame.freshL m.2.newL)
        (by rw [label]; exact freshFrom_succ R ρ xR.2 y.2 frame.freshR m.2.newR)
        (fun i e h => by simp at h) (fun i e h => by simp at h),
      fun i a b h => by simp at h, ⟨fun i e h => by simp at h, fun _ => ⟨[], fun i e h => by simp at h⟩⟩,
      ⟨fun i e h => by simp at h, fun _ => ⟨[], fun i e h => by simp at h⟩⟩,
      fun _ i i' a b h => by simp at h, fun _ i i' a b h => by simp at h,
      fun i a b h => by simp at h,
      ⟨fun _ => 0, fun _ => 0, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun i a b h => by simp at h⟩,
      sliceSound_none K R N (j + 1) cR₀ xL.1.1 y.2,
      fun _ _ => ⟨fun i i' a b h => by simp at h, fun _ _ => rfl⟩⟩
  · intro x y m state' sent h' hle' hbad
    have inbox := coinInbox_eq K R real xL.1.2 xR.1.2 sliceCtx
      sliceLbl ρ 1 (sliceCoinPost K N j) xL.2 xR.2 self frame.live x y m sent
    have liveNew := coinState_live K R real xL.1.2 xR.1.2 sliceCtx
      sliceLbl ρ 1 (sliceCoinPost K N j) xL.2 xR.2 self frame.live
      (fun a b r inbox h => sliceCoinPost_self K N j a b h r inbox) x y m sent
    have grows : ∀ (c w : World hs C), c ≤ w → w.1 ≤ h' → c ≤ (h', w.2) := fun c w hcw hw =>
      Prod.le_def.2 ⟨(Prod.le_def.1 hcw).1.trans hw, (Prod.le_def.1 hcw).2⟩
    have shape : ∀ (st : C.Party → Option (SliceEntry C P E × Shares C E))
        (rs : C.Party → Option (PrssOutput C E)) (i : C.Party) (e' : SliceEntry C P E),
        roundState R.D (coinLoc K R real sliceCtx sliceLbl 1)
          (coinOut K sliceCtx 1) (sliceCoinPost K N j) st rs sent i = some e' →
        ∃ e r, st i = some e ∧ rs i = some r ∧ e'.1 = e.1.1 ∧ e'.2.1 = e.1.2.1 ∧
          e'.2.2.1 = sliceNext K N e.1.1.ctx e.1.2.1 j e.1.2.2.1 e.2
            (openedCoin K e.1.1.ctx r (coinInbox K R real sliceCtx
              sliceLbl 1 (sliceCoinPost K N j) st rs sent i)) ∧
          e'.2.2.2 = ({ e.1.2.2.2 with label := e.1.2.2.2.label + 1 } : RunState C) := by
      intro st rs i e' h
      obtain ⟨e, r, he, hr, hp⟩ := coinState_some K R real sliceCtx sliceLbl 1
        (sliceCoinPost K N j) st rs sent i e' h
      obtain rfl := sliceCoinPost_some K N j e r _ e' hp
      exact ⟨e, r, he, hr, rfl, rfl, rfl, rfl⟩
    refine ⟨cL₀, cR₀, coinFrame_next R real _ _ frame _ _ label bnd rfl liveNew rfl
        (grows xL.2 x.2 m.2.leL hle') (grows xR.2 y.2 m.2.leR (m.2.hash ▸ hle'))
        (by rw [label]; exact freshFrom_succ R ρ xL.2 (h', x.2.2) frame.freshL m.2.newL)
        (by rw [label]; exact freshFrom_succ R ρ xR.2 (h', y.2.2) frame.freshR m.2.newR)
        (fun i e' h => by
          obtain ⟨e, -, he, -, h1, -, -, h4⟩ := shape _ _ i e' h
          exact ⟨e, he, h1, h4⟩)
        (fun i e' h => by
          obtain ⟨e, -, he, -, h1, -, -, h4⟩ := shape _ _ i e' h
          exact ⟨e, he, h1, h4⟩), ?_, ?_, ?_,
      sliceAgree_coin real K R N j xL.1.2 x.1 sent xL.1.1 state' xL.2 (h', x.2.2)
        (fun i a ha => (frame.before.scheduleL i a.1.1 (frame.stateL i a ha)).1 ▸ rfl) agreeL,
      sliceAgree_coin real K R N j xR.1.2 y.1 sent xL.1.1 state' xR.2 (h', y.2.2)
        (fun i a ha => (frame.before.scheduleR i a.1.1 (frame.stateR i a ha)).1 ▸ rfl) agreeR,
      ?_, ?_, not_not.1 hbad, ?_⟩
    · intro i a b ha hb
      obtain ⟨ea, -, hea, -, -, ha2, -⟩ := shape _ _ i a ha
      obtain ⟨eb, -, heb, -, -, hb2, -⟩ := shape _ _ i b hb
      rw [ha2, hb2]
      exact coins i ea eb hea heb
    · refine ⟨fun i e' h => ?_, fun all => ?_⟩
      · obtain ⟨e, -, he, -, -, h2, -⟩ := shape _ _ i e' h
        rw [h2]
        exact coinsL.1 i e.1 (by simp [fstCut, he])
      · obtain ⟨τ, hτ⟩ := coinsL.2 fun i hi => by
          obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all i hi)
          obtain ⟨e, -, he, -⟩ := shape _ _ i e' he'
          simp [fstCut, he]
        refine ⟨τ, fun i e' h => ?_⟩
        obtain ⟨e, -, he, -, -, h2, -⟩ := shape _ _ i e' h
        rw [h2]
        exact hτ i e.1 (by simp [fstCut, he])
    · refine ⟨fun i e' h => ?_, fun all => ?_⟩
      · obtain ⟨e, -, he, -, -, h2, -⟩ := shape _ _ i e' h
        rw [h2]
        exact coinsR.1 i e.1 (by simp [fstCut, he])
      · obtain ⟨τ, hτ⟩ := coinsR.2 fun i hi => by
          obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all i hi)
          obtain ⟨e, -, he, -⟩ := shape _ _ i e' he'
          simp [fstCut, he]
        refine ⟨τ, fun i e' h => ?_⟩
        obtain ⟨e, -, he, -, -, h2, -⟩ := shape _ _ i e' h
        rw [h2]
        exact hτ i e.1 (by simp [fstCut, he])
    · intro i a b ha hb T hT
      obtain ⟨ea, ra, hea, hra, -, -, ha3, -⟩ := shape _ _ i a ha
      obtain ⟨eb, rb, heb, hrb, -, -, hb3, -⟩ := shape _ _ i b hb
      obtain rfl : ra = rb := (m.1 i).2.2 ra rb hra hrb
      have hr : openedCoin K ea.1.1.ctx ra (coinInbox K R real sliceCtx
            sliceLbl 1 (sliceCoinPost K N j) xL.1.2 x.1 sent i) =
          openedCoin K eb.1.1.ctx ra (coinInbox K R real sliceCtx
            sliceLbl 1 (sliceCoinPost K N j) xR.1.2 y.1 sent i) := by
        rw [inbox i]
        exact (openedCoin_self K (self i ea eb hea heb) ra _).1
      have hk := known i ea eb hea heb T hT
      have hτ := coins i ea eb hea heb
      rw [ha3, hb3, hr]
      unfold sliceNext
      dsimp only
      rw [hk.1, hk.2]
      exact ⟨rfl, rfl⟩
    · have selfL : ∀ i a, xL.1.2 i = some a → a.1.1.ctx.self = i := fun i a ha =>
        (frame.before.scheduleL i a.1.1 (frame.stateL i a ha)).1 ▸ rfl
      have selfR : ∀ i a, xR.1.2 i = some a → a.1.1.ctx.self = i := fun i a ha =>
        (frame.before.scheduleR i a.1.1 (frame.stateR i a ha)).1 ▸ rfl
      obtain ⟨W, W', agreeW, preW⟩ := claimPre
      obtain ⟨outsK, outsL, outsR⟩ := outs
      obtain ⟨rL, hrL⟩ : ∃ rL : C.Party → E, ∀ i e r, xL.1.2 i = some e → x.1 i = some r →
          rL i = openedCoin K e.1.1.ctx r (coinInbox K R real sliceCtx
            sliceLbl 1 (sliceCoinPost K N j) xL.1.2 x.1 sent i) :=
        ⟨fun i => match xL.1.2 i, x.1 i with
          | some e, some r => openedCoin K e.1.1.ctx r (coinInbox K R real sliceCtx
            sliceLbl 1 (sliceCoinPost K N j) xL.1.2 x.1 sent i)
          | _, _ => 0, fun i e r he hr => by simp only [he, hr]⟩
      obtain ⟨rR, hrR⟩ : ∃ rR : C.Party → E, ∀ i e r, xR.1.2 i = some e → y.1 i = some r →
          rR i = openedCoin K e.1.1.ctx r (coinInbox K R real sliceCtx
            sliceLbl 1 (sliceCoinPost K N j) xR.1.2 y.1 sent i) :=
        ⟨fun i => match xR.1.2 i, y.1 i with
          | some e, some r => openedCoin K e.1.1.ctx r (coinInbox K R real sliceCtx
            sliceLbl 1 (sliceCoinPost K N j) xR.1.2 y.1 sent i)
          | _, _ => 0, fun i e r he hr => by simp only [he, hr]⟩
      refine ⟨fun i => sliceClaimPre (((xL.1.2 i).map (·.1.2.1)).getD []) j (rL i) (W i)
          (((xL.1.2 i).map (·.2)).getD 0),
        fun i => sliceClaimPre (((xR.1.2 i).map (·.1.2.1)).getD []) j (rR i) (W' i)
          (((xR.1.2 i).map (·.2)).getD 0), fun all i i' T hT hi hi' => ?_, fun i a b ha hb => ?_⟩
      · have hon : ∀ k, k ∈ C.holders T → k ∉ R.D.1 := fun k hk hD => hT ⟨k, hD, hk⟩
        have cL := sliceCoin_honest real K R N j xL.1.2 x.1 sent selfL all
        have cR := sliceCoin_honest real K R N j xR.1.2 y.1 sent selfR fun k hk => by
          rw [← liveNew k]
          exact all k hk
        have liveL : ∀ k, k ∉ R.D.1 → (xL.1.2 k).isSome := fun k hk => by
          obtain ⟨e, -, he, -⟩ := cL k hk
          simp [he]
        have liveR : ∀ k, k ∉ R.D.1 → (xR.1.2 k).isSome := fun k hk => by
          obtain ⟨e, -, he, -⟩ := cR k hk
          simp [he]
        obtain ⟨ea, ra, hea, hra, ca⟩ := cL i (hon i hi)
        obtain ⟨eb, rb, heb, hrb, cb⟩ := cL i' (hon i' hi')
        obtain ⟨ea', ra', hea', hra', ca'⟩ := cR i (hon i hi)
        obtain ⟨eb', rb', heb', hrb', cb'⟩ := cR i' (hon i' hi')
        obtain ⟨τ, hτ⟩ := coinsL.2 fun k hk => by simpa [fstCut] using liveL k hk
        obtain ⟨τ', hτ'⟩ := coinsR.2 fun k hk => by simpa [fstCut] using liveR k hk
        have hW := agreeW liveL i i' T hT hi hi'
        simp only [hea, heb, hea', heb', Option.map_some, Option.getD_some]
        rw [hrL i ea ra hea hra, hrL i' eb rb heb hrb, hrR i ea' ra' hea' hra',
          hrR i' eb' rb' heb' hrb', ca, cb, ca', cb', hτ i ea.1 (by simp [fstCut, hea]),
          hτ i' eb.1 (by simp [fstCut, heb]), hτ' i ea'.1 (by simp [fstCut, hea']),
          hτ' i' eb'.1 (by simp [fstCut, heb'])]
        exact ⟨sliceClaimPre_congr _ _ _ _ _ _ _ T hW.1 (outsL i i' ea eb hea heb T hT hi hi'),
          sliceClaimPre_congr _ _ _ _ _ _ _ T hW.2 (outsR i i' ea' eb' hea' heb' T hT hi hi')⟩
      · obtain ⟨ea, ra, hea, hra, ha1, -, ha3, -⟩ := shape _ _ i a ha
        obtain ⟨eb, rb, heb, hrb, hb1, -, hb3, -⟩ := shape _ _ i b hb
        have hra' := hrL i ea ra hea hra
        have hrb' := hrR i eb rb heb hrb
        obtain ⟨pa, pb, pk⟩ := preW i ea eb hea heb
        obtain rfl : ra = rb := (m.1 i).2.2 ra rb hra hrb
        have hr : openedCoin K ea.1.1.ctx ra (coinInbox K R real sliceCtx
              sliceLbl 1 (sliceCoinPost K N j) xL.1.2 x.1 sent i) =
            openedCoin K eb.1.1.ctx ra (coinInbox K R real sliceCtx
              sliceLbl 1 (sliceCoinPost K N j) xR.1.2 y.1 sent i) := by
          rw [inbox i]
          exact (openedCoin_self K (self i ea eb hea heb) ra _).1
        have hLR : rL i = rR i := by rw [hra', hrb', hr]
        simp only [hea, heb, Option.map_some, Option.getD_some]
        refine ⟨?_, ?_, fun T hT => ?_⟩
        · show a.2.2.1.2.2 = conv K a.1.ctx _ 0
          rw [ha3, ha1, hra']
          exact sliceNext_claimPre K N ea.1.1.ctx ea.1.2.1 j ea.1.2.2.1 ea.2 _ (W i) pa
        · show b.2.2.1.2.2 = conv K b.1.ctx _ 0
          rw [hb3, hb1, hrb']
          exact sliceNext_claimPre K N eb.1.1.ctx eb.1.2.1 j eb.1.2.2.1 eb.2 _ (W' i) pb
        · rw [hLR, coins i ea eb hea heb]
          exact sliceClaimPre_congr _ _ _ _ _ _ _ T (pk T hT) (outsK i ea eb hea heb T hT)
    · have corL := frame.corruptL real R pre s (liftNet net₀)
      have corR := frame.corruptR real R pre s (liftNet net₀)
      have hselfL : ∀ i a, xL.1.2 i = some a → a.1.1.ctx.self = i := fun i a ha =>
        (frame.before.scheduleL i a.1.1 (frame.stateL i a ha)).1 ▸ rfl
      refine sliceErrEq_coin K R N j hj cL₀ xL xR _ _ (fun allY => ?_) liveNew corL corR coins
        (fun i a ha => (coinsL.1 i a.1 (by simp [fstCut, ha])).2 (sliceBits - 1 - j) (by omega))
        errEq resh
      have honest := sliceCoin_honest real K R N j xL.1.2 x.1 sent hselfL allY
      refine ⟨honestCoinAt K R sliceCtx xL.1.2 x.1 0, fun i e' he' => ?_, fun i e' he' => ?_⟩
      · obtain ⟨e, r, he, hr, h1, h2, h3, -⟩ := shape _ _ i e' he'
        have hi : i ∉ R.D.1 := fun m => by rw [corL i m] at he; cases he
        obtain ⟨e2, r2, he2, hr2, hc⟩ := honest i hi
        rw [he] at he2
        rw [hr] at hr2
        cases he2
        cases hr2
        exact ⟨e, he, h1, h2, by rw [h3, hc]⟩
      · obtain ⟨eb, rb, heb, hrb, h1, h2, h3, -⟩ := shape _ _ i e' he'
        have hi : i ∉ R.D.1 := fun m => by rw [corR i m] at heb; cases heb
        obtain ⟨ea, ra, hea, hra, hc⟩ := honest i hi
        obtain rfl : ra = rb := (m.1 i).2.2 ra rb hra hrb
        have hr : openedCoin K eb.1.1.ctx ra (coinInbox K R real sliceCtx
              sliceLbl 1 (sliceCoinPost K N j) xR.1.2 y.1 sent i) =
            openedCoin K ea.1.1.ctx ra (coinInbox K R real sliceCtx
              sliceLbl 1 (sliceCoinPost K N j) xL.1.2 x.1 sent i) := by
          rw [inbox i]
          exact (openedCoin_self K (self i ea eb hea heb).symm ra _).1
        exact ⟨eb, heb, h1, h2, by rw [h3, hr, hc]⟩

/-- `SliceSteps` from the reshare and the bound of the coin. -/
theorem sliceSteps_of (reshare : SliceReshareStep real K P) (bound : SliceCoinBound real K P) :
    SliceSteps real K P := by
  intro R proper s pre path hsym hst net₀ j hj h0 x y h
  refine transports_of_evalDistEq
    (cutPhase_sliceStepAt (hiddenHash real R.D) K s.tupleBits R.D (liftNet net₀) j h0 x)
    (cutPhase_sliceStepAt (hiddenHash real R.D) K s.tupleBits R.D (liftNet net₀) j h0 y) ?_
  rw [← zero_add (ENNReal.ofReal (2 / (Fintype.card E - 2)))]
  exact ThresholdLeanXmss.Mpc.transports_bind _ _ _ _ _ _ _ _
    (reshare R proper s pre path hsym hst net₀ j hj x y h)
    fun x' y' h' => sliceCoin_rel real K bound R proper s pre path hsym hst net₀ j hj x' y' h'

end Steps

end ThresholdLeanXmss.Mpc

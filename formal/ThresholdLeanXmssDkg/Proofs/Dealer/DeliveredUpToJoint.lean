module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredUpToTable

/-!
# Joint event for forgery and bottom-tree failure

Accepting whenever a requested bottom tree fails bounds the dealer hybrid after each output of
seed generation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- Each continuation below another continuation, on the support, gives a bind below the other
bind. -/
theorem prEvent_bind_le_bind {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (hle : ∀ a ∈ support mx, Pr{let b ← f a}[b = true] ≤ Pr{let b ← g a}[b = true]) :
    Pr{let b ← mx >>= f}[b = true] ≤ Pr{let b ← mx >>= g}[b = true] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · gcongr
    exact hle a ha
  · simp [prEvent_eq_zero_of_not_mem_support mx ha]

/-- `prEvent_bind_le_bind` in the proof world. -/
theorem prEvent_law_bind_le {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (f g : α → OracleComp (unifSpec + StreamWorld HashSpec C) Bool) (w : World HashSpec C)
    (hle : ∀ p ∈ support ((simulateQ worldImpl oa).run w),
      Pr{let b ← law (f p.1) p.2}[b = true] ≤ Pr{let b ← law (g p.1) p.2}[b = true]) :
    Pr{let b ← law (oa >>= f) w}[b = true] ≤ Pr{let b ← law (oa >>= g) w}[b = true] := by
  rw [law_bind', law_bind']
  exact prEvent_bind_le_bind _ _ _ hle

/-- A read with no use before two computations. -/
theorem prEvent_law_read_le {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (ob oc : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) (w : World HashSpec C)
    (hle : ∀ p ∈ support ((simulateQ worldImpl oa).run w),
      Pr{let b ← law ob p.2}[b = true] ≤ Pr{let b ← law oc p.2}[b = true]) :
    Pr{let b ← law ob w}[b = true] ≤ Pr{let b ← law oc w}[b = true] := by
  rw [← prEvent_law_drop_all (· = true) oa ob w, ← prEvent_law_drop_all (· = true) oa oc w]
  exact prEvent_law_bind_le oa _ _ w hle

section Joint

variable (aes : Aes) [Field E] [Algebra Bit E] (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ) (Th : HashInput → HashOutput)

/-- **Joint game bound**. For a forger within its hash budget, top-session forgery acceptance
bounds the joint event up to the seed coupling error and the sum of the search failure
bounds for the bottom trees. -/
def DealtJointIsTop : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th) (dealtJointGame aes K circuits settings ceremonies D A) ≤
        accepts (baseCache Th) (topForgeryGame (Tsig.romHash C) D
            (dkgReductionTop D K circuits settings ceremonies aes A)) +
          seedCouplingError C q + 2 ^ LAYER_HEIGHT * searchFailure

end Joint

section JointUpTo

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **The main and the test of the dealer against the joint tree phase, main and output** after
the corruption, in a world where the top tree, each bottom tree and each opened randomizer of the
dealer are settled. A failed bottom tree makes the joint output `true`. -/
private theorem dealerMain_le_jointPhase (A : DkgForger HashSpec C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (start : HybridStarts D (state, keys, true))
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (top : GenTree)
    (corrupt : ((C.Party → Option (Tsig.Keys C)) × Tsig.SignerState C) ×
      QueryLog (Tsig.OperatorSpec C))
    (hcorrupt : corrupt.1.2 = { dealerStartState (gameParam D keys) (dealtSeeds D keys fresh)
      (dealtPairs D keys pairs) top.toTop with corrupt := D.1 })
    (w : World HashSpec C)
    (settledTop : Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys)
      (dealtSeeds D keys fresh) .top) top)
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (opened : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (built : ∀ b, Settled w (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D keys) (dealtSeeds D keys fresh) top.toTop b) (trees b))
    (hopened : ∀ b, Settled w (Tsig.F (hiddenHash (romHash C aes) D).toHash
      (dealtSeeds D keys fresh) (.randomizer .top (UInt32.ofNat b.val))) (opened b))
    (L : List (Fin (2 ^ LAYER_HEIGHT))) (hmemL : ∀ b, b ∈ L) :
    Pr{let b ← law ((simulateQ (dealerMainImpl aes D K circuits settings ceremonies A top
          (dealerStateOf (keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh)
            (dealtPairs D keys pairs) top) SignState.init, corrupt.2)
          (gameSeeds D (committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)))
          (gameSeeds D (committed true keys)) (committed true keys)) A.main).run
          ⟨state, ⟨committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i), []⟩,
            seedsDiffer D (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) ||
              split D (committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)),
            (dealerStateOf (keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh)
              (dealtPairs D keys pairs) top) SignState.init, corrupt.2)⟩ >>= fun x =>
          match heldTree D x.2.held.public .top with
          | some _ => dealerTest aes D top x.2.aux.1 x.2.aux.2 x.1
          | none => pure false) w}[b = true] ≤
      Pr{let b ← law ((simulateQ (dealtSide D top) (treeUniv (C := C))).run
          (corrupt.1.2, corrupt.2) >>= fun phase =>
        (simulateQ (flatForgerImpl aes D K circuits settings ceremonies top
          ⟨corrupt.1.1, phase.1, top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed true keys))
          (committed true keys) A) A.main).run (ceremonySeedState D state keys true (), phase.2) >>=
            fun y => Tsig.checkForgery (Tsig.scheme C (hiddenHash (romHash C aes) D).toHash)
              ⟨⟨top.toTop.root, gameParam D keys⟩, top.toTop⟩
              (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh)
                (dealtPairs D keys pairs) top.toTop)
              (y.1, y.2.2.2) >>= fun accept =>
            pure (accept || L.any fun b => (phase.1 b).isNone)) w}[b = true] := by
  have hdealer : corrupt.1.2.dealer = ⟨gameParam D keys, dealtSeeds D keys fresh,
      dealtPairs D keys pairs, top.toTop⟩ := by
    rw [hcorrupt]
    rfl
  obtain ⟨s', hs'⟩ := dealtSide_treeUniv_run_settled aes D top (corrupt.1.2, corrupt.2) w trees
    opened (fun b => Or.inl (by rw [hcorrupt]; rfl))
    (fun b => by
      show Settled w (Tsig.bottomTree _ corrupt.1.2.dealer.publicParam corrupt.1.2.dealer.seeds
        corrupt.1.2.dealer.top b) (trees b)
      rw [hdealer]
      exact built b)
    (fun b => by
      show Settled w (Tsig.F _ corrupt.1.2.dealer.seeds _) (opened b)
      rw [hdealer]
      exact hopened b)
  have hrun : (simulateQ worldImpl ((simulateQ (dealtSide D top) (treeUniv (C := C))).run
      (corrupt.1.2, corrupt.2))).run w = pure ((fun b => (trees b).map (·, opened b), s'), w) := hs'
  by_cases present : ∀ b, (trees b).isSome
  ·
    have hany : (L.any fun b => ((trees b).map (·, opened b)).isNone) = false := by
      rw [List.any_eq_false]
      intro b _
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (present b)
      simp [ht]
    refine (dealerMain_le_treePhase aes D K circuits settings ceremonies A state keys start shaped
      fresh pairs top corrupt hcorrupt w settledTop trees opened built hopened present).trans
      (le_of_eq ?_)
    rw [law_bind' ((simulateQ (dealtSide D top) (treeUniv (C := C))).run (corrupt.1.2, corrupt.2)),
      law_bind' ((simulateQ (dealtSide D top) (treeUniv (C := C))).run (corrupt.1.2, corrupt.2)),
      hrun]
    simp only [pure_bind, hany, Bool.or_false, bind_pure]
  ·
    obtain ⟨b, hb⟩ := not_forall.1 present
    have hany : (L.any fun b => ((trees b).map (·, opened b)).isNone) = true := by
      rw [List.any_eq_true]
      refine ⟨b, hmemL b, ?_⟩
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hb
    rw [law_bind' ((simulateQ (dealtSide D top) (treeUniv (C := C))).run (corrupt.1.2, corrupt.2)),
      hrun, pure_bind]
    simp only [hany, Bool.or_true]
    rw [← bind_assoc, prEvent_law_drop_all (· = true) _ (pure true)]
    have one : Pr{let b ← law (hs := HashSpec) (C := C) (pure true) w}[b = true] = 1 := by
      simp [law_pure]
    rw [one]
    exact prEvent_le_one _

/-- The dealer hybrid accepts at most as often as the joint rest gives `true`, from each world.
`shaped` gives the seeds of the dealt keys (`dealerKeys_dealt`), and the seed phase gives
it (`seedPhaseIdeal_shaped`). -/
private theorem dealerHybridRest_le_dealtJointRest (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (shaped : HybridStarts D z → KeysShaped D z.2.1) (w0 : World HashSpec C) :
    Pr{let b ← law (dealerHybridRest aes K circuits settings ceremonies D A z) w0}[b = true] ≤
      Pr{let b ← law (dealtJointRest aes K circuits settings ceremonies D A z) w0}[b = true] := by
  by_cases start : HybridStarts D z
  swap
  · rw [dealerHybridRest_eq, ite_eq_right start]
    simp [law]
  have hshaped := shaped start
  obtain ⟨state, keys, ok⟩ := z
  obtain rfl : ok = true := start.1
  rw [dealerHybridRest_eq, ite_eq_left start]
  unfold dealtJointRest
  rw [ite_eq_left start]
  refine prEvent_law_bind_le _ _ _ w0 fun x1 _ => ?_
  refine prEvent_law_bind_le _ _ _ x1.2 fun x2 _ => ?_
  rw [prEvent_topTree_dealerTree aes D]
  refine prEvent_law_bind_le _ _ _ x2.2 fun x3 hx3 => ?_
  have settledTop := dealerTree_settled_of_run aes D _ _ .top x2.2 x3 hx3
  refine prEvent_law_bind_le _ _ _ x3.2 fun x4 hx4 => ?_
  have hcorrupt := corruptCoalition_state _ D _ rfl x4.1
    (mem_support_of_mem_support_simulateQ_run _ _ _ hx4)
  have le4 := run_support_le _ _ _ hx4
  -- The list stays a variable, so that no local has the type of a run over all bottom trees.
  have hmemL : ∀ b, b ∈ List.finRange (2 ^ LAYER_HEIGHT) := List.mem_finRange
  generalize List.finRange (2 ^ LAYER_HEIGHT) = L at hmemL ⊢
  refine prEvent_law_read_le (L.mapM fun b =>
    Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys)
      (dealtSeeds D keys x1.1) x3.1.toTop b) _ _ x4.2 fun x5 hx5 => ?_
  have settled5 := replays_of_noCoin (allQueries_mapM _ (fun b => noCoin_bottomTree aes D _ _ _ b) _)
    x4.2 x5 hx5
  have le5 := run_support_le _ _ _ hx5
  refine prEvent_law_read_le (L.mapM fun b =>
    Tsig.F (hiddenHash (romHash C aes) D).toHash (dealtSeeds D keys x1.1)
      (.randomizer .top (UInt32.ofNat b.val))) _ _ x5.2 fun x6 hx6 => ?_
  have settled6 := replays_of_noCoin (allQueries_mapM _ (fun b => allQueries_F
    (hiddenHash (romHash C aes) D).toHash (noCoin_prf aes D) _ _) _) x5.2 x6 hx6
  have le6 := run_support_le _ _ _ hx6
  obtain ⟨builtAll, -⟩ := Settled.mapM_inv none _ (settled5.mono le6)
  obtain ⟨openedAll, -⟩ := Settled.mapM_inv ⟨0, 0⟩ _ settled6
  exact dealerMain_le_jointPhase aes D K circuits settings ceremonies A state keys start hshaped
    x1.1 x2.1 x3.1 x4.1 hcorrupt x6.2 (settledTop.mono (le4.trans (le5.trans le6))) _ _
    (fun b => builtAll b (hmemL b)) (fun b => openedAll b (hmemL b)) L hmemL

end JointUpTo

section Compose

variable (aes : Aes) [Field E] [Algebra Bit E] (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ) (Th : HashInput → HashOutput)

/-- For each forger, the dealer hybrid after the ideal seed phase accepts at most as often as
the joint game gives `true`, with no error. -/
private theorem streamAccepts_dealerHybrid_le_dealtJoint (D : Coalition C) (A : DkgForger HashSpec C E) :
    streamAccepts (baseCache Th)
        (seedPhaseIdeal aes D A.net >>= dealerHybridRest aes K circuits settings ceremonies D A) ≤
      accepts (baseCache Th) (dealtJointGame aes K circuits settings ceremonies D A) := by
  have world := run_tableWorld aes false (seedPhaseIdeal aes D A.net) ⟨∅, ∅, ∅, [], []⟩
    (baseCache Th)
  rw [tableWorld_baseCache] at world
  have hleft : streamAccepts (baseCache Th)
      (seedPhaseIdeal aes D A.net >>= dealerHybridRest aes K circuits settings ceremonies D A) =
      (Pr{let b ← (simulateQ HashSpec.romImpl
          ((simulateQ ((byteWorld (C := C) aes).streamCall false) (seedPhaseIdeal aes D A.net)).run
            ⟨∅, ∅, ∅, [], []⟩)).run (baseCache Th) >>= fun p => (simulateQ worldImpl
          (dealerHybridRest aes K circuits settings ceremonies D A p.1.1)).run'
            (tableWorld p.2 p.1.2)}[b = true]).toReal := by
    rw [streamAccepts_eq_world, simulateQ_bind, StateT.run'_eq, StateT.run_bind, ← world,
      bind_map_left]
    simp only [StateT.run'_eq, map_bind]
  rw [hleft, accepts_dealtJointGame]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)) ?_
  refine prEvent_bind_le_bind _ _ _ fun p hp => ?_
  have hz : p.1.1 ∈ support (seedPhaseIdeal aes D A.net) :=
    mem_support_of_mem_support_simulateQ_run _ _ _
      (mem_support_of_mem_support_simulateQ_run _ _ _ hp)
  refine dealerHybridRest_le_dealtJointRest aes D K circuits settings ceremonies A p.1.1
    (fun start => ?_) (tableWorld p.2 p.1.2)
  have h := seedPhaseIdeal_shaped D aes A.net p.1.1 hz
  rw [start.1] at h
  exact h

/-- The seed disagreement bound, the dealer comparison and the joint event bound give the
forgery bound after ideal seed generation. -/
theorem idealSeedFreeForgeryIsTop_of_joint
    (joint : DealtJointIsTop aes K circuits settings ceremonies Th) :
    IdealSeedFreeForgeryIsTop aes Th K circuits settings ceremonies := by
  refine idealSeedFreeForgeryIsTop_of_hybridIsTop aes Th K circuits settings ceremonies ?_
  intro D A q hq
  have rest : idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
      (A.toHybrid aes D) = idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        (A.toCeremony (romHash C aes).toHash D).liftStreams :=
    funext (idealRest_toHybrid aes K circuits settings ceremonies D (signAuxLiftsStreams aes D) A)
  rw [rest]
  have h1 := streamAccepts_bind_le_add_of_eq (baseCache Th) (seedPhaseIdeal aes D A.net)
    (idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
      (A.toCeremony (romHash C aes).toHash D).liftStreams)
    (fun z => if SeedPhaseBad D z then pure false
      else idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        (A.toCeremony (romHash C aes).toHash D).liftStreams z)
    (SeedPhaseBad D) fun z hz => by simp only [hz, ↓reduceIte]
  have h2 := streamAccepts_idealRest_eq_dealerHybridRest aes Th K circuits settings ceremonies D A
  have h3 := idealSeedPhaseAgrees (E := E) aes Th circuits settings ceremonies D A q hq
  have h4 := streamAccepts_dealerHybrid_le_dealtJoint aes K circuits settings ceremonies Th D A
  have h5 := joint D A q hq
  have h6 := seedEchoError_add_le (C := C) q
  linarith

end Compose

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

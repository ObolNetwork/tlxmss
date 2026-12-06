module

public import ThresholdLeanXmssDkg.Proofs.Dealer.SeedVoteHybrid

/-!
# Comparing the ideal continuation with the dealer hybrid

When the honest operators keep consistent keys after the vote, their continuation has the law of
the dealer hybrid. The comparison charges the probability of disagreement.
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

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- If two continuations agree outside an event in their common prefix, their acceptance
probabilities differ by at most the probability of that event. -/
theorem streamAccepts_bind_le_add_of_eq {α : Type} (cache : HashSpec.QueryCache)
    (pre : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (k₁ k₂ : α → OracleComp (unifSpec + StreamWorld HashSpec C) Bool) (bad : α → Prop)
    (h : ∀ x, ¬ bad x → k₁ x = k₂ x) :
    streamAccepts cache (pre >>= k₁) ≤ streamAccepts cache (pre >>= k₂) +
      (Pr{let x ← (simulateQ worldImpl pre).run' (cache, ∅)}[bad x]).toReal := by
  have hle := prEvent_bind_le_add_of_eq ((simulateQ worldImpl pre).run (cache, ∅))
    (fun z => (simulateQ worldImpl (k₁ z.1)).run' z.2)
    (fun z => (simulateQ worldImpl (k₂ z.1)).run' z.2) (fun z => bad z.1)
    (fun z hz => by rw [h z.1 hz]) (· = true)
  have hrun : ∀ k : α → OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      (simulateQ worldImpl (pre >>= k)).run' (cache, ∅) =
        (simulateQ worldImpl pre).run (cache, ∅) >>= fun z => (simulateQ worldImpl (k z.1)).run' z.2 := by
    intro k
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  have hbad : Pr{let x ← (simulateQ worldImpl pre).run' (cache, ∅)}[bad x] =
      Pr{let z ← (simulateQ worldImpl pre).run (cache, ∅)}[bad z.1] := by
    rw [StateT.run'_eq, prEvent_map]
  rw [streamAccepts_eq_world, streamAccepts_eq_world, hrun, hrun, hbad]
  have hfin : ∀ {γ : Type} (mx : ProbComp γ) (q : γ → Prop), Pr{let x ← mx}[q x] ≠ ⊤ := fun mx q =>
    ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)
  rw [← ENNReal.toReal_add (hfin _ _) (hfin _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩) hle

section Logged

variable {aes : Aes} {D : Coalition C} {keys : C.Party → Option (Tsig.Keys C)}
  {param : PublicParam} {seeds : C.Term → Seed} {stD : GenTree → Tsig.SignerState C}

variable (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
  (program : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
    (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
  (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
  (net : NetAdversary (StreamWorld HashSpec C) C E)
  (main : OracleComp ((unifSpec + StreamWorld HashSpec C) +
    ((CeremonySpec C + SignSpec C) + StateSpec net.State)) Bool)

/-- The ideal continuation and the dealer hybrid still agree when the log comes from a
computation after the top tree, provided every resulting log has the required release and
agreement properties. -/
private theorem idealRest_lawEq_dealerHybrid_logged (natural : SignAuxLiftsStreams aes D)
    (dk : ∀ top, DealerKeys D keys (stD top) top) {β : Type}
    (logs : GenTree → OracleComp (unifSpec + StreamWorld HashSpec C) (β × QueryLog (Tsig.OperatorSpec C)))
    (hlogs : ∀ top, ∀ c ∈ support (logs top), LogRelated D SignState.init c.2 ∧
      ∀ leafIndex message i, i ∈ Tsig.signersAt c.2 leafIndex message → i ∈ D.1)
    (init : GenTree → QueryLog (Tsig.OperatorSpec C) → DealerSide C)
    (s : CeremonyState C net.State (SignState C))
    (hkeys : s.held.keys = keys) (hkept : s.held.kept = []) (haux : s.aux = SignState.init)
    (hparam : ∀ top, (stD top).dealer.publicParam = param)
    (hseeds : ∀ top, (stD top).dealer.seeds = seeds) (good : World HashSpec C → Prop) :
    LawEq good
      ((·.1) <$> (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings
        D ceremonies program monitor
        (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E
          (signOracle (romHash C aes).toHash D).liftStreams)) main).run s)
      (dealerTree (hiddenHash (romHash C aes) D).toHash param seeds .top >>= fun top =>
        logs top >>= fun c =>
        (·.1) <$> (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits
          settings D ceremonies program monitor
          (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E
            (dealerHybridAux aes D top (init top c.2)))) main).run
          ⟨s.adversary, s.held, s.flag, (dealerStateOf (stD top) s.aux, c.2)⟩) := by
  have bridge : ∀ log : QueryLog (Tsig.OperatorSpec C),
      (·.1) <$> (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D)
        circuits settings D ceremonies program monitor
        (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E
          (signOracle (romHash C aes).toHash D).liftStreams)) main).run s =
      (·.1) <$> (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits
        settings D ceremonies program monitor
        (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E (signHybridAux aes D)))
        main).run ⟨s.adversary, s.held, s.flag, (s.aux, log)⟩ := fun log => by
    have h := congrArg (fun x => (·.1) <$> x)
      (deliveredImpl_signHybridAux circuits settings ceremonies program monitor net main natural main
        ⟨s.adversary, s.held, s.flag, (s.aux, log)⟩)
    simp only [Functor.map_map] at h
    exact h.symm
  refine (lawEq_symm (LawEq.drop good
    (dealerTree (hiddenHash (romHash C aes) D).toHash param seeds .top) _)).trans ?_
  refine LawEq.bind_inv_left (LawEq.refl good _) (good' := fun top w =>
      Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash param seeds .top) top)
    (fun w _ z hz => dealerTree_settled_of_run aes D param seeds .top w z hz) fun top => ?_
  refine (lawEq_symm (LawEq.drop _ (logs top) _)).trans ?_
  refine LawEq.bind_inv_left (LawEq.refl _ _) (good' := fun c w =>
      Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash param seeds .top) top ∧
        c ∈ support (logs top))
    (fun w hw p hp => ⟨Settled.mono hw (run_support_le _ _ _ hp),
      mem_support_of_mem_support_simulateQ_run _ _ _ hp⟩) fun c => ?_
  rw [bridge c.2]
  have h := LawEq.map_left (idealMain_lawEq (aes := aes) circuits settings ceremonies program monitor
    net main (dk top) (init top c.2) main ⟨s.adversary, s.held, s.flag, (s.aux, c.2)⟩) (·.1)
  simp only [Functor.map_map] at h
  exact lawEq_of_imp h fun w hw =>
    mainGood_start s c.2 hkeys hkept haux hparam hseeds (hlogs top c hw.2).1 (hlogs top c hw.2).2
      top w hw.1

end Logged

section Compose

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- With the vote `true`, no difference at the honest operators, keys of the shape of
`deriveKeys` and keys at each honest operator, the rest of the ideal process for the hybrid
forger and `dealerHybridRest` have one law in each context. -/
private theorem idealRest_lawEq_dealerHybridRest (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (start : HybridStarts D z)
    (shaped : KeysShaped D z.2.1) (present : ∀ i, i ∉ D.1 → (z.2.1 i).isSome) :
    LawEq (fun _ => True)
      (idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        (A.toCeremony (romHash C aes).toHash D).liftStreams z)
      (dealerHybridRest aes K circuits settings ceremonies D A z) := by
  obtain ⟨state, keys, ok⟩ := z
  have hok : ok = true := start.1
  subst hok
  unfold dealerHybridRest
  simp only [start, ↓reduceIte]
  unfold idealRest
  dsimp only
  refine LawEq.bind (fun _ _ _ _ => trivial) (LawEq.refl _ _) fun fresh => ?_
  refine LawEq.bind (fun _ _ _ _ => trivial) (LawEq.refl _ _) fun pairs => ?_
  exact idealRest_lawEq_dealerHybrid_logged circuits settings ceremonies _ _ _ _
    (signAuxLiftsStreams aes D) (fun top => dealerKeys_dealt start.2.1 shaped present fresh pairs top)
    (fun top => ((corruptCoalition (hiddenHash (romHash C aes) D).toHash D).run
      (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
        top.toTop)).run)
    (fun top c hc => corruptLogStarts (hiddenHash (romHash C aes) D).toHash D _ rfl c hc)
    (fun top log => (dealerStateOf (keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh)
      (dealtPairs D keys pairs) top) SignState.init, log))
    _ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) _

omit [Fintype E] [DecidableEq E] in
/-- Outside the seed failure event, the ideal continuation gives `false` if the vote fails or
no honest operator holds keys. -/
private theorem idealRest_false_of_not_starts (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (bad : ¬ SeedPhaseBad D z)
    (start : ¬ HybridStarts D z) :
    ∀ b ∈ support (idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
      (A.toCeremony (romHash C aes).toHash D).liftStreams z), b = false := by
  have noKeys : ∀ i, i ∉ D.1 → committed z.2.2 z.2.1 i = none := fun i hi => by
    unfold committed
    by_cases hok : z.2.2 = true
    · have differ : seedsDiffer D z.2.1 = false := by
        by_contra h
        exact bad ⟨hok, Or.inl (by simpa using h)⟩
      have hsplit : split D z.2.1 = false := by
        by_contra h
        exact bad ⟨hok, Or.inr (by simpa using h)⟩
      have hnone : (z.2.1 i).isSome = false := by
        by_contra h
        exact start ⟨hok, differ, hsplit, i, hi, by simpa [Option.isSome_iff_ne_none] using h⟩
      simpa [hok] using hnone
    · simp [hok]
  obtain ⟨oa, k, hmain, hk⟩ := toCeremony_liftStreams_main (aes := aes) (D := D) A
  obtain ⟨state, keys, ok⟩ := z
  unfold idealRest
  simp only [mem_support_bind_iff, support_map, Set.mem_image, forall_exists_index, and_imp]
  intro b fresh _ pairs _ p hp hb
  rw [← hb]
  rw [hmain] at hp
  have held : ∀ i, i ∉ D.1 → committed ok (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) i =
      none := fun i hi => by
    have h := noKeys i hi
    cases ok <;> simp_all [committed]
  exact support_simulateQ_bind_run_false _ (fun s : CeremonyState C
      (A.toCeremony (romHash C aes).toHash D).liftStreams.net.State
      (signOracle (romHash C aes).toHash D).liftStreams.State => ∀ i, i ∉ D.1 → s.held.keys i = none)
    (fun t s hs p hp i hi => by
      rw [deliveredImpl_keys (aes := aes) (D := D) circuits settings ceremonies _ _ _ t s p hp]
      exact hs i hi) oa k _ held
    (fun forgery s hs p hp => signOracle_test_of_keys s hs forgery p (by rw [hk] at hp; exact hp)) p hp

omit [Fintype E] [DecidableEq E] in
/-- Off the seed phase event and off a start of the hybrid, both rests accept with probability `0`
from each world. -/
private theorem law_idealRest_of_not_starts (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (bad : ¬ SeedPhaseBad D z)
    (start : ¬ HybridStarts D z) (w : World HashSpec C) :
    Pr{let b ← law (if SeedPhaseBad D z then pure false
        else idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
          (A.toCeremony (romHash C aes).toHash D).liftStreams z) w}[b = true] =
      Pr{let b ← law (dealerHybridRest aes K circuits settings ceremonies D A z) w}[b = true] := by
  have zero : Pr{let b ← law (idealRest (hiddenHash (romHash C aes) D) K circuits settings D
      ceremonies (A.toCeremony (romHash C aes).toHash D).liftStreams z) w}[b = true] = 0 :=
    prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => by
      unfold law at hb
      rw [idealRest_false_of_not_starts aes K circuits settings ceremonies D A z bad start b
        (support_simulateQ_run'_subset worldImpl _ w hb)]
      exact Bool.false_ne_true
  unfold dealerHybridRest
  simp only [bad, start, ↓reduceIte]
  rw [zero, law_pure]
  simp

/-- At a start of the hybrid, each honest operator holds keys. -/
theorem HybridStarts.present {D : Coalition C} {σ : Type}
    {z : σ × (C.Party → Option (Tsig.Keys C)) × Bool} (start : HybridStarts D z) :
    ∀ i, i ∉ D.1 → (z.2.1 i).isSome := fun j hj => by
  obtain ⟨i, hi, hsome⟩ := start.2.2.2
  by_contra hnone
  have hsplit := start.2.2.1
  unfold split at hsplit
  rw [decide_eq_false_iff_not] at hsplit
  exact hsplit ⟨i, j, hi, hj, hsome, by simpa using hnone⟩

omit [Fintype E] [DecidableEq E] in
/-- After the ideal seed phase, the rest of the ideal process with `false` on `SeedPhaseBad`
and `dealerHybridRest` accept with one probability. -/
theorem streamAccepts_idealRest_eq_dealerHybridRest (D : Coalition C) (A : DkgForger HashSpec C E) :
    streamAccepts (baseCache Th) (seedPhaseIdeal aes D A.net >>= fun z =>
        if SeedPhaseBad D z then pure false
        else idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
          (A.toCeremony (romHash C aes).toHash D).liftStreams z) =
      streamAccepts (baseCache Th)
        (seedPhaseIdeal aes D A.net >>= dealerHybridRest aes K circuits settings ceremonies D A) := by
  rw [streamAccepts_eq_world, streamAccepts_eq_world]
  congr 1
  refine prEvent_law_bind_congr_support _ _ _ _ (· = true) fun p hp => ?_
  have hz := mem_support_of_mem_support_simulateQ_run _ _ _ hp
  by_cases bad : SeedPhaseBad D p.1
  · have nstart : ¬ HybridStarts D p.1 := fun start => by
      rcases bad.2 with h | h
      · rw [start.2.1] at h
        exact Bool.false_ne_true h
      · rw [start.2.2.1] at h
        exact Bool.false_ne_true h
    simp only [bad, nstart, dealerHybridRest, ↓reduceIte]
  by_cases start : HybridStarts D p.1
  · simp only [bad, ↓reduceIte]
    have shaped : KeysShaped D p.1.2.1 := by
      have h := seedPhaseIdeal_shaped D aes A.net p.1 hz
      rw [start.1] at h
      exact h
    have h := idealRest_lawEq_dealerHybridRest aes K circuits settings ceremonies D A p.1 start shaped
      start.present Bool pure p.2 (· = true) trivial
    simpa only [bind_pure] using h
  · exact law_idealRest_of_not_starts aes K circuits settings ceremonies D A p.1 bad start p.2

end Compose

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

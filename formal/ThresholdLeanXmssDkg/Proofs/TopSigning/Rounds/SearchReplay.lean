module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Agree

/-!
# Agreement of the second round until a binding failure

Cache replay lets the simulator replace the honest search up to a second opening of the top
commitment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {C : Committee}

section Map

variable {m m' : Type → Type} [Monad m] [Monad m'] (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
  (hash : Tsig.Hash C m)

include map_pure map_bind

/-- `commitmentAt`, over the image of the hash. -/
theorem commitmentAt_map_monad (publicParam : PublicParam) (layer : Layer) (e : UInt32) (ρ : Digest) :
    φ (commitmentAt hash publicParam layer e ρ) =
      commitmentAt (Reduction.MapMonad.mapHash φ hash) publicParam layer e ρ := by
  simp only [commitmentAt, map_bind, map_pure]
  rfl

/-- `coalitionParts`, over the image of the hash. -/
private theorem coalitionParts_map_monad (D : Coalition C) (corrupt : C.Party → Option (Tsig.Keys C)) (J : C.Quorum)
    (root : Digest) (x : Tsig.Point) :
    φ (coalitionParts hash D corrupt J root x) =
      coalitionParts (Reduction.MapMonad.mapHash φ hash) D corrupt J root x := by
  simp only [coalitionParts, Reduction.MapMonad.mapM_map_monad φ map_pure map_bind]
  congr 1
  funext j
  split
  · exact Reduction.MapMonad.eval_map_monad φ map_pure map_bind hash _ _ _ _ _
  · exact map_pure _

/-- `topSimulatedPart`, over the image of the hash. -/
private theorem topSimulatedPart_map_monad (D : Coalition C) (corrupt : C.Party → Option (Tsig.Keys C)) (J : C.Quorum)
    (root : Digest) (pad : C.Party → Digest) (target : Digest) (i : C.Party) (x : Tsig.Point) :
    φ (topSimulatedPart hash D corrupt J root pad target i x) =
      topSimulatedPart (Reduction.MapMonad.mapHash φ hash) D corrupt J root pad target i x := by
  unfold topSimulatedPart
  split
  · exact map_pure _
  · split_ifs
    · simp only [map_bind, map_pure, coalitionParts_map_monad φ map_pure map_bind]
    · exact map_pure _

end Map

/-- `commitmentAt` on the random-oracle hash is the lift of `commitmentAt` on the hash calls only. -/
private theorem liftComp_commitmentAt (publicParam : PublicParam) (layer : Layer) (e : UInt32) (ρ : Digest) :
    commitmentAt (Tsig.romHash C) publicParam layer e ρ =
      liftComp (commitmentAt (hashOnly C) publicParam layer e ρ) (unifSpec + HashSpec) := by
  rw [romHash_eq_mapHash]
  exact (commitmentAt_map_monad (fun y => liftComp y (unifSpec + HashSpec))
    (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f) (hashOnly C) _ _ _ _).symm

/-- The part of Game 2 on the random-oracle hash is the lift of a hash-only computation. -/
private theorem liftComp_idealTopPart (D : Coalition C) (pads : CellPadIndex C → Digest) (st : Tsig.SignerState C)
    (i : C.Party) (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (x : Tsig.Point) :
    idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C)) st i J b tree x =
      liftComp (do
        let value ← Tsig.F (hashOnly C) st.dealer.seeds x
        topSimulatedPart (hashOnly C) D (coalitionKeys D st.dealer) J tree.root
          (fun j => pads (b, J, pointCell x, j)) value i x) (unifSpec + HashSpec) := by
  rw [liftComp_bind, idealTopPart, dealerTarget, liftComp_F]
  congr 1
  funext value
  rw [romHash_eq_mapHash]
  exact (topSimulatedPart_map_monad (fun y => liftComp y (unifSpec + HashSpec))
    (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f) (hashOnly C) _ _ _ _ _ _ _ _).symm

/-- After `Tsig.bottomOnce`, the state stores the tree that it gives, under the same dealer. -/
private theorem trees_of_mem_support_run_bottomOnce (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (c : HashSpec.QueryCache) {z : (Option Tsig.BottomTree × Tsig.SignerState C) × HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl (Tsig.bottomOnce (Tsig.romHash C) st b)).run c)) :
    z.1.2.trees b = some z.1.1 ∧ z.1.2.dealer = st.dealer := by
  unfold Tsig.bottomOnce at hz
  split at hz
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨by assumption, rfl⟩
  · simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact ⟨by simp, rfl⟩

/-- After a run of a hash-only computation, the cache gives its output back. -/
private theorem read_of_mem_support_liftComp {α : Type} (oa : OracleComp HashSpec α) (c : HashSpec.QueryCache)
    {z : α × HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl (liftComp oa (unifSpec + HashSpec))).run c)) :
    simulateQ z.2.toPartialImpl oa = some z.1 := by
  rw [QueryImpl.simulateQ_add_liftComp_right] at hz
  exact QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching uniformSampleImpl _ hz

/-- With the values of the part and of the commitment in the cache and no binding event, the round 2
of Game 2 and the round 2 of Game 1 give the same output with the same cache. -/
private theorem run_topSignRound2_dealerSearch_eq (D : Coalition C) (pads : CellPadIndex C → Digest) (st : Tsig.SignerState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (i : C.Party) (J : C.Quorum) (top : GenTree)
    (parts : C.Party → Digest) (c : HashSpec.QueryCache) {ρ own cm : Digest}
    (hreplay : stateReplay st c) (hstored : st.trees b = some (some tree))
    (hρ : simulateQ c.toPartialImpl (Tsig.F (hashOnly C) st.dealer.seeds (.randomizer .top (topKey b))) = some ρ)
    (hown : (simulateQ HashSpec.romImpl (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C)) st i J b
      tree (.randomizer .top (topKey b)))).run c = pure (own, c))
    (hcm : (simulateQ HashSpec.romImpl (commitmentAt (Tsig.romHash C) st.dealer.publicParam .top (topKey b)
      (Tsig.combine J (Function.update parts i own)))).run c = pure (cm, c))
    (hbad : ¬ (cm = top.commitments[b] ∧ Tsig.combine J (Function.update parts i own) ≠ ρ)) :
    (simulateQ HashSpec.romImpl (topSignRound2 (Tsig.romHash C)
        (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C)) st i J b tree)
        (dealerSearch (Tsig.romHash C) st b tree) st.dealer.publicParam J i top b parts)).run c =
      (simulateQ HashSpec.romImpl (topSignRound2 (Tsig.romHash C)
        (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C)) st i J b tree)
        (realTopSearch (Tsig.romHash C) st b tree) st.dealer.publicParam J i top b parts)).run c := by
  simp only [topSignRound2, simulateQ_bind, StateT.run_bind, hown, pure_bind, hcm]
  by_cases hc : cm = top.commitments[b]
  · have hsum : Tsig.combine J (Function.update parts i own) = ρ := by
      by_contra hne
      exact hbad ⟨hc, hne⟩
    simp only [hc, ne_eq, not_true_eq_false, ite_false, simulateQ_bind, StateT.run_bind, hsum,
      run_dealerSearch_eq_run_realTopSearch st b tree c hreplay hstored hρ]
  · simp only [hc, ne_eq, not_false_eq_true, ite_true]

/-- The answer of Game 2 to a round 2 of a top session, with no binding event, puts at most the mass
of the answer of Game 1 on each event. -/
private theorem prEvent_round2_dealerSearch_le (D : Coalition C) (pads : CellPadIndex C → Digest) (top : GenTree)
    (st : Tsig.SignerState C) (c : HashSpec.QueryCache) (hc : stateReplay st c)
    (i : C.Party) (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest)
    (E : ((TopSessionSpec C (TopRequest.round2 i J b parts) × Bool) × Tsig.SignerState C) × HashSpec.QueryCache →
      Prop) :
    Pr{let z ← (simulateQ HashSpec.romImpl (topFlagAnswerWith (Tsig.romHash C) D
        (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) (dealerSearch (Tsig.romHash C)) top st
        (TopRequest.round2 i J b parts))).run c}[E z ∧ z.1.1.2 = false] ≤
      Pr{let z ← (simulateQ HashSpec.romImpl (topFlagAnswerWith (Tsig.romHash C) D
        (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) (realTopSearch (Tsig.romHash C)) top st
        (TopRequest.round2 i J b parts))).run c}[E z] := by
  simp only [topFlagAnswerWith]
  split_ifs with hi
  · exact prEvent_mono _ _ _ fun z hz => hz.1
  simp only [simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun y hy => ?_
  obtain ⟨hstored, -⟩ := trees_of_mem_support_run_bottomOnce st b c hy
  have hreplay := keepsReplay_bottomOnce st b c hc y hy
  rcases y with ⟨⟨_ | tree, st'⟩, c1⟩
  · exact prEvent_mono _ _ _ fun z hz => hz.1
  simp only [simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun y hy => ?_
  have hle1 := le_of_mem_support_romImpl _ c1 hy
  rw [liftComp_F] at hy
  have hρ := read_of_mem_support_liftComp _ c1 hy
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp => ?_
  rcases p with ⟨_ | _, c3⟩
  · simp only [bindingEvent, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨⟨own, c2⟩, hown, ⟨cm, c3'⟩, hcm, hpair⟩ := hp
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hbad, hc3⟩ := hpair
    subst hc3
    have hle2 := le_of_mem_support_romImpl _ _ hown
    have hle3 := le_of_mem_support_romImpl _ _ hcm
    rw [liftComp_idealTopPart] at hown
    rw [liftComp_commitmentAt] at hcm
    have hownRun : (simulateQ HashSpec.romImpl (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))
        st' i J b tree (.randomizer .top (topKey b)))).run c3 = pure (own, c3) := by
      rw [liftComp_idealTopPart]
      exact run_romImpl_liftComp_rerun _ _ hown hle3
    have hcmRun : (simulateQ HashSpec.romImpl (commitmentAt (Tsig.romHash C) st'.dealer.publicParam .top (topKey b)
        (Tsig.combine J (Function.update parts i own)))).run c3 = pure (cm, c3) := by
      rw [liftComp_commitmentAt]
      exact run_romImpl_liftComp_rerun _ _ hcm le_rfl
    have hreplay3 : stateReplay st' c3 := stateReplay_mono hreplay rfl rfl ((hle1.trans hle2).trans hle3)
    have hρ3 := OracleSpec.QueryCache.simulateQ_toPartialImpl_mono (hle2.trans hle3) _ hρ
    rw [run_topSignRound2_dealerSearch_eq D pads st' b tree i J top parts c3 hreplay3 hstored hρ3 hownRun
      hcmRun (of_decide_eq_false hbad.symm)]
    exact prEvent_mono _ _ _ fun z hz => hz.1
  · rw [prEvent_eq_zero_of_forall_mem_support]
    · exact zero_le
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    simp

/-- `TopSearchReplay` holds. -/
private theorem topSearchReplay (Th : HashInput → HashOutput) : TopSearchReplay (C := C) Th := by
  intro D w hw i J b parts s hs hb Q
  obtain ⟨f, st, l, c⟩ := s
  have hinner : ∀ search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)),
      ((((flagImpl (Tsig.romHash C) D (fun pads => topFlagAnswerWith (Tsig.romHash C) D
        (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) search) w.1.st.dealer w.1.values w.1.top)
        (Sum.inr (Sum.inr (TopRequest.round2 i J b parts)))).run f).run st).run =
      (fun y => (((y.1.1, (f.1, f.2 || y.1.2)), y.2), ([] : QueryLog (Tsig.OperatorSpec C)))) <$>
        topFlagAnswerWith (Tsig.romHash C) D
          (idealTopPart (Tsig.romHash C) D w.1.values (dealerTarget (Tsig.romHash C)))
          search w.1.top st (TopRequest.round2 i J b parts) := by
    intro search
    simp only [flagImpl, QueryImpl.add_apply_inr, StateT.run_mk, WriterT.run_bind', WriterT.run_monadLift',
      WriterT.run_pure', map_eq_bind_pure_comp, bind_assoc, pure_bind]
    rfl
  simp only [searchStepImpl, flatImpl, StateT.run_mk, id]
  rw [hinner, hinner, simulateQ_map, simulateQ_map, StateT.run_map, StateT.run_map, Functor.map_map, Functor.map_map,
    prEvent_map, prEvent_map]
  have hf : f.2 = false := by simpa using hb
  refine le_trans (prEvent_mono _ _ _ fun a ha => ⟨ha.1, ?_⟩)
    (prEvent_round2_dealerSearch_le D w.1.values w.1.top st c hs i J b parts
      (fun a => Q (flatOut l ((((a.1.1.1, f.1, f.2 || a.1.1.2), a.1.2), []), a.2))))
  have h2 := ha.2
  simp only [flatOut, hf, Bool.false_or, Bool.not_eq_true] at h2
  exact h2

/-- The honest and simulated searches agree until a top commitment accepts a second opening. -/
theorem topSearchHop (Th : HashInput → HashOutput) : TopSearchHop (C := C) Th :=
  topSearchHop_of_dominated Th
    (topSearchDominated_of_round2 Th (topSearchRound2_of_replay Th (topSearchReplay Th)))

end ThresholdLeanXmss.Dkg.TreeGeneration

module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoHidden

/-!
# Filled shared-key cells at the end of the commit round

Only logged calls can fill a shared-key cell before programming.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys
variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

private def Logged (s : TableState C) : Prop :=
  ∀ L, (s.table (sharedKeysBytes .seedGen L)).isSome → sharedKeysBytes .seedGen L ∈ s.log.map Prod.fst

private theorem keeps_logged (flag : Bool) (t : (unifSpec + StreamWorld HashSpec C).Domain)
    (ht : flag = true ∨ ¬ CoupleOpenTargetQuery SharedKeysCell t) :
    StateT.PreservesInv ((byteWorld (C := C) aes).streamCall flag t) Logged := by
  rcases t with n | x | x
  · exact StateT.PreservesInv.lift' _ _
  · change StateT.PreservesInv (byteCall flag (.inr x)) Logged
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · intro s hs z hz L hL
      obtain ⟨_, other, hlog⟩ := coupleOpen_byteCall_support flag x hset s z hz
      rw [hlog]
      by_cases he : sharedKeysBytes .seedGen L = x
      · have hf := ht.resolve_right fun hn => hn ⟨L, he.symm⟩
        simp [hf, he]
      · rw [other _ he] at hL
        have hh := hs L hL
        cases flag <;> simp [hh]
    · simp only [byteCall, hset, ↓reduceIte]
      exact StateT.PreservesInv.lift' _ _
  · intro s hs z hz
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, _, rfl⟩ := hz
    exact hs

private theorem commits_logged (i : C.Party) (own : Parts C) :
    StateT.PreservesInv ((byteWorld (C := C) aes).roles.honest
      (commitQueries ((byteWorld aes).emulatedHash D) .seedGen i own)) Logged := by
  apply preservesInv_simulateQ_of_bound _ _ (CoupleOpenTargetQuery SharedKeysCell)
    (fun t ht => keeps_logged aes false t (.inr ht))
  apply isQueryBoundP_mapM_zero
  intro j
  show IsQueryBoundP ((hiddenHash (romHash C aes) D).commit _ _ _ _) _ _
  apply coupleOpen_isQueryBoundP_liftStreams_base
  simp only [romHash, Hash.ofBytes, isQueryBoundP_map_iff]
  refine (isQueryBoundP_map_iff _ _ _).2 (coupleOpen_isQueryBoundP_base_query _ _ _ ?_)
  exact fun h => (not_sharedKeysCell_commit .seedGen i j (revealTo .seedGen own i j) h).elim

private theorem prefix_logged (A : NetAdversary (StreamWorld HashSpec C) C E)
    {w : Before A} (hw : w ∈ support ((setupPrefix aes D A).run ⟨∅, ∅, ∅, [], []⟩)) :
    Logged w.2 := by
  have hn : ((w.1.1, w.1.2.2.log, w.1.2.1.2.2), w.2) ∈ support
      ((setupPrefixNormal aes D A).run ⟨∅, ∅, ∅, [], []⟩) := by
    rw [← setupPrefix_map_eq_normal, StateT.run_map, support_map]
    exact ⟨w, hw, rfl⟩
  have hadv {α : Type} (oa : Comp C α) : StateT.PreservesInv
      ((byteWorld (C := C) aes).roles.adversary oa) Logged :=
    OracleComp.simulateQ_run_preservesInv _ _ (fun t => keeps_logged aes true t (.inl rfl)) oa
  have hnorm : StateT.PreservesInv (setupPrefixNormal aes D A) Logged := by
    unfold setupPrefixNormal
    refine StateT.PreservesInv.bind' (hadv _) fun st => ?_
    rw [byteWorld_honest_liftComp]
    refine StateT.PreservesInv.bind' (StateT.PreservesInv.lift' _ _) fun parts => ?_
    refine StateT.PreservesInv.bind' (sequenceFin_preservesInv _ fun i => ?_) fun cs => ?_
    · split_ifs
      · exact StateT.PreservesInv.pure' _ _
      · exact commits_logged aes D i _
    · refine StateT.PreservesInv.bind' (hadv _) fun _ => ?_
      intro s hs z hz
      simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      rw [hz]
      exact hs
  exact hnorm _ (fun L h => by cases h) _ hn

private theorem known_or_other (dealer : Tsig.Dealer C) (high : Seed)
    (V : C.Party → C.Party → Parts C) (own : C.Party → Parts C) {T : C.Term}
    (hK : ¬ KnownTo D.1 T) (hn : ¬ Alias D own V) :
    ∀ p ∈ programCells D dealer.publicParam (coalitionKeys D dealer) high (mixView D V own),
      ownInput own T ≠ p.1 := by
  intro p hp he
  simp only [programCells, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_flatMap,
    Option.map_eq_some_iff] at hp
  rcases hp with rfl | (⟨U, _, a, hfind, rfl⟩ | ⟨j, _, i, _, hp⟩)
  · cases coupleOpen_deriveBytes_kind he
  · have hh := List.find?_some hfind
    simp only [decide_eq_true_eq] at hh
    by_cases hTU : T = U
    · exact hK ⟨a, hh.1, hTU ▸ hh.2⟩
    · exact hn ⟨T, U, hTU, hK, _, he⟩
  · split_ifs at hp
    cases hp
    cases coupleOpen_deriveBytes_kind he

/-- A hidden term's cell is empty after programming if no log entry guesses its input and no
different term aliases it. -/
theorem start_hidden (A : NetAdversary (StreamWorld HashSpec C) C E) (dealer : Tsig.Dealer C)
    (high : Seed) {w : Before A} (hw : w ∈ support ((setupPrefix aes D A).run ⟨∅, ∅, ∅, [], []⟩))
    (hO : ¬ Old D w.1.1 w.1.2.2.log) (hN : ¬ Alias D w.1.1 (logView w.1.2.2.log w.1.2.1.2.2))
    {T : C.Term} (hK : ¬ KnownTo D.1 T) (cache : HashSpec.QueryCache) :
    (tableWorld cache (start aes D A w.1 dealer high)).1 (ownInput w.1.1 T) = none := by
  rw [tableWorld_setup (x := ownInput w.1.1 T) ⟨.derive .seedGen .term _, rfl⟩]
  unfold start view views
  rw [program_other aes D _ _ _ _ _ _ (known_or_other D dealer high _ _ hK hN)]
  apply Option.not_isSome_iff_eq_none.1
  intro h
  obtain ⟨e, he, hval⟩ := tableLogged_setupPrefix aes D A w hw _ h ⟨.term, _, rfl⟩
  refine hO ⟨e, he, ?_⟩
  rw [hval]
  exact List.mem_map.2 ⟨T, List.mem_filter.2 ⟨by simp [Committee.terms], decide_eq_true hK⟩, rfl⟩

/-- Every filled shared-key cell after programming has an input in the commit prefix log. -/
theorem start_shared (A : NetAdversary (StreamWorld HashSpec C) C E) (dealer : Tsig.Dealer C)
    (high : Seed) {w : Before A} (hw : w ∈ support ((setupPrefix aes D A).run ⟨∅, ∅, ∅, [], []⟩))
    (cache : HashSpec.QueryCache) : ∀ L, ((tableWorld cache (start aes D A w.1 dealer high)).1
      (sharedKeysBytes .seedGen L)).isSome → sharedKeysBytes .seedGen L ∈ w.1.2.2.log.map Prod.fst := by
  intro L
  rw [tableWorld_setup (x := sharedKeysBytes .seedGen L) ⟨.sharedKeys .seedGen L, rfl⟩]
  unfold start
  rw [program_other]
  · rw [← coupleOpen_setupPrefix_state aes D A _ w hw]
    exact prefix_logged aes D A hw L
  · intro p hp
    obtain ⟨k, l, e⟩ := programCells_isDeriveInput D _ _ _ _ p hp
    rw [e]
    exact Ne.symm (derive_ne_shared k l L)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Search

/-!
# Replay of cached bottom trees

The replay invariant relates each stored bottom tree to a build that reads only cached hash
answers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- A bottom tree on the random-oracle hash is the lift of the bottom tree on the hash calls only. -/
private theorem bottomTree_romHash_eq_liftComp (publicParam : PublicParam) (seeds : C.Term → Seed) (top : Tsig.TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomTree (Tsig.romHash C) publicParam seeds top b =
      liftComp (Tsig.bottomTree (hashOnly C) publicParam seeds top b) (unifSpec + HashSpec) := by
  rw [romHash_eq_mapHash, Reduction.MapMonad.bottomTree_map_monad (fun y => liftComp y (unifSpec + HashSpec))
    (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f)]

/-- After a build of a bottom tree in the random-oracle model, the cache gives the same tree back. -/
private theorem read_bottomTree_of_mem_support (publicParam : PublicParam) (seeds : C.Term → Seed) (top : Tsig.TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (c : HashSpec.QueryCache) {z : Option Tsig.BottomTree × HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl (Tsig.bottomTree (Tsig.romHash C) publicParam seeds top b)).run c)) :
    simulateQ z.2.toPartialImpl (Tsig.bottomTree (hashOnly C) publicParam seeds top b) = some z.1 := by
  rw [bottomTree_romHash_eq_liftComp, QueryImpl.simulateQ_add_liftComp_right] at hz
  exact QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching uniformSampleImpl _ hz

/-- **Tree replay** means that the cache supplies every hash answer for each stored bottom tree.
-/
def stateReplay (st : Tsig.SignerState C) (c : HashSpec.QueryCache) : Prop :=
  ∀ b tree, st.trees b = some tree →
    simulateQ c.toPartialImpl (Tsig.bottomTree (hashOnly C) st.dealer.publicParam st.dealer.seeds
      st.dealer.top b) = some tree

/-- The replay holds on each larger cache, for a state with the same trees and the same dealer. -/
theorem stateReplay_mono {st st' : Tsig.SignerState C} {c c' : HashSpec.QueryCache} (h : stateReplay st c)
    (htrees : st'.trees = st.trees) (hdealer : st'.dealer = st.dealer) (hle : c ≤ c') : stateReplay st' c' := by
  intro b tree hb
  rw [htrees] at hb
  rw [hdealer]
  exact OracleSpec.QueryCache.simulateQ_toPartialImpl_mono hle _ (h b tree hb)

/-- A computation preserves replay if each run from a state with replay ends in a state with
replay. -/
def KeepsReplay {α : Type} (st : Tsig.SignerState C)
    (oa : OracleComp (unifSpec + HashSpec) (α × Tsig.SignerState C)) : Prop :=
  ∀ c, stateReplay st c → ∀ z ∈ support ((simulateQ HashSpec.romImpl oa).run c), stateReplay z.1.2 z.2

/-- A run in the random-oracle model only adds cells to the cache. -/
theorem le_of_mem_support_romImpl {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) (c : HashSpec.QueryCache)
    {z : α × HashSpec.QueryCache} (hz : z ∈ support ((simulateQ HashSpec.romImpl oa).run c)) : c ≤ z.2 :=
  OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl _ hz

/-- A computation that keeps the trees and the dealer keeps the replay. -/
private theorem keepsReplay_of_state {α : Type} (st : Tsig.SignerState C)
    (oa : OracleComp (unifSpec + HashSpec) (α × Tsig.SignerState C))
    (h : ∀ x ∈ support oa, x.2.trees = st.trees ∧ x.2.dealer = st.dealer) : KeepsReplay st oa := by
  intro c hc z hz
  have hx : z.1 ∈ support oa := support_simulateQ_run'_subset HashSpec.romImpl oa c
    (by rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)
  exact stateReplay_mono hc (h z.1 hx).1 (h z.1 hx).2 (le_of_mem_support_romImpl oa c hz)

/-- A bind of two computations that keep the replay keeps the replay. -/
private theorem keepsReplay_bind {α β : Type} (st : Tsig.SignerState C)
    (oa : OracleComp (unifSpec + HashSpec) (α × Tsig.SignerState C))
    (k : α × Tsig.SignerState C → OracleComp (unifSpec + HashSpec) (β × Tsig.SignerState C))
    (hoa : KeepsReplay st oa) (hk : ∀ x ∈ support oa, KeepsReplay x.2 (k x)) : KeepsReplay st (oa >>= k) := by
  intro c hc z hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have hx : y.1 ∈ support oa := support_simulateQ_run'_subset HashSpec.romImpl oa c
    (by rw [StateT.run'_eq, support_map]; exact ⟨y, hy, rfl⟩)
  exact hk y.1 hx y.2 (hoa c hc y hy) z hz

/-- `Tsig.bottomOnce` keeps the replay. -/
theorem keepsReplay_bottomOnce (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    KeepsReplay st (Tsig.bottomOnce (Tsig.romHash C) st b) := by
  unfold Tsig.bottomOnce
  split
  · exact keepsReplay_of_state st _ fun x hx => by simp_all
  · intro c hc z hz
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hle := le_of_mem_support_romImpl _ c hy
    have hread := read_bottomTree_of_mem_support _ _ _ b c hy
    intro b' tree hb'
    by_cases hbb : b' = b
    · subst hbb
      simp only [Function.update_self, Option.some.injEq] at hb'
      subst hb'
      exact hread
    · simp only [ne_eq, hbb, not_false_eq_true, Function.update_of_ne] at hb'
      exact OracleSpec.QueryCache.simulateQ_toPartialImpl_mono hle _ (hc b' tree hb')

/-- The operators of the signing keep the replay on each request. -/
private theorem keepsReplay_answer (st : Tsig.SignerState C) (request : Tsig.Request C) :
    KeepsReplay st (Tsig.answer (Tsig.romHash C) st request) := by
  cases request with
  | corrupt i =>
      exact keepsReplay_of_state st _ fun x hx => by
        simp only [Tsig.answer] at hx
        split_ifs at hx <;> simp_all
  | tree b =>
      refine keepsReplay_bind st _ _ (keepsReplay_bottomOnce st b) fun x _ => ?_
      exact keepsReplay_of_state _ _ fun y hy => by
        rcases x with ⟨_ | tree, st'⟩ <;> simp at hy
        · subst hy; simp
        · obtain ⟨_, _, rfl⟩ := hy; simp
  | round1 i J leafIndex message =>
      exact keepsReplay_of_state st _ fun x hx => by
        simp only [Tsig.answer] at hx
        split_ifs at hx <;> simp at hx
        · subst hx; simp
        · obtain ⟨_, _, rfl⟩ := hx; simp
  | round2 i J leafIndex message parts =>
      simp only [Tsig.answer]
      split_ifs
      · exact keepsReplay_of_state st _ fun x hx => by simp_all
      · refine keepsReplay_bind st _ _ (keepsReplay_bottomOnce st _) fun x _ => ?_
        exact keepsReplay_of_state _ _ fun y hy => by
          rcases x with ⟨_ | tree, st'⟩ <;> simp at hy
          · subst hy; simp
          · obtain ⟨_, _, _, _, rfl⟩ := hy; simp

/-- The operators of the forgery claim keep the replay on each request. -/
private theorem keepsReplay_staticOperators (st : Tsig.SignerState C) (request : Tsig.Request C) :
    KeepsReplay st (Prod.fst <$> ((staticOperators (Tsig.romHash C) request).run st).run) := by
  cases request with
  | corrupt i =>
      exact keepsReplay_of_state st _ fun x hx => by
        have hpure : ((staticOperators (Tsig.romHash C) (.corrupt i)).run st).run =
            (pure ((none, st), []) : OracleComp (unifSpec + HashSpec)
              ((((Tsig.OperatorSpec C).Range (.corrupt i)) × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C))) :=
          rfl
        rw [hpure, map_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨rfl, rfl⟩
  | tree b =>
      simpa [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run, StateT.mk, WriterT.run, WriterT.mk,
        Functor.map_map] using keepsReplay_answer st (.tree b)
  | round1 i J leafIndex message =>
      simpa [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run, StateT.mk, WriterT.run, WriterT.mk,
        Functor.map_map] using keepsReplay_answer st (.round1 i J leafIndex message)
  | round2 i J leafIndex message parts =>
      simpa [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run, StateT.mk, WriterT.run, WriterT.mk,
        Functor.map_map] using keepsReplay_answer st (.round2 i J leafIndex message parts)

/-- The operators of a top session keep the replay on each request, for each part and each search. -/
private theorem keepsReplay_topFlagAnswerWith (D : Coalition C)
    (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Tsig.Point → OracleComp (unifSpec + HashSpec) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    KeepsReplay st (topFlagAnswerWith (Tsig.romHash C) D evalPart search top st request) := by
  cases request with
  | round1 i J b =>
      simp only [topFlagAnswerWith, topAnswerWith]
      split_ifs
      · exact keepsReplay_of_state st _ fun x hx => by simp_all
      · rw [map_bind]
        refine keepsReplay_bind st _ _ (keepsReplay_bottomOnce st b) fun x _ => ?_
        exact keepsReplay_of_state _ _ fun y hy => by
          rcases x with ⟨_ | tree, st'⟩ <;> simp at hy
          · subst hy; simp
          · obtain ⟨_, _, rfl⟩ := hy; simp
  | round2 i J b parts =>
      simp only [topFlagAnswerWith]
      split_ifs
      · exact keepsReplay_of_state st _ fun x hx => by simp_all
      · refine keepsReplay_bind st _ _ (keepsReplay_bottomOnce st b) fun x _ => ?_
        exact keepsReplay_of_state _ _ fun y hy => by
          rcases x with ⟨_ | tree, st'⟩ <;> simp at hy
          · subst hy; simp
          · obtain ⟨_, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ := hy <;> simp

section Replay

variable (Th : HashInput → HashOutput)

/-- **The replay invariant** requires the cache to contain the answers used to build each stored
bottom tree. -/
def treeReplay (x : FlatState (Bool × Bool) (Tsig.SignerState C)
    ((t : (Tsig.OperatorSpec C).Domain) × (Tsig.OperatorSpec C).Range t)) : Prop :=
  stateReplay x.2.1 x.2.2.2

/-- The replay invariant holds on each larger cache. -/
private theorem treeReplay_mono {x y : FlatState (Bool × Bool) (Tsig.SignerState C)
      ((t : (Tsig.OperatorSpec C).Domain) × (Tsig.OperatorSpec C).Range t)}
    (hx : treeReplay x) (hst : y.2.1 = x.2.1) (hle : x.2.2.2 ≤ y.2.2.2) : treeReplay y :=
  stateReplay_mono hx (congrArg _ hst) (congrArg _ hst) hle

/-- A hash query or coin draw preserves replay because it retains all cached answers. -/
private theorem searchStepImpl_inl_preserves (D : Coalition C)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (w : FlagStart C (CellPadIndex C → Digest)) (t : (unifSpec + HashSpec).Domain) :
    StateT.PreservesInv (searchStepImpl D search w (Sum.inl t)) treeReplay := by
  rintro ⟨f, st, l, c⟩ hx z hz
  simp only [searchStepImpl, flatImpl, flagImpl, QueryImpl.add_apply_inl, StateT.run_mk, support_map,
    Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hle : c ≤ r.2 := OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl _ hr
  have hlift : ((QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) t).run st).run =
      (fun a => ((a, st), ([] : QueryLog (Tsig.OperatorSpec C)))) <$>
        (liftM (OracleSpec.query t) : OracleComp (unifSpec + HashSpec) _) := by
    simp [QueryImpl.ofLift, WriterT.run]
    rfl
  simp only [StateT.run_map, WriterT.run_map', hlift, simulateQ_map, StateT.run_map, Functor.map_map,
    support_map, Set.mem_image] at hr
  obtain ⟨y, -, rfl⟩ := hr
  exact treeReplay_mono hx rfl hle

/-- A request to the operators keeps the replay invariant. -/
private theorem searchStepImpl_operator_preserves (D : Coalition C)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (w : FlagStart C (CellPadIndex C → Digest)) (request : Tsig.Request C) :
    StateT.PreservesInv (searchStepImpl D search w (Sum.inr (Sum.inl request))) treeReplay := by
  rintro ⟨f, st, l, c⟩ hx z hz
  simp only [searchStepImpl, flatImpl, flagImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_mk,
    support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hinner : (((StateT.lift (staticOperators (Tsig.romHash C) request) : FlagM C _).run f).run st).run =
      (fun y => (((y.1.1, f), y.1.2), y.2)) <$> ((staticOperators (Tsig.romHash C) request).run st).run := by
    simp [StateT.run_bind, map_eq_bind_pure_comp]
  rw [hinner, simulateQ_map, StateT.run_map, support_map] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have hkeep := keepsReplay_staticOperators st request c hx (y.1.1, y.2)
    (by rw [simulateQ_map, StateT.run_map, support_map]; exact ⟨y, hy, rfl⟩)
  exact hkeep

/-- A request of a top session keeps the replay invariant. -/
private theorem searchStepImpl_top_preserves (D : Coalition C)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (w : FlagStart C (CellPadIndex C → Digest)) (request : TopRequest C) :
    StateT.PreservesInv (searchStepImpl D search w (Sum.inr (Sum.inr request))) treeReplay := by
  rintro ⟨f, st, l, c⟩ hx z hz
  simp only [searchStepImpl, flatImpl, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hinner : ((((flagImpl (Tsig.romHash C) D (fun pads => topFlagAnswerWith (Tsig.romHash C) D
        (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) search) w.st.dealer w.values w.top)
        (Sum.inr (Sum.inr request))).run f).run st).run =
      (fun y => (((y.1.1, (f.1, f.2 || y.1.2)), y.2), ([] : QueryLog (Tsig.OperatorSpec C)))) <$>
        topFlagAnswerWith (Tsig.romHash C) D (idealTopPart (Tsig.romHash C) D w.values (dealerTarget (Tsig.romHash C)))
          search w.top st request := by
    simp only [flagImpl, QueryImpl.add_apply_inr, StateT.run_mk, WriterT.run_bind', WriterT.run_monadLift',
      WriterT.run_pure', map_eq_bind_pure_comp, bind_assoc, pure_bind]
    rfl
  rw [hinner, simulateQ_map, StateT.run_map, support_map] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact keepsReplay_topFlagAnswerWith D _ search w.top st request c hx y hy

/-- Each step of the handler keeps the replay invariant. -/
private theorem searchStepImpl_preserves (D : Coalition C)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (w : FlagStart C (CellPadIndex C → Digest)) :
    QueryImpl.PreservesInv (searchStepImpl D search w) treeReplay := by
  rintro (t | t | t)
  · exact searchStepImpl_inl_preserves D search w t
  · exact searchStepImpl_operator_preserves D search w t
  · exact searchStepImpl_top_preserves D search w t

/-- **The round 2 under the replay invariant.** Under `treeReplay`, the round 2 of a top session of
Game 2 puts at most the mass of the round 2 of Game 1 on each event with no binding flag after the
step. -/
def TopSearchReplay : Prop :=
  ∀ (D : Coalition C),
    ∀ w ∈ support ((simulateQ HashSpec.romImpl (flagStart (Tsig.romHash C) D (fun dealer => do
        let top ← dealerTree (Tsig.romHash C) dealer.publicParam dealer.seeds .top
        let pads ← samplePads
        pure (top, pads)))).run (baseCache Th)),
      ∀ i J b parts s, treeReplay s → ¬ s.1.2 = true →
        ∀ Q : (TopSessionSpec C (TopRequest.round2 i J b parts)) × _ → Prop,
          Pr{let z ← (searchStepImpl D (dealerSearch (Tsig.romHash C)) w.1
              (Sum.inr (Sum.inr (TopRequest.round2 i J b parts)))).run s}[Q (z.1, id z.2) ∧ ¬ z.2.1.2 = true] ≤
            Pr{let z ← (searchStepImpl D (realTopSearch (Tsig.romHash C)) w.1
              (Sum.inr (Sum.inr (TopRequest.round2 i J b parts)))).run (id s)}[Q z]

/-- `TopSearchRound2` from the search step under the replay invariant, which holds at the start. -/
theorem topSearchRound2_of_replay (replay : TopSearchReplay (C := C) Th) : TopSearchRound2 (C := C) Th := by
  intro D
  refine ⟨fun _ => treeReplay, fun w hw => ⟨replay D w hw, searchStepImpl_preserves D _ w.1, ?_⟩⟩
  intro b tree hb
  have htrees := trees_of_mem_support_run_flagStart (Tsig.romHash C) D _ (baseCache Th) hw
  have hb' : w.1.st'.trees b = some tree := hb
  rw [htrees] at hb'
  exact absurd hb' (by simp)

end Replay

end ThresholdLeanXmss.Dkg.TreeGeneration

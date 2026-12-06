module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RealMove

/-!
# The pair keys of two corrupt operators

The operators of the game read keys only of honest operators, so a change of the pair keys of two
corrupt operators commutes with the game (`run_game_corruptPairsTo`).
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

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- The pair keys `old` with `pairs p` at each pair `p` of two operators of the coalition that are
both in `corrupt`. -/
private def corruptPairKeys (D : Coalition C) (pairs : C.Pair → Seed) (corrupt : Finset C.Party)
    (old : C.Pair → Seed) (p : C.Pair) : Seed :=
  if p.1.1 ∈ D.1 ∧ p.1.2 ∈ D.1 ∧ p.1.1 ∈ corrupt ∧ p.1.2 ∈ corrupt then pairs p else old p

/-- The state with the pair key `pairs p` at each pair `p` of two operators of the coalition that
are both corrupt in the state. -/
private def corruptPairsTo (D : Coalition C) (pairs : C.Pair → Seed) (st : Tsig.SignerState C) :
    Tsig.SignerState C :=
  { st with dealer := { st.dealer with pairKeys := corruptPairKeys D pairs st.corrupt st.dealer.pairKeys } }

/-- The keys of an operator outside the coalition or not corrupt in the state do not change. -/
private theorem keys_corruptPairsTo (D : Coalition C) (pairs : C.Pair → Seed) (st : Tsig.SignerState C)
    (i : C.Party) (hi : i ∉ D.1 ∨ i ∉ st.corrupt) :
    (corruptPairsTo D pairs st).dealer.keys i = st.dealer.keys i := by
  simp only [Tsig.Dealer.keys, corruptPairsTo, corruptPairKeys, Tsig.Keys.mk.injEq, true_and]
  funext j
  split_ifs with hji hp
  · rfl
  · exfalso
    rcases ThresholdLeanXmss.Dkg.SeedGeneration.pairOf_cases i j (Ne.symm hji) with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [h1] at hp
      rcases hi with hi | hi
      · exact hi hp.1
      · exact hi hp.2.2.1
    · rw [h2] at hp
      rcases hi with hi | hi
      · exact hi hp.2.1
      · exact hi hp.2.2.2
  · rfl

variable {m : Type → Type} [Monad m] [LawfulMonad m] (hash : Tsig.Hash C m)

private theorem bottomOnce_corruptPairsTo (D : Coalition C) (pairs : C.Pair → Seed)
    (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomOnce hash (corruptPairsTo D pairs st) b =
      Prod.map id (corruptPairsTo D pairs) <$> Tsig.bottomOnce hash st b := by
  unfold Tsig.bottomOnce
  cases h : st.trees b with
  | some tree =>
    have h' : (corruptPairsTo D pairs st).trees b = some tree := h
    simp only [h', map_pure, Prod.map]
    rfl
  | none =>
    have h' : (corruptPairsTo D pairs st).trees b = none := h
    simp only [h', map_bind, map_pure, Prod.map]
    rfl

/-- `bottomOnce` changes only the trees of the state. -/
private theorem bottomOnce_trees (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomOnce hash st b =
      (fun r => (r.1, { st with trees := r.2.trees })) <$> Tsig.bottomOnce hash st b := by
  unfold Tsig.bottomOnce
  cases st.trees b with
  | some tree => simp only [map_pure]
  | none => simp only [map_bind, map_pure]

/-- Updating pair keys shared by corrupt operators commutes with an operator's answer to a
request other than corruption. -/
private theorem answer_corruptPairsTo (D : Coalition C) (pairs : C.Pair → Seed) (st : Tsig.SignerState C)
    (request : Tsig.Request C) (hreq : ∀ i, request ≠ .corrupt i) :
    Tsig.answer hash (corruptPairsTo D pairs st) request =
      Prod.map id (corruptPairsTo D pairs) <$> Tsig.answer hash st request := by
  cases request with
  | corrupt i => exact absurd rfl (hreq i)
  | tree b =>
    simp only [Tsig.answer]
    rw [bottomOnce_corruptPairsTo, bind_map_left, map_bind]
    refine bind_congr fun r => ?_
    rcases r with ⟨_ | tree, st'⟩
    · simp only [Prod.map, id, map_pure]
    · simp only [Prod.map, id, map_bind, map_pure]
      rfl
  | round1 i J leafIndex message =>
    simp only [Tsig.answer]
    by_cases h : i ∈ st.corrupt ∨ i ∉ J.1 ∨ (st.bound leafIndex).any (· ≠ message)
    · have h' : i ∈ (corruptPairsTo D pairs st).corrupt ∨ i ∉ J.1 ∨
          ((corruptPairsTo D pairs st).bound leafIndex).any (· ≠ message) := h
      simp only [h, h', ↓reduceIte, map_pure]
      rfl
    · have h' : ¬ (i ∈ (corruptPairsTo D pairs st).corrupt ∨ i ∉ J.1 ∨
          ((corruptPairsTo D pairs st).bound leafIndex).any (· ≠ message)) := h
      simp only [h, h', ↓reduceIte, map_bind, map_pure]
      rw [keys_corruptPairsTo D pairs st i (Or.inr fun hc => h (Or.inl hc))]
      rfl
  | round2 i J leafIndex message parts =>
    simp only [Tsig.answer]
    by_cases h : i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message
    · have h' : i ∈ (corruptPairsTo D pairs st).corrupt ∨ i ∉ J.1 ∨
          (corruptPairsTo D pairs st).bound leafIndex ≠ some message := h
      simp only [h, h', ↓reduceIte, map_pure]
      rfl
    · have h' : ¬ (i ∈ (corruptPairsTo D pairs st).corrupt ∨ i ∉ J.1 ∨
          (corruptPairsTo D pairs st).bound leafIndex ≠ some message) := h
      have hi : i ∉ st.corrupt := fun hc => h (Or.inl hc)
      simp only [h, h', ↓reduceIte]
      rw [bottomOnce_corruptPairsTo, bind_map_left, map_bind, bottomOnce_trees, bind_map_left,
        bind_map_left]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · simp only [Prod.map, id, map_pure]
      · simp only [Prod.map, id, map_bind, map_pure]
        rw [keys_corruptPairsTo D pairs { st with trees := st'.trees } i (Or.inr hi)]

section Game

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))

private theorem staticOperators_corruptPairsTo (D : Coalition C) (pairs : C.Pair → Seed)
    (request : Tsig.Request C) (st : Tsig.SignerState C) :
    (staticOperators hash request).run (corruptPairsTo D pairs st) =
      Prod.map id (corruptPairsTo D pairs) <$> (staticOperators hash request).run st := by
  cases request with
  | corrupt i => simp only [staticOperators]; rfl
  | tree b =>
    simp only [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run_mk,
      answer_corruptPairsTo hash D pairs st (.tree b) fun _ h => by cases h]
    refine WriterT.ext _ _ ?_
    simp only [WriterT.run_mk, WriterT.run_map', Functor.map_map]
    rfl
  | round1 i J leafIndex message =>
    simp only [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run_mk,
      answer_corruptPairsTo hash D pairs st (.round1 i J leafIndex message) fun _ h => by cases h]
    refine WriterT.ext _ _ ?_
    simp only [WriterT.run_mk, WriterT.run_map', Functor.map_map]
    rfl
  | round2 i J leafIndex message parts =>
    simp only [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run_mk,
      answer_corruptPairsTo hash D pairs st (.round2 i J leafIndex message parts) fun _ h => by cases h]
    refine WriterT.ext _ _ ?_
    simp only [WriterT.run_mk, WriterT.run_map', Functor.map_map]
    rfl

private theorem topAnswer_corruptPairsTo (D : Coalition C) (pairs : C.Pair → Seed) (top : GenTree)
    (st : Tsig.SignerState C) (request : TopRequest C) :
    topAnswer hash D top (corruptPairsTo D pairs st) request =
      Prod.map id (corruptPairsTo D pairs) <$> topAnswer hash D top st request := by
  cases request with
  | round1 i J b =>
    simp only [topAnswer, topAnswerWith]
    by_cases h : i ∈ D.1 ∨ i ∉ J.1
    · simp only [h, ↓reduceIte, map_pure]
      rfl
    · have hi : i ∉ D.1 := fun hc => h (Or.inl hc)
      simp only [h, ↓reduceIte]
      rw [bottomOnce_corruptPairsTo, bind_map_left, map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · simp only [Prod.map, id, map_pure]
      · simp only [Prod.map, id, map_bind, map_pure, realTopPart]
        rw [keys_corruptPairsTo D pairs st' i (Or.inl hi)]
  | round2 i J b parts =>
    simp only [topAnswer, topAnswerWith]
    by_cases h : i ∈ D.1 ∨ i ∉ J.1
    · simp only [h, ↓reduceIte, map_pure]
      rfl
    · have hi : i ∉ D.1 := fun hc => h (Or.inl hc)
      simp only [h, ↓reduceIte]
      rw [bottomOnce_corruptPairsTo, bind_map_left, map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · simp only [Prod.map, id, map_pure]
      · have hpart : realTopPart hash (corruptPairsTo D pairs st') i = realTopPart hash st' i := by
          funext J' b' tree' x
          simp only [realTopPart]
          rw [keys_corruptPairsTo D pairs st' i (Or.inl hi)]
        simp only [Prod.map, id, map_bind, map_pure, hpart]
        rfl

end Game

/-- The handler of the forgery game with top sessions on the top tree `top`. -/
def gameImpl (D : Coalition C) (top : GenTree) : QueryImpl (TopForgerSpec C) (GameM HashSpec C) :=
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
    (staticOperators (Tsig.romHash C) + topOperators)

/-- **A step of the forgery game commutes with the change of the pair keys of two corrupt
operators.** -/
private theorem run_gameStep_corruptPairsTo (D : Coalition C) (pairs : C.Pair → Seed) (top : GenTree)
    (t : (TopForgerSpec C).Domain) (st : Tsig.SignerState C) :
    ((gameImpl D top t).run
        (corruptPairsTo D pairs st)).run =
      (fun z => ((z.1.1, corruptPairsTo D pairs z.1.2), z.2)) <$>
        ((gameImpl D top t).run
          st).run := by
  rcases t with x | request | request
  · have h0 : (gameImpl D top (Sum.inl x) : GameM HashSpec C _) =
        liftM ((unifSpec + HashSpec).query x) := rfl
    rw [h0]
    erw [run_game_liftM, run_game_liftM]
    simp only [Functor.map_map]
  · change ((staticOperators (Tsig.romHash C) request).run (corruptPairsTo D pairs st)).run =
      (fun z => ((z.1.1, corruptPairsTo D pairs z.1.2), z.2)) <$>
        ((staticOperators (Tsig.romHash C) request).run st).run
    rw [staticOperators_corruptPairsTo, WriterT.run_map']
    rfl
  · change (liftM (topAnswer (Tsig.romHash C) D top (corruptPairsTo D pairs st) request) :
        WriterT (QueryLog (Tsig.OperatorSpec C)) (OracleComp (unifSpec + HashSpec)) _).run =
      (fun z => ((z.1.1, corruptPairsTo D pairs z.1.2), z.2)) <$>
        (liftM (topAnswer (Tsig.romHash C) D top st request) :
          WriterT (QueryLog (Tsig.OperatorSpec C)) (OracleComp (unifSpec + HashSpec)) _).run
    rw [topAnswer_corruptPairsTo]
    erw [WriterT.run_monadLift', WriterT.run_monadLift']
    simp only [Functor.map_map]
    rfl

/-- Updating pair keys shared by corrupt operators before the forger's run has the same effect
as updating its final state. -/
private theorem run_game_corruptPairsTo (D : Coalition C) (pairs : C.Pair → Seed) (top : GenTree) {α : Type}
    (oa : OracleComp (TopForgerSpec C) α) (st : Tsig.SignerState C) :
    ((simulateQ (gameImpl D top) oa).run
        (corruptPairsTo D pairs st)).run =
      (fun z => ((z.1.1, corruptPairsTo D pairs z.1.2), z.2)) <$>
        ((simulateQ (gameImpl D top) oa).run
          st).run := by
  have hstep : ∀ t (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)),
      (writerStateImpl (gameImpl D top) t).run ((fun p => (corruptPairsTo D pairs p.1, p.2)) p) =
        Prod.map id (fun p => (corruptPairsTo D pairs p.1, p.2)) <$> (writerStateImpl (gameImpl D top) t).run p := by
    intro t p
    simp only [writerStateImpl, StateT.run_mk, run_gameStep_corruptPairsTo, Functor.map_map]
    rfl
  have hmap := run_simulateQ_map_state (writerStateImpl (gameImpl D top)) (writerStateImpl (gameImpl D top))
    (fun p => (corruptPairsTo D pairs p.1, p.2)) hstep oa (st, [])
  rw [← run_writerStateImpl (gameImpl D top) oa st [], ← run_writerStateImpl (gameImpl D top) oa (corruptPairsTo D pairs st) []]
    at hmap
  have hinv := congrArg (fun x => (fun w => ((w.1, w.2.1), w.2.2)) <$> x) hmap
  simpa only [Functor.map_map, List.nil_append, Prod.map, id, Prod.mk.eta, id_map'] using hinv

/-- Corrupting the listed members of the coalition returns their dealer keys, marks them
corrupt and logs each answer. -/
private theorem run_corrupt_mapM {ι : Type} {hs : OracleSpec ι}
    (H : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) :
    ∀ (l : List C.Party) (st : Tsig.SignerState C), st.corrupt ⊆ D.1 →
      ((l.mapM fun i => if i ∈ D.1 then
          Tsig.operatorOracle (Tsig.scheme C H) (.corrupt i) else
          (pure none : GameM hs C (Option (Tsig.Keys C)))).run st).run =
        pure ((l.map fun i => if i ∈ D.1 then some (st.dealer.keys i) else none,
          { st with corrupt := st.corrupt ∪ (l.filter (· ∈ D.1)).toFinset }),
          (l.filter (· ∈ D.1)).map fun i =>
            (⟨Tsig.Request.corrupt i, (some (st.dealer.keys i) : Option (Tsig.Keys C))⟩ :
              (t : Tsig.Request C) × Tsig.OperatorSpec C t))
  | [], st, _ => by
    simp only [List.mapM_nil, StateT.run_pure, WriterT.run_pure', List.map_nil, List.filter_nil,
      List.toFinset_nil, Finset.union_empty]
    rfl
  | i :: l, st, hsub => by
    rw [List.mapM_cons, StateT.run_bind, WriterT.run_bind']
    by_cases hi : i ∈ D.1
    · have hcard : ¬ C.t - 1 < (insert i st.corrupt).card :=
        not_lt.2 ((Finset.card_le_card (Finset.insert_subset hi hsub)).trans D.2)
      have hstep : ((if i ∈ D.1 then Tsig.operatorOracle (Tsig.scheme C H) (.corrupt i) else
          (pure none : GameM hs C (Option (Tsig.Keys C)))).run st).run =
          pure ((some (st.dealer.keys i), { st with corrupt := insert i st.corrupt }),
            [(⟨Tsig.Request.corrupt i, (some (st.dealer.keys i) : Option (Tsig.Keys C))⟩ :
              (t : Tsig.Request C) × Tsig.OperatorSpec C t)]) := by
        simp only [hi, ↓reduceIte, Tsig.operatorOracle, Tsig.scheme, StateT.run, WriterT.run,
          StateT.mk, WriterT.mk, Tsig.answer, hcard, map_pure]
        rfl
      erw [hstep, pure_bind]
      dsimp only
      erw [StateT.run_bind, WriterT.run_bind',
        run_corrupt_mapM H D l _ (Finset.insert_subset hi hsub), pure_bind]
      simp [hi, Finset.union_insert, Finset.insert_union]
    · erw [ite_eq_right_of_eq_false _ _ (eq_false hi), StateT.run_pure, WriterT.run_pure', pure_bind]
      dsimp only
      erw [StateT.run_bind, WriterT.run_bind', run_corrupt_mapM H D l _ hsub, pure_bind]
      simp [hi]

/-- The corruption log contains one dealer key record for each operator in the coalition. -/
def corruptLog (D : Coalition C) (dealer : Tsig.Dealer C) : QueryLog (Tsig.OperatorSpec C) :=
  (C.parties.filter (· ∈ D.1)).map fun i =>
    ⟨Tsig.Request.corrupt i, (some (dealer.keys i) : Option (Tsig.Keys C))⟩

/-- From an empty coalition, corruption gives the coalition its dealer keys and records one
answer per operator. -/
theorem run_corruptCoalition_game {ι : Type} {hs : OracleSpec ι}
    (H : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (st : Tsig.SignerState C)
    (hst : st.corrupt = ∅) :
    ((corruptCoalition H D).run st).run =
      pure ((coalitionKeys D st.dealer, { st with corrupt := D.1 }), corruptLog D st.dealer) := by
  unfold corruptCoalition
  rw [StateT.run_bind, WriterT.run_bind',
    run_corrupt_mapM H D C.parties st (by rw [hst]; exact Finset.empty_subset _), pure_bind]
  simp only [StateT.run_pure, WriterT.run_pure', map_pure, Prod.map, id, hst, Finset.empty_union]
  have hkeys : (fun i : C.Party => (C.parties.map fun j => if j ∈ D.1 then some (st.dealer.keys j)
      else none).getD i.val none) = coalitionKeys D st.dealer := by
    funext i
    simp only [coalitionKeys, Committee.parties]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact i.isLt)]
    simp
  have hset : (C.parties.filter (· ∈ D.1)).toFinset = D.1 := by
    ext i
    simp [Committee.parties]
  rw [hkeys, hset]
  erw [List.append_nil]
  rfl

section Forger

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (K : Constants C E) (circuits : RowCircuits) (settings : Settings)
  (ceremonies : ℕ)

/-- **Independence of the forger from corrupt pair keys**. Changing only pair keys shared by
corrupt operators preserves the joint law of the forgery, state and log for the two
dealers' coalition keys. -/
def ForgerIgnoresCorruptPairs : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (table : TableState C)
    (dealer : Tsig.Dealer C) (pairs : C.Pair → Seed),
    (∀ p : C.Pair, ¬ (p.1.1 ∈ D.1 ∧ p.1.2 ∈ D.1) → dealer.pairKeys p = pairs p) →
    ∀ (publicKey : PublicKey) (top : GenTree) (st : Tsig.SignerState C)
      (rest : (Tsig.Forgery × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C) →
        OracleComp (unifSpec + HashSpec) Bool) (cache : HashSpec.QueryCache),
      accepts cache (((simulateQ (gameImpl D top)
          ((dealtForger aes K circuits settings ceremonies D A state keys ok table).main
            ⟨publicKey, top, coalitionKeys D dealer⟩)).run st).run >>= rest) =
        accepts cache (((simulateQ (gameImpl D top)
          ((dealtForger aes K circuits settings ceremonies D A state keys ok table).main
            ⟨publicKey, top, coalitionKeys D { dealer with pairKeys := pairs }⟩)).run st).run >>= rest)

/-- `dealtRestWith` with the corruption of the coalition as its fixed result. -/
private theorem dealtRestWith_eq (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (param : PublicParam) (seeds : C.Term → Seed) (pairs : C.Pair → Seed)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (table : TableState C) :
    dealtRestWith aes K circuits settings ceremonies test D A param seeds pairs z table =
      Tsig.topTree (Tsig.romHash C) param seeds >>= fun dealerTop =>
      dealerTree (Tsig.romHash C) param seeds .top >>= fun top =>
      ((simulateQ (gameImpl D top)
          ((dealtForger aes K circuits settings ceremonies D A z.1 z.2.1 z.2.2 table).main
            ⟨⟨dealerTop.root, param⟩, top, coalitionKeys D ⟨param, seeds, pairs, dealerTop⟩⟩)).run
        { dealerStartState param seeds pairs dealerTop with corrupt := D.1 }).run >>= fun y =>
      test ⟨⟨dealerTop.root, param⟩, dealerTop⟩ (dealerStartState param seeds pairs dealerTop)
        (y.1.1, corruptLog D ⟨param, seeds, pairs, dealerTop⟩ ++ y.2) := by
  rcases z with ⟨state, keys, ok⟩
  unfold dealtRestWith
  refine bind_congr fun dealerTop => bind_congr fun top => ?_
  dsimp only
  erw [StateT.run_bind, WriterT.run_bind', run_corruptCoalition_game _ D _ rfl, pure_bind]
  dsimp only
  erw [bind_map_left]
  rfl

/-- The operators commute with changes to corrupt pair keys. If the forger ignores these keys
and the test ignores them in the state and log, the dealt continuation does too. -/
private theorem corruptPairsUnread_of_forger
    (forger : ForgerIgnoresCorruptPairs aes K circuits settings ceremonies) :
    CorruptPairsUnread aes K circuits settings ceremonies := by
  intro test hpairs hlog D A param seeds pairs pairs' hagree z table cache
  rw [dealtRestWith_eq, dealtRestWith_eq]
  refine accepts_bind_eq_of_eq _ _ _ _ fun dealerTop cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun top cache => ?_
  have hstate : { dealerStartState param seeds pairs' dealerTop with corrupt := D.1 } =
      corruptPairsTo D pairs' { dealerStartState param seeds pairs dealerTop with corrupt := D.1 } := by
    simp only [corruptPairsTo, dealerStartState, Tsig.SignerState.mk.injEq,
      Tsig.Dealer.mk.injEq, true_and, and_true]
    funext p
    unfold corruptPairKeys
    split_ifs with h
    · rfl
    · exact (hagree p fun h' => h ⟨h'.1, h'.2, h'.1, h'.2⟩).symm
  let out : Tsig.PublicOutput := ⟨⟨dealerTop.root, param⟩, dealerTop⟩
  have htest : ∀ y : (Tsig.Forgery × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C),
      test out (dealerStartState param seeds pairs' dealerTop)
          (y.1.1, corruptLog D ⟨param, seeds, pairs', dealerTop⟩ ++ y.2) =
        test out (dealerStartState param seeds pairs dealerTop)
          (y.1.1, corruptLog D ⟨param, seeds, pairs, dealerTop⟩ ++ y.2) := by
    intro y
    have h1 : test out (dealerStartState param seeds pairs' dealerTop)
          (y.1.1, corruptLog D ⟨param, seeds, pairs', dealerTop⟩ ++ y.2) =
        test out (dealerStartState param seeds pairs dealerTop)
          (y.1.1, corruptLog D ⟨param, seeds, pairs', dealerTop⟩ ++ y.2) :=
      hpairs out (dealerStartState param seeds pairs dealerTop) _ pairs'
    rw [h1, ← hlog out _ y.1.1 (corruptLog D ⟨param, seeds, pairs', dealerTop⟩ ++ y.2),
      ← hlog out _ y.1.1 (corruptLog D ⟨param, seeds, pairs, dealerTop⟩ ++ y.2), List.map_append,
      List.map_append]
    simp only [corruptLog, List.map_map]
    rfl
  rw [hstate, run_game_corruptPairsTo, bind_map_left]
  refine (forger D A z.1 z.2.1 z.2.2 table ⟨param, seeds, pairs, dealerTop⟩ pairs' hagree
    ⟨dealerTop.root, param⟩ top _ (fun y => test out (dealerStartState param seeds pairs dealerTop)
      (y.1.1, corruptLog D ⟨param, seeds, pairs, dealerTop⟩ ++ y.2)) cache).trans ?_
  congr 1
  exact bind_congr fun y => (htest _).symm

variable (Th : HashInput → HashOutput)

/-- Programming equivalence and independence of the forger from corrupt pair keys give the
comparison up to the pre-vote discrepancy. -/
theorem coupleRealIsTopUpToRaw_of_forger
    (lazy : SeedPhaseIsProgrammed aes Th K circuits settings ceremonies)
    (forger : ForgerIgnoresCorruptPairs aes K circuits settings ceremonies) :
    CoupleRealIsTopUpToRaw aes Th K circuits settings ceremonies :=
  coupleRealIsTopUpToRaw_of_lazy aes K circuits settings ceremonies Th lazy
    (corruptPairsUnread_of_forger aes K circuits settings ceremonies forger)

end Forger

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

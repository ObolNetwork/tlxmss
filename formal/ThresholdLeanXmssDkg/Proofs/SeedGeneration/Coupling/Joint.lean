module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.Events
public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredUpToTop

/-!
# Joint test for a forgery or a failed bottom tree

The seed coupling applies to a test that accepts if forgery verification succeeds or a dealer
bottom tree fails.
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
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

variable (C) in
/-- **The joint test**. The forgery passes `Tsig.checkForgery`, or some bottom tree of the
dealer of the state is `none`. -/
def jointTest : ForgeryTest C := fun out st y => do
  let accepted ← Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st y
  let trees ← (List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b =>
    Tsig.bottomTree (Tsig.romHash C) st.dealer.publicParam st.dealer.seeds st.dealer.top b
  pure (accepted || trees.any Option.isNone)

/-- The joint test reads no pair key of the dealer. -/
theorem jointTest_ignoresPairs : TestIgnoresPairs (jointTest C) := fun _ _ _ _ => rfl

/-- Neither the forgery check nor the bottom-tree test makes a setup call. -/
theorem jointTest_noSetupCall : TestNoSetupCall (jointTest C) := fun out st y =>
  allQueriesSatisfy_bind (checkForgery_noSetupCall out st y.1 y.2) fun _ =>
    allQueriesSatisfy_bind (allQueries_mapM _ (fun _ => allQueries_bottomTree _
      romHash_lanes_noSetupCall romHash_prf_noSetupCall _ _ _ _) _) fun _ => allQueriesSatisfy_pure _ _

/-- `runIn` of the lazy random oracle from a cache is the run of the game from the cache. -/
theorem runIn_lazyFrom_eq {α : Type} (cache : HashSpec.QueryCache)
    (game : OracleComp (unifSpec + HashSpec) α) :
    runIn (lazyFrom cache) game = (simulateQ HashSpec.romImpl game).run' cache := by
  simp only [runIn, lazyFrom, pure_bind]
  rfl

section Loops

variable {m : Type → Type} [Monad m] (hash : Tsig.Hash C m)

/-- Some bottom tree of the dealer is `none`, by the list of the trees of `jointTest`. -/
private def treesFail (dealer : Tsig.Dealer C) : m Bool :=
  (fun trees => trees.any Option.isNone) <$> (List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b =>
    Tsig.bottomTree hash dealer.publicParam dealer.seeds dealer.top b

/-- Some bottom tree of the dealer is `none`, by the loop of `topForgeryTreesGame`. -/
private def spareFail (dealer : Tsig.Dealer C) : m Bool :=
  (fun pairs => (List.finRange (2 ^ LAYER_HEIGHT)).any fun b => pairs[b].2.isNone) <$>
    ofFnInOrder (2 ^ LAYER_HEIGHT) (spareStep hash dealer)

end Loops

/-- The two forms of a failed bottom tree agree for each answer function. -/
private theorem treesFail_agrees (dealer : Tsig.Dealer C) (f : QueryImpl HashSpec Id) :
    evalWithAnswerFn f (treesFail (hashOnly C) dealer) =
      evalWithAnswerFn f (spareFail (hashOnly C) dealer) := by
  have hpure : ∀ {β : Type} (b : β), (simulateQ f (pure b : OracleComp HashSpec β) : Id β) = pure b :=
    fun b => simulateQ_pure _ b
  have hbind : ∀ {β γ : Type} (x : OracleComp HashSpec β) (g : β → OracleComp HashSpec γ),
      (simulateQ f (x >>= g) : Id γ) = simulateQ f x >>= fun b => simulateQ f (g b) :=
    fun x g => simulateQ_bind _ x g
  unfold treesFail spareFail evalWithAnswerFn
  rw [simulateQ_map, simulateQ_map,
    Reduction.MapMonad.mapM_map_monad (fun x => (simulateQ f x : Id _)) hpure hbind,
    HashSig.ofFnInOrder_map_monad (fun x => (simulateQ f x : Id _)) hpure hbind]
  have hlist : ∀ {β : Type} (l : List (Fin (2 ^ LAYER_HEIGHT))) (g : Fin (2 ^ LAYER_HEIGHT) → Id β),
      l.mapM g = (pure (l.map fun b => (g b).run) : Id (List β)) := fun _ _ => List.idRun_mapM
  have hvec : ∀ {β : Type} (g : Fin (2 ^ LAYER_HEIGHT) → Id β),
      ofFnInOrder (2 ^ LAYER_HEIGHT) g = (pure (Vector.ofFn fun i => (g i).run) : Id _) :=
    fun g => HashSig.ofFnInOrder_run _ g
  rw [hlist, hvec, map_pure, map_pure]
  congr 1
  simp only [spareStep, hbind, hpure, Id.run_bind, Id.run_pure, List.any_map, Vector.getElem_ofFn,
    Fin.getElem_fin]
  rfl

/-- The failed bottom tree with only the hash oracle, lifted, is the failed bottom tree with
`Tsig.romHash`. -/
private theorem liftComp_treesFail (dealer : Tsig.Dealer C) :
    liftComp (treesFail (hashOnly C) dealer) (unifSpec + HashSpec) =
      treesFail (Tsig.romHash C) dealer := by
  simp only [treesFail, liftComp_map,
    Reduction.MapMonad.mapM_map_monad (fun y => liftComp y (unifSpec + HashSpec))
      (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f),
    Reduction.MapMonad.bottomTree_map_monad (fun y => liftComp y (unifSpec + HashSpec))
      (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f), ← romHash_eq_mapHash]

private theorem liftComp_spareFail (dealer : Tsig.Dealer C) :
    liftComp (spareFail (hashOnly C) dealer) (unifSpec + HashSpec) =
      spareFail (Tsig.romHash C) dealer := by
  simp only [spareFail, liftComp_map]
  rw [HashSig.ofFnInOrder_map_monad (fun y => liftComp y (unifSpec + HashSpec))
    (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f)]
  simp only [spareStep_map_monad (fun y => liftComp y (unifSpec + HashSpec))
    (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f), ← romHash_eq_mapHash]

/-- The run of the forger in the forgery game at the top sessions after `KeyGen`, with its log. -/
private def topRun (D : Coalition C) (B : TopForger HashSpec C) (x : Tsig.PublicOutput × Tsig.SignerState C) :
    OracleComp (unifSpec + HashSpec) (Tsig.Forgery × QueryLog (Tsig.OperatorSpec C)) := do
  let top ← dealerTree (Tsig.romHash C) x.2.dealer.publicParam x.2.dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C Tsig.Forgery := do
    let coalition ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators)) (B.main ⟨x.1.publicKey, top, coalition⟩)
  let r ← (run.run x.2).run
  pure (r.1.1, r.2)

private theorem topForgeryGameTest_eq (test : ForgeryTest C) (D : Coalition C) (B : TopForger HashSpec C) :
    topForgeryGameTest test D B = (Tsig.scheme C (Tsig.romHash C)).keyGen >>= fun x =>
      topRun D B x >>= fun y => test x.1 x.2 y := by
  unfold topForgeryGameTest topRun
  simp only [bind_assoc, pure_bind]

private theorem topForgeryRest_eq (D : Coalition C) (B : TopForger HashSpec C)
    (x : Tsig.PublicOutput × Tsig.SignerState C) :
    topForgeryRest D B x = topRun D B x >>= fun y =>
      Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) x.1 x.2 y := by
  unfold topForgeryRest topRun
  simp only [bind_map_left, bind_assoc, pure_bind]

/-- The forgery game with `jointTest` accepts as `topForgeryGame` with the failure of the
bottom trees of the dealer (`topForgeryTreesGame`). The trees move to the start by
`Tsig.prEvent_comm`, and the two loops agree for each table. -/
theorem accepts_topForgeryGameTest_joint (cache : HashSpec.QueryCache) (D : Coalition C)
    (B : TopForger HashSpec C) :
    accepts cache (topForgeryGameTest (jointTest C) D B) =
      accepts cache (topForgeryTreesGame D B) := by
  let keyGen := (Tsig.scheme C (Tsig.romHash C)).keyGen
  let trees := fun x : Tsig.PublicOutput × Tsig.SignerState C =>
    (List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b => Tsig.bottomTree (Tsig.romHash C)
      x.2.dealer.publicParam x.2.dealer.seeds x.2.dealer.top b
  let rest := fun (x : Tsig.PublicOutput × Tsig.SignerState C) (failed : Bool) =>
    topForgeryRest D B x >>= fun accept => pure (accept || failed)
  have hjoint : topForgeryGameTest (jointTest C) D B = keyGen >>= fun x =>
      topForgeryRest D B x >>= fun accept => trees x >>= fun list =>
        pure (accept || list.any Option.isNone) := by
    rw [topForgeryGameTest_eq]
    simp only [jointTest, topForgeryRest_eq, bind_assoc, keyGen, trees]
  have hcomm := Tsig.prEvent_comm keyGen (topForgeryRest D B) trees
    (fun _ accept list => pure (accept || list.any Option.isNone)) cache (· = true)
  have hleft : (keyGen >>= fun x => trees x >>= fun list => topForgeryRest D B x >>= fun accept =>
      pure (accept || list.any Option.isNone)) =
      keyGen >>= fun x => liftComp (treesFail (hashOnly C) x.2.dealer) (unifSpec + HashSpec) >>=
        rest x := by
    simp only [liftComp_treesFail]
    simp only [treesFail, bind_map_left, rest, trees]
  have hright : topForgeryTreesGame D B = keyGen >>= fun x =>
      liftComp (spareFail (hashOnly C) x.2.dealer) (unifSpec + HashSpec) >>= rest x := by
    simp only [liftComp_spareFail]
    simp only [spareFail, bind_map_left, rest, topForgeryTreesGame, keyGen]
  have hswap := accepts_interchange cache keyGen (fun x => treesFail (hashOnly C) x.2.dealer)
    (fun x => spareFail (hashOnly C) x.2.dealer) (fun x f => treesFail_agrees x.2.dealer f) rest
  rw [hright, ← hswap, ← hleft, hjoint]
  unfold accepts
  rw [runIn_lazyFrom_eq, runIn_lazyFrom_eq]
  exact congrArg ENNReal.toReal hcomm

section Game

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- **The joint game is the dealt game with the joint test**. `dealtJointGame` reads the
failure of the bottom trees from the tree phase of the forger, and the dealt game with
`jointTest` builds the bottom trees of the same dealer again after the forger. -/
def DealtJointIsTest : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E),
    accepts (baseCache Th) (dealtJointGame aes K circuits settings ceremonies D A) ≤
      accepts (baseCache Th) (dealtTopGameWith aes K circuits settings ceremonies (jointTest C) D A
        (seedPhaseIdeal aes D A.net))

/-- A settled computation before a continuation has the law of the continuation at its value. -/
private theorem prEvent_law_bind_settled {α : Type} {w : World HashSpec C}
    {oa : OracleComp (unifSpec + StreamWorld HashSpec C) α} {a : α} (h : Settled w oa a)
    (f : α → OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    Pr{let b ← law (oa >>= f) w}[b = true] = Pr{let b ← law (f a) w}[b = true] := by
  unfold law
  unfold Settled at h
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, h, pure_bind, StateT.run'_eq]

private theorem liftStreams_mapM {α β : Type} (f : α → OracleComp (unifSpec + HashSpec) β) :
    ∀ l : List α, liftStreams (C := C) (l.mapM f) = l.mapM fun x => liftStreams (C := C) (f x)
  | [] => by rw [List.mapM_nil, List.mapM_nil, liftStreams_isMonadHom.map_pure]
  | x :: l => by
    rw [List.mapM_cons, List.mapM_cons, liftStreams_isMonadHom.map_bind]
    refine bind_congr fun b => ?_
    rw [liftStreams_isMonadHom.map_bind, liftStreams_mapM f l]
    exact bind_congr fun bs => liftStreams_isMonadHom.map_pure _

/-- From each world, the joint rest gives `true` at most as often as the dealt rest with the
joint test. The tree phase of the forger reads the bottom trees of the dealer, so the
bottom trees of the joint test are the same values. -/
private theorem dealtJointRest_le_jointTest (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (w0 : World HashSpec C) :
    Pr{let b ← law (dealtJointRest aes K circuits settings ceremonies D A z) w0}[b = true] ≤
      Pr{let b ← law (dealtStreamRestTest aes K circuits settings ceremonies (jointTest C) D A
        z) w0}[b = true] := by
  rw [← dealtJointStreamRest_eq]
  obtain ⟨state, keys, ok⟩ := z
  unfold dealtJointStreamRest dealtStreamRestTest
  split_ifs with start
  swap
  · exact le_rfl
  dsimp only
  simp only [liftStreams_corruptCoalition aes D]
  refine prEvent_law_bind_le _ _ _ w0 fun x1 _ => ?_
  refine prEvent_law_bind_le _ _ _ x1.2 fun x2 _ => ?_
  refine prEvent_law_bind_le _ _ _ x2.2 fun x3 _ => ?_
  refine prEvent_law_bind_le _ _ _ x3.2 fun x4 _ => ?_
  refine prEvent_law_bind_le _ _ _ x4.2 fun x5 hx5 => ?_
  have hcorrupt := corruptCoalition_state _ D _ rfl x5.1
    (mem_support_of_mem_support_simulateQ_run _ _ _ hx5)
  rw [run_simulateQ_dealtSide_univJointForger, run_simulateQ_dealtSide_univForger, bind_assoc,
    bind_assoc]
  have hmemL : ∀ b, b ∈ List.finRange (2 ^ LAYER_HEIGHT) := List.mem_finRange
  refine prEvent_law_read_le ((List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b =>
    Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys)
      (dealtSeeds D keys x1.1) x3.1 b) _ _ x5.2 fun x6 hx6 => ?_
  have settled6 := replays_of_noCoin (allQueries_mapM _ (fun b => noCoin_bottomTree aes D _ _ _ b) _)
    x5.2 x6 hx6
  have le6 := run_support_le _ _ _ hx6
  refine prEvent_law_read_le ((List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b =>
    Tsig.F (hiddenHash (romHash C aes) D).toHash (dealtSeeds D keys x1.1)
      (.randomizer .top (UInt32.ofNat b.val))) _ _ x6.2 fun x7 hx7 => ?_
  have settled7 := replays_of_noCoin (allQueries_mapM _ (fun b => allQueries_F
    (hiddenHash (romHash C aes) D).toHash (noCoin_prf aes D) _ _) _) x6.2 x7 hx7
  have le7 := run_support_le _ _ _ hx7
  obtain ⟨builtAll, hlist⟩ := Settled.mapM_inv none _ (settled6.mono le7)
  obtain ⟨openedAll, -⟩ := Settled.mapM_inv ⟨0, 0⟩ _ settled7
  obtain ⟨s', hrun⟩ := dealtSide_treeUniv_run_settled aes D x4.1 (x5.1.1.2, x5.1.2) x7.2
    (fun b => settledValue x7.2 (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D keys) (dealtSeeds D keys x1.1) x3.1 b) none)
    (fun b => settledValue x7.2 (Tsig.F (hiddenHash (romHash C aes) D).toHash
      (dealtSeeds D keys x1.1) (.randomizer .top (UInt32.ofNat b.val))) ⟨0, 0⟩)
    (fun b => by rw [hcorrupt]; exact Or.inl rfl)
    (fun b => by rw [hcorrupt]; exact builtAll b (hmemL b))
    (fun b => by rw [hcorrupt]; exact openedAll b (hmemL b))
  refine ((prEvent_law_bind_settled hrun _).trans_le ?_).trans_eq
    (prEvent_law_bind_settled hrun _).symm
  dsimp only
  rw [bind_map_left, bind_map_left]
  refine prEvent_law_bind_le _ _ _ x7.2 fun y hy => ?_
  have leY := run_support_le _ _ _ hy
  dsimp only
  unfold jointTest
  rw [liftStreams_isMonadHom.map_bind, liftStreams_isMonadHom.map_bind]
  refine prEvent_law_bind_le _ _ _ y.2 fun a ha => ?_
  have leA := run_support_le _ _ _ ha
  rw [liftStreams_isMonadHom.map_bind, liftStreams_mapM, liftStreams_isMonadHom.map_pure]
  simp only [← bottomTree_hiddenHash aes D]
  refine le_of_eq_of_le ?_ (le_of_eq (prEvent_law_bind_settled
    (settled6.mono (le7.trans (leY.trans leA))) _).symm)
  rw [liftStreams_isMonadHom.map_pure, law_pure, law_pure, hlist, List.any_map]
  simp only [Option.isNone_map, Function.comp_def]

/-- **The step from the joint game to the dealt game with the joint test**, with no error. -/
theorem dealtJointIsTest : DealtJointIsTest aes Th K circuits settings ceremonies := by
  intro D A
  have world := run_tableWorld aes false (seedPhaseIdeal aes D A.net) ⟨∅, ∅, ∅, [], []⟩
    (baseCache Th)
  rw [tableWorld_baseCache] at world
  have hright : accepts (baseCache Th) (dealtTopGameWith aes K circuits settings ceremonies
      (jointTest C) D A (seedPhaseIdeal aes D A.net)) =
      (Pr{let b ← (simulateQ HashSpec.romImpl
          ((simulateQ ((byteWorld (C := C) aes).streamCall false) (seedPhaseIdeal aes D A.net)).run
            ⟨∅, ∅, ∅, [], []⟩)).run (baseCache Th) >>= fun p => (simulateQ worldImpl
          (dealtStreamRestTest aes K circuits settings ceremonies (jointTest C) D A p.1.1)).run'
            (tableWorld p.2 p.1.2)}[b = true]).toReal := by
    rw [accepts_dealtTopGameWith (test := jointTest C) (htest := jointTest_noSetupCall),
      streamAccepts_eq_world, simulateQ_bind, StateT.run'_eq, StateT.run_bind, ← world,
      bind_map_left]
    simp only [StateT.run'_eq, map_bind]
  rw [hright, accepts_dealtJointGame]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)) ?_
  exact prEvent_bind_le_bind _ _ _ fun p _ =>
    dealtJointRest_le_jointTest aes K circuits settings ceremonies D A p.1.1 _

end Game

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

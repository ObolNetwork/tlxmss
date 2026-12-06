module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredUpTo

/-!
# The joint game in the form of the dealt game

`dealtJointGame` is `dealtTopGame` with a universal forger that also gives the failure of a bottom
tree of its tree phase, and the output `accept || failed`.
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

section Table

variable (aes : Aes) [Field E] [Algebra Bit E] (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The universal forger that also gives `true` when a bottom tree of its tree phase is `none`. -/
def univJointForger (D : Coalition C) (A : DkgForger HashSpec C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (pub : TopPublic C) :
    OracleComp (UnivSpec C) (Tsig.Forgery × Bool) := do
  let bottom ← treeUniv (C := C)
  let held := committed ok keys
  let data : Dealt C := ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩
  (·, (List.finRange (2 ^ LAYER_HEIGHT)).any fun b => (bottom b).isNone) <$>
    (simulateQ (univForgerImpl aes D K circuits settings ceremonies data (gameSeeds D held) held A)
      A.main).run' (ceremonySeedState D state keys ok ())

/-- **The joint rest of the dealt game**. The rest of the dealt game on the hidden hash, in the
form of `dealtStreamRest_eq`. It gives `true` when the forgery passes the check or when a
bottom tree of its own tree phase is `none`. -/
def dealtJointRest (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  if HybridStarts D z then do
    let (state, keys, ok) := z
    let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C)
    let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C)
    let dealerTop ← Tsig.topTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys)
      (dealtSeeds D keys fresh)
    let st := dealerStartState (gameParam D keys) (dealtSeeds D keys fresh)
      (dealtPairs D keys pairs) dealerTop
    let out : Tsig.PublicOutput := ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
    let top ← dealerTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys)
      (dealtSeeds D keys fresh) .top
    let corrupt ← ((corruptCoalition (hiddenHash (romHash C aes) D).toHash D).run st).run
    let trees ← (simulateQ (dealtSide D top) (treeUniv (C := C))).run (corrupt.1.2, corrupt.2)
    let y ← (simulateQ (flatForgerImpl aes D K circuits settings ceremonies top
      ⟨corrupt.1.1, trees.1, top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed ok keys))
      (committed ok keys) A) A.main).run (ceremonySeedState D state keys ok (), trees.2)
    let accept ← Tsig.checkForgery (Tsig.scheme C (hiddenHash (romHash C aes) D).toHash) out st
      (y.1, y.2.2.2)
    pure (accept || (List.finRange (2 ^ LAYER_HEIGHT)).any fun b => (trees.1 b).isNone)
  else pure false

/-- **The joint rest in the form of the dealt game**. `dealtTopRest` with `univJointForger` on
the table `table` and the output `accept || failed`. -/
def dealtJointTopRest (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (table : TableState C) :
    OracleComp (unifSpec + HashSpec) Bool :=
  if HybridStarts D z then do
    let (state, keys, ok) := z
    let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + HashSpec)
    let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + HashSpec)
    let dealerTop ← Tsig.topTree (Tsig.romHash C) (gameParam D keys) (dealtSeeds D keys fresh)
    let st := dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
      dealerTop
    let out : Tsig.PublicOutput := ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
    let top ← dealerTree (Tsig.romHash C) (gameParam D keys) (dealtSeeds D keys fresh) .top
    let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
      StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
    let run : GameM HashSpec C (Tsig.Forgery × Bool) := do
      let coalition ← corruptCoalition (Tsig.romHash C) D
      simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
          (staticOperators (Tsig.romHash C) + topOperators))
        ((simulateQ (byteSideImpl (byteRoles aes)) (univJointForger aes K circuits settings
          ceremonies D A state keys ok ⟨out.publicKey, top, coalition⟩)).run' table)
    let ((result, _), log) ← (run.run st).run
    let accept ← Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st (result.1, log)
    pure (accept || result.2)
  else pure false

/-- **Joint game on the forger's table**. Run the ideal seed phase on that table, then run
`dealtJointTopRest`. -/
def dealtJointGame (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) Bool :=
  (simulateQ ((byteWorld aes).streamCall false) (seedPhaseIdeal aes D A.net)).run
      ⟨∅, ∅, ∅, [], []⟩ >>= fun p =>
    dealtJointTopRest aes K circuits settings ceremonies D A p.1 p.2

/-- `dealtJointTopRest` in the stream world, with the forger on `dealtSide`. -/
def dealtJointStreamRest (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  if HybridStarts D z then do
    let (state, keys, ok) := z
    let fresh ← liftStreams (C := C) (liftComp (sampleSeeds (C := C)) (unifSpec + HashSpec))
    let pairs ← liftStreams (C := C) (liftComp (samplePairKeys (C := C)) (unifSpec + HashSpec))
    let dealerTop ← liftStreams (C := C)
      (Tsig.topTree (Tsig.romHash C) (gameParam D keys) (dealtSeeds D keys fresh))
    let st := dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
      dealerTop
    let out : Tsig.PublicOutput := ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
    let top ← liftStreams (C := C)
      (dealerTree (Tsig.romHash C) (gameParam D keys) (dealtSeeds D keys fresh) .top)
    let corrupt ← liftStreams (C := C) (((corruptCoalition (Tsig.romHash C) D).run st).run)
    let result ← (simulateQ (dealtSide D top) (univJointForger aes K circuits settings ceremonies D A
      state keys ok ⟨out.publicKey, top, corrupt.1.1⟩)).run (corrupt.1.2, corrupt.2)
    liftStreams (C := C) (Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st
      (result.1.1, result.2.2) >>= fun accept => pure (accept || result.1.2))
  else pure false

/-- The joint rest on the table is the joint rest in the stream world, from the world of the
forger tables. -/
private theorem run'_dealtJointTopRest_tableWorld (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (table : TableState C)
    (cache : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl
        (dealtJointTopRest aes K circuits settings ceremonies D A z table)).run' cache =
      (simulateQ worldImpl (dealtJointStreamRest aes K circuits settings ceremonies D A z)).run'
        (tableWorld cache table) := by
  have hcorrupt := corruptCoalition_noSetupCall (C := C) D
  have hops := dealtOperators_noSetupCall (C := C) D
  have hcheck := checkForgery_noSetupCall (C := C)
  obtain ⟨state, keys, ok⟩ := z
  unfold dealtJointTopRest dealtJointStreamRest
  split_ifs with hs
  · dsimp only
    refine run'_bind_noSetupCall _ (liftComp_noSetupCall _) table cache _ _ fun fresh c => ?_
    refine run'_bind_noSetupCall _ (liftComp_noSetupCall _) table c _ _ fun pairs c => ?_
    refine run'_bind_noSetupCall _ (topTree_noSetupCall _ _) table c _ _ fun dealerTop c => ?_
    refine run'_bind_noSetupCall _ (dealerTree_noSetupCall _ _ _) table c _ _ fun top c => ?_
    simp only [StateT.run_bind, WriterT.run_bind', bind_assoc, StateT.run'_eq,
      simulateQ_map, StateT.run_map, WriterT.run_map', bind_map_left, Prod.map_fst, Prod.map_snd,
      id]
    simp only [← StateT.run'_eq]
    refine run'_bind_noSetupCall _ (hcorrupt _) table c _ _ fun p c => ?_
    rw [run'_writer_bind (F := fun (r : (Tsig.Forgery × Bool) × TableState C)
      (log : QueryLog (Tsig.OperatorSpec C)) => Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C))
      ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
      (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
        dealerTop) (r.1.1, log) >>= fun accept => pure (accept || r.1.2))]
    exact run'_bind_tableWorld _ _
      (fun z : ((Tsig.Forgery × Bool) × TableState C) ×
          (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) => (z.1.1, z.2))
      (fun z : ((Tsig.Forgery × Bool) × TableState C) ×
          (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) => z.1.2) c (tableWorld c table)
      (run_tableWorld_answer (tableRelated_byteRoles aes) (writerStateImpl (dealtOperators D top))
        (hops top) (univJointForger aes K circuits settings ceremonies D A state keys ok
          ⟨⟨dealerTop.root, gameParam D keys⟩, top, p.1.1⟩) table (p.1.2, p.2) c)
      (fun y : (Tsig.Forgery × Bool) × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) =>
        Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C))
          ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
          (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
            dealerTop) (y.1.1, y.2.2) >>= fun accept => pure (accept || y.1.2))
      (fun y : (Tsig.Forgery × Bool) × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) =>
        liftStreams (C := C) (Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C))
          ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
          (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
            dealerTop) (y.1.1, y.2.2) >>= fun accept => pure (accept || y.1.2)))
      (fun b c => run'_tableWorld_liftStreams _ (allQueriesSatisfy_bind (hcheck _ _ b.1.1.1 b.2.2)
        fun _ => allQueriesSatisfy_pure _ _) c b.1.2)
  · simp

/-- The joint universal forger on `dealtSide` is the tree requests, then the forger of the
adversary on the flat handler, with the failure of the tree requests. -/
theorem run_simulateQ_dealtSide_univJointForger (D : Coalition C) (top : GenTree)
    (A : DkgForger HashSpec C E)
    (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (pub : TopPublic C)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :
    (simulateQ (dealtSide D top) (univJointForger aes K circuits settings ceremonies D A state keys ok
        pub)).run p =
      (simulateQ (dealtSide D top) (treeUniv (C := C))).run p >>= fun z =>
        (fun y => ((y.1, (List.finRange (2 ^ LAYER_HEIGHT)).any fun b => (z.1 b).isNone), y.2.2)) <$>
          (simulateQ (flatForgerImpl aes D K circuits settings ceremonies top
            ⟨pub.coalition, z.1, pub.top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed ok keys))
            (committed ok keys) A) A.main).run (ceremonySeedState D state keys ok (), z.2) := by
  unfold univJointForger
  simp only [simulateQ_bind, StateT.run_bind]
  refine bind_congr fun z => ?_
  rw [simulateQ_map, StateT.run_map, StateT.run'_eq, simulateQ_map, StateT.run_map,
    simulateQ_StateT_compose _ _
    (fun q => StateT.mk fun s => simulateQ (dealtSide D top) ((univForgerImpl aes D K circuits settings
      ceremonies ⟨pub.coalition, z.1, pub.top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed ok keys))
      (committed ok keys) A q).run s)) (fun _ _ => rfl), run_run_simulateQ_pairStateImpl]
  simp only [Functor.map_map]
  rfl

/-- The lift of a test followed by a disjunction with a fixed bit. -/
private theorem liftStreams_or (m : OracleComp (unifSpec + HashSpec) Bool) (x : Bool) :
    liftStreams (C := C) (m >>= fun a => pure (a || x)) =
      liftStreams (C := C) m >>= fun a => pure (a || x) := by
  rw [liftStreams_isMonadHom.map_bind]
  exact bind_congr fun a => liftStreams_isMonadHom.map_pure _

/-- The joint rest in the stream world is `dealtJointRest`. -/
theorem dealtJointStreamRest_eq (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    dealtJointStreamRest aes K circuits settings ceremonies D A z =
      dealtJointRest aes K circuits settings ceremonies D A z := by
  obtain ⟨state, keys, ok⟩ := z
  unfold dealtJointStreamRest dealtJointRest
  split_ifs
  · simp only [liftStreams_liftComp]
    refine bind_congr fun fresh => bind_congr fun pairs => ?_
    rw [← topTree_hiddenHash]
    refine bind_congr fun dealerTop => ?_
    rw [← dealerTree_hiddenHash]
    refine bind_congr fun top => ?_
    rw [liftStreams_corruptCoalition]
    refine bind_congr fun corrupt => ?_
    rw [run_simulateQ_dealtSide_univJointForger, bind_assoc]
    refine bind_congr fun phase => ?_
    rw [bind_map_left]
    refine bind_congr fun y => ?_
    dsimp only
    rw [liftStreams_or, liftStreams_checkForgery aes D]
  · rfl

variable (Th : HashInput → HashOutput) in
/-- In the world of the forger tables, the joint game is the seed phase followed by
`dealtJointRest`. -/
theorem accepts_dealtJointGame (D : Coalition C) (A : DkgForger HashSpec C E) :
    accepts (baseCache Th) (dealtJointGame aes K circuits settings ceremonies D A) =
      (Pr{let b ← (simulateQ HashSpec.romImpl
          ((simulateQ ((byteWorld (C := C) aes).streamCall false) (seedPhaseIdeal aes D A.net)).run
            ⟨∅, ∅, ∅, [], []⟩)).run (baseCache Th) >>= fun p =>
          (simulateQ worldImpl (dealtJointRest aes K circuits settings ceremonies D A p.1.1)).run'
            (tableWorld p.2 p.1.2)}[b = true]).toReal := by
  unfold accepts dealtJointGame
  rw [runIn_lazyFrom_bind]
  simp only [run'_dealtJointTopRest_tableWorld, dealtJointStreamRest_eq]

end Table

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

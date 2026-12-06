module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredGame
public import ThresholdLeanXmssDkg.Proofs.Dealer.Calls

/-!
# The dealt forgery game in the stream world

The universal forger runs against the lifted signing and top-session operators after seed
generation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- A computation on bytes whose results, with the state mapped to the world of the forger
tables of the table `tab`, have the law of a computation in the stream world, followed by
continuations with equal output laws. -/
theorem run'_bind_tableWorld {β γ δ : Type} (x : OracleComp SetupSpec β)
    (y : OracleComp (unifSpec + StreamWorld HashSpec C) γ) (out : β → γ) (tab : β → TableState C)
    (cache : HashSpec.QueryCache) (w : World HashSpec C)
    (hxy : (fun z => (out z.1, tableWorld z.2 (tab z.1))) <$>
      (simulateQ HashSpec.romImpl x).run cache = (simulateQ worldImpl y).run w)
    (f : γ → OracleComp SetupSpec δ) (g : γ → OracleComp (unifSpec + StreamWorld HashSpec C) δ)
    (h : ∀ b c, (simulateQ HashSpec.romImpl (f (out b))).run' c =
      (simulateQ worldImpl (g (out b))).run' (tableWorld c (tab b))) :
    (simulateQ HashSpec.romImpl (x >>= fun b => f (out b))).run' cache =
      (simulateQ worldImpl (y >>= g)).run' w := by
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind] at h ⊢
  rw [← hxy, bind_map_left]
  exact bind_congr fun z => h z.1 z.2

/-- A step with no setup call through the world change. -/
theorem run'_bind_noSetupCall {β δ : Type} (x : OracleComp SetupSpec β)
    (hx : AllQueriesSatisfy x (NoSetupCall C)) (table : TableState C) (cache : HashSpec.QueryCache)
    (f : β → OracleComp SetupSpec δ) (g : β → OracleComp (unifSpec + StreamWorld HashSpec C) δ)
    (h : ∀ b c, (simulateQ HashSpec.romImpl (f b)).run' c =
      (simulateQ worldImpl (g b)).run' (tableWorld c table)) :
    (simulateQ HashSpec.romImpl (x >>= f)).run' cache =
      (simulateQ worldImpl (liftStreams (C := C) x >>= g)).run' (tableWorld cache table) :=
  run'_bind_tableWorld x _ id (fun _ => table) cache _ (run_tableWorld_liftStreams x hx cache table)
    f g h

/-- The two copies of the stream world on the stream world. -/
abbrev publicCopies : QueryImpl (RoleSpec C) (OracleComp (unifSpec + StreamWorld HashSpec C)) :=
  QueryImpl.ofLift (unifSpec + StreamWorld HashSpec C) (OracleComp (unifSpec + StreamWorld HashSpec C)) +
    QueryImpl.ofLift (unifSpec + StreamWorld HashSpec C) (OracleComp (unifSpec + StreamWorld HashSpec C))

section Writer

variable {κ : Type} {X : OracleSpec κ}

private theorem writerStateImpl_ofLift_add (ops : QueryImpl X (GameM HashSpec C)) :
    writerStateImpl (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) + ops) =
      answerImpl (writerStateImpl ops) := by
  funext x
  rcases x with t | x
  · ext p
    simp only [writerStateImpl, answerImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply,
      StateT.run_mk]
    change (fun a => (a.1, p.1, p.2 ++ a.2)) <$> ((·, ∅) <$>
      (liftM (OracleSpec.query (spec := unifSpec + HashSpec) t) : OracleComp (unifSpec + HashSpec) _)) = _
    simp [Functor.map_map]
  · rfl

/-- The forgery game after the corruption, with its log moved into the state. -/
theorem run'_writer_bind {β δ : Type} (ops : QueryImpl X (GameM HashSpec C))
    (B : OracleComp (SetupSpec + X) β) (st : Tsig.SignerState C) (log : QueryLog (Tsig.OperatorSpec C))
    (F : β → QueryLog (Tsig.OperatorSpec C) → OracleComp SetupSpec δ) (cache : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl
        (((simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) + ops) B).run st).run >>=
          fun a => F a.1.1 (log ++ a.2))).run' cache =
      (simulateQ HashSpec.romImpl ((simulateQ (answerImpl (writerStateImpl ops)) B).run (st, log) >>=
        fun y => F y.1 y.2.2)).run' cache := by
  rw [← writerStateImpl_ofLift_add, ← run_writerStateImpl, bind_map_left]

end Writer

/-- The two calls of the world of the forger on bytes are related to the two copies of the stream
world. -/
theorem tableRelated_byteRoles (aes : Aes) :
    TableRelated (byteRoles (C := C) aes) publicCopies :=
  (tableRelated_streamCall aes true).add (tableRelated_streamCall aes false)

section Rest

variable (aes : Aes) [Field E] [Algebra Bit E] (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The operators of the forgery game with top sessions on the top tree `top`. -/
def dealtOperators (D : Coalition C) (top : GenTree) :
    QueryImpl (Tsig.OperatorSpec C + TopSessionSpec C) (GameM HashSpec C) :=
  staticOperators (Tsig.romHash C) + (fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request) :
      QueryImpl (TopSessionSpec C) (GameM HashSpec C))

section Calls

/-- An operator of the forgery claim on the hash of the signing makes no setup call. -/
private theorem operatorOracle_noSetupCall (request : Tsig.Request C) (st : Tsig.SignerState C) :
    AllQueriesSatisfy (((Tsig.operatorOracle (Tsig.scheme C (Tsig.romHash C)) request).run st).run)
      (NoSetupCall C) :=
  allQueries_map _ (allQueries_answer _ romHash_lanes_noSetupCall romHash_prf_noSetupCall
    romHash_mask_noSetupCall st request)

/-- The corruption of the coalition makes no setup call. -/
theorem corruptCoalition_noSetupCall (D : Coalition C) (st : Tsig.SignerState C) :
    AllQueriesSatisfy (((corruptCoalition (Tsig.romHash C) D).run st).run) (NoSetupCall C) := by
  unfold corruptCoalition
  refine allQueries_gameM_bind _ _ (allQueries_gameM_mapM _ (fun i st' => ?_) _)
    (fun _ _ => allQueriesSatisfy_pure _ _) st
  exact allQueries_gameM_ite _ _ _ (operatorOracle_noSetupCall _) (fun _ => allQueriesSatisfy_pure _ _)
    st'

/-- The operators of the forgery game with top sessions, with the log in the state, make no setup
call. -/
theorem dealtOperators_noSetupCall (D : Coalition C) (top : GenTree)
    (x : (Tsig.OperatorSpec C + TopSessionSpec C).Domain)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :
    AllQueriesSatisfy ((writerStateImpl (dealtOperators D top) x).run p) (NoSetupCall C) := by
  refine allQueries_map _ ?_
  rcases x with request | request
  · cases request with
    | corrupt i => exact allQueriesSatisfy_pure _ _
    | tree b => exact operatorOracle_noSetupCall _ _
    | round1 i J leafIndex message => exact operatorOracle_noSetupCall _ _
    | round2 i J leafIndex message parts => exact operatorOracle_noSetupCall _ _
  · exact allQueries_map _ (allQueries_topAnswer _ romHash_lanes_noSetupCall romHash_prf_noSetupCall
      romHash_mask_noSetupCall _ _ _ _)

/-- The check of a forgery makes no setup call. -/
theorem checkForgery_noSetupCall (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (forgery : Tsig.Forgery) (log : QueryLog (Tsig.OperatorSpec C)) :
    AllQueriesSatisfy (Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st (forgery, log))
      (NoSetupCall C) := by
  unfold Tsig.checkForgery
  refine allQueriesSatisfy_bind (allQueries_verifyWith _ romHash_lanes_noSetupCall _ _ _) fun _ => ?_
  dsimp only
  split
  · exact allQueriesSatisfy_bind (allQueriesSatisfy_pure _ _) fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueries_honestSignature _ romHash_lanes_noSetupCall
      romHash_prf_noSetupCall _ _ _) fun _ =>
        allQueriesSatisfy_bind (allQueriesSatisfy_pure _ _) fun _ => allQueriesSatisfy_pure _ _

end Calls

end Rest

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

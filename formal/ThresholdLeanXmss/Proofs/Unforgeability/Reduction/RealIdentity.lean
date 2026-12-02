module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.RealIdentityStep

/-!
# The real identity

`realIdentity` proves `RealIdentity C`. The win probability of an adversary in the signing game in
the random-oracle model is the probability that `D A` gives `true` in the real threshold-PRF
experiment. The two games draw `P` and the master key in another order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.RealIdentity

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open ThresholdLeanXmss.Tprf
open Tsig (Point Hash Keys Dealer SignerState TopTree OperatorSpec)

variable {C : Committee} (master : MasterKey C) (publicParam : PublicParam) (top : TopTree)

/-- The operators of the game on the scheme over the random oracle. -/
abbrev gameImpl (C : Committee) := QueryImpl.ofLift (unifSpec + HashSpec)
    (StateT (SignerState C) (WriterT (QueryLog (OperatorSpec C)) Rom)) + Tsig.operatorOracle (schemeRom C)

/-- The facts after one query of the adversary. -/
def StepQ {R : Type} (p : ((R × SignerState C) × QueryLog (OperatorSpec C)) × Log C) : Prop :=
  p.1.1.2.dealer = dealerD publicParam top ∧ LogInv p.1.1.2.corrupt p.1.1.2.bound p.2

/-- A coin or a hash call of `A` through `D` in the real experiment. -/
theorem realMap_ownD_run (t : (unifSpec + HashSpec).Domain) (st : SignerState C) :
    realMap master (((ownD (C := C) t).run st).run) =
      (fun a => ((a, st), ([] : QueryLog (OperatorSpec C)))) <$> liftLog (liftM ((unifSpec + HashSpec).query t)) := by
  have hq : realMap master (liftM ((DistinguisherSpec C).query (.inl t))) =
      liftLog (C := C) (liftM ((unifSpec + HashSpec).query t)) := by
    rw [realMap, simulateQ_spec_query]
    rfl
  simp only [ownD, StateT.run_monadLift]
  rw [← hq, ← HashSig.map_monad_map (realMap master) (realMap_pure master) (realMap_bind master)]
  rfl

/-- A coin or a hash call of `A` in the game. -/
theorem gameImpl_inl_run (t : (unifSpec + HashSpec).Domain) (st : SignerState C) :
    (((gameImpl C) (.inl t)).run st).run =
      (fun a => ((a, st), ([] : QueryLog (OperatorSpec C)))) <$> (liftM ((unifSpec + HashSpec).query t) : Rom _) := by
  simp [StateT.run_monadLift]
  rfl

theorem couple_query (sD : SignerState C) (hD : sD.dealer = dealerD publicParam top)
    (t : ((unifSpec + HashSpec) + OperatorSpec C).Domain) :
    Couple (LogInv sD.corrupt sD.bound) (StepQ publicParam top) (fun r => ((r.1.1, toG master publicParam top r.1.2), r.2))
      (realMap master (((ownD (C := C) + operatorD (C := C) publicParam) t).run sD).run)
      ((((gameImpl C) t).run (toG master publicParam top sD)).run) := by
  obtain ⟨d, corrupt, bound, trees⟩ := sD
  subst hD
  rcases t with t | request
  · simp only [QueryImpl.add_apply_inl]
    rw [realMap_ownD_run]
    erw [gameImpl_inl_run]
    exact couple_map _ _ (couple_lift _ _) (fun _ _ hl => ⟨rfl, hl⟩) fun _ => rfl
  · simp only [QueryImpl.add_apply_inr, operatorD, Tsig.operatorOracle, StateT.run_mk, WriterT.run_mk,
      HashSig.map_monad_map (realMap master) (realMap_pure master) (realMap_bind master)]
    exact couple_map _ _ (couple_answer master publicParam top corrupt bound trees request) (fun _ _ h => h)
      fun _ => rfl

/-- The adaptive run of `D` in the real experiment is the run of the game, by `couple_answer` for
each query. -/
theorem couple_run {α : Type} (oa : OracleComp ((unifSpec + HashSpec) + OperatorSpec C) α) (sD : SignerState C)
    (hD : sD.dealer = dealerD publicParam top) :
    Couple (LogInv sD.corrupt sD.bound) (fun _ => True) (fun r => ((r.1.1, toG master publicParam top r.1.2), r.2))
      (realMap master ((simulateQ (ownD (C := C) + operatorD (C := C) publicParam) oa).run sD).run)
      (((simulateQ (gameImpl C) oa).run (toG master publicParam top sD)).run) := by
  induction oa using OracleComp.inductionOn generalizing sD with
  | pure a => exact couple_pure _ _ fun _ _ => trivial
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, LawfulFunctor.id_map, id_map,
      StateT.run_bind, WriterT.run_bind, realMap_bind,
      HashSig.map_monad_map (realMap master) (realMap_pure master) (realMap_bind master)]
    refine couple_bind (couple_query master publicParam top sD hD t) fun b => ?_
    simp only [StepQ]
    refine couple_assume fun hb => ?_
    exact couple_map _ _ (ih b.1.1 b.1.2 hb) (fun _ _ _ => trivial) fun _ => rfl

/-! ## The dealer and the check -/

/-- The top tree of `D` is the top tree of the scheme over the master key. It reads no log. -/
theorem realMap_topTree :
    realMap master (Tsig.topTree (hashD C) publicParam (valueSeeds C)) =
      liftLog (Tsig.topTree (hashRom C) publicParam master.seeds) := by
  rw [MapMonad.topTree_map_monad (realMap master) (realMap_pure master) (realMap_bind master)]
  exact (topTree_congr (hashM_lanes master) (F_hashM master) _).trans
    (MapMonad.topTree_map_monad liftLog liftLog_pure liftLog_bind _ _ _).symm

/-- The verification of `D` is the verification of the scheme. -/
theorem realMap_verifyWith (pk : PublicKey) (message : Message) (signature : Signature) :
    realMap master (verifyWith (hashD C).lanes pk message signature) =
      liftLog (verifyWith (hashRom C).lanes pk message signature) := by
  rw [verifyWith_map_monad (realMap master) (realMap_pure master) (realMap_bind master),
    verifyWith_map_monad liftLog liftLog_pure liftLog_bind]
  exact congrArg (fun H => verifyWith H pk message signature) (hashM_lanes master)

/-- The signature of the honest quorums of `D` is the signature on the original dealer. -/
theorem realMap_honestSignature (leafIndex : LeafIndex) (message : Message) :
    realMap master (Tsig.honestSignature (hashD C) (dealerD publicParam top) leafIndex message) =
      liftLog (Tsig.honestSignature (hashRom C) (dealerG master publicParam top) leafIndex message) := by
  rw [MapMonad.honestSignature_map_monad (realMap master) (realMap_pure master) (realMap_bind master)]
  exact (honestSignature_congr (hashM_lanes master) (F_hashM master) _ _ _ _ _ _).trans
    (MapMonad.honestSignature_map_monad liftLog liftLog_pure liftLog_bind _ _ _ _).symm

/-- In the terminal check, `checkD` is `Tsig.checkForgery` on the original dealer. -/
theorem realMap_checkD (forgery : Tsig.Forgery) (log : QueryLog (OperatorSpec C)) :
    realMap master (checkD ⟨dealerD publicParam top, forgery, log⟩) =
      liftLog (Tsig.checkForgery (schemeRom C) ⟨⟨top.root, publicParam⟩, top⟩
        ⟨dealerG master publicParam top, ∅, fun _ => none, fun _ => none⟩ (forgery, log)) := by
  unfold checkD Tsig.checkForgery
  rw [realMap_bind, liftLog_bind]
  refine Eq.trans (congrArg (· >>= _) (realMap_verifyWith master _ _ _)) (bind_congr fun verified => ?_)
  dsimp only
  split_ifs
  · simp only [realMap_pure, liftLog_pure, pure_bind]
  · simp only [realMap_bind, liftLog_bind, realMap_pure, liftLog_pure, pure_bind]
    rw [realMap_honestSignature]
    rfl

/-! ## The two experiments -/

/-- The game after the draw of `P` and of the master key. -/
def gameAfter (A : Tsig.Adversary HashSpec C) (master : MasterKey C) (P : BitVec 128) : Rom Bool := do
  let top ← Tsig.topTree (hashRom C) (Tsig.lanes2 P) master.seeds
  let x ← ((simulateQ (gameImpl C) (A.main ⟨⟨top.root, Tsig.lanes2 P⟩, top⟩)).run
    ⟨dealerG master (Tsig.lanes2 P) top, ∅, fun _ => none, fun _ => none⟩).run
  Tsig.checkForgery (schemeRom C) ⟨⟨top.root, Tsig.lanes2 P⟩, top⟩
    ⟨dealerG master (Tsig.lanes2 P) top, ∅, fun _ => none, fun _ => none⟩ (x.1.1, x.2)

/-- The start of the game draws `P`, then the master key, then runs `gameAfter`. -/
theorem game_eq (A : Tsig.Adversary HashSpec C) :
    Tsig.game (schemeRom C) A = (liftM ($ᵗ BitVec 128 : ProbComp _) : Rom _) >>= fun P =>
      (liftM (sampleMasterKey (C := C)) : Rom _) >>= fun master => gameAfter A master P := by
  simp only [Tsig.game, schemeRom, Tsig.scheme, Tsig.dealerKeyGen, sampleMasterKey, gameAfter, liftM_bind,
    liftM_pure, bind_assoc, pure_bind]
  rfl

/-- The run of `D` for one master key draws `P` and runs `gameAfter`. -/
theorem realMap_D (A : Tsig.Adversary HashSpec C) :
    (realMap master (D A)).run' Log.empty =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : Rom _) >>= fun P => gameAfter A master P := by
  have h : Couple (fun l => l = Log.empty) (fun _ => True) id (realMap master (D A))
      ((liftM ($ᵗ BitVec 128 : ProbComp _) : Rom _) >>= fun P => gameAfter A master P) := by
    simp only [D, runD, gameAfter, realMap_bind, bind_assoc, pure_bind,
      realMap_liftM_prob, realMap_topTree]
    refine couple_bind (couple_lift _ _) fun P => ?_
    refine couple_bind (couple_lift _ _) fun top => ?_
    refine couple_bind ((couple_run master (Tsig.lanes2 P) top (A.main ⟨⟨top.root, Tsig.lanes2 P⟩, top⟩)
      ⟨dealerD (Tsig.lanes2 P) top, ∅, fun _ => none, fun _ => none⟩ rfl).mono
        (fun l hl => ?_) fun _ _ => trivial) fun x => ?_
    · subst hl
      exact ⟨rfl, fun x ec h => by simp [Log.empty] at h⟩
    · show Couple _ _ _ (realMap master (checkD ⟨dealerD (Tsig.lanes2 P) top, x.1.1, x.2⟩)) _
      rw [realMap_checkD]
      exact (couple_lift _ _).mono (fun _ _ => trivial) fun _ _ => trivial
  rw [h.eq Log.empty rfl, StateT.run'_eq]
  rfl

/-- The real experiment draws the master key and runs `D` with the log of the threshold-PRF
experiment. -/
theorem realExperiment_eq (A : Tsig.Adversary HashSpec C) :
    realExperiment true (D A) = (liftM (sampleMasterKey (C := C)) : Rom _) >>= fun master =>
      (realMap master (D A)).run' Log.empty :=
  rfl

/-- A coin at the start of a run in the random-oracle model is the same coin before the run. -/
theorem runIn_liftM_bind {β γ : Type} (c : ProbComp β) (f : β → Rom γ) :
    runIn (randomOracleModel HashSpec) ((liftM c : Rom β) >>= f) =
      c >>= fun b => runIn (randomOracleModel HashSpec) (f b) := by
  simp only [SufCma.runIn_randomOracleModel, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, map_bind]

/-- The real identity. -/
theorem realIdentity : RealIdentity C := by
  intro A
  have hswap := EvalDistEq.bind_bind_swap ($ᵗ BitVec 128 : ProbComp _) (sampleMasterKey (C := C))
    fun P master => runIn (randomOracleModel HashSpec) (gameAfter A master P)
  unfold Tsig.advantage realProb
  rw [game_eq, realExperiment_eq, runIn_liftM_bind]
  simp only [realMap_D, runIn_liftM_bind]
  exact hswap.prEvent_eq (· = true)

end ThresholdLeanXmss.Reduction.RealIdentity

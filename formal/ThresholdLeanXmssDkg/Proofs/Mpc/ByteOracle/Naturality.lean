module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.NaturalGames

/-!
# The naturality of the ceremony games under the streams of the byte oracle

The streams of the byte oracle turn each ceremony game with the hidden streams and the lifted
adversary into the same game on the byte oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}

section Honest

variable (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))

/-- Mapping the local programs of a real ceremony gives the programs of the ceremony with the
mapped hash. -/
theorem localSessionParties_sessionParty [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (F : MpcFamily C)
    (mode : ReshareMode) (keys : C.Party → Option (Tsig.Keys C)) :
    (fun session tree => mapParties impl <$> simulateQ impl
        (localSessionParties (fun session i => sessionParty F hash K mode session i (keys i))
          session tree)) =
      localSessionParties fun session i =>
        sessionParty F (mapDkgHash (simulateQ impl) hash) K mode session i (keys i) := by
  funext session tree
  simp [localSessionParties, mapParties_def, mapParty_sessionParty]

/-- Changing the handler preserves the monitor that never reports a fault. -/
theorem simulateQ_noMonitor {F : MpcFamily C} :
    (fun keys tree outputs => simulateQ impl
        ((noMonitor (hs := hs) (F := F)) keys tree outputs)) = noMonitor := by
  funext keys tree outputs
  simp [noMonitor]

/-- The honest run commutes with the map of the local calls, when `impl` fixes the coins. -/
private theorem simulateQ_honestSession [Field E] [Algebra Bit E]
    (coins : ∀ n, impl (.inl n) = query (spec := unifSpec + hs') (.inl n))
    (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (F : MpcFamily C)
    (mode : ReshareMode) (tree : F.Request) :
    simulateQ impl (honestSession F hash K mode tree) =
      honestSession F (mapDkgHash (simulateQ impl) hash) K mode tree := by
  unfold honestSession
  simp only [simulateQ_bind, simulateQ_seedPhase impl hash coins]
  refine bind_congr fun r => ?_
  have request := congrArg (fun x => StateT.run x
      (seedGenState noCoalition r.1 r.2.1 r.2.2 ())) (mapState_sessionRequest impl hash
      F mode noCoalition 1
      (localSessionParties fun session i => sessionParty F hash K mode session i
        (committed r.2.2 r.2.1 i))
      noMonitor (α := Unit) honestNet tree)
  simp only [mapState, StateT.run_mk, localSessionParties_sessionParty, simulateQ_noMonitor] at request
  rw [request]
  rfl

/-- A run of a stateful handler commutes with the map of its calls, when each query does. -/
private theorem simulateQ_run_simulateQ {κ : Type} {spec : OracleSpec κ} {σ α : Type}
    (implS : QueryImpl spec (StateT σ (OracleComp (unifSpec + hs))))
    (implS' : QueryImpl spec (StateT σ (OracleComp (unifSpec + hs'))))
    (h : ∀ t s, simulateQ impl ((implS t).run s) = (implS' t).run s) (oa : OracleComp spec α)
    (s : σ) : simulateQ impl ((simulateQ implS oa).run s) = (simulateQ implS' oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    have split : ∀ {m : Type → Type} [Monad m] [LawfulMonad m]
        (implT : QueryImpl spec (StateT σ m)),
        (simulateQ implT (liftM (OracleSpec.query t) >>= k)).run s =
          (implT t).run s >>= fun p => (simulateQ implT (k p.1)).run p.2 :=
      fun _ => by simp
    rw [split, split, simulateQ_bind, h]
    exact bind_congr fun p => ih p.1 p.2

/-- A single simulated query runs its handler in the initial state. -/
theorem run_simulateQ_query {κ : Type} {spec : OracleSpec κ} {σ : Type} {m : Type → Type} [Monad m]
    [LawfulMonad m] (implS : QueryImpl spec (StateT σ m)) (t : spec.Domain) (s : σ) :
    (simulateQ implS (liftM (spec.query t))).run s = (implS t).run s := by
  simp

/-- A run of a stateful handler on a relabeled computation commutes with the map of its calls,
when each relabeled query does. -/
theorem simulateQ_run_simulateQ_simulateQ {κ κ₁ : Type} {spec : OracleSpec κ}
    {spec₁ : OracleSpec κ₁} {σ α : Type} (relabel : QueryImpl spec (OracleComp spec₁))
    (implS : QueryImpl spec₁ (StateT σ (OracleComp (unifSpec + hs))))
    (implS' : QueryImpl spec (StateT σ (OracleComp (unifSpec + hs'))))
    (h : ∀ t s, simulateQ impl ((simulateQ implS (relabel t)).run s) = (implS' t).run s)
    (oa : OracleComp spec α) (s : σ) :
    simulateQ impl ((simulateQ implS (simulateQ relabel oa)).run s) =
      (simulateQ implS' oa).run s := by
  rw [← QueryImpl.simulateQ_compose]
  exact simulateQ_run_simulateQ impl _ implS' h oa s

end Honest

section Byte

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

variable {F} in
private theorem byteStreamImpl_coin (n : ℕ) :
    byteStreamImpl (C := C) aes (.inl n) = query (spec := unifSpec + HashSpec) (.inl n) := rfl

omit [Field E] [Algebra Bit E] in
/-- The oracles of `main` of the lifted adversary with the hidden streams, under the streams of the
byte oracle, are the oracles of `main` on the byte oracle, for each program and each monitor. -/
private theorem simulateQ_byte_sessionMain {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    (D : Coalition C)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (program' : ℕ → F.Request → OracleComp (unifSpec + HashSpec)
      (C.Party → PartyM HashSpec C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + HashSpec) Bool)
    (hprogram : (fun session tree => mapParties (byteStreamImpl aes) <$>
      simulateQ (byteStreamImpl aes) (program session tree)) = program')
    (hmonitor : (fun keys tree outputs => simulateQ (byteStreamImpl aes) (monitor keys tree outputs)) =
      monitor')
    (s : SessionState F A.net.State X.State) :
    simulateQ (byteStreamImpl aes) ((simulateQ (mpcImpl publicRoles (hiddenHash (romHash C aes) D) mode D sessions program monitor A.liftStreams) A.liftStreams.main).run s) =
      (simulateQ (mpcImpl publicRoles (romHash C aes) mode D sessions program'
        monitor' A) A.main).run s := by
  subst hprogram hmonitor
  refine simulateQ_run_simulateQ_simulateQ (byteStreamImpl aes) _ _ _ (fun t s => ?_) A.main s
  rcases t with ((n | x) | ((tree | x) | (_ | st))) <;> erw [run_simulateQ_query] <;>
    dsimp only [MpcAdversary.liftStreams]
  · simp [mpcImpl, publicRoles_adversary]
    rfl
  · simp [mpcImpl, publicRoles_adversary]
    rfl
  · have request := congrArg (fun x => StateT.run x s) (mapState_sessionRequest
      (byteStreamImpl aes) (hiddenHash (romHash C aes) D) F mode D sessions program
      monitor A.liftStreams.net tree)
    simp only [mapState, mapDkgHash_hiddenHash] at request
    exact request.trans (run_sessionRequest_net _ _ _ _ _ _ _ _ _ _ _
      (simulateQ_byteStreamImpl_liftStreams aes _)
      (funext fun state => funext fun sent => simulateQ_byteStreamImpl_liftStreams aes _) tree s)
  · simp [mpcImpl, mpcAuxRequest, publicRoles_adversary, simulateQ_byteStreamImpl_liftStreams]
  · rfl
  · rfl

section Delivered

variable {ι : Type} {hs : OracleSpec ι} {m : Type → Type} [Monad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool) {X : MpcAux hs F} (A : MpcAdversary hs F E X)

omit [Field E] [Algebra Bit E] in
/-- Tree delivery preserves the handler for coins and hash queries. -/
theorem deliveredImpl_inl (t : (unifSpec + hs).Domain) :
    deliveredImpl Ro hash mode D sessions program monitor A (.inl t) =
      mpcImpl Ro hash mode D sessions program monitor A (.inl t) := rfl

omit [Field E] [Algebra Bit E] in
/-- Tree delivery preserves the handler for auxiliary requests. -/
theorem deliveredImpl_aux (x : X.Query) :
    deliveredImpl Ro hash mode D sessions program monitor A (.inr (.inl (.inr x))) =
      mpcImpl Ro hash mode D sessions program monitor A
        (.inr (.inl (.inr x))) := rfl

end Delivered

omit [Field E] [Algebra Bit E] in
/-- The oracles of `main` with the delivery of the tree of the dealer, for the lifted adversary
with the hidden streams, under the streams of the byte oracle, are the same oracles on the byte
oracle, for each program and each monitor. -/
private theorem simulateQ_byte_deliveredMain {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) (D : Coalition C)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (program' : ℕ → F.Request → OracleComp (unifSpec + HashSpec)
      (C.Party → PartyM HashSpec C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + HashSpec) Bool)
    (hprogram : (fun session tree => mapParties (byteStreamImpl aes) <$>
      simulateQ (byteStreamImpl aes) (program session tree)) = program')
    (hmonitor : (fun keys tree outputs => simulateQ (byteStreamImpl aes) (monitor keys tree outputs)) =
      monitor')
    (s : SessionState F A.net.State X.State) :
    simulateQ (byteStreamImpl aes) ((simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) mode D sessions program monitor A.liftStreams)
        A.liftStreams.main).run s) =
      (simulateQ (deliveredImpl publicRoles (romHash C aes) mode D sessions program'
        monitor' A) A.main).run s := by
  subst hprogram hmonitor
  refine simulateQ_run_simulateQ_simulateQ (byteStreamImpl aes) _ _ _ (fun t s => ?_) A.main s
  rcases t with ((n | x) | ((tree | x) | (_ | st))) <;> erw [run_simulateQ_query] <;>
    dsimp only [MpcAdversary.liftStreams]
  · erw [deliveredImpl_inl, deliveredImpl_inl]
    simp [mpcImpl, publicRoles_adversary]
    rfl
  · erw [deliveredImpl_inl, deliveredImpl_inl]
    simp [mpcImpl, publicRoles_adversary]
    rfl
  · have request := congrArg (fun x => StateT.run x s) (mapState_deliveredRequest
      (byteStreamImpl aes) (hiddenHash (romHash C aes) D) F mode D sessions program
      monitor A.liftStreams.net tree)
    simp only [mapState, mapDkgHash_hiddenHash] at request
    exact request.trans (run_deliveredRequest_net _ _ _ _ _ _ _ _ _ _ _
      (simulateQ_byteStreamImpl_liftStreams aes _)
      (funext fun state => funext fun sent => simulateQ_byteStreamImpl_liftStreams aes _) tree s)
  · erw [deliveredImpl_aux, deliveredImpl_aux]
    simp [mpcImpl, mpcAuxRequest, publicRoles_adversary, simulateQ_byteStreamImpl_liftStreams]
  · rfl
  · rfl

variable {F} in
private theorem mapHash_hiddenHash (D : Coalition C) :
    mapHash (simulateQ (byteStreamImpl (C := C) aes)) (hiddenHash (romHash C aes) D).toHash =
      (romHash C aes).toHash := by
  rw [← mapDkgHash_toHash, mapDkgHash_hiddenHash]

variable {F} in
omit [Field E] [Algebra Bit E] in
private theorem simulateQ_byte_seedPhase {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    (D : Coalition C) :
    simulateQ (byteStreamImpl aes) (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net) =
      seedPhase (romHash C aes) D A.net := by
  rw [simulateQ_seedPhase _ _ (byteStreamImpl_coin aes), mapDkgHash_hiddenHash]
  exact seedPhase_net _ D _ _ _ _ (simulateQ_byteStreamImpl_liftStreams aes _)
    (funext fun state => funext fun sent => simulateQ_byteStreamImpl_liftStreams aes _)

/-- The run of the ceremony game with a monitor, for each monitor that commutes with the streams
of the byte oracle. -/
private theorem simulateQ_byte_mpcGameRun (D : Coalition C) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + HashSpec) Bool)
    (hmonitor : (fun keys tree outputs => simulateQ (byteStreamImpl aes) (monitor keys tree outputs)) =
      monitor') :
    simulateQ (byteStreamImpl aes) (mpcGameRun F (hiddenHash (romHash C aes) D) K mode D sessions A.liftStreams monitor) =
      mpcGameRun F (romHash C aes) K mode D sessions A monitor' := by
  unfold mpcGameRun
  rw [simulateQ_bind, simulateQ_byte_seedPhase]
  refine bind_congr fun r => ?_
  refine simulateQ_byte_sessionMain aes F mode sessions A D _ _ _ _ ?_ hmonitor _
  rw [localSessionParties_sessionParty, mapDkgHash_hiddenHash]

/-- Implementing hidden streams on the byte oracle gives the byte-oracle real game. -/
theorem mpcGame_byteNatural :
    ByteNatural aes Th fun h D _ A => mpcGame F h K mode D sessions A := by
  refine byteNatural_of_eq aes Th _ fun D X A => ?_
  simp only [mpcGame, simulateQ_map]
  rw [simulateQ_byte_mpcGameRun aes K F mode sessions D A _ _
    (simulateQ_noMonitor (byteStreamImpl aes))]
  rfl

/-- Implementing hidden streams on the byte oracle gives the byte-oracle fault game. -/
theorem mpcFaultGame_byteNatural :
    ByteNatural aes Th fun h D _ A => mpcFaultGame F h K mode D sessions A := by
  refine byteNatural_of_eq aes Th _ fun D X A => ?_
  simp only [mpcFaultGame, simulateQ_map]
  rw [simulateQ_byte_mpcGameRun aes K F mode sessions D A _
    (wrongOutput (romHash C aes).toHash D)]
  · rfl
  · funext keys tree outputs
    rw [simulateQ_wrongOutput, mapHash_hiddenHash]

private theorem dealerSessionParties_byte (D : Coalition C) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) :
    (fun session tree => mapParties (byteStreamImpl aes) <$> simulateQ (byteStreamImpl aes)
      (dealerSessionParties F (hiddenHash (romHash C aes) D) K mode D dealer seeds keys
        session tree)) =
      dealerSessionParties F (romHash C aes) K mode D dealer seeds keys := by
  funext session tree
  rw [simulateQ_dealerSessionParties, mapDkgHash_hiddenHash]

/-- Implementing hidden streams on the byte oracle gives the byte-oracle ideal game. -/
theorem mpcIdealGame_byteNatural :
    ByteNatural aes Th fun h D _ A => mpcIdealGame F h K mode D sessions A := by
  refine byteNatural_of_eq aes Th _ fun D X A => ?_
  unfold mpcIdealGame
  rw [simulateQ_bind, simulateQ_byte_seedPhase]
  refine bind_congr fun r => ?_
  simp only [simulateQ_bind, simulateQ_map, simulateQ_liftComp_coins _ (byteStreamImpl_coin aes)]
  refine bind_congr fun fresh => bind_congr fun pairs => ?_
  exact congrArg (fun x => (fun y => y.1) <$> x) (simulateQ_byte_deliveredMain aes F
    mode sessions A D _ _ _ _ (dealerSessionParties_byte aes K F mode D _ _ _)
    (simulateQ_noMonitor (byteStreamImpl aes)) _)

/-- `HonestByteNatural` holds. -/
private theorem honestByteNatural : HonestByteNatural aes Th K F mode := by
  intro tree test
  rw [simulateQ_map, simulateQ_honestSession _ (byteStreamImpl_coin aes),
    mapDkgHash_hiddenHash]

end Byte

/-! ## The hops from the bound of the flag -/

section Hops

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

omit [DecidableEq E] in
/-- `MpcCompletenessByte` from the bound of the flag of the honest run. -/
theorem mpcCompletenessByte_of_keyBad (bad : HonestKeyBadBounded aes Th K F mode) :
    MpcCompletenessByte aes Th K F mode :=
  mpcCompletenessByte_of_natural aes Th K F mode
    (honestByteNatural aes Th K F mode) bad

end Hops

end ThresholdLeanXmss.Mpc

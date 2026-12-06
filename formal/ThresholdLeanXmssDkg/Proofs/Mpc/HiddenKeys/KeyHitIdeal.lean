module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitShadow

/-!
# The second phase of the ideal game by name

The tree of the dealer on the seeds after a map `σ` is the tree with the hash calls after `σ`
(`MpcFamily.evaluate_relabel`).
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

section

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C) (names : Finset (KeyName C))
  (p : KeyName C → Seed)

variable {F : MpcFamily C} in
/-- The key calls on the held keys with the hash calls by name. -/
def namedKeyImpl (held : SessionHeld F) :
    QueryImpl ((unifSpec + HashSpec) + KeySpec C) (OracleComp (NamedWorld C (KeyCell C))) :=
  fun t => match t with
  | .inl t => simulateQ (liftNamed (C := C) (Q := KeyCell C))
      (Dkg.liftStreams (C := C) (liftM ((unifSpec + HashSpec).query t)))
  | .inr (.prf i T x) =>
      match held.keys i with
      | some keys => (namedHash aes D p names).prf (keys.seed T) x
      | none => pure ⟨0, 0⟩
  | .inr (.mask i j x message J) =>
      match held.keys i with
      | some keys => (namedHash aes D p names).mask (keys.pairKey j) x message J
      | none => pure ⟨0, 0⟩

variable {F : MpcFamily C} in
/-- The answer of a keyed oracle `Aux` with the key calls by name. -/
def namedAnswer (X : KeyedAux HashSpec F) (held : SessionHeld F) (state : X.State) (x : X.Query) :
    OracleComp (NamedWorld C (KeyCell C)) (X.spec x × X.State) :=
  simulateQ (namedKeyImpl aes D names p held) (X.answer held.public state x)

variable {F : MpcFamily C} in
/-- Under the table `v`, the answer by name is the answer of `Aux` on the held keys after the map
`p n ↦ v n`. -/
theorem simulateQ_namedImpl_namedAnswer (v : KeyName C → Seed) (X : KeyedAux HashSpec F)
    (held : SessionHeld F) (state : X.State) (x : X.Query) :
    simulateQ (namedImpl keyCell v) (namedAnswer aes D names p X held state x) =
      ((X.toAux (romHash C aes).toHash).liftStreams.relabel (placeMap p v names)).answer held
        state x := by
  have hprf := fun seed x => congrArg (fun h => h.prf seed x) (mapDkgHash_namedHash aes D p names v)
  have hmask := fun key x message J =>
    congrArg (fun h => h.mask key x message J) (mapDkgHash_namedHash aes D p names v)
  simp only [mapDkgHash, relabelHash, hiddenHash] at hprf hmask
  change _ = Dkg.liftStreams (simulateQ (keyImpl (romHash C aes).toHash
    (relabelHeld (placeMap p v names) held)) (X.answer (relabelHeld (placeMap p v names) held).public
      state x))
  rw [public_relabelHeld, keyImpl_relabelHeld]
  unfold namedAnswer Dkg.liftStreams
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with t | ⟨i, T, x⟩ | ⟨i, j, x, message, J⟩
  · simp only [QueryImpl.apply_compose, namedKeyImpl, simulateQ_namedImpl_liftNamed]
    rfl
  · simp only [QueryImpl.apply_compose, namedKeyImpl, keyImpl]
    cases held.keys i with
    | none => simp
    | some keys => exact hprf _ _
  · simp only [QueryImpl.apply_compose, namedKeyImpl, keyImpl]
    cases held.keys i with
    | none => simp
    | some keys => exact hmask _ _ _ _

end

section

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The clear evaluation on the seeds after `σ` is the clear evaluation with the hash calls after
`σ`. -/
theorem MpcFamily.evaluate_relabel (F : MpcFamily C) (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (σ : Seed → Seed) (publicParam : PublicParam) (seeds : C.Term → Seed) (request : F.Request) :
    F.evaluate hash publicParam (fun T => σ (seeds T)) request =
      F.evaluate (relabelTsig σ hash) publicParam seeds request := by
  simp only [MpcFamily.evaluate, clear_relabel]

section Party

variable (hash : Hash C (OracleComp (unifSpec + hs))) (σ : Seed → Seed) [Field E] [Algebra Bit E]
  (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)

/-- The simulator on the keys and the seeds after the map `σ` is the simulator with the hash calls
that apply `σ` to each key. -/
theorem simulatedSessionParties_relabel (D : Coalition C) (seeds : C.Term → Seed)
    (publicTree : F.Out) (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : F.Request) :
    simulatedSessionParties F hash K mode D (fun T => σ (seeds T)) publicTree
        (fun i => (keys i).map (relabelKeys σ)) session tree =
      simulatedSessionParties F (relabelHash σ hash) K mode D seeds publicTree keys
        session tree := by
  simp only [simulatedSessionParties, gameParam_relabel, clear_relabel, toHash_relabelHash,
    emulatedSessionParty_relabel]

/-- The ceremony with the dealer on the keys and the seeds after the map `σ` is the ceremony on the
keys and the seeds before the map, with the hash calls that apply `σ` to each key. -/
private theorem dealerSessionParties_relabel (D : Coalition C) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : F.Request) :
    dealerSessionParties F hash K mode D (fun T => σ (dealer T))
        (fun T => σ (seeds T)) (fun i => (keys i).map (relabelKeys σ)) session tree =
      dealerSessionParties F (relabelHash σ hash) K mode D dealer seeds keys session
        tree := by
  simp only [dealerSessionParties, gameParam_relabel, MpcFamily.evaluate_relabel, toHash_relabelHash,
    simulatedSessionParties_relabel]

end Party

section Request

variable {m : Type → Type} [Monad m] [LawfulMonad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

omit [LawfulMonad m] in
/-- A ceremony request reads no key through its hash calls. -/
private theorem sessionRequest_relabelHash (σ : Seed → Seed) {α : Type} (A : NetAdversary hs C E)
    (tree : F.Request) :
    sessionRequest (α := α) Ro (relabelHash σ hash) mode D sessions program monitor
        A tree =
      sessionRequest Ro hash mode D sessions program monitor A tree := by
  simp only [sessionRequest, MpcFamily.runVote_relabel]

/-- A delivered ceremony request on the held keys after `σ` is the request on the held keys with
the hash calls after `σ`, when `σ` fixes `zeroSeed` and the monitor reads no seed. -/
private theorem deliveredRequest_relabelCState (σ : Seed → Seed) (c : Bool) (hzero : σ zeroSeed = zeroSeed)
    (hmonitor : ∀ keys, monitor (fun i => (keys i).map (relabelKeys σ)) = monitor keys) {α : Type}
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F A.State α) :
    (deliveredRequest Ro hash mode D sessions program monitor A tree).run
        (relabelCState σ c s) =
      Prod.map id (relabelCState σ c) <$>
        (deliveredRequest Ro (relabelHash σ hash) mode D sessions program monitor A
          tree).run s := by
  have hkept : (relabelCState σ c s).held.kept = s.held.kept := rfl
  have htree : F.evaluate hash.toHash (gameParam D (relabelCState σ c s).held.keys)
      (gameSeeds D (relabelCState σ c s).held.keys) tree =
      F.evaluate (relabelHash σ hash).toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys)
        tree := by
    change F.evaluate hash.toHash (gameParam D fun i => (s.held.keys i).map (relabelKeys σ))
      (gameSeeds D fun i => (s.held.keys i).map (relabelKeys σ)) tree = _
    have hseeds : (gameSeeds D fun i => (s.held.keys i).map (relabelKeys σ)) =
        fun T => σ (gameSeeds D s.held.keys T) := funext (gameSeeds_relabel σ hzero D _)
    rw [gameParam_relabel, hseeds]
    rfl
  unfold deliveredRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hkept, htree,
    sessionRequest_relabelCState Ro hash F mode D sessions program monitor σ c hmonitor,
    sessionRequest_relabelHash, bind_map_left, map_bind]
  refine congrArg _ (funext fun z => ?_)
  split_ifs with h
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
      pure_bind, map_bind, map_pure, Prod.map, id_eq, relabelCState, relabelHeld]
  · simp
    rfl

/-- One step of the oracles of `main` with the delivery on the held keys after `σ` is the step with
the hash calls and `Aux` after `σ`, when `σ` fixes `zeroSeed` and the monitor reads no seed. -/
theorem deliveredImpl_relabelCState (σ : Seed → Seed) (c : Bool) (hzero : σ zeroSeed = zeroSeed)
    (hmonitor : ∀ keys, monitor (fun i => (keys i).map (relabelKeys σ)) = monitor keys)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X) (t)
    (s : SessionState F A.net.State X.State) :
    (deliveredImpl Ro hash mode D sessions program monitor A t).run
        (relabelCState σ c s) =
      Prod.map id (relabelCState σ c) <$>
        (deliveredImpl Ro (relabelHash σ hash) mode D sessions program monitor
          (A.relabel σ) t).run s := by
  rcases t with t | (tree | x) | st
  · exact (mpcImpl_relabelCState Ro hash F mode D sessions program monitor σ c
      hmonitor A (.inl t) s).trans (by
        change _ = Prod.map id (relabelCState σ c) <$> (mpcImpl Ro (relabelHash σ hash) mode D sessions program monitor (A.relabel σ) _).run s
        rw [mpcImpl_relabel])
  · exact deliveredRequest_relabelCState Ro hash F mode D sessions program monitor σ c
      hzero hmonitor A.net tree s
  · exact (mpcImpl_relabelCState Ro hash F mode D sessions program monitor σ c
      hmonitor A (.inr (.inl (.inr x))) s).trans (by
        change _ = Prod.map id (relabelCState σ c) <$> (mpcImpl Ro (relabelHash σ hash) mode D sessions program monitor (A.relabel σ) _).run s
        rw [mpcImpl_relabel])
  · exact (mpcImpl_relabelCState Ro hash F mode D sessions program monitor σ c
      hmonitor A (.inr (.inr st)) s).trans (by
        change _ = Prod.map id (relabelCState σ c) <$> (mpcImpl Ro (relabelHash σ hash) mode D sessions program monitor (A.relabel σ) _).run s
        rw [mpcImpl_relabel])

end Request

section Named

variable (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)

/-- Under the table `v`, the oracles of `main` with the delivery for the adversary in the world with
calls by name are the oracles of `main` with the delivery, with the programs, the monitor and the
answer of `Aux` under the table. -/
theorem simulateQ_withNamed_deliveredMain {Q : Type} {X : MpcAux (StreamWorld HashSpec C) F}
    (A : MpcAdversary (StreamWorld HashSpec C) F E X) (cell : Seed → Q → HashInput)
    (v : KeyName C → Seed) (hash : Hash C (OracleComp (NamedWorld C Q)))
    (program : ℕ → F.Request → OracleComp (NamedWorld C Q)
      (C.Party → PartyM (StreamWorld HashSpec C + NamedSpec C Q) C E RealSpec F.Out))
    (program' : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C Q) Bool)
    (monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (answer : SessionHeld F → X.State → (x : X.Query) → OracleComp (NamedWorld C Q) (X.spec x × X.State))
    (answer' : SessionHeld F → X.State → (x : X.Query) →
      OracleComp (unifSpec + StreamWorld HashSpec C) (X.spec x × X.State))
    (hprogram : (fun session tree => mapParties (namedImpl cell v) <$>
      simulateQ (namedImpl cell v) (program session tree)) = program')
    (hmonitor : (fun keys tree outputs => simulateQ (namedImpl cell v) (monitor keys tree outputs)) =
      monitor')
    (hanswer : ∀ held state x, simulateQ (namedImpl cell v) (answer held state x) =
      answer' held state x)
    (s : SessionState F A.net.State X.State) :
    simulateQ (namedImpl cell v) ((simulateQ (deliveredImpl publicRoles hash mode D
        sessions program monitor (A.withNamed answer)) (A.withNamed answer).main).run s) =
      (simulateQ (deliveredImpl publicRoles (mapDkgHash (simulateQ (namedImpl cell v)) hash) mode D sessions program' monitor' (A.withAnswer answer')) A.main).run s := by
  subst hprogram hmonitor
  refine simulateQ_run_simulateQ_simulateQ (namedImpl cell v) _ _ _ (fun t s => ?_) A.main s
  rcases t with ((n | x) | ((tree | x) | (_ | st))) <;> erw [run_simulateQ_query] <;>
    dsimp only [MpcAdversary.withNamed]
  · erw [deliveredImpl_inl, deliveredImpl_inl]
    simp [mpcImpl, publicRoles_adversary, namedImpl]
    rfl
  · erw [deliveredImpl_inl, deliveredImpl_inl]
    simp [mpcImpl, publicRoles_adversary, namedImpl]
    rfl
  · have request := congrArg (fun x => StateT.run x s) (mapState_deliveredRequest
      (namedImpl cell v) hash F mode D sessions program monitor
      (A.withNamed answer).net tree)
    simp only [mapState] at request
    exact request.trans (run_deliveredRequest_net _ _ _ _ _ _ _ _ _ _ _
      (simulateQ_namedImpl_liftNamed cell v _)
      (funext fun state => funext fun sent => simulateQ_namedImpl_liftNamed cell v _) tree s)
  · erw [deliveredImpl_aux, deliveredImpl_aux]
    simp [mpcImpl, mpcAuxRequest, publicRoles_adversary, hanswer]
  · rfl
  · rfl

end Named

variable (aes : Aes) (D : Coalition C) (names : Finset (KeyName C)) (p : KeyName C → Seed)
  [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- The ceremony with the dealer on the placeholder keys and seeds with the hash calls by name,
under the table `v`, is the ceremony with the dealer on the keys and the seeds after the map
`p n ↦ v n`. -/
theorem dealerSessionParties_namedHash (v : KeyName C → Seed) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : F.Request) :
    mapParties (namedImpl keyCell v) <$> simulateQ (namedImpl keyCell v)
        (dealerSessionParties F (namedHash aes D p names) K mode D dealer seeds keys
          session tree) =
      dealerSessionParties F (hiddenHash (romHash C aes) D) K mode D
        (fun T => placeMap p v names (dealer T)) (fun T => placeMap p v names (seeds T))
        (fun i => (keys i).map (relabelKeys (placeMap p v names))) session tree := by
  rw [simulateQ_dealerSessionParties, mapDkgHash_namedHash, dealerSessionParties_relabel]

end

end ThresholdLeanXmss.Mpc

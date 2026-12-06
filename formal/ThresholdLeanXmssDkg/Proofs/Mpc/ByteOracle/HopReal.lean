module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitIdeal

/-!
# The second phase of the real game by name

The second phase of the ceremony game with the real runs, on placeholder keys and with the hash
calls by name (`sessionNamedPhase`), reads no value of the table.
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

section SessionHeld

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
variable {m : Type → Type} [Monad m] [LawfulMonad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- A ceremony request on the held keys after `σ` is the request on the held keys with the monitor
`monitor'`, when `monitor'` is the monitor on the keys after `σ`. -/
private theorem sessionRequest_relabelCState_monitor (σ : Seed → Seed) (c : Bool)
    (hmonitor : ∀ keys, monitor (fun i => (keys i).map (relabelKeys σ)) = monitor' keys)
    {α : Type} (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F A.State α) :
    (sessionRequest Ro hash mode D sessions program monitor A tree).run
        (relabelCState σ c s) =
      Prod.map id (relabelCState σ c) <$>
        (sessionRequest Ro hash mode D sessions program monitor' A tree).run s := by
  have hkept : (relabelCState σ c s).held.kept = s.held.kept := rfl
  unfold sessionRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hkept]
  split_ifs with h
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, bind_assoc, pure_bind, map_bind,
      hmonitor, Option.map_map, StateT.run_pure, map_pure, relabelCState, relabelHeld,
      Function.comp_def, relabelKeys, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    simp only [Prod.map, id_eq, relabelCState, relabelHeld, Bool.or_comm]
  · simp

/-- One step of the oracles of `main` on the held keys after `σ` is the step with `Aux` on the
keys after `σ` and with the monitor `monitor'` on the keys before the map. -/
private theorem mpcImpl_relabelCState_monitor (σ : Seed → Seed) (c : Bool)
    (hmonitor : ∀ keys, monitor (fun i => (keys i).map (relabelKeys σ)) = monitor' keys)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X) (t)
    (s : SessionState F A.net.State X.State) :
    (mpcImpl Ro hash mode D sessions program monitor A t).run
        (relabelCState σ c s) =
      Prod.map id (relabelCState σ c) <$>
        (mpcImpl Ro hash mode D sessions program monitor' (A.relabel σ) t).run
          s := by
  rcases t with t | (tree | x) | (_ | state)
  · simp [mpcImpl, relabelCState]
  · exact sessionRequest_relabelCState_monitor Ro hash F mode D sessions program
      monitor monitor' σ c hmonitor A.net tree s
  · simp [mpcImpl, mpcAuxRequest, relabelCState]
  · change ((·.adversary) <$> (get : StateT (SessionState F A.net.State X.State) m _) :
        StateT _ m A.net.State).run (relabelCState σ c s) =
      Prod.map id (relabelCState σ c) <$> ((·.adversary) <$>
        (get : StateT (SessionState F A.net.State X.State) m _) : StateT _ m A.net.State).run s
    simp [relabelCState]
  · change (modify (fun s' : SessionState F A.net.State X.State => { s' with adversary := state }) :
        StateT _ m PUnit).run (relabelCState σ c s) =
      Prod.map id (relabelCState σ c) <$> (modify (fun s' : SessionState F A.net.State X.State =>
        { s' with adversary := state }) : StateT _ m PUnit).run s
    simp [relabelCState]

end SessionHeld

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C) (names : Finset (KeyName C))
  (p : KeyName C → Seed)

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)

/-- **Real phase by name**. Operators and the auxiliary oracle use the held keys. Calls under
placeholders use names, and the monitor flag starts clear. -/
def sessionNamedPhase
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C (KeyCell C)) Bool)
    {X : KeyedAux HashSpec F} (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (state : A.liftStreams.net.State) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) :
    OracleComp (NamedWorld C (KeyCell C)) (Bool × SessionState F A.liftStreams.net.State X.State) :=
  (simulateQ (mpcImpl publicRoles (namedHash aes D p names) mode D sessions
    (localSessionParties fun session i => sessionParty F (namedHash aes D p names) K mode
      session i (committed ok keys i))
    monitor (A.liftStreams.withNamed (namedAnswer aes D names p X)))
      (A.liftStreams.withNamed (namedAnswer aes D names p X)).main).run
    ⟨state, ⟨committed ok keys, []⟩, false, X.init⟩

omit [Fintype E] [DecidableEq E] in
/-- Under the table `v`, the second phase by name on the keys `keys` is the second phase of the
real game on the keys after the map `p n ↦ v n`, after the map of the held keys and with the flag
of the seed generation, when the monitor by name under the table is the monitor on the keys after
the map. -/
theorem sessionMainPhase_eq_named
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C (KeyCell C)) Bool)
    {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (v : KeyName C → Seed)
    (hmonitor : ∀ keys tree outputs, simulateQ (namedImpl keyCell v) (namedMonitor keys tree outputs) =
      monitor (fun i => (keys i).map (relabelKeys (placeMap p v names))) tree outputs)
    (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (keys : C.Party → Option (Tsig.Keys C))
    (hkeys : (fun i => (keys i).map (relabelKeys (placeMap p v names))) = x.2.1) :
    sessionMainPhase aes K F mode sessions D monitor A x =
      Prod.map id (relabelCState (placeMap p v names)
          (seedsDiffer D x.2.1 || split D (committed x.2.2 x.2.1))) <$>
        simulateQ (namedImpl keyCell v)
          (sessionNamedPhase aes D names p K F mode sessions namedMonitor A x.1 keys
            x.2.2) := by
  set σ := placeMap p v names
  have hreal : (fun i => (committed x.2.2 keys i).map (relabelKeys σ)) =
      committed x.2.2 x.2.1 := by
    funext i
    rw [← committed_map, hkeys]
  have hprog : (fun session tree => mapParties (namedImpl keyCell v) <$>
      simulateQ (namedImpl keyCell v) (localSessionParties (fun session i => sessionParty F (namedHash aes D p names) K mode session i (committed x.2.2 keys i))
        session tree)) =
      localSessionParties fun session i => sessionParty F (hiddenHash (romHash C aes) D) K mode
        session i (committed x.2.2 x.2.1 i) := by
    rw [localParties_namedHash, ← hreal]
  have hstate : seedGenState (F := F) D x.1 x.2.1 x.2.2
      (X.toAux (romHash C aes).toHash).liftStreams.init =
      relabelCState σ (seedsDiffer D x.2.1 || split D (committed x.2.2 x.2.1))
        ⟨x.1, ⟨committed x.2.2 keys, []⟩, false, X.init⟩ := by
    simp only [seedGenState, relabelCState, relabelHeld, hreal, Bool.false_or]
  unfold sessionMainPhase
  rw [hstate, run_simulateQ_mapState _ _ _ (fun t s => mpcImpl_relabelCState_monitor
    publicRoles _ F mode D sessions _ monitor
    (fun keys => monitor (fun i => (keys i).map (relabelKeys σ))) σ _ (fun _ => rfl)
    A.liftStreams t s)]
  congr 1
  unfold sessionNamedPhase
  symm
  refine (simulateQ_withNamed_sessionMain F mode D sessions A.liftStreams keyCell v
    (namedHash aes D p names) _ _ _ _ _
    (fun held => (X.toAux (romHash C aes).toHash).liftStreams.answer (relabelHeld σ held)) hprog
    (funext fun keys => funext fun tree => funext fun outputs => hmonitor keys tree outputs)
    (simulateQ_namedImpl_namedAnswer aes D names p v X) _).trans ?_
  rw [mapDkgHash_namedHash, mpcImpl_relabel]
  rfl

/-- **Ideal phase by name**. The dealer uses the given term seeds. Operators and the auxiliary
oracle make calls under placeholders by name, with the flag initially clear. -/
def idealKeysNamedPhase {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (state : A.liftStreams.net.State) (dealer seeds : C.Term → Seed)
    (keys held : C.Party → Option (Tsig.Keys C)) (ok : Bool) :
    OracleComp (NamedWorld C (KeyCell C)) Bool :=
  Prod.fst <$> (simulateQ (deliveredImpl publicRoles (namedHash aes D p names) mode D
    sessions
    (dealerSessionParties F (namedHash aes D p names) K mode D dealer seeds
      (committed ok keys))
    noMonitor (A.liftStreams.withNamed (namedAnswer aes D names p X)))
      (A.liftStreams.withNamed (namedAnswer aes D names p X)).main).run
    ⟨state, ⟨committed ok held, []⟩, false, X.init⟩

omit [Fintype E] [DecidableEq E] in
/-- Under the table `v`, the second phase of the ideal game by name is the second phase of the
ideal game, when the map `p n ↦ v n` takes the keys, the held keys and the seeds of the phase by
name to those of the ideal game and fixes `zeroSeed`. The table can be the fresh values or the
real keys. -/
theorem idealMainPhase_eq_keysNamed {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (v : KeyName C → Seed)
    (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
      (C.Pair → Seed))
    (dealer seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C))
    (hzero : placeMap p v names zeroSeed = zeroSeed)
    (hkeys : (fun i => (keys i).map (relabelKeys (placeMap p v names))) = y.1.2.1)
    (hheld : (fun i => (held i).map (relabelKeys (placeMap p v names))) = dealtOf D y)
    (hdealer : (fun T => placeMap p v names (dealer T)) =
      gameSeeds D (committed y.1.2.2 (dealtOf D y)))
    (hseeds : (fun T => placeMap p v names (seeds T)) = gameSeeds D (committed y.1.2.2 y.1.2.1)) :
    idealMainPhase aes K F mode sessions D A y =
      simulateQ (namedImpl keyCell v)
        (idealKeysNamedPhase aes D names p K F mode sessions A y.1.1 dealer seeds keys
          held y.1.2.2) := by
  set σ := placeMap p v names
  have hreal : (fun i => (committed y.1.2.2 keys i).map (relabelKeys σ)) =
      committed y.1.2.2 y.1.2.1 := by
    funext i
    rw [← committed_map, hkeys]
  have hheld' : (fun i => (committed y.1.2.2 held i).map (relabelKeys σ)) =
      committed y.1.2.2 (dealtOf D y) := by
    funext i
    rw [← committed_map, hheld]
  have hprog : (fun session tree => mapParties (namedImpl keyCell v) <$>
      simulateQ (namedImpl keyCell v) (dealerSessionParties F (namedHash aes D p names) K mode D dealer seeds (committed y.1.2.2 keys) session tree)) =
      dealerSessionParties F (hiddenHash (romHash C aes) D) K mode D
        (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
        (gameSeeds D (committed y.1.2.2 y.1.2.1)) (committed y.1.2.2 y.1.2.1) := by
    funext session tree
    rw [dealerSessionParties_namedHash, hdealer, hseeds, hreal]
  have hstate : seedGenState (F := F) D y.1.1 (dealtOf D y) y.1.2.2
      (X.toAux (romHash C aes).toHash).liftStreams.init =
      relabelCState σ (seedsDiffer D (dealtOf D y) || split D (committed y.1.2.2 (dealtOf D y)))
        ⟨y.1.1, ⟨committed y.1.2.2 held, []⟩, false, X.init⟩ := by
    simp only [seedGenState, relabelCState, relabelHeld, hheld', Bool.false_or]
  unfold idealMainPhase idealKeysNamedPhase
  rw [hstate, run_simulateQ_mapState _ _ _ (fun t s => deliveredImpl_relabelCState publicRoles _
    F mode D sessions _ _ σ _ hzero (fun _ => rfl) A.liftStreams t s),
    Functor.map_map, simulateQ_map]
  change Prod.fst <$> _ = _
  congr 1
  symm
  refine (simulateQ_withNamed_deliveredMain F mode D sessions A.liftStreams keyCell v
    (namedHash aes D p names) _ _ _ _ _
    (fun held => (X.toAux (romHash C aes).toHash).liftStreams.answer (relabelHeld σ held)) hprog
    (simulateQ_noMonitor (namedImpl keyCell v))
    (simulateQ_namedImpl_namedAnswer aes D names p v X) _).trans ?_
  rw [mapDkgHash_namedHash]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- If the table agrees with every live hidden name and represents the real keys and monitor,
its named phase bounds the hit probability of the real phase. -/
theorem prEvent_mpcHit_le_named
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C (KeyCell C)) Bool)
    {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (v : KeyName C → Seed)
    (hmonitor : ∀ keys tree outputs, simulateQ (namedImpl keyCell v) (namedMonitor keys tree outputs) =
      monitor (fun i => (keys i).map (relabelKeys (placeMap p v names))) tree outputs)
    (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (keys : C.Party → Option (Tsig.Keys C))
    (hkeys : (fun i => (keys i).map (relabelKeys (placeMap p v names))) = x.2.1)
    (hnames : ∀ n, Hidden D n → n ∈ names)
    (hval : ∀ n, Hidden D n → LiveName D (committed x.2.2 x.2.1) n →
      v n = agreeVal D (committed x.2.2 x.2.1) n)
    (s : KeyState C) (b : Bool) :
    Pr{let w ← (simulateQ (hitImpl aes (fun n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
        (agreeVal D (committed x.2.2 x.2.1)))
        (sessionMainPhase aes K F mode sessions D monitor A x)).run (s, b)}[
          w.2.2 = true] ≤
      Pr{let w ← (simulateQ (hitImpl aes (· ∈ names) v) (simulateQ (namedImpl keyCell v)
        (sessionNamedPhase aes D names p K F mode sessions namedMonitor A x.1 keys
          x.2.2))).run (s, b)}[w.2.2 = true] := by
  rw [sessionMainPhase_eq_named aes D names p K F mode sessions monitor namedMonitor A
    v hmonitor x keys hkeys, simulateQ_map, StateT.run_map, prEvent_map]
  exact prEvent_hitImpl_mono aes (fun n hn => ⟨hnames n hn.1, hval n hn.1 hn.2⟩) _ s b b id

omit [Fintype E] [DecidableEq E] in
/-- With compatible placeholders for the operator keys, held keys and dealer seeds, the ideal
phase by name bounds the hit probability on live hidden names. -/
theorem prEvent_idealHit_le_keysNamed {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (v : KeyName C → Seed)
    (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
      (C.Pair → Seed))
    (dealer seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C))
    (hzero : placeMap p v names zeroSeed = zeroSeed)
    (hkeys : (fun i => (keys i).map (relabelKeys (placeMap p v names))) = y.1.2.1)
    (hheld : (fun i => (held i).map (relabelKeys (placeMap p v names))) = dealtOf D y)
    (hdealer : (fun T => placeMap p v names (dealer T)) =
      gameSeeds D (committed y.1.2.2 (dealtOf D y)))
    (hseeds : (fun T => placeMap p v names (seeds T)) = gameSeeds D (committed y.1.2.2 y.1.2.1))
    (hnames : ∀ n, Hidden D n → n ∈ names)
    (hval : ∀ n, Hidden D n → LiveName D (committed y.1.2.2 y.1.2.1) n →
      v n = agreeVal D (committed y.1.2.2 y.1.2.1) n)
    (s : KeyState C) (b : Bool) :
    Pr{let w ← (simulateQ (hitImpl aes
        (fun n => Hidden D n ∧ LiveName D (committed y.1.2.2 y.1.2.1) n)
        (agreeVal D (committed y.1.2.2 y.1.2.1)))
        (idealMainPhase aes K F mode sessions D A y)).run (s, b)}[w.2.2 = true] ≤
      Pr{let w ← (simulateQ (hitImpl aes (· ∈ names) v) (simulateQ (namedImpl keyCell v)
        (idealKeysNamedPhase aes D names p K F mode sessions A y.1.1 dealer seeds keys
          held y.1.2.2))).run (s, b)}[w.2.2 = true] := by
  rw [idealMainPhase_eq_keysNamed aes D names p K F mode sessions A v y dealer seeds
    keys held hzero hkeys hheld hdealer hseeds]
  exact prEvent_hitImpl_mono aes (fun n hn => ⟨hnames n hn.1, hval n hn.1 hn.2⟩) _ s b b id

end ThresholdLeanXmss.Mpc

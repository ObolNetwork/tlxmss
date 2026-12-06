module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.NaturalExec

/-!
# The pieces of the ceremony games under the map of the local calls

The vote of a tree, the clear evaluation, the programs of a ceremony, the seed generation and one
ceremony request commute with the map of the local calls by `impl`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}
  {P : Type}

variable (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
  (hash : Hash C (OracleComp (unifSpec + hs)))

/-- Projection to the signing hash commutes with changing the local handler. -/
theorem mapDkgHash_toHash :
    (mapDkgHash (simulateQ impl) hash).toHash = mapHash (simulateQ impl) hash.toHash := rfl

/-- The vote of a family commutes with the map of the local calls. -/
theorem MpcFamily.simulateQ_runVote (F : MpcFamily C) (publicParam : PublicParam)
    (tree : F.Request) (t : F.Out) :
    simulateQ impl (F.runVote hash publicParam tree t) =
      F.runVote (mapDkgHash (simulateQ impl) hash) publicParam tree t :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => by cases q <;> rfl) _

section Clear

variable (tsig : Tsig.Hash C (OracleComp (unifSpec + hs)))

/-- Handling the calls of a clear evaluation gives clear evaluation with the mapped signing
hash. -/
theorem simulateQ_programClear (seeds : C.Term → Seed) (p : Program P) (pub : P) :
    simulateQ impl (p.clear tsig seeds pub) = p.clear (mapHash (simulateQ impl) tsig) seeds pub :=
  simulateQ_clearFrom impl tsig seeds none p _

/-- The clear evaluation of a family commutes with the map of its calls. -/
private theorem MpcFamily.simulateQ_evaluate (F : MpcFamily C) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (request : F.Request) :
    simulateQ impl (F.evaluate tsig publicParam seeds request) =
      F.evaluate (mapHash (simulateQ impl) tsig) publicParam seeds request := by
  unfold MpcFamily.evaluate
  rw [simulateQ_map, simulateQ_programClear]

variable {F : MpcFamily C} in
/-- The monitor of the wrong trees commutes with the map of its calls. -/
theorem simulateQ_wrongOutput (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C))
    (tree : F.Request) (outputs : C.Party → Option F.Out) :
    simulateQ impl (wrongOutput tsig D keys tree outputs) =
      wrongOutput (mapHash (simulateQ impl) tsig) D keys tree outputs := by
  simp only [wrongOutput, simulateQ_bind, simulateQ_pure, F.simulateQ_evaluate]

end Clear

/-- A list of programs of the operators, each with its local calls by `impl`. -/
def mapParties {α : Type} (parties : C.Party → PartyM hs C E RealSpec α) :
    C.Party → PartyM hs' C E RealSpec α :=
  fun i => mapParty impl (parties i)

/-- The local handler maps each operator program separately. -/
theorem mapParties_def {α : Type} (parties : C.Party → PartyM hs C E RealSpec α) :
    mapParties impl parties = fun i => mapParty impl (parties i) := rfl

private theorem publicRoles_honest {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    (publicRoles (hs := hs)).honest oa = oa := rfl

/-- The public adversary role runs the given oracle computation directly. -/
theorem publicRoles_adversary {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    (publicRoles (hs := hs)).adversary oa = oa := rfl

section Parties

variable [Field E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)

/-- Changing the local handler of a real ceremony operator changes only its hash implementation.
-/
theorem mapParty_sessionParty (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C))
    (tree : F.Request) :
    mapParty impl (sessionParty F hash K mode session i keys tree) =
      sessionParty F (mapDkgHash (simulateQ impl) hash) K mode session i keys tree := by
  cases keys with
  | none => exact mapParty_failure impl
  | some keys =>
    unfold sessionParty
    exact mapParty_programParty impl hash K _ _ _ _ _ _ _

/-- Changing the local handler of an emulated operator preserves its coalition and shifts. -/
theorem mapParty_emulatedSessionParty (D : Coalition C) (shifts : List (List Bit)) (session : ℕ)
    (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : F.Request) :
    mapParty impl (emulatedSessionParty F hash K mode D shifts session i keys tree) =
      emulatedSessionParty F (mapDkgHash (simulateQ impl) hash) K mode D shifts session
        i keys tree := by
  cases keys with
  | none => exact mapParty_failure impl
  | some keys =>
    unfold emulatedSessionParty
    exact mapParty_programParty impl hash K _ _ _ _ _ _ _

/-- The dealer's setup and the operator programs it returns commute with a change of local
handler. -/
theorem simulateQ_dealerSessionParties (D : Coalition C) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : F.Request) :
    mapParties impl <$> simulateQ impl
        (dealerSessionParties F hash K mode D dealer seeds keys session tree) =
      dealerSessionParties F (mapDkgHash (simulateQ impl) hash) K mode D dealer seeds
        keys session tree := by
  simp only [dealerSessionParties, simulatedSessionParties, simulateQ_bind, simulateQ_pure,
    map_bind, map_pure, mapDkgHash_toHash, F.simulateQ_evaluate,
    simulateQ_programClear, mapParties_def, mapParty_emulatedSessionParty]

end Parties

/-- The seed generation and its vote commute with the map of the local calls, when `impl` fixes
the coins. -/
theorem simulateQ_seedPhase (coins : ∀ n, impl (.inl n) = query (spec := unifSpec + hs') (.inl n))
    (D : Coalition C) (A : NetAdversary hs C E) :
    simulateQ impl (seedPhase hash D A) = seedPhase (mapDkgHash (simulateQ impl) hash) D
      (NetAdversary.mapImpl impl A) := by
  unfold seedPhase
  simp only [simulateQ_bind, simulateQ_executePhase_mapImpl, mapParty_seedGen impl hash coins,
    simulateQ_voteRound_mapImpl, simulateQ_pure]
  refine bind_congr fun state => bind_congr fun r => ?_
  have e : (fun j => Option.map (simulateQ impl)
      (Option.map (fun k => hash.voteSeed k.publicParam) (r.2 j))) =
      fun j => Option.map (fun k => (mapDkgHash (simulateQ impl) hash).voteSeed k.publicParam)
        (r.2 j) := funext fun j => by cases r.2 j <;> rfl
  rw [e]

/-- A program on a state over the coins and the hash calls, with its calls by `impl`. -/
def mapState {σ α : Type} (x : StateT σ (OracleComp (unifSpec + hs)) α) :
    StateT σ (OracleComp (unifSpec + hs')) α :=
  StateT.mk fun s => simulateQ impl (x.run s)

private theorem mapState_pure {σ α : Type} (a : α) :
    mapState (σ := σ) impl (pure a) = pure a := by
  apply StateT.ext
  intro s
  simp [mapState]

private theorem mapState_bind {σ α β : Type} (x : StateT σ (OracleComp (unifSpec + hs)) α)
    (f : α → StateT σ (OracleComp (unifSpec + hs)) β) :
    mapState impl (x >>= f) = mapState impl x >>= fun a => mapState impl (f a) := by
  apply StateT.ext
  intro s
  simp [mapState]

private theorem mapState_get {σ : Type} :
    mapState impl (get : StateT σ (OracleComp (unifSpec + hs)) σ) = get := by
  apply StateT.ext
  intro s
  simp [mapState]

private theorem mapState_lift {σ α : Type} (oa : OracleComp (unifSpec + hs) α) :
    mapState (σ := σ) impl (StateT.lift oa) = StateT.lift (simulateQ impl oa) := by
  apply StateT.ext
  intro s
  simp [mapState]

private theorem mapState_modify {σ : Type} (f : σ → σ) :
    mapState impl (modify f : StateT σ (OracleComp (unifSpec + hs)) PUnit) = modify f := by
  apply StateT.ext
  intro s
  simp [mapState]

/-- Adversaries with equal start and round computations give equal seed phases. -/
theorem seedPhase_net {S : Type} (D : Coalition C) (start start' : OracleComp (unifSpec + hs) S)
    (round round' : S → (C.Party → C.Party → Option (Msg E)) →
      OracleComp (unifSpec + hs) (S × (C.Party → C.Party → Option (Msg E))))
    (hstart : start = start') (hround : round = round') :
    seedPhase hash D (⟨S, start, round⟩ : NetAdversary hs C E) = seedPhase hash D ⟨S, start', round'⟩ := by
  subst hstart hround
  rfl

section Request

variable (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

variable {F} in
private theorem option_map_genVote (keys : Option (Tsig.Keys C)) (tree : F.Request) (output : Option F.Out) :
    (output.bind fun t => keys.map fun k => F.runVote hash k.publicParam tree t).map (simulateQ impl) =
      output.bind fun t => keys.map fun k =>
        F.runVote (mapDkgHash (simulateQ impl) hash) k.publicParam tree t := by
  cases output <;> cases keys <;> simp [F.simulateQ_runVote]

/-- One ceremony request commutes with the map of the local calls, for each program and each
monitor. -/
theorem mapState_sessionRequest {α : Type} (A : NetAdversary hs C E) (tree : F.Request) :
    mapState impl (sessionRequest (α := α) publicRoles hash mode D sessions program
        monitor A tree) =
      sessionRequest publicRoles (mapDkgHash (simulateQ impl) hash) mode D sessions
        (fun session tree => mapParties impl <$> simulateQ impl (program session tree))
        (fun keys tree outputs => simulateQ impl (monitor keys tree outputs)) (NetAdversary.mapImpl impl A)
        tree := by
  apply StateT.ext
  intro s
  simp only [mapState, sessionRequest, StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [publicRoles_honest, StateT.run_bind, StateT.run_lift,
      StateT.run_set, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind,
      bind_map_left, simulateQ_executePhase_mapImpl, simulateQ_voteRound_mapImpl, option_map_genVote]
    rfl
  · simp

/-- A ceremony request reads the network adversary only through its fields. -/
theorem run_sessionRequest_net {α S : Type} (start start' : OracleComp (unifSpec + hs) S)
    (round round' : S → (C.Party → C.Party → Option (Msg E)) →
      OracleComp (unifSpec + hs) (S × (C.Party → C.Party → Option (Msg E))))
    (hstart : start = start') (hround : round = round') (tree : F.Request) (s : SessionState F S α) :
    (sessionRequest publicRoles hash mode D sessions program monitor
        ⟨S, start, round⟩ tree).run s =
      (sessionRequest publicRoles hash mode D sessions program monitor
        ⟨S, start', round'⟩ tree).run s := by
  subst hstart hround
  rfl

/-- One ceremony request with the delivery of the tree of the dealer commutes with the map of the
local calls, for each program and each monitor. -/
theorem mapState_deliveredRequest {α : Type} (A : NetAdversary hs C E) (tree : F.Request) :
    mapState impl (deliveredRequest (α := α) publicRoles hash mode D sessions program
        monitor A tree) =
      deliveredRequest publicRoles (mapDkgHash (simulateQ impl) hash) mode D sessions
        (fun session tree => mapParties impl <$> simulateQ impl (program session tree))
        (fun keys tree outputs => simulateQ impl (monitor keys tree outputs)) (NetAdversary.mapImpl impl A)
        tree := by
  simp only [deliveredRequest, mapState_bind, mapState_get, mapState_sessionRequest,
    apply_ite (mapState impl), mapState_lift, publicRoles_honest, mapDkgHash_toHash,
    F.simulateQ_evaluate, mapState_modify, mapState_pure]

/-- A delivered ceremony request reads the network adversary only through its fields. -/
theorem run_deliveredRequest_net {α S : Type} (start start' : OracleComp (unifSpec + hs) S)
    (round round' : S → (C.Party → C.Party → Option (Msg E)) →
      OracleComp (unifSpec + hs) (S × (C.Party → C.Party → Option (Msg E))))
    (hstart : start = start') (hround : round = round') (tree : F.Request) (s : SessionState F S α) :
    (deliveredRequest publicRoles hash mode D sessions program monitor
        ⟨S, start, round⟩ tree).run s =
      (deliveredRequest publicRoles hash mode D sessions program monitor
        ⟨S, start', round'⟩ tree).run s := by
  subst hstart hround
  rfl

end Request

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitRelabel

/-!
# Relabeling held keys

When the monitor reads no seed, relabeling the held keys in a ceremony request changes the
auxiliary answers by the same key map.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- A map of the state commutes with a run when it commutes with each step. -/
theorem run_simulateQ_mapState {κ : Type} {spec : OracleSpec κ} {m : Type → Type} [Monad m]
    [LawfulMonad m] {S : Type} (impl impl' : QueryImpl spec (StateT S m)) (f : S → S)
    (h : ∀ t s, (impl t).run (f s) = Prod.map id f <$> (impl' t).run s) {α : Type}
    (oa : OracleComp spec α) (s : S) :
    (simulateQ impl oa).run (f s) = Prod.map id f <$> (simulateQ impl' oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, h, bind_map_left, map_bind, Prod.map_fst, id_eq, Prod.map_snd]
    exact congrArg _ (funext fun z => ih z.1 z.2)

variable {F : MpcFamily C} in
/-- The held state after the map `σ` of each held key. -/
def relabelHeld (σ : Seed → Seed) (held : SessionHeld F) : SessionHeld F :=
  ⟨fun i => (held.keys i).map (relabelKeys σ), held.kept⟩

variable {F : MpcFamily C} in
/-- The map of the held keys keeps the public part of the held state. -/
theorem public_relabelHeld (σ : Seed → Seed) (held : SessionHeld F) :
    (relabelHeld σ held).public = held.public := by
  simp only [SessionHeld.public, relabelHeld, Option.map_map]
  rfl

variable {F : MpcFamily C} in
/-- The key calls on the keys after `σ` are the key calls with the hash calls after `σ`. -/
theorem keyImpl_relabelHeld (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (σ : Seed → Seed)
    (held : SessionHeld F) : keyImpl hash (relabelHeld σ held) = keyImpl (relabelTsig σ hash) held := by
  funext t
  rcases t with t | ⟨i, T, x⟩ | ⟨i, j, x, message, J⟩
  · rfl
  all_goals cases h : held.keys i <;> simp [keyImpl, relabelHeld, h, relabelTsig, relabelKeys]

variable {F : MpcFamily C} in
/-- The oracle `Aux` with the answer `answer`. -/
@[reducible] def MpcAux.withAnswer (X : MpcAux hs F)
    (answer : SessionHeld F → X.State → (x : X.Query) → OracleComp (unifSpec + hs) (X.spec x × X.State)) :
    MpcAux hs F :=
  { X with answer := answer }

variable {F : MpcFamily C} in
/-- The adversary with the answer `answer` of `Aux`. -/
@[reducible] def MpcAdversary.withAnswer {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (answer : SessionHeld F → X.State → (x : X.Query) → OracleComp (unifSpec + hs) (X.spec x × X.State)) :
    MpcAdversary hs F E (X.withAnswer answer) :=
  ⟨A.net, A.main⟩

variable {F : MpcFamily C} in
/-- The oracle `Aux` on the held keys after `σ`. -/
@[reducible] def MpcAux.relabel (σ : Seed → Seed) (X : MpcAux hs F) : MpcAux hs F :=
  X.withAnswer fun held => X.answer (relabelHeld σ held)

variable {F : MpcFamily C} in
/-- The adversary with the oracle `Aux` on the held keys after `σ`. -/
@[reducible] def MpcAdversary.relabel {X : MpcAux hs F} (σ : Seed → Seed)
    (A : MpcAdversary hs F E X) : MpcAdversary hs F E (X.relabel σ) :=
  A.withAnswer _

variable {F : MpcFamily C} in
/-- The state of the ceremony game after the map `σ` of each held key and with the flag `c`. -/
def relabelCState {S α : Type} (σ : Seed → Seed) (c : Bool) (s : SessionState F S α) :
    SessionState F S α :=
  { s with held := relabelHeld σ s.held, flag := s.flag || c }

section Game

variable {m : Type → Type} [Monad m] [LawfulMonad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- A ceremony request on the held keys after `σ` is the request on the held keys, when the monitor
reads no seed. -/
theorem sessionRequest_relabelCState (σ : Seed → Seed) (c : Bool)
    (hmonitor : ∀ keys, monitor (fun i => (keys i).map (relabelKeys σ)) = monitor keys) {α : Type}
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F A.State α) :
    (sessionRequest Ro hash mode D sessions program monitor A tree).run
        (relabelCState σ c s) =
      Prod.map id (relabelCState σ c) <$>
        (sessionRequest Ro hash mode D sessions program monitor A tree).run s := by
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
keys after `σ`, when the monitor reads no seed. -/
theorem mpcImpl_relabelCState (σ : Seed → Seed) (c : Bool)
    (hmonitor : ∀ keys, monitor (fun i => (keys i).map (relabelKeys σ)) = monitor keys)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X) (t)
    (s : SessionState F A.net.State X.State) :
    (mpcImpl Ro hash mode D sessions program monitor A t).run
        (relabelCState σ c s) =
      Prod.map id (relabelCState σ c) <$>
        (mpcImpl Ro hash mode D sessions program monitor (A.relabel σ) t).run
          s := by
  rcases t with t | (tree | x) | (_ | state)
  · simp [mpcImpl, relabelCState]
  · exact sessionRequest_relabelCState Ro hash F mode D sessions program monitor σ c
      hmonitor A.net tree s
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

end Game

end ThresholdLeanXmss.Mpc

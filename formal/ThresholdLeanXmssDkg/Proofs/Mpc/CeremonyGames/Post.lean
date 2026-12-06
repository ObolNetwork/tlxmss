module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Ideal

/-!
# The oracles of `main` with a step after each ceremony

`postImpl` runs a step `post` after each ceremony below the limit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

section Post

variable {m : Type → Type} [Monad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- One ceremony of `tree`, and after a ceremony below the limit the step `post` on the state
before the ceremony, the tree and the kept outputs. -/
def postRequest {α : Type} (A : NetAdversary hs C E)
    (post : SessionState F A.State α → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.State α) m (C.Party → Option F.Out)) (tree : F.Request) :
    StateT (SessionState F A.State α) m (C.Party → Option F.Out) := do
  let s ← get
  let kept ← sessionRequest Ro hash mode D sessions program monitor A tree
  if s.held.kept.length < sessions then post s tree kept else pure kept

/-- The oracles of `main` with the step `post` after each ceremony below the limit. -/
def postImpl {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) m (C.Party → Option F.Out)) :
    QueryImpl ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State))
        (StateT (SessionState F A.net.State X.State) m) := fun t =>
  match t with
  | .inr (.inl (.inl tree)) =>
      postRequest Ro hash F mode D sessions program monitor A.net post tree
  | t => mpcImpl Ro hash mode D sessions program monitor A t

variable {F} in
/-- **Delivery step.** Each honest operator that keeps an output receives the clear tree on the
held seeds. -/
def deliverPost {σ α : Type} (s : SessionState F σ α) (tree : F.Request)
    (kept : C.Party → Option F.Out) :
    StateT (SessionState F σ α) m (C.Party → Option F.Out) := do
  let reference ← StateT.lift (Ro.honest
    (F.evaluate hash.toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree))
  let delivered := deliverOutput D reference kept
  modify fun s' => { s' with held := ⟨s'.held.keys, (tree, delivered) :: s'.held.kept.tail⟩ }
  pure delivered

/-- `deliveredImpl` is `postImpl` with the step of the delivery. -/
theorem deliveredImpl_eq_postImpl {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    deliveredImpl Ro hash mode D sessions program monitor A =
      postImpl Ro hash F mode D sessions program monitor A (deliverPost Ro hash D) := by
  funext t
  rcases t with t | ((tree | x) | t) <;> rfl

end Post

/-! ## The games with a step after each ceremony -/

section Games

variable (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)

/-- `shadowRunFrom` with the step `post` after each ceremony below the limit. -/
def postShadowRunFrom {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) (OracleComp (unifSpec + hs))
        (C.Party → Option F.Out))
    (phase : OracleComp (unifSpec + hs) (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool))
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → F.Request →
      OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) := do
  let (state, keys, ok) ← phase
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let shadow : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (hiddenKeys D fresh pairs i)
  (simulateQ (postImpl publicRoles hash F mode D sessions
    (program (gameSeeds D (committed ok keys)) (gameSeeds D (committed ok shadow))
      (committed ok shadow))
    noMonitor A post) A.main).run (seedGenState D state keys ok X.init)

/-- `dealtRunFrom` with the step `post` after each ceremony below the limit. -/
def postDealtRunFrom {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) (OracleComp (unifSpec + hs))
        (C.Party → Option F.Out))
    (phase : OracleComp (unifSpec + hs) (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool))
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → F.Request →
      OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) := do
  let (state, keys, ok) ← phase
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let dealt : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (hiddenKeys D fresh pairs i)
  (simulateQ (postImpl publicRoles hash F mode D sessions
    (program (gameSeeds D (committed ok dealt)) (gameSeeds D (committed ok keys))
      (committed ok keys))
    noMonitor A post) A.main).run (seedGenState D state dealt ok X.init)

/-- The common rest of the two runs with the step `post` after a phase and two draws. -/
def postSwapRest {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) (OracleComp (unifSpec + hs))
        (C.Party → Option F.Out))
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → F.Request →
      OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (heldSeeds : C.Term → Seed) (heldPairs : C.Pair → Seed) (otherSeeds : C.Term → Seed)
    (otherPairs : C.Pair → Seed) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) :=
  let held : C.Party → Option (Tsig.Keys C) := fun i =>
    (z.2.1 i).map (hiddenKeys D heldSeeds heldPairs i)
  let other : C.Party → Option (Tsig.Keys C) := fun i =>
    (z.2.1 i).map (hiddenKeys D otherSeeds otherPairs i)
  (simulateQ (postImpl publicRoles hash F mode D sessions
    (program (gameSeeds D (committed z.2.2 held)) (gameSeeds D (committed z.2.2 other))
      (committed z.2.2 other))
    noMonitor A post) A.main).run (seedGenState D z.1 held z.2.2 X.init)

/-- `postShadowRunFrom` after a phase is the phase and then the run after its result. -/
theorem postShadowRunFrom_eq_bind {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) (OracleComp (unifSpec + hs))
        (C.Party → Option F.Out))
    (phase : OracleComp (unifSpec + hs) (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool))
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → F.Request →
      OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    postShadowRunFrom hash F mode D sessions A post phase program =
      phase >>= fun z =>
        postShadowRunFrom hash F mode D sessions A post (pure z) program := by
  simp only [postShadowRunFrom, pure_bind]

/-- `postDealtRunFrom` after a phase is the phase and then the run after its result. -/
theorem postDealtRunFrom_eq_bind {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) (OracleComp (unifSpec + hs))
        (C.Party → Option F.Out))
    (phase : OracleComp (unifSpec + hs) (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool))
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → F.Request →
      OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    postDealtRunFrom hash F mode D sessions A post phase program =
      phase >>= fun z =>
        postDealtRunFrom hash F mode D sessions A post (pure z) program := by
  simp only [postDealtRunFrom, pure_bind]

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The run of the ceremony game with the real runs and the step `post` after each ceremony. -/
def postGameRun {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.net.State X.State → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.net.State X.State) (OracleComp (unifSpec + hs))
        (C.Party → Option F.Out)) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) := do
  let (state, keys, ok) ← seedPhase hash D A.net
  (simulateQ (postImpl publicRoles hash F mode D sessions
    (localSessionParties fun session i => sessionParty F hash K mode session i
      (committed ok keys i))
    noMonitor A post) A.main).run (seedGenState D state keys ok X.init)

/-- The delivered game with the real runs is the game with the step of the delivery. -/
theorem mpcDeliveredGame_eq_postGameRun {X : MpcAux hs F}
    (A : MpcAdversary hs F E X) :
    mpcDeliveredGame F hash K mode D sessions A =
      (·.1) <$> postGameRun hash F mode D sessions K A (deliverPost publicRoles hash D) := by
  simp only [mpcDeliveredGame, postGameRun, deliveredImpl_eq_postImpl, map_bind]

end Games

end ThresholdLeanXmss.Mpc

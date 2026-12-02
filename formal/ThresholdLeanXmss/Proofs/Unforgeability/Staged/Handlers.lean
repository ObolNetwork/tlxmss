module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Scheme

/-!
# Proofs: two matched handlers of the staged signer

A lazy handler searches at the request that needs the result, as `answerA` does.
An eager handler searches at the binding of the message, and keeps the result.
Both have the public replies and the failures of `answerA`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4)

/-- The result of the search, the randomizer and the codeword of the first accepted trial. -/
abbrev Found := Randomizer × Vector (Fin CHAIN_LENGTH) V

variable {m : Type → Type} [Monad m] (H : Array UInt64 → m Lanes4)

/-- The search of `sign` in `Internal.signWithTrials`, with `P` of the secret key. -/
def signSearch (st : StateA) (leafIndex : LeafIndex) (message : Message) : m (Option Found) := do
  let base ← randomizerBase st.secretKey.publicParam (st.key.prf H) .bottom
    (UInt32.ofNat leafIndex.toNat) message.toArray
  Internal.findCodeword H st.secretKey.publicParam .bottom (UInt32.ofNat leafIndex.toNat)
    message.toArray base 0 MAX_RANDOMIZER_TRIALS

/-- The steps of `Internal.signWithTrials` after its search, from the result of a search. -/
def signFrom (st : StateA) (leafIndex : LeafIndex) :
    Option Found → m (Except XmssError Signature × SecretKey)
  | none => pure (.error (.noAdmissibleEncoding .bottom leafIndex.toNat), st.secretKey)
  | some (randomizer, x) => do
      let starts ← chainStarts st.secretKey.publicParam (st.key.prf H) .bottom
        (UInt32.ofNat leafIndex.toNat)
      let chainValues ← ofFnInOrder V fun i =>
        chain H st.secretKey.publicParam .bottom (UInt32.ofNat leafIndex.toNat) i 0 x[i] (by simp)
          starts[i]
      let (t, secretKey) ← Internal.fetchTreeWith H (st.key.prf H) st.secretKey
        (bottomTree leafIndex) (hashTrials H)
      let bottom : LayerSignature :=
        { randomizer, chainValues, path := t.tree.path LAYER_HEIGHT leafIndex.toNat }
      match t.top with
      | .ok top => pure (.ok { leafIndex, bottom, top }, secretKey)
      | .error err => pure (.error err, secretKey)

/-! ## The lazy handler -/

/-- The lazy handler. `sign` runs its search, then the rest of the signer on its result. -/
def answerLazy (st : StateA) : RequestA → m (Option AnswerA × StateA)
  | .sign leafIndex message =>
      if st.refuses leafIndex message then pure (none, st) else do
        let found ← signSearch H st leafIndex message
        let (result, secretKey) ← signFrom H st leafIndex found
        pure (result.toOption.map .signature, { st.bind leafIndex message with secretKey })
  | request => answerA H st request

/-- `sign` of `Internal.signWithTrials` is its search, then the rest of the signer. -/
theorem signWithTrials_eq_signFrom [LawfulMonad m] (st : StateA) (leafIndex : LeafIndex)
    (message : Message) :
    Internal.signWithTrials H (st.key.prf H) st.secretKey leafIndex message (hashTrials H) =
      signSearch H st leafIndex message >>= signFrom H st leafIndex := by
  simp only [Internal.signWithTrials, Internal.otsSignTrials, signSearch, bind_assoc]
  refine bind_congr fun base => bind_congr fun found => ?_
  rcases found with _ | ⟨randomizer, x⟩
  · simp [signFrom]
  · simp only [signFrom, bind_assoc, pure_bind]
    rfl

/-- The lazy handler is `answerA`, an equality of computations on each state and request. -/
theorem answerLazy_eq_answerA [LawfulMonad m] (st : StateA) (request : RequestA) :
    answerLazy H st request = answerA H st request := by
  cases request with
  | sign leafIndex message =>
      simp only [answerLazy, answerA, signWithTrials_eq_signFrom, bind_assoc]
  | _ => rfl

/-! ## The eager handler -/

/-- The state of the eager handler is the state of `answerA` with the kept result of each binding.

The kept result of a leaf index has a meaning only once its message is bound. -/
structure StateE extends StateA where
  found : LeafIndex → Option Found

/-- The binding of a message with a given search, which runs only for a new binding. -/
def StateE.bindWith {n : Type → Type} [Monad n]
    (bindSearch : StateA → LeafIndex → Message → n (Option Found)) (st : StateE)
    (leafIndex : LeafIndex) (message : Message) : n StateE :=
  if st.bound leafIndex = some message then pure st else do
    let found ← bindSearch st.toStateA leafIndex message
    pure ⟨st.toStateA.bind leafIndex message, Function.update st.found leafIndex found⟩

/-- The eager handler, with the hash `Hn` and the search `bindSearch` at each new binding.

`tree` is the `tree` of `answerA`. -/
def answerEagerWith {n : Type → Type} [Monad n] (Hn : Array UInt64 → n Lanes4)
    (bindSearch : StateA → LeafIndex → Message → n (Option Found)) (st : StateE) :
    RequestA → n (Option AnswerA × StateE)
  | .tree b => do
      let (answer, next) ← answerA Hn st.toStateA (.tree b)
      pure (answer, { st with toStateA := next })
  | .opening leafIndex message =>
      if st.refuses leafIndex message then pure (none, st) else do
        let next ← st.bindWith bindSearch leafIndex message
        pure (some (.opening leafIndex (st.key.seed .bottom leafIndex)), next)
  | .find leafIndex message =>
      if st.bound leafIndex ≠ some message then pure (none, st)
      else pure ((st.found leafIndex).map fun result => .found result.1 result.2, st)
  | .sign leafIndex message =>
      if st.refuses leafIndex message then pure (none, st) else do
        let next ← st.bindWith bindSearch leafIndex message
        let (result, secretKey) ← signFrom Hn next.toStateA leafIndex (next.found leafIndex)
        pure (result.toOption.map .signature, { next with secretKey })

/-- The eager handler. Its search at the binding is the search of `find`. -/
def answerEager (st : StateE) (request : RequestA) : m (Option AnswerA × StateE) :=
  answerEagerWith H (search H) st request

/-- The eager handler answers `find` from the kept result, with no hash call. -/
theorem answerEager_find (st : StateE) (leafIndex : LeafIndex) (message : Message) :
    answerEager H st (.find leafIndex message) =
      pure (if st.bound leafIndex ≠ some message then none
        else (st.found leafIndex).map fun result => .found result.1 result.2, st) := by
  simp only [answerEager, answerEagerWith]
  split_ifs <;> rfl

/-- A new binding runs the search of `find` once and keeps its result. -/
theorem bindWith_search_new [LawfulMonad m] (st : StateE) (leafIndex : LeafIndex)
    (message : Message) (h : st.bound leafIndex ≠ some message) :
    st.bindWith (search H) leafIndex message =
      (fun found => (⟨st.toStateA.bind leafIndex message,
        Function.update st.found leafIndex found⟩ : StateE)) <$>
          search H st.toStateA leafIndex message := by
  simp only [StateE.bindWith, h, ite_false, map_eq_bind_pure_comp]
  rfl

/-! ## The two schemes and their games -/

/-- The key generation of the eager handler is the one of `schemeA`, with no kept result. -/
def keyGenE : OracleComp (unifSpec + XmssSecurity.HashSpec) (PublicKeyA × StateE) :=
  (fun keys => (keys.1, { toStateA := keys.2, found := fun _ => none })) <$> schemeA.keyGen

/-- The staged scheme with the lazy handler. -/
def schemeLazy :
    SufCma.Scheme XmssSecurity.HashSpec RequestA Message PublicKeyA StateA AnswerA :=
  { schemeA with sign := fun st request => liftM (answerLazy Unforgeability.H st request) }

/-- The staged scheme with the eager handler. -/
def schemeEager :
    SufCma.Scheme XmssSecurity.HashSpec RequestA Message PublicKeyA StateE AnswerA :=
  { schemeA with
    keyGen := keyGenE
    sign := fun st request => liftM (answerEager Unforgeability.H st request) }

/-- The lazy scheme is `schemeA`. -/
theorem schemeLazy_eq : schemeLazy = schemeA := by
  simp only [schemeLazy, answerLazy_eq_answerA]
  rfl

/-- The adversary with its oracles, from a secret key, as in `SufCma.gameAfterKeys`.

It returns the output of the adversary and the log of its requests, and drops the final key. -/
def runWithSigner {σ α : Type}
    (scheme : SufCma.Scheme XmssSecurity.HashSpec RequestA Message PublicKeyA σ AnswerA)
    (main : OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (st : σ) :
    OracleComp (unifSpec + XmssSecurity.HashSpec)
      (α × QueryLog (SufCma.SigningSpec RequestA AnswerA)) :=
  (fun x => (x.1.1, x.2)) <$> ((simulateQ (QueryImpl.ofLift (unifSpec + XmssSecurity.HashSpec)
      (StateT σ (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA))
        (OracleComp (unifSpec + XmssSecurity.HashSpec)))) + SufCma.signingOracle scheme)
      main).run st).run

/-- The run of a game makes the keys, runs the adversary, then runs a check on the public key. -/
def gameRun {σ α β : Type}
    (scheme : SufCma.Scheme XmssSecurity.HashSpec RequestA Message PublicKeyA σ AnswerA)
    (main : PublicKeyA →
      OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × QueryLog (SufCma.SigningSpec RequestA AnswerA) →
      OracleComp (unifSpec + XmssSecurity.HashSpec) β) :
    ProbComp β :=
  SufCma.runIn (SufCma.randomOracleModel XmssSecurity.HashSpec)
    (scheme.keyGen >>= fun keys => runWithSigner scheme (main keys.1) keys.2 >>= post keys.1)

/-- The lazy and the eager games have one law, for each adaptive adversary.

The adversary returns any output, so it can return each reply and the count of its own calls.
The check `post` runs after it on the same random oracle, so it reads freshness and the rule of use.
The final cache and the final secret key are private, and the law drops them. -/
def LazyEagerGamesAgree : Prop :=
  ∀ {α β : Type}
    (main : PublicKeyA →
      OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × QueryLog (SufCma.SigningSpec RequestA AnswerA) →
      OracleComp (unifSpec + XmssSecurity.HashSpec) β),
    gameRun schemeLazy main post =ᵈ gameRun schemeEager main post

/-- The game of a scheme is its run with the check of the forgery. -/
theorem game_eq_gameRun {σ : Type}
    (scheme : SufCma.Scheme XmssSecurity.HashSpec RequestA Message PublicKeyA σ AnswerA)
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA) :
    SufCma.runIn (SufCma.randomOracleModel XmssSecurity.HashSpec) (SufCma.game scheme adversary) =
      gameRun scheme adversary.main fun pk y => SufCma.checkForgery scheme pk y := by
  simp only [gameRun, SufCma.game, SufCma.gameAfterKeys, runWithSigner, bind_map_left]

/-- With one law of the games, the two schemes have one advantage against each adversary. -/
theorem advantage_eq_of_lazyEagerGamesAgree (h : LazyEagerGamesAgree)
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA) :
    SufCma.advantage schemeEager (SufCma.randomOracleModel XmssSecurity.HashSpec) adversary =
      SufCma.advantage schemeA (SufCma.randomOracleModel XmssSecurity.HashSpec) adversary := by
  have hcheck : (fun pk y => SufCma.checkForgery schemeEager pk y) =
      fun pk y => SufCma.checkForgery schemeLazy pk y := rfl
  unfold SufCma.advantage
  rw [game_eq_gameRun, game_eq_gameRun, hcheck, ← schemeLazy_eq]
  exact ((h adversary.main _).prEvent_eq _).symm

/-- With one law of the games, the claim of the eager scheme is `StronglyUnforgeableA`. -/
theorem stronglyUnforgeable_eager_iff (h : LazyEagerGamesAgree) (slack bits : ℕ) :
    SufCma.StronglyUnforgeable schemeEager (SufCma.randomOracleModel XmssSecurity.HashSpec)
        maxRequestsA slack bits ↔ StronglyUnforgeableA slack bits := by
  unfold StronglyUnforgeableA SufCma.StronglyUnforgeable
  simp only [advantage_eq_of_lazyEagerGamesAgree h]

end LeanXmssStaged

module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Complete
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Dealer
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Ideal
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Run
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Vote

/-!
# Tree generation as an MPC program family

Each public parameter and tree select a program. Its games, vote, public openings and errors
specialize the corresponding family definitions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The trees as a finite type -/

/-- A tree is the top tree or a bottom tree. -/
def treeEquiv : Tree ≃ Option (Fin (2 ^ LAYER_HEIGHT)) where
  toFun
    | .top => none
    | .bottom b => some b
  invFun
    | none => .top
    | some b => .bottom b
  left_inv t := by cases t <;> rfl
  right_inv o := by cases o <;> rfl

/-- The top tree and the bottom tree indices enumerate all tree choices. -/
instance : Fintype Tree := Fintype.ofEquiv _ treeEquiv.symm

/-- A supremum over a product does not change under an equivalence of the second factor. -/
private theorem sup_univ_prod_equiv {α β β' M : Type} [Fintype α] [Fintype β] [Fintype β']
    [SemilatticeSup M] [OrderBot M] (e : β' ≃ β) (f : α × β → M) :
    Finset.univ.sup f = Finset.univ.sup fun x : α × β' => f (x.1, e x.2) := by
  rw [← Finset.univ_map_equiv_to_embedding ((Equiv.refl α).prodCongr e), Finset.sup_map]
  rfl

/-! ## The family of the DKG -/

section TreeGen

variable (C) (circuits : TreeGeneration.RowCircuits) (size : ℕ) (bounded : TreeGeneration.RowCircuitsBounded circuits)

/-- **The tree generation family** selects the full program for a public parameter and a tree,
together with its output, session and vote. -/
@[reducible] def treeGenProgram : MpcFamily C where
  Request := Tree
  Pub := TreeGeneration.GenPub
  Out := TreeGeneration.GenTree
  program publicParam tree := TreeGeneration.treeGen (C := C) circuits size publicParam tree (2 ^ LAYER_HEIGHT)
  start := ⟨[], none⟩
  output pub := pub.output.getD (TreeGeneration.genOpened 0 [])
  session := sessionOf
  vote := TreeGeneration.genVote (voteHash (C := C))
  leak := TreeGeneration.genLeak size
  proper publicParam tree :=
    ⟨TreeGeneration.treeGen_static circuits size publicParam tree _,
      TreeGeneration.treeGen_wellFormed circuits (fun p k => (bounded p k).1) size publicParam tree _,
      TreeGeneration.treeGen_publicLast circuits size publicParam tree _,
      TreeGeneration.treeGen_labels_lt circuits size publicParam tree _ (fun p k => (bounded p k).1)
        (by simp [LAYER_HEIGHT]) (2 ^ 32) (2 ^ 32) (fun k => (bounded publicParam k).2.1)
        (fun k => (bounded publicParam k).2.2) le_rfl le_rfl⟩
  session_injective h := TreeGeneration.sessionOf_injective h

/-- The vote of the family of the tree generation with the hash calls `hash` is `genVote`. -/
theorem treeGenProgram_runVote {ι : Type} {hs : OracleSpec ι}
    (hash : Hash C (OracleComp (unifSpec + hs))) (publicParam : PublicParam) (tree : Tree)
    (t : TreeGeneration.GenTree) :
    (treeGenProgram C circuits size bounded).runVote hash publicParam tree t =
      TreeGeneration.genVote hash publicParam tree t := by
  have hl : ∀ x, simulateQ (voteCallImpl hash) ((voteHash (C := C)).lanes x) = hash.lanes x :=
    fun x => simulateQ_spec_query _ _
  have hv : ∀ leaves root, simulateQ (voteCallImpl hash) ((voteHash (C := C)).voteTop leaves root) =
      hash.voteTop leaves root := fun _ _ => simulateQ_spec_query _ _
  unfold MpcFamily.runVote
  cases tree with
  | top =>
    rw [show (treeGenProgram C circuits size bounded).vote publicParam .top t =
      TreeGeneration.genVote (voteHash (C := C)) publicParam .top t from rfl, TreeGeneration.genVote,
      TreeGeneration.genVote, simulateQ_bind]
    simp only [topLeaves, TreeGeneration.map_ofFnInOrder (simulateQ_isMonadHom _), otsLeafHash,
      TreeGeneration.map_th (simulateQ_isMonadHom _), hl, hv]
  | bottom b => exact simulateQ_spec_query _ _

end TreeGen

section Errors

variable (circuits : TreeGeneration.RowCircuits) (settings : Settings)
  (bounded : TreeGeneration.RowCircuitsBounded circuits)

/-- The fuel of the family is the fuel of the DKG game. -/
private theorem treeGenProgram_fuel :
    (treeGenProgram C circuits settings.batchSize bounded).fuel settings.mode =
      TreeGeneration.baseTreeFuel C circuits settings := by
  unfold MpcFamily.fuel TreeGeneration.baseTreeFuel
  refine (sup_univ_prod_equiv (β := Tree) treeEquiv.symm _).trans
    (Finset.sup_congr rfl fun x _ => ?_)
  rcases x with ⟨p, _ | b⟩ <;> rfl

/-- The budget of the family is the budget of the DKG game. -/
private theorem treeGenProgram_rounds (ceremonies : ℕ) :
    mpcRounds (treeGenProgram C circuits settings.batchSize bounded) settings.mode ceremonies =
      TreeGeneration.ceremonyRounds C circuits settings ceremonies := by
  unfold mpcRounds TreeGeneration.ceremonyRounds
  rw [treeGenProgram_fuel]

/-- The batches of the family are the batches of the DKG game. -/
private theorem treeGenProgram_batches :
    (treeGenProgram C circuits settings.batchSize bounded).batches =
      Finset.univ.sup fun x => (TreeGeneration.genProgram C circuits settings x).batches := by
  unfold MpcFamily.batches
  refine (sup_univ_prod_equiv (β := Tree) treeEquiv.symm _).trans
    (Finset.sup_congr rfl fun x _ => ?_)
  rcases x with ⟨p, _ | b⟩ <;> rfl

variable (E) [Field E] [Fintype E]

omit [Field E] in
/-- The emulation error of the family is the emulation error of `treeGen`. -/
private theorem treeGenProgram_emulationError :
    (treeGenProgram C circuits settings.batchSize bounded).emulationError E =
      TreeGeneration.treeGenEmulationError C E circuits settings := by
  unfold MpcFamily.emulationError TreeGeneration.treeGenEmulationError
  refine (sup_univ_prod_equiv (β := Tree) treeEquiv.symm _).trans
    (Finset.sup_congr rfl fun x _ => ?_)
  rcases x with ⟨p, _ | b⟩ <;> rfl

omit [Field E] in
private theorem treeGenProgram_emulationError_eq (ceremonies q : ℕ) :
    mpcEmulationError (treeGenProgram C circuits settings.batchSize bounded) E ceremonies q =
      TreeGeneration.ceremonyEmulationError C E circuits settings ceremonies q := by
  unfold mpcEmulationError mpcRunsError TreeGeneration.ceremonyEmulationError TreeGeneration.ceremonyRunsError
    seedSwapError
  rw [treeGenProgram_emulationError]

omit [Field E] in
/-- The family correctness error specializes to the ceremony correctness error. -/
theorem treeGenProgram_correctnessError_eq (ceremonies q : ℕ) :
    mpcCorrectnessError (treeGenProgram C circuits settings.batchSize bounded) E ceremonies q =
      TreeGeneration.ceremonyCorrectnessError C E circuits settings ceremonies q := by
  unfold mpcCorrectnessError mpcCopyError TreeGeneration.ceremonyCorrectnessError
    TreeGeneration.ceremonyCopyError TreeGeneration.ceremonyBatches
  rw [treeGenProgram_emulationError, treeGenProgram_batches]

/-- The family security error specializes to the error for the ideal ceremony game. -/
theorem treeGenProgram_securityError_eq (ceremonies q : ℕ) :
    mpcSecurityError (treeGenProgram C circuits settings.batchSize bounded) E ceremonies q =
      TreeGeneration.ceremonyIdealError C E circuits settings ceremonies q := by
  unfold mpcSecurityError TreeGeneration.ceremonyIdealError
  rw [treeGenProgram_emulationError_eq, treeGenProgram_correctnessError_eq]

omit [Field E] in
/-- The family completeness error specializes to the honest ceremony abort error for the chosen
tree. -/
theorem treeGenProgram_completenessError_eq (tree : Tree) :
    mpcCompletenessError (treeGenProgram C circuits settings.batchSize bounded) E tree =
      TreeGeneration.ceremonyAbortError C E circuits settings tree := rfl

end Errors

/-! ## The games of the family are the DKG games -/

section Games

variable {circuits : TreeGeneration.RowCircuits} {size : ℕ} {bounded : TreeGeneration.RowCircuitsBounded circuits}

/-- The held state of the DKG game as the held state of the family. -/
def _root_.ThresholdLeanXmss.Dkg.TreeGeneration.Held.toSession (held : TreeGeneration.Held C) :
    SessionHeld (treeGenProgram C circuits size bounded) := ⟨held.keys, held.kept⟩

/-- The oracle `Aux` of the DKG game as an oracle of the family. -/
@[reducible] def _root_.ThresholdLeanXmss.Dkg.TreeGeneration.AuxOracle.toMpc (X : TreeGeneration.AuxOracle hs C) :
    MpcAux hs (treeGenProgram C circuits size bounded) :=
  ⟨X.Query, X.spec, X.State, X.init, fun held => X.answer ⟨held.keys, held.kept⟩⟩

/-- The adversary of the DKG game as an adversary of the family. -/
@[reducible] def _root_.ThresholdLeanXmss.Dkg.TreeGeneration.CeremonyAdversary.toMpc {X : TreeGeneration.AuxOracle hs C}
    (A : TreeGeneration.CeremonyAdversary hs C E X) :
    MpcAdversary hs (treeGenProgram C circuits size bounded) E
      (X.toMpc (circuits := circuits) (size := size) (bounded := bounded)) :=
  ⟨A.net, A.main⟩

/-- The state of the DKG game as the state of the game of the family. -/
def _root_.ThresholdLeanXmss.Dkg.TreeGeneration.CeremonyState.toSession {σ α : Type} (s : TreeGeneration.CeremonyState C σ α) :
    SessionState (treeGenProgram C circuits size bounded) σ α :=
  ⟨s.adversary, s.held.toSession, s.flag, s.aux⟩

/-- The lift of an adversary of the DKG game commutes with the translation. -/
theorem _root_.ThresholdLeanXmss.Dkg.TreeGeneration.CeremonyAdversary.liftStreams_toMpc {X : TreeGeneration.AuxOracle hs C} (A : TreeGeneration.CeremonyAdversary hs C E X) :
    (A.liftStreams.toMpc : MpcAdversary _ (treeGenProgram C circuits size bounded) E _) =
      A.toMpc.liftStreams := by
  unfold TreeGeneration.CeremonyAdversary.liftStreams MpcAdversary.liftStreams
    TreeGeneration.CeremonyAdversary.toMpc
  congr 1
  dsimp only
  congr 1
  funext t
  rcases t with (n | x) | t <;> rfl

variable (circuits) (bounded)

/-- An operator of the family is an operator of the DKG ceremony. -/
private theorem sessionParty_treeGenProgram [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (settings : Settings)
    (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C)) :
    sessionParty (treeGenProgram C circuits settings.batchSize bounded) hash K settings.mode session
        i keys =
      TreeGeneration.ceremonyParty hash K circuits settings session i keys := by
  funext (tree : Tree)
  cases keys with
  | none => rfl
  | some keys =>
    simp only [sessionParty, TreeGeneration.ceremonyParty]
    rw [TreeGeneration.treeGen_party]
    simp only [Program.party, Function.comp_apply, map_eq_bind_pure_comp]
    rfl

variable (settings : Settings)

/-- One session of the family is one ceremony of the DKG game, on the states. -/
theorem sessionRequest_run_toSession {m : Type → Type} [Monad m] [LawfulMonad m] (Ro : Roles hs m)
    (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (ceremonies : ℕ)
    (program : ℕ → Tree → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec TreeGeneration.GenTree))
    (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option TreeGeneration.GenTree) →
      OracleComp (unifSpec + hs) Bool)
    {α : Type} (net : NetAdversary hs C E) (tree : Tree) (s : TreeGeneration.CeremonyState C net.State α) :
    Prod.map id TreeGeneration.CeremonyState.toSession <$>
        (TreeGeneration.ceremonyRequest Ro hash circuits settings D ceremonies program monitor net
          tree).run s =
      (sessionRequest (F := treeGenProgram C circuits settings.batchSize bounded) Ro hash
        settings.mode D ceremonies program monitor net tree).run s.toSession := by
    unfold TreeGeneration.ceremonyRequest sessionRequest
    rw [treeGenProgram_fuel]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with h₁ h₂ h₂
    · simp [TreeGeneration.CeremonyState.toSession, TreeGeneration.Held.toSession, StateT.run_bind,
        StateT.run_lift, map_bind, treeGenProgram_runVote]
      rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · simp [TreeGeneration.CeremonyState.toSession, TreeGeneration.Held.toSession]

/-- Each oracle of `main` in the game of the family is the oracle of the DKG game, on the states. -/
theorem mpcImpl_toSession {m : Type → Type} [Monad m] [LawfulMonad m] (Ro : Roles hs m)
    (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (ceremonies : ℕ)
    (program : ℕ → Tree → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec TreeGeneration.GenTree))
    (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option TreeGeneration.GenTree) →
      OracleComp (unifSpec + hs) Bool)
    {X : TreeGeneration.AuxOracle hs C} (A : TreeGeneration.CeremonyAdversary hs C E X) (t) (s) :
    Prod.map id TreeGeneration.CeremonyState.toSession <$>
        (TreeGeneration.ceremonyImpl Ro hash circuits settings D ceremonies program monitor A t).run s =
      (mpcImpl (F := treeGenProgram C circuits settings.batchSize bounded) Ro hash settings.mode D
        ceremonies program monitor A.toMpc t).run s.toSession := by
  match t with
  | .inl t =>
    simp only [TreeGeneration.ceremonyImpl, mpcImpl, StateT.run_lift, map_bind, map_pure]
    rfl
  | .inr (.inl (.inl tree)) =>
    exact sessionRequest_run_toSession circuits bounded settings Ro hash D ceremonies program monitor
      A.net tree s
  | .inr (.inl (.inr x)) =>
    show Prod.map id TreeGeneration.CeremonyState.toSession <$> (TreeGeneration.auxRequest Ro X x).run s =
      (mpcAuxRequest (F := treeGenProgram C circuits settings.batchSize bounded) Ro X.toMpc x).run
        s.toSession
    unfold TreeGeneration.auxRequest mpcAuxRequest
    simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
      StateT.run_set, StateT.run_pure, map_bind, map_pure]
    rfl
  | .inr (.inr .read) =>
    show Prod.map id TreeGeneration.CeremonyState.toSession <$>
        ((·.adversary) <$> (get : StateT (TreeGeneration.CeremonyState C A.net.State X.State) m _)).run s =
      ((·.adversary) <$> (get : StateT (SessionState (treeGenProgram C circuits settings.batchSize
        bounded) A.net.State X.State) m _)).run s.toSession
    simp only [StateT.run_map, StateT.run_get, map_pure]
    rfl
  | .inr (.inr (.write state)) =>
    show Prod.map id TreeGeneration.CeremonyState.toSession <$>
        (modify fun s' => { s' with adversary := state } :
          StateT (TreeGeneration.CeremonyState C A.net.State X.State) m _).run s =
      (modify fun s' => { s' with adversary := state } : StateT (SessionState
        (treeGenProgram C circuits settings.batchSize bounded) A.net.State X.State) m _).run
        s.toSession
    simp only [StateT.run_modify, map_pure]
    rfl

/-- An emulated operator of the family is an emulated operator of the DKG ceremony. -/
theorem emulatedSessionParty_treeGenProgram [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (D : Coalition C)
    (shifts : List (List Bit)) (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C))
    (tree : Tree) :
    emulatedSessionParty (treeGenProgram C circuits settings.batchSize bounded) hash K settings.mode
        D shifts session i keys tree =
      TreeGeneration.emulatedCeremonyParty hash K circuits settings D shifts session i keys tree := by
  cases keys with
  | none => rfl
  | some keys =>
    simp only [emulatedSessionParty, TreeGeneration.emulatedCeremonyParty]
    rw [TreeGeneration.treeGen_party]
    simp only [Program.party, Function.comp_apply, map_eq_bind_pure_comp]
    rfl

/-- The run of `main` in the game of the family is the run of `main` in the DKG game, for the
same programs of the sessions. -/
private theorem run_mpcImpl_toSession [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + hs)))
    (D : Coalition C) (ceremonies : ℕ)
    (program : ℕ → Tree → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec TreeGeneration.GenTree))
    {X : TreeGeneration.AuxOracle hs C} (A : TreeGeneration.CeremonyAdversary hs C E X)
    (s : TreeGeneration.CeremonyState C A.net.State X.State) :
    Prod.fst <$> (simulateQ (mpcImpl (F := treeGenProgram C circuits settings.batchSize bounded)
        publicRoles hash settings.mode D ceremonies program noMonitor A.toMpc) A.main).run
          s.toSession =
      Prod.fst <$> (simulateQ (TreeGeneration.ceremonyImpl publicRoles hash circuits settings D ceremonies
        program TreeGeneration.noBaseMonitor.tree A) A.main).run s := by
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ TreeGeneration.CeremonyState.toSession
    (mpcImpl_toSession circuits bounded settings publicRoles hash D ceremonies program
      TreeGeneration.noBaseMonitor.tree A) A.main s
  have h' := congrArg (fun x => Prod.fst <$> x) h
  simp only [Functor.map_map] at h'
  exact h'.symm

/-- The game of the family with the real runs is the DKG game with the real runs. -/
theorem mpcGame_treeGenProgram [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + hs)))
    (K : Constants C E) (D : Coalition C) (ceremonies : ℕ) {X : TreeGeneration.AuxOracle hs C}
    (A : TreeGeneration.CeremonyAdversary hs C E X) :
    mpcGame (treeGenProgram C circuits settings.batchSize bounded) hash K settings.mode D ceremonies
        A.toMpc =
      TreeGeneration.ceremonyGame hash K circuits settings D ceremonies A := by
  unfold mpcGame mpcGameRun TreeGeneration.ceremonyGame TreeGeneration.ceremonyGameRun
  simp only [map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨state, keys, ok⟩
  simp only [sessionParty_treeGenProgram]
  exact run_mpcImpl_toSession circuits bounded settings hash D ceremonies _ A
    (TreeGeneration.ceremonySeedState D state keys ok X.init)

/-- The budget of an adversary in the game of the family is its budget in the DKG game. -/
theorem treeGenProgram_hashBounded {X : TreeGeneration.AuxOracle hs C}
    (A : TreeGeneration.CeremonyAdversary hs C E X) (ceremonies q : ℕ) :
    TreeGeneration.CeremonyHashBounded circuits settings ceremonies A q ↔
      MpcHashBounded (F := treeGenProgram C circuits settings.batchSize bounded) settings.mode
        ceremonies A.toMpc q := by
  have hq : IsMpcAuxQuery hs (treeGenProgram C circuits settings.batchSize bounded) X.toMpc
      A.net.State = TreeGeneration.IsAuxQuery hs C X A.net.State := by
    funext t
    rcases t with (_ | _) | ((_ | _) | _) <;> rfl
  have hm : IsMpcMainHash hs (treeGenProgram C circuits settings.batchSize bounded) X.toMpc
      A.net.State = TreeGeneration.IsMainHash hs C X A.net.State := by
    funext t
    rcases t with (_ | _) | ((_ | _) | _) <;> rfl
  unfold TreeGeneration.CeremonyHashBounded MpcHashBounded
  rw [treeGenProgram_rounds]
  simp only [TreeGeneration.CeremonyAdversary.toMpc]
  rw [hm, hq]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h held => h ⟨held.keys, held.kept⟩,
        fun h held => h ⟨held.keys, held.kept⟩⟩))))

/-- The clear evaluation of the family of the tree generation is the clear evaluation of
`treeGen`. -/
private theorem treeGenProgram_clearFrom (circuits : TreeGeneration.RowCircuits) (size : ℕ)
    (bounded : TreeGeneration.RowCircuitsBounded circuits) {ι : Type} {hs : OracleSpec ι}
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) (publicParam : PublicParam) (tree : Tree)
    (st : ClearState TreeGeneration.GenPub) :
    ((treeGenProgram C circuits size bounded).program publicParam tree).clearFrom hash seeds second st =
      (TreeGeneration.treeGen (C := C) circuits size publicParam tree (2 ^ LAYER_HEIGHT)).clearFrom hash seeds
        second st := rfl

/-- The tree generation vote uses only the real hash and clear evaluation returns an output. -/
theorem treeGenProgram_separated (circuits : TreeGeneration.RowCircuits) (size : ℕ)
    (bounded : TreeGeneration.RowCircuitsBounded circuits) :
    (treeGenProgram C circuits size bounded).Separated where
  vote_seedGenFree aes D publicParam tree t := by
    rw [treeGenProgram_runVote]
    exact TreeGeneration.genVote_seedGenFree aes D publicParam tree t
  vote_copyFree aes D publicParam tree t := by
    rw [treeGenProgram_runVote]
    exact TreeGeneration.genVote_copyFree aes D publicParam tree t
  clearFrom_not_failed hash seeds second publicParam tree st hst := by
    -- The rewrite keeps the register type out of the kernel check of the support.
    rw [treeGenProgram_clearFrom]
    intro failed hfailed
    simp only [support_map, Set.mem_image] at hfailed
    obtain ⟨cs, hcs, rfl⟩ := hfailed
    exact TreeGeneration.treeGen_clearFrom_not_failed hash seeds second circuits size publicParam tree _ st hst
      cs hcs

/-- The game of a fault of the family is the DKG game with the monitor `wrongOutput`, whose
reference is the clear evaluation in the place of `dealerTree`. -/
theorem mpcFaultGame_treeGenProgram [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (D : Coalition C)
    (ceremonies : ℕ) {X : TreeGeneration.AuxOracle hs C} (A : TreeGeneration.CeremonyAdversary hs C E X) :
    mpcFaultGame (treeGenProgram C circuits settings.batchSize bounded) hash K settings.mode D
        ceremonies A.toMpc =
      (·.2.flag) <$> TreeGeneration.ceremonyGameRun hash K circuits settings D ceremonies A
        (wrongOutput (F := treeGenProgram C circuits settings.batchSize bounded) hash.toHash D) := by
  unfold mpcFaultGame mpcGameRun TreeGeneration.ceremonyGameRun
  simp only [map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨state, keys, ok⟩
  simp only [sessionParty_treeGenProgram]
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ TreeGeneration.CeremonyState.toSession
    (mpcImpl_toSession circuits bounded settings publicRoles hash D ceremonies
      (TreeGeneration.localParties fun session i =>
        TreeGeneration.ceremonyParty hash K circuits settings session i (committed ok keys i))
      (wrongOutput (F := treeGenProgram C circuits settings.batchSize bounded) hash.toHash D) A)
    A.main (TreeGeneration.ceremonySeedState D state keys ok X.init)
  have h' := congrArg (fun x => (·.2.flag) <$> x) h
  simp only [Functor.map_map] at h'
  exact h'.symm

section Facts

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes)
  (Th : HashInput → HashOutput) (K : Constants C E) (ceremonies : ℕ)

/-- The monitor with the clear evaluation and the monitor `wrongTree` with `dealerTree` give one
probability of a fault, in the world with the hidden streams. -/
def TreeGenFaultGamesAgree : Prop :=
  ∀ (D : Coalition C) (X : TreeGeneration.AuxOracle HashSpec C)
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X),
    streamAccepts (TreeGeneration.baseCache Th) ((·.2.flag) <$> TreeGeneration.ceremonyGameRun
        (hiddenHash (romHash C aes) D) K circuits settings D ceremonies A.liftStreams
        (wrongOutput (F := treeGenProgram C circuits settings.batchSize bounded)
          (hiddenHash (romHash C aes) D).toHash D)) =
      streamAccepts (TreeGeneration.baseCache Th) (TreeGeneration.ceremonyTreeGame
        (hiddenHash (romHash C aes) D) K circuits settings D ceremonies A.liftStreams)

/-- The ideal process of the family and the ideal process of the DKG, with `dealerTree` as the
reference and the input of the simulator, have one probability of acceptance. -/
def TreeGenIdealGamesAgree : Prop :=
  ∀ (D : Coalition C) (X : TreeGeneration.AuxOracle HashSpec C)
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X),
    streamAccepts (TreeGeneration.baseCache Th) (mpcIdealGame
        (treeGenProgram C circuits settings.batchSize bounded) (hiddenHash (romHash C aes) D) K
        settings.mode D ceremonies A.toMpc.liftStreams) =
      streamAccepts (TreeGeneration.baseCache Th) (TreeGeneration.idealCeremonyGame
        (hiddenHash (romHash C aes) D) K circuits settings D ceremonies A.liftStreams)

/-- Each opened value of `treeGen` is the leak of its output, for each fixed hash that agrees with
`Th` on the table. -/
def TreeGenOpensOutput : Prop :=
  TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th) → 0 < settings.batchSize →
    (treeGenProgram C circuits settings.batchSize bounded).OpensOutput Th

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The opened circuit values are exactly the public openings that the dealer's output tree
determines. -/
theorem treeGenProgram_opensOutput : TreeGenOpensOutput (C := C) circuits bounded settings Th := by
  intro hcomp hsize hash hagree publicParam seeds tree
  have hcomp' : TreeGeneration.RowCircuitsCompute circuits hash :=
    hcomp.of_agree fun x hx => hagree x (Th (EthLib.Cryptography.Hash.Keccak.lanesBytes x))
      (by simp [TreeGeneration.baseCache, hx])
  have hopen := TreeGeneration.treeGen_clear_openings (hs := HashSpec) (hash := hash) (seeds := seeds)
    (second := none) circuits settings.batchSize publicParam tree (2 ^ LAYER_HEIGHT)
  have hdealer := TreeGeneration.treeGen_clear_dealer (hs := HashSpec) hash seeds none circuits hcomp'
    settings.batchSize hsize publicParam tree
  have hleak := TreeGeneration.genLeak_dealerTree (hash := hash) (seeds := seeds) circuits hcomp'
    settings.batchSize publicParam tree
  have eLeft := congrArg (fun x => (List.map (·.1)) <$> x) hopen
  have eRight := congrArg
    (fun x => (fun r : Bool × Option TreeGeneration.GenTree =>
      TreeGeneration.genLeak settings.batchSize (r.2.getD (TreeGeneration.genOpened 0 []))) <$> x) hdealer
  simp only [Functor.map_map, map_pure] at eLeft eRight
  simp only [Program.clear, treeGenProgram]
  rw [eLeft, eRight, Option.getD_some, hleak, List.map_map]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- The honest run of the family is the honest run of the DKG ceremony. -/
theorem honestSession_treeGenProgram (hash : Hash C (OracleComp (unifSpec + hs))) (tree : Tree) :
    honestSession (treeGenProgram C circuits settings.batchSize bounded) hash K settings.mode tree =
      TreeGeneration.honestCeremony hash K circuits settings tree := by
  unfold honestSession TreeGeneration.honestCeremony
  refine bind_congr fun r => ?_
  rcases r with ⟨state, keys, ok⟩
  simp only [sessionParty_treeGenProgram]
  rw [show seedGenState noCoalition state keys ok () =
      (TreeGeneration.ceremonySeedState noCoalition state keys ok () :
        TreeGeneration.CeremonyState C (honestNet : NetAdversary hs C E).State Unit).toSession from rfl,
    ← sessionRequest_run_toSession, bind_map_left]
  rfl

end Facts

end Games

end ThresholdLeanXmss.Dkg

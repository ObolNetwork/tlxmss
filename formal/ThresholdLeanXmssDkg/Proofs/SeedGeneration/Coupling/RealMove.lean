module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RealTop

/-!
# The emulated setup of `dkgReductionTop` runs first

The emulated setup of `dkgReductionTop` makes no request to the operators and reads only the
parameter and the keys of the coalition.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- The run of a lifted computation of the random oracle in the game keeps the state and writes
no log. -/
theorem run_game_liftM {α : Type} (x : OracleComp (unifSpec + HashSpec) α)
    (st : Tsig.SignerState C) :
    ((liftM x : GameM HashSpec C α).run st).run = (fun a => ((a, st), [])) <$> x := by
  simp [StateT.run_monadLift]

/-- **A step of the game that keeps the state and writes no log moves out of the game.** -/
private theorem accepts_game_moveOut {α β γ : Type} (cache : HashSpec.QueryCache)
    (g : GameM HashSpec C β) (m : GameM HashSpec C α) (x : OracleComp (unifSpec + HashSpec) α)
    (hm : ∀ st, (m.run st).run = (fun a => ((a, st), [])) <$> x)
    (k : α → β → GameM HashSpec C γ) (st : Tsig.SignerState C)
    (rest : (γ × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C) →
      OracleComp (unifSpec + HashSpec) Bool) :
    accepts cache ((((g >>= fun b => m >>= fun a => k a b).run st).run) >>= rest) =
      accepts cache (x >>= fun a => (((g >>= fun b => k a b).run st).run) >>= rest) := by
  simp only [StateT.run_bind, WriterT.run_bind', hm, bind_assoc, bind_map_left, map_bind,
    List.nil_append]
  exact accepts_bind_swap cache _ _ _

/-- A step of the game that keeps the state, writes no log and reads neither draw runs before
the two draws. -/
private theorem accepts_moveOut_two {τ₁ τ₂ α β γ δ : Type} (cache : HashSpec.QueryCache)
    (A₁ : OracleComp (unifSpec + HashSpec) τ₁) (A₂ : τ₁ → OracleComp (unifSpec + HashSpec) τ₂)
    (x : OracleComp (unifSpec + HashSpec) α) (G₁ : τ₁ → τ₂ → GameM HashSpec C δ)
    (G₂ : τ₁ → τ₂ → GameM HashSpec C β) (m : τ₁ → τ₂ → GameM HashSpec C α)
    (hm : ∀ a b st, ((m a b).run st).run = (fun z => ((z, st), [])) <$> x)
    (k : τ₁ → τ₂ → β → α → GameM HashSpec C γ) (st : τ₁ → Tsig.SignerState C)
    (rest : τ₁ → τ₂ → (γ × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C) →
      OracleComp (unifSpec + HashSpec) Bool) :
    accepts cache (A₁ >>= fun a => A₂ a >>= fun b =>
        (((G₁ a b >>= fun _ => G₂ a b >>= fun c => m a b >>= fun z => k a b c z).run (st a)).run)
          >>= rest a b) =
      accepts cache (x >>= fun z => A₁ >>= fun a => A₂ a >>= fun b =>
        (((G₁ a b >>= fun _ => G₂ a b >>= fun c => k a b c z).run (st a)).run) >>= rest a b) := by
  have hstep : ∀ a b cache', accepts cache'
      ((((G₁ a b >>= fun _ => G₂ a b >>= fun c => m a b >>= fun z => k a b c z).run (st a)).run)
        >>= rest a b) =
      accepts cache' (x >>= fun z =>
        (((G₁ a b >>= fun _ => G₂ a b >>= fun c => k a b c z).run (st a)).run) >>= rest a b) := by
    intro a b cache'
    have h := accepts_game_moveOut cache' (G₁ a b >>= fun _ => G₂ a b) (m a b) x (hm a b)
      (fun z c => k a b c z) (st a) (rest a b)
    simpa only [bind_assoc] using h
  rw [accepts_bind_eq_of_eq cache A₁ _ _ fun a cache' =>
    accepts_bind_eq_of_eq cache' (A₂ a) _ _ fun b cache'' => hstep a b cache'']
  rw [accepts_bind_eq_of_eq cache A₁ _ _ fun a cache' => accepts_bind_swap cache' (A₂ a) x _]
  exact accepts_bind_swap cache A₁ x _

/-- Two continuations with ordered `accepts` at each output and each cache give ordered `accepts`. -/
private theorem accepts_bind_le_of_le {α : Type} (cache : HashSpec.QueryCache)
    (pre : OracleComp (unifSpec + HashSpec) α) (k₁ k₂ : α → OracleComp (unifSpec + HashSpec) Bool)
    (h : ∀ x cache, accepts cache (k₁ x) ≤ accepts cache (k₂ x)) :
    accepts cache (pre >>= k₁) ≤ accepts cache (pre >>= k₂) := by
  have hfin : ∀ {γ : Type} (mx : ProbComp γ) (q : γ → Prop), Pr{let x ← mx}[q x] ≠ ⊤ := fun mx q =>
    ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)
  have hk : ∀ z : α × HashSpec.QueryCache,
      Pr{let b ← (simulateQ HashSpec.romImpl (k₁ z.1)).run' z.2}[b = true] ≤
        Pr{let b ← (simulateQ HashSpec.romImpl (k₂ z.1)).run' z.2}[b = true] := fun z =>
    (ENNReal.toReal_le_toReal (hfin _ _) (hfin _ _)).1 (h z.1 z.2)
  unfold accepts
  refine ENNReal.toReal_mono (hfin _ _) ?_
  rw [runIn_lazyFrom_bind, runIn_lazyFrom_bind, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  exact tsum_le_tsum fun z => mul_le_mul' le_rfl (hk z)

/-- A test that gives `false` in one branch accepts at most as often as its other branch. -/
private theorem accepts_ite_false_le (cache : HashSpec.QueryCache) (p : Prop) [Decidable p]
    (X : OracleComp (unifSpec + HashSpec) Bool) :
    accepts cache (if p then X else pure false) ≤ accepts cache X := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, le_refl]
  · simp only [hp, ↓reduceIte]
    unfold accepts
    rw [runIn_lazyFrom_eq]
    simp only [simulateQ_pure, StateT.run'_pure', prEvent_pure, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg

/-- A computation whose continuation accepts as a constant accepts as the constant. -/
theorem accepts_bind_pure_eq {α : Type} (cache : HashSpec.QueryCache)
    (pre : OracleComp (unifSpec + HashSpec) α) (k : α → OracleComp (unifSpec + HashSpec) Bool)
    (b : Bool) (h : ∀ x cache, accepts cache (k x) = accepts cache (pure b)) :
    accepts cache (pre >>= k) = accepts cache (pure b) := by
  rw [accepts_bind_eq_of_eq cache pre k (fun _ => pure b) h]
  unfold accepts
  rw [runIn_lazyFrom_bind]
  simp only [runIn_lazyFrom_eq, simulateQ_pure, StateT.run'_pure']
  exact congrArg ENNReal.toReal
    ((EvalDistEq.bind_const _ (pure b : ProbComp Bool)).prEvent_eq (· = true))

/-- A computation and a Boolean of its output accept as the probability of the event. -/
private theorem accepts_bind_pure_decide {α : Type} (cache : HashSpec.QueryCache)
    (pre : OracleComp (unifSpec + HashSpec) α) (P : α → Prop) :
    accepts cache (pre >>= fun x => pure (decide (P x))) =
      (Pr{let x ← runIn (lazyFrom cache) pre}[P x]).toReal := by
  have h := accepts_map_eq cache (fun x => decide (P x)) pre
  rw [map_eq_bind_pure_comp] at h
  simpa only [Function.comp_def, decide_eq_true_eq] using h

/-- **A step of the game that keeps the state and writes no log, with a constant output after it,
moves out of the game under two draws.** -/
theorem accepts_moveOut_const {τ₁ τ₂ α β γ δ : Type} (cache : HashSpec.QueryCache)
    (A₁ : OracleComp (unifSpec + HashSpec) τ₁) (A₂ : τ₁ → OracleComp (unifSpec + HashSpec) τ₂)
    (x : OracleComp (unifSpec + HashSpec) α) (G₁ : τ₁ → τ₂ → GameM HashSpec C δ)
    (G₂ : τ₁ → τ₂ → GameM HashSpec C β) (m : τ₁ → τ₂ → GameM HashSpec C α)
    (hm : ∀ a b st, ((m a b).run st).run = (fun z => ((z, st), [])) <$> x)
    (k : τ₁ → τ₂ → β → α → GameM HashSpec C γ) (f : α → Bool) (st : τ₁ → Tsig.SignerState C) :
    accepts cache (A₁ >>= fun a => A₂ a >>= fun b =>
        (((G₁ a b >>= fun _ => G₂ a b >>= fun c => m a b >>= fun z =>
          (fun _ => f z) <$> k a b c z).run (st a)).run) >>= fun r => pure r.1.1) =
      accepts cache (x >>= fun z => pure (f z)) := by
  rw [accepts_moveOut_two cache A₁ A₂ x G₁ G₂ m hm (fun a b c z => (fun _ => f z) <$> k a b c z) st
    (fun _ _ r => pure r.1.1)]
  refine accepts_bind_eq_of_eq cache x _ _ fun z cache' => ?_
  refine accepts_bind_pure_eq cache' A₁ _ _ fun a cache'' => ?_
  refine accepts_bind_pure_eq cache'' (A₂ a) _ _ fun b cache''' => ?_
  have hmap : (G₁ a b >>= fun _ => G₂ a b >>= fun c => (fun _ => f z) <$> k a b c z) =
      (fun _ => f z) <$> (G₁ a b >>= fun _ => G₂ a b >>= fun c => k a b c z) := by
    simp only [map_bind]
  rw [hmap, StateT.run_map, WriterT.run_map, bind_map_left]
  exact accepts_bind_pure_eq cache''' _ _ _ fun _ _ => rfl

/-- The tree requests of `treePhase` as requests of a forger with top sessions. -/
def treeQuery : OracleComp (TopForgerSpec C) (Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) := do
  let trees ← (List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b =>
    (liftM ((TopForgerSpec C).query (.inr (.inl (.tree b)))) :
      OracleComp (TopForgerSpec C) (Option (Tsig.BottomTree × Digest)))
  pure fun b => trees.getD b.val none

/-- A list of lifted steps keeps the state. -/
private theorem run_mapM_stateLift {σ β γ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (q : β → m γ) (l : List β) (s : σ) :
    (l.mapM fun b => (StateT.lift (q b) : StateT σ m γ)).run s = (fun r => (r, s)) <$> l.mapM q := by
  induction l with
  | nil => simp
  | cons b l ih => simp [List.mapM_cons, ih, map_bind]

/-- `simulateQ` of a list of steps is the list of the simulated steps. -/
private theorem simulateQ_mapM {κ ι β γ : Type} {spec : OracleSpec κ} {spec' : OracleSpec ι}
    (impl : QueryImpl spec (OracleComp spec')) (q : β → OracleComp spec γ) (l : List β) :
    simulateQ impl (l.mapM q) = l.mapM fun b => simulateQ impl (q b) := by
  induction l with
  | nil => simp
  | cons b l ih => simp [List.mapM_cons, ih]

/-- `treePhase` keeps the table of the forger. -/
theorem run_liftTable_treePhase_query (t : TableState C) :
    (liftTable (treePhase (C := C))).run t = (fun b => (b, t)) <$> treeQuery := by
  have h := run_mapM_stateLift (σ := TableState C) (fun b : Fin (2 ^ LAYER_HEIGHT) =>
    (liftM ((ForgerSpec C).query (.inr (.tree b))) :
      OracleComp (ForgerSpec C) (Option (Tsig.BottomTree × Digest)))) (List.finRange _) t
  unfold liftTable treePhase treeQuery operatorCall
  rw [StateT.run_mk, StateT.run_bind]
  erw [h]
  rw [bind_map_left, simulateQ_bind, simulateQ_mapM]
  simp only [map_eq_bind_pure_comp, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  congr 1

/-- The handler of the forgery game on a computation of the coins and the byte oracle beside the
operators keeps the state and writes no log. -/
theorem run_simulateQ_game_setupLeft {α : Type}
    (impl : QueryImpl (Tsig.OperatorSpec C + TopSessionSpec C) (GameM HashSpec C))
    (y : OracleComp (unifSpec + HashSpec) α) (st : Tsig.SignerState C) :
    ((simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) + impl)
      (simulateQ (setupLeft (X := Tsig.OperatorSpec C + TopSessionSpec C)) y)).run st).run =
      (fun a => ((a, st), [])) <$> y := by
  induction y using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, setupLeft, StateT.run_bind,
      WriterT.run_bind']
    have h0 : ((QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) + impl) (Sum.inl t) :
        GameM HashSpec C _) = liftM ((unifSpec + HashSpec).query t) := rfl
    rw [h0]
    erw [run_game_liftM]
    simp [ih]
    rfl

section Forger

variable [Field E] [Algebra Bit E] (aes : Aes) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The emulated setup starts the adversary, generates seeds and votes on `param`. -/
def setupCore (w : ForgerWorld HashSpec C) (D : Coalition C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) :
    SetupM C (A.State × (C.Party → Option (Tsig.Keys C)) × Bool) := do
  let state ← w.roles.adversary A.start
  let (state, keys) ← seedGenEmulation w D param coalition A state
  let (state, ok) ← voteRound w.roles D A state fun i =>
    (keys i).map fun _ => (w.emulatedHash D).voteSeed param
  pure (state, keys, ok)

omit [Field E] [Algebra Bit E] in
private theorem forgerSetupTop_eq (w : ForgerWorld HashSpec C) (D : Coalition C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    forgerSetupTop w D A pub bottom =
      (fun z => ((⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩ : Dealt C),
        gameSeeds D (committed z.2.2 z.2.1), committed z.2.2 z.2.1,
        ceremonySeedState D z.1 z.2.1 z.2.2 ())) <$>
        setupCore w D A pub.publicKey.publicParam pub.coalition := by
  simp [forgerSetupTop, setupCore, map_bind]

/-- The reduction requests trees, runs emulated setup with coins and the byte oracle, then runs
the forger from the setup table. -/
private theorem dkgReductionTop_main (D : Coalition C) (A : DkgForger HashSpec C E) (pub : TopPublic C) :
    (dkgReductionTop D K circuits settings ceremonies aes A).main pub =
      treeQuery >>= fun bottom =>
        simulateQ (setupLeft (X := Tsig.OperatorSpec C + TopSessionSpec C))
          ((setupCore (byteWorld aes) D (liftNet A.net) pub.publicKey.publicParam
            pub.coalition).run ⟨∅, ∅, ∅, [], []⟩) >>= fun z =>
        ((simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies
          ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed z.1.2.2 z.1.2.1))
          (committed z.1.2.2 z.1.2.1) A) A.main).run'
            (ceremonySeedState D z.1.1 z.1.2.1 z.1.2.2 ())).run' z.2 := by
  unfold dkgReductionTop dkgReductionTopIn
  simp only [StateT.run'_eq, StateT.run_bind, run_liftTable_treePhase_query, bind_map_left,
    run_liftTable_liftSetup, forgerSetupTop_eq, StateT.run_map, simulateQ_map, map_bind]
  refine bind_congr fun bottom => bind_congr fun z => ?_
  erw [StateT.run_map]
  simp only [Functor.map_map]
  rfl

/-- The dealt forger requests the trees and runs the adversary's forger from `table`. -/
private theorem dealtForger_main_tree (D : Coalition C) (A : DkgForger HashSpec C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (table : TableState C) (pub : TopPublic C) :
    (dealtForger aes K circuits settings ceremonies D A state keys ok table).main pub =
      treeQuery >>= fun bottom =>
        ((simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies
          ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed ok keys))
          (committed ok keys) A) A.main).run' (ceremonySeedState D state keys ok ())).run' table := by
  unfold dealtForger
  simp only [StateT.run'_eq, StateT.run_bind, run_liftTable_treePhase_query, bind_map_left, map_bind]

/-- The keys of the coalition under the dealer of the parameter `param`, the seeds `seeds` and the
pair keys `pairs`. They do not read the top tree. -/
def coalitionKeysOf (D : Coalition C) (param : PublicParam) (seeds : C.Term → Seed)
    (pairs : C.Pair → Seed) : C.Party → Option (Tsig.Keys C) :=
  coalitionKeys D ⟨param, seeds, pairs, zeroTop⟩

omit [Field E] [Algebra Bit E] in
/-- The coalition keys depend only on the dealer's parameter, term seeds and pair keys. -/
theorem coalitionKeys_eq_of (D : Coalition C) (param : PublicParam) (seeds : C.Term → Seed)
    (pairs : C.Pair → Seed) (top : Tsig.TopTree) :
    coalitionKeys D ⟨param, seeds, pairs, top⟩ = coalitionKeysOf D param seeds pairs := rfl

/-- The forgery game at `dkgReductionTop` with the emulated setup before the key generation of the
dealer. The emulated setup reads only the parameter and the keys of the coalition. -/
private def topGameSetupFirst (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let publicParam ← (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let seeds ← (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let pairKeys ← (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let dealer : Tsig.Dealer C := ⟨Tsig.lanes2 publicParam, fun T => Tsig.lanes4 (seeds T),
    fun p => Tsig.lanes4 (pairKeys p), zeroTop⟩
  let z ← (setupCore (byteWorld aes) D (liftNet A.net) dealer.publicParam
    (coalitionKeys D dealer)).run ⟨∅, ∅, ∅, [], []⟩
  let dealerTop ← Tsig.topTree (Tsig.romHash C) dealer.publicParam dealer.seeds
  let st := dealerStartState dealer.publicParam dealer.seeds dealer.pairKeys dealerTop
  let out : Tsig.PublicOutput := ⟨⟨dealerTop.root, dealer.publicParam⟩, dealerTop⟩
  let top ← dealerTree (Tsig.romHash C) dealer.publicParam dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C Tsig.Forgery := do
    let _ ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators))
      (treeQuery >>= fun bottom =>
        ((simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies
          ⟨coalitionKeys D dealer, bottom, top, fun _ => ⟨0, 0⟩⟩
          (gameSeeds D (committed z.1.2.2 z.1.2.1)) (committed z.1.2.2 z.1.2.1) A) A.main).run'
            (ceremonySeedState D z.1.1 z.1.2.1 z.1.2.2 ())).run' z.2)
  let ((forgery, _), log) ← (run.run st).run
  test out st (forgery, log)

/-- The emulated setup makes no operator request and reads only the parameter and coalition
keys. It can precede the corruption, tree requests, top tree and key generation. -/
private theorem accepts_topForgeryGameTest_setupFirst (cache : HashSpec.QueryCache) (test : ForgeryTest C)
    (D : Coalition C) (A : DkgForger HashSpec C E) :
    accepts cache (topForgeryGameTest test D (dkgReductionTop D K circuits settings ceremonies aes A)) =
      accepts cache (topGameSetupFirst aes K circuits settings ceremonies test D A) := by
  rw [accepts_topForgeryGameTest_keys]
  unfold topForgeryGameKeys topGameSetupFirst
  simp only [Tsig.scheme, Tsig.dealerKeyGen, bind_assoc, pure_bind, dkgReductionTop_main,
    simulateQ_bind, coalitionKeys_eq_of, dealerStartState]
  refine accepts_bind_eq_of_eq _ _ _ _ fun publicParam cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun seeds cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun pairKeys cache => ?_
  refine accepts_moveOut_two cache _ _ _ _ _ _ ?_ _ _ _
  intro a b st
  exact run_simulateQ_game_setupLeft _ _ st

omit [Field E] [Algebra Bit E] in
/-- The run of `setupCore` is the run of the start and the seed generation, then the run of the
vote. -/
private theorem run_setupCore (w : ForgerWorld HashSpec C) (D : Coalition C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) (t : TableState C) :
    (setupCore w D A param coalition).run t =
      ((do
        let state ← w.roles.adversary A.start
        seedGenEmulation w D param coalition A state).run t) >>= fun r =>
      (voteRound w.roles D A r.1.1 fun i =>
        (r.1.2 i).map fun _ => (w.emulatedHash D).voteSeed param).run r.2 >>= fun r' =>
      pure ((r'.1.1, r.1.2, r'.1.2), r'.2) := by
  simp only [setupCore, StateT.run_bind, bind_assoc]
  refine bind_congr fun a => bind_congr fun r => ?_
  simp only [StateT.run_pure]

variable (Th : HashInput → HashOutput)

/-- On a start of the hybrid the two games are one game, and otherwise the right rest gives
`false`. -/
private theorem accepts_programmedRight_le_setupFirst (test : ForgeryTest C) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    accepts (baseCache Th) (programmedPrefix aes D A >>=
        programmedRestRight aes K circuits settings ceremonies test D A) ≤
      accepts (baseCache Th) (topGameSetupFirst aes K circuits settings ceremonies test D A) := by
  unfold programmedPrefix topGameSetupFirst
  simp only [bind_assoc, pure_bind, run_setupCore]
  refine accepts_bind_le_of_le _ _ _ _ fun publicParam cache => ?_
  refine accepts_bind_le_of_le _ _ _ _ fun seeds cache => ?_
  refine accepts_bind_le_of_le _ _ _ _ fun pairKeys cache => ?_
  erw [bind_assoc]
  refine accepts_bind_le_of_le _ _ _ _ fun r cache => ?_
  erw [pure_bind]
  unfold programmedRestRight programmedRest
  dsimp only
  refine accepts_bind_le_of_le _ _ _ _ fun r' cache => ?_
  refine (accepts_ite_false_le _ _ _).trans (le_of_eq ?_)
  unfold dealtRestWith
  simp only [coalitionKeys_eq_of, dealerStartState]
  refine accepts_bind_eq_of_eq _ _ _ _ fun dealerTop cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun top cache => ?_
  rw [accepts_run_corruptCoalition_bind cache _ D _ rfl]
  erw [dealtForger_main_tree]
  rfl

/-- The emulated setup starts the adversary, runs seed generation with failure flags and votes
on `param`. -/
def rawCore (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) :
    SetupM C (A.State × (C.Party → Option (Tsig.Keys C)) × Bool × Bool × Bool × Bool) := do
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let (state, keys, flags) ← seedGenEmulationFlags aes D param coalition A state
  let (state, ok) ← voteRound (byteWorld (C := C) aes).roles D A state fun i =>
    (keys i).map fun _ => ((byteWorld (C := C) aes).emulatedHash D).voteSeed param
  pure (state, keys, ok, flags)

omit [Field E] [Algebra Bit E] in
/-- Mapping the output of the flagged setup recovers the forger's state, flags and pre-vote
keys. -/
theorem forgerSetupTopRaw_eq (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (pub : TopPublic C) (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    forgerSetupTopRaw aes D A pub bottom =
      (fun z => ((((⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩ : Dealt C),
        gameSeeds D (committed z.2.2.1 z.2.1), committed z.2.2.1 z.2.1,
        ceremonySeedState D z.1 z.2.1 z.2.2.1 ()), z.2.2.2), z.2.1)) <$>
        rawCore aes D A pub.publicKey.publicParam pub.coalition := by
  simp [forgerSetupTopRaw, rawCore, map_bind]

/-- The miss before the vote of `dkgReductionTopRawMain` is a function of its emulated setup. -/
private theorem dkgReductionTopRawMain_miss (D : Coalition C) (A : DkgForger HashSpec C E)
    (pub : TopPublic C) :
    (fun r => r.2.2) <$> dkgReductionTopRawMain aes K circuits settings ceremonies D A pub =
      treeQuery >>= fun bottom =>
        simulateQ (setupLeft (X := Tsig.OperatorSpec C + TopSessionSpec C))
          ((rawCore aes D (liftNet A.net) pub.publicKey.publicParam pub.coalition).run
            ⟨∅, ∅, ∅, [], []⟩) >>= fun z =>
        (fun _ => decide (SetupMisses D pub z.1.2.1)) <$>
          ((simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies
            ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed z.1.2.2.1 z.1.2.1))
            (committed z.1.2.2.1 z.1.2.1) A) A.main).run'
              (ceremonySeedState D z.1.1 z.1.2.1 z.1.2.2.1 ())).run' z.2 := by
  unfold dkgReductionTopRawMain
  simp only [StateT.run'_eq, StateT.run_bind, run_liftTable_treePhase_query, bind_map_left,
    run_liftTable_liftSetup, forgerSetupTopRaw_eq, StateT.run_map, simulateQ_map, map_bind]
  refine bind_congr fun bottom => bind_congr fun z => ?_
  simp only [StateT.run_pure, map_pure, Functor.map_map, bind_pure_comp]
  erw [StateT.run'_eq, StateT.run_map]
  simp only [Functor.map_map]
  rfl

/-- `SetupMisses` on the public data with the parameter `param` and the keys `coalition` of the
coalition. It reads no other public value. -/
def SetupMissesOf (D : Coalition C) (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (keys : C.Party → Option (Tsig.Keys C)) : Prop :=
  SetupMisses D ⟨⟨⟨0, 0⟩, param⟩,
    ⟨Vector.replicate _ (Vector.replicate _ (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)), Vector.replicate _ ⟨0, 0⟩,
      ⟨0, 0⟩⟩, coalition⟩ keys

omit [Field E] [Algebra Bit E] in
private theorem setupMisses_eq_of (D : Coalition C) (publicKey : PublicKey) (top : GenTree)
    (coalition keys : C.Party → Option (Tsig.Keys C)) :
    SetupMisses D ⟨publicKey, top, coalition⟩ keys =
      SetupMissesOf D publicKey.publicParam coalition keys := rfl

/-- The game of the miss before the vote of `topForgeryGameRaw`, with the keys of the coalition
under the dealer as the output of the corruption. -/
private def topForgeryGameRawMiss (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let (out, st) ← (Tsig.scheme C (Tsig.romHash C)).keyGen
  let top ← dealerTree (Tsig.romHash C) st.dealer.publicParam st.dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C Bool := do
    let _ ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators))
      ((fun r => r.2.2) <$> dkgReductionTopRawMain aes K circuits settings ceremonies D A
        ⟨out.publicKey, top, coalitionKeys D st.dealer⟩)
  let ((miss, _), _) ← (run.run st).run
  pure miss

/-- The raw forgery game and the setup discrepancy game have the same pre-vote discrepancy
probability. -/
private theorem accepts_topForgeryGameRaw_miss (cache : HashSpec.QueryCache) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    accepts cache ((fun z => z.2.2) <$> topForgeryGameRaw aes K circuits settings ceremonies D A) =
      accepts cache (topForgeryGameRawMiss aes K circuits settings ceremonies D A) := by
  unfold topForgeryGameRaw topForgeryGameRawMiss
  simp only [Tsig.scheme, bind_assoc, pure_bind, map_bind, map_pure]
  refine accepts_bind_eq_of_eq _ _ _ _ fun dealer cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun top cache => ?_
  rw [accepts_run_corruptCoalition_bind cache _ D _ rfl]
  simp only [simulateQ_map]
  rw [run_bind_map_gameM, bind_map_left]
  refine accepts_bind_eq_of_eq _ _ _ _ fun r cache => ?_
  exact accepts_bind_pure_eq cache _ _ _ fun _ _ => rfl

/-- The miss before the vote of the emulated setup with the parameter and the keys of the coalition
of a uniform dealer. -/
private def setupMissGame (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let publicParam ← (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let seeds ← (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let pairKeys ← (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let dealer : Tsig.Dealer C := ⟨Tsig.lanes2 publicParam, fun T => Tsig.lanes4 (seeds T),
    fun p => Tsig.lanes4 (pairKeys p), zeroTop⟩
  let z ← (rawCore aes D (liftNet A.net) dealer.publicParam
    (coalitionKeys D dealer)).run ⟨∅, ∅, ∅, [], []⟩
  pure (decide (SetupMisses D (dealerPublic D dealer) z.1.2.1))

/-- **The emulated setup of the miss game runs first** (`accepts_moveOut_const`). -/
private theorem accepts_topForgeryGameRawMiss_eq (cache : HashSpec.QueryCache) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    accepts cache (topForgeryGameRawMiss aes K circuits settings ceremonies D A) =
      accepts cache (setupMissGame aes D A) := by
  unfold topForgeryGameRawMiss setupMissGame dealerPublic
  simp only [Tsig.scheme, Tsig.dealerKeyGen, bind_assoc, pure_bind, dkgReductionTopRawMain_miss,
    simulateQ_bind, simulateQ_map, coalitionKeys_eq_of, setupMisses_eq_of]
  refine accepts_bind_eq_of_eq _ _ _ _ fun publicParam cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun seeds cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun pairKeys cache => ?_
  refine accepts_moveOut_const cache _ _
    ((rawCore aes D (liftNet A.net) (Tsig.lanes2 publicParam)
      (coalitionKeysOf D (Tsig.lanes2 publicParam) (fun T => Tsig.lanes4 (seeds T))
        fun p => Tsig.lanes4 (pairKeys p))).run ⟨∅, ∅, ∅, [], []⟩) _ _ _ ?_ _
    (fun z => decide (SetupMissesOf D (Tsig.lanes2 publicParam)
      (coalitionKeysOf D (Tsig.lanes2 publicParam) (fun T => Tsig.lanes4 (seeds T))
        fun p => Tsig.lanes4 (pairKeys p)) z.1.2.1)) _
  intro a b st
  exact run_simulateQ_game_setupLeft _ _ st

omit [Field E] [Algebra Bit E] in
/-- The run of `rawCore` is the run of the start and the seed generation with its flags, then the
run of the vote. -/
private theorem run_rawCore (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) (t : TableState C) :
    (rawCore aes D A param coalition).run t =
      ((do
        let state ← (byteWorld (C := C) aes).roles.adversary A.start
        seedGenEmulationFlags aes D param coalition A state).run t) >>= fun r =>
      (voteRound (byteWorld (C := C) aes).roles D A r.1.1 fun i =>
        (r.1.2.1 i).map fun _ => ((byteWorld (C := C) aes).emulatedHash D).voteSeed param).run r.2
        >>= fun r' => pure ((r'.1.1, r.1.2.1, r'.1.2, r.1.2.2), r'.2) := by
  simp only [rawCore, StateT.run_bind, bind_assoc]
  refine bind_congr fun a => bind_congr fun r => ?_
  simp only [StateT.run_pure]

omit [Field E] [Algebra Bit E] in
/-- The vote and the failure flags preserve the pre-vote keys, so a test of those keys can run
before the vote. -/
private theorem accepts_rawCore_keys (cache : HashSpec.QueryCache) (D : Coalition C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) (t : TableState C)
    (b : (C.Party → Option (Tsig.Keys C)) → Bool) :
    accepts cache ((rawCore aes D A param coalition).run t >>= fun z => pure (b z.1.2.1)) =
      accepts cache (((do
        let state ← (byteWorld (C := C) aes).roles.adversary A.start
        seedGenEmulation (byteWorld aes) D param coalition A state).run t) >>= fun r =>
          pure (b r.1.2)) := by
  rw [run_rawCore]
  simp only [bind_assoc, pure_bind]
  have hflags : (do
        let state ← (byteWorld (C := C) aes).roles.adversary A.start
        seedGenEmulation (byteWorld aes) D param coalition A state) =
      (fun r => (r.1, r.2.1)) <$> (do
        let state ← (byteWorld (C := C) aes).roles.adversary A.start
        seedGenEmulationFlags aes D param coalition A state) := by
    simp only [map_bind, seedGenEmulationFlags_map]
  rw [hflags, StateT.run_map, bind_map_left]
  exact accepts_bind_eq_of_eq cache _ _ _ fun r c => accepts_bind_pure_eq c _ _ _ fun _ _ => rfl

omit [Field E] [Algebra Bit E] in
/-- The vote and the flags of the miss game do not change the keys before the vote. -/
private theorem accepts_prefixMisses_eq (cache : HashSpec.QueryCache) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    accepts cache (programmedPrefix aes D A >>= fun x => pure (decide (PrefixMisses D x))) =
      accepts cache (setupMissGame aes D A) := by
  unfold programmedPrefix setupMissGame
  simp only [bind_assoc]
  refine accepts_bind_eq_of_eq _ _ _ _ fun publicParam cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun seeds cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun pairKeys cache => ?_
  erw [bind_assoc]
  simp only [pure_bind, PrefixMisses]
  exact (accepts_rawCore_keys aes cache D (liftNet A.net) _ _ _ fun keys =>
    decide (SetupMisses D (dealerPublic D ⟨Tsig.lanes2 publicParam, fun T => Tsig.lanes4 (seeds T),
      fun p => Tsig.lanes4 (pairKeys p), zeroTop⟩) keys)).symm

/-- The common prefix followed by the reduction continuation accepts at most as often as the
game at `dkgReductionTop`. -/
private theorem accepts_programmedRight_le_top (test : ForgeryTest C) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    accepts (baseCache Th) (programmedPrefix aes D A >>=
        programmedRestRight aes K circuits settings ceremonies test D A) ≤
      accepts (baseCache Th) (topForgeryGameTest test D
        (dkgReductionTop D K circuits settings ceremonies aes A)) :=
  (accepts_programmedRight_le_setupFirst aes K circuits settings ceremonies Th test D A).trans
    (accepts_topForgeryGameTest_setupFirst aes K circuits settings ceremonies _ test D A).ge

/-- **The miss of the prefix is the miss before the vote**. The second part of `PrefixedIsTop`.
The emulated setup of `topForgeryGameRaw` runs first and reads only the parameter and the
keys of the coalition, as in `accepts_topForgeryGameTest_setupFirst`. -/
private def PrefixMissIsRaw : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E),
    (Pr{let x ← runIn (lazyFrom (baseCache Th)) (programmedPrefix aes D A)}[
        PrefixMisses D x]).toReal ≤
      accepts (baseCache Th)
        ((fun z => z.2.2) <$> topForgeryGameRaw aes K circuits settings ceremonies D A)

/-- The prefix discrepancy and the pre-vote discrepancy in the raw forgery game both have the
law of the setup discrepancy game. -/
private theorem prefixMissIsRaw : PrefixMissIsRaw aes K circuits settings ceremonies Th := fun D A => by
  rw [← accepts_bind_pure_decide, accepts_prefixMisses_eq, accepts_topForgeryGameRaw_miss,
    accepts_topForgeryGameRawMiss_eq]

/-- **`PrefixedIsTop` holds.** -/
private theorem prefixedIsTop : PrefixedIsTop aes Th K circuits settings ceremonies := fun test D A =>
  ⟨accepts_programmedRight_le_top aes K circuits settings ceremonies Th test D A,
    prefixMissIsRaw aes K circuits settings ceremonies Th D A⟩

/-- Programming equivalence and independence from corrupt pair keys bound the excess acceptance
by the probability of a pre-vote discrepancy. -/
theorem coupleRealIsTopUpToRaw_of_lazy
    (lazy : SeedPhaseIsProgrammed aes Th K circuits settings ceremonies)
    (unread : CorruptPairsUnread aes K circuits settings ceremonies) :
    CoupleRealIsTopUpToRaw aes Th K circuits settings ceremonies :=
  coupleRealIsTopUpToRaw_of_steps aes Th K circuits settings ceremonies lazy
    (programmedIsPrefixed_of_fresh aes Th K circuits settings ceremonies
      (prefixedFreshIsDrawn_of_unread aes Th K circuits settings ceremonies unread))
    (prefixedIsTop aes K circuits settings ceremonies Th)

end Forger

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

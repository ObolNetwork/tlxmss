module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Step
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Post

/-!
# The calls of `main` keep the relation of the two games

A rule for two simulations of one computation with a budget, and its use on the oracles of `main` in
the hybrid game, in which each real ceremony starts with a read of its clear evaluation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

/-- Two simulations of one computation with a budget. Each allowed query from two related states
spends a part of the budget and keeps the relation, with the error `ε` for each spent unit. Then
the computation keeps the relation, with the error `ε` for each unit of the start budget. -/
theorem transports_simulateQ_budget {κ κ' : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
    {S W : Type} (world : QueryImpl spec' (StateT W ProbComp))
    (implL implR : QueryImpl spec (StateT S (OracleComp spec'))) (Q : κ → Prop)
    (Inv : ℕ → S × W → S × W → Prop) (ε : ℝ≥0∞)
    (step : ∀ (t : κ), Q t → ∀ (n : ℕ) (x y : S × W), Inv n x y → ∃ m ≤ n,
      Transports ((n - m : ℕ) * ε)
        (fun a b => a.1.1 = b.1.1 ∧ Inv m (a.1.2, a.2) (b.1.2, b.2))
        ((simulateQ world ((implL t).run x.1)).run x.2)
        ((simulateQ world ((implR t).run y.1)).run y.2))
    {β : Type} (oa : OracleComp spec β) (allowed : AllQueriesSatisfy oa Q) (n : ℕ)
    (x y : S × W) (h : Inv n x y) :
    Transports (n * ε) (fun a b => a.1.1 = b.1.1 ∧ ∃ m, Inv m (a.1.2, a.2) (b.1.2, b.2))
      ((simulateQ world ((simulateQ implL oa).run x.1)).run x.2)
      ((simulateQ world ((simulateQ implR oa).run y.1)).run y.2) := by
  induction oa using OracleComp.inductionOn generalizing n x y with
  | pure b =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact ThresholdLeanXmss.Mpc.transports_mono (by simp) (fun _ _ h => h)
      (transports_pure _ _ _ ⟨rfl, n, h⟩)
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    have split : ∀ (impl : QueryImpl spec (StateT S (OracleComp spec'))) (z : S × W),
        (simulateQ world ((simulateQ impl (liftM (OracleSpec.query t) >>= k)).run z.1)).run z.2 =
          (simulateQ world ((impl t).run z.1)).run z.2 >>= fun p =>
            (simulateQ world ((simulateQ impl (k p.1.1)).run p.1.2)).run p.2 :=
      fun _ _ => by simp
    obtain ⟨m, hm, first⟩ := step t allowed.1 n x y h
    rw [split, split]
    refine transports_bind_le (ε' := m * ε) first (fun a b hab => ?_) ?_
    · rw [← hab.1]
      exact ih a.1.1 (allowed.2 a.1.1) m _ _ hab.2
    · rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hm]

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
  [∀ t, SampleableType (hs.Range t)]

/-! ## The calls of `main` that are no ceremony -/

/-- Starting with the same hash cache gives the same result and final hash cache for a lifted hash
computation. Each world keeps its own stream cache. -/
private theorem transports_map_liftStreams {β γ : Type} (oa : OracleComp (unifSpec + hs) β) (f : β → γ)
    (wL wR : World hs C) (h : wL.1 = wR.1) :
    Transports 0
      (fun a b : γ × World hs C => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = wL.2 ∧ b.2.2 = wR.2)
      ((simulateQ worldImpl (f <$> Dkg.liftStreams (C := C) oa)).run wL)
      ((simulateQ worldImpl (f <$> Dkg.liftStreams (C := C) oa)).run wR) := by
  simp only [simulateQ_map, StateT.run_map]
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (transports_map_map (transports_liftStreams (C := C) oa wL wR h) _ _)
  rintro a b ⟨a₀, b₀, ⟨h₁, h₂, h₃, h₄, -⟩, rfl, rfl⟩
  exact ⟨congrArg f h₁, h₂, h₃, h₄⟩

/-- A call of `main` that is no call of the streams. -/
def IsNoStreamCall {κ : Type} {spec : OracleSpec κ} :
    ((unifSpec + StreamWorld hs C) + spec).Domain → Prop
  | .inl (.inr (.inr _)) => False
  | _ => True

variable {F : MpcFamily C} in
omit [∀ t, SampleableType (hs.Range t)] in
/-- The adversary in the world with the stream oracle never calls the streams in `main`. -/
theorem liftStreams_main_noStreamCall {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    AllQueriesSatisfy A.liftStreams.main (IsNoStreamCall (hs := hs) (C := C)
      (spec := (SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)) := by
  unfold MpcAdversary.liftStreams
  dsimp only
  generalize A.main = main
  induction main using OracleComp.inductionOn with
  | pure b => exact allQueriesSatisfy_pure b _
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_query]
    refine allQueriesSatisfy_bind ?_ ih
    rcases t with (n | x) | t <;> exact (allQueriesSatisfy_query_iff _ _).2 trivial

/-! ## The hybrid game -/

section Hybrid

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
  (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
  (shifts : List (List Bit))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- The hybrid oracles run the real game and read the clear evaluation on the held keys before
each ceremony below the session limit. -/
def readSessionImpl {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    QueryImpl ((unifSpec + StreamWorld hs C) +
        ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State))
      (StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld hs C))) := fun t =>
  match t with
  | .inr (.inl (.inl tree)) => StateT.mk fun s =>
      let request := sessionRequest publicRoles (hiddenHash real D) mode D sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash real D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams.net tree
      if s.held.kept.length < sessions then
        (sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
          (F.program (gameParam D keys) tree)
        >>= fun _ => request.run s
      else request.run s
  | t => mpcImpl publicRoles (hiddenHash real D) mode D sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash real D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams t

end Hybrid

variable {F : MpcFamily C} in
/-- **Invariant of the calls of `main`.** The games share a state and a hash cache. The remaining
budget covers later sessions, and their stream windows are fresh in each world. -/
private def MainRel {σ α : Type} (sessions n : ℕ) (x y : SessionState F σ α × World hs C) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ sessions ≤ n + x.1.held.kept.length ∧
    ∀ tree attempt, sessionAttempts tree x.1.held.kept ≤ attempt →
      WindowFresh (F.session tree attempt) x.2 ∧ WindowFresh (F.session tree attempt) y.2

variable {F : MpcFamily C} in
omit [∀ t, SampleableType (hs.Range t)] in
/-- `MainRel` holds again after a step that keeps the held state and each cache of the streams,
and that gives one cache of the hash oracles. -/
private theorem MainRel.of_keep {σ α : Type} {sessions n : ℕ} {s s₂ : SessionState F σ α}
    {wL wR zL zR : World hs C} (h : MainRel sessions n (s, wL) (s, wR)) (held : s₂.held = s.held)
    (hash : zL.1 = zR.1) (keepL : zL.2 = wL.2) (keepR : zR.2 = wR.2) :
    MainRel sessions n (s₂, zL) (s₂, zR) := by
  obtain ⟨-, -, hle, later⟩ := h
  refine ⟨rfl, hash, by rw [held]; exact hle, fun tree attempt ha => ?_⟩
  rw [held] at ha
  obtain ⟨l, r⟩ := later tree attempt ha
  exact ⟨fun x hx => l x (keepL ▸ hx), fun x hx => r x (keepR ▸ hx)⟩

variable {F : MpcFamily C} in
/-- A lifted hash computation preserves the held state and `MainRel` with no error. -/
private theorem transports_mainRel_lift {σ α β γ : Type} {sessions n : ℕ} (s : SessionState F σ α)
    (oa : OracleComp (unifSpec + hs) β) (f : β → γ × SessionState F σ α)
    (held : ∀ b, (f b).2.held = s.held) (wL wR : World hs C)
    (h : MainRel sessions n (s, wL) (s, wR)) :
    Transports 0 (fun a b : (γ × SessionState F σ α) × World hs C =>
        a.1.1 = b.1.1 ∧ MainRel sessions n (a.1.2, a.2) (b.1.2, b.2))
      ((simulateQ worldImpl (f <$> Dkg.liftStreams (C := C) oa)).run wL)
      ((simulateQ worldImpl (f <$> Dkg.liftStreams (C := C) oa)).run wR) := by
  have base := transports_map_liftStreams oa f wL wR h.2.1
  have support : ∀ a ∈ support ((simulateQ worldImpl (f <$> Dkg.liftStreams (C := C) oa)).run wL),
      ∃ b, a.1 = f b := by
    intro a ha
    simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at ha
    obtain ⟨r, _, rfl⟩ := ha
    exact ⟨r.1, rfl⟩
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (transports_support base _ (fun _ => True) support (fun _ _ => trivial))
  rintro ⟨⟨c, s₂⟩, zL⟩ ⟨⟨c', s₂'⟩, zR⟩ ⟨⟨h₁, h₂, h₃, h₄⟩, ⟨b, hb⟩, -⟩
  simp only [Prod.mk.injEq] at h₁ hb ⊢
  obtain ⟨rfl, rfl⟩ := h₁
  refine ⟨rfl, MainRel.of_keep h ?_ h₂ h₃ h₄⟩
  have e := congrArg Prod.snd hb
  simp only at e
  rw [e]
  exact held b

/-- One call of `main` that is no call of the streams keeps `MainRel`. A ceremony below the limit
spends one unit of the budget, with an error at most `ε`. -/
private theorem readSessionImpl_step (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Fintype E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (input : InputContract real K mode F.Pub)
    (and : AndContract real K mode F.Pub) (out : OutContract real K mode F.Pub)
    (rerand : RerandContract real K mode F.Pub)
    (check : CheckContract real K mode F.Pub)
    («open» : OpenContract real K mode F.Pub)
    («public» : PublicContract real K mode F.Pub)
    (hashOnly : HashOnly hs C real.toHash)
    (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) (ε : ℝ≥0∞)
    (err : ∀ tree, Program.emulationError E
      (F.program (gameParam D keys) tree) ≤ ε)
    (t : ((unifSpec + StreamWorld hs C) +
        ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)).Domain)
    (ht : IsNoStreamCall t) (n : ℕ)
    (x y : SessionState F A.liftStreams.net.State X.liftStreams.State × World hs C)
    (h : MainRel sessions n x y) :
    ∃ m ≤ n, Transports ((n - m : ℕ) * ε)
      (fun a b => a.1.1 = b.1.1 ∧ MainRel sessions m (a.1.2, a.2) (b.1.2, b.2))
      ((simulateQ worldImpl ((readSessionImpl real K F mode D sessions keys fresh
          pairs shifts monitor A t).run x.1)).run x.2)
      ((simulateQ worldImpl ((mpcImpl publicRoles (hiddenHash real D) mode D
          sessions
          (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
            (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
            fun i => (keys i).map (hiddenKeys D fresh pairs i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          A.liftStreams t).run y.1)).run y.2) := by
  obtain ⟨s, wL⟩ := x
  obtain ⟨s', wR⟩ := y
  obtain ⟨hs, hw, hle, later⟩ := h
  simp only at hs hw hle later
  subst hs
  have start : MainRel sessions n (s, wL) (s, wR) := ⟨rfl, hw, hle, later⟩
  set realProgram := localSessionParties fun session i =>
    sessionParty F (hiddenHash real D) K mode session i (keys i) with hReal
  set emuProgram := emulatedSessionParties F (hiddenHash real D) K mode D
    (gameSeeds D keys) (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
    fun i => (keys i).map (hiddenKeys D fresh pairs i) with hEmu
  set monitor' := fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs)
    with hMonitor
  set implL := readSessionImpl real K F mode D sessions keys fresh pairs shifts
    monitor A with hL
  set implR := mpcImpl publicRoles (hiddenHash real D) mode D sessions emuProgram
    monitor' A.liftStreams with hR
  rcases t with ((n' | x' | x') | ((tree | q) | (_ | state)))
  · refine ⟨n, le_rfl, ?_⟩
    rw [Nat.sub_self, Nat.cast_zero, zero_mul]
    have e : (StateT.lift (liftM (OracleSpec.query (spec := unifSpec + StreamWorld hs C) (.inl n')) :
          OracleComp (unifSpec + StreamWorld hs C) (Fin (n' + 1))) :
          StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld hs C)) (Fin (n' + 1))).run s =
        (fun a => (a, s)) <$> Dkg.liftStreams (C := C)
          (liftM (OracleSpec.query (spec := unifSpec + hs) (.inl n')) :
            OracleComp (unifSpec + hs) (Fin (n' + 1))) := by
      simp [Dkg.liftStreams]
    have lifted : implL (.inl (.inl n')) = StateT.lift (liftM (OracleSpec.query
        (spec := unifSpec + StreamWorld hs C) (.inl n')) :
          OracleComp (unifSpec + StreamWorld hs C) (Fin (n' + 1))) := rfl
    have lifted' : implR (.inl (.inl n')) = StateT.lift (liftM (OracleSpec.query
        (spec := unifSpec + StreamWorld hs C) (.inl n')) :
          OracleComp (unifSpec + StreamWorld hs C) (Fin (n' + 1))) := rfl
    dsimp only
    rw [lifted, lifted', e]
    exact transports_mainRel_lift s _ _ (fun _ => rfl) wL wR start
  · refine ⟨n, le_rfl, ?_⟩
    rw [Nat.sub_self, Nat.cast_zero, zero_mul]
    have e : (StateT.lift (liftM (OracleSpec.query (spec := unifSpec + StreamWorld hs C)
          (.inr (.inl x'))) : OracleComp (unifSpec + StreamWorld hs C) (hs.Range x')) :
          StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld hs C)) (hs.Range x')).run s =
        (fun a => (a, s)) <$> Dkg.liftStreams (C := C)
          (liftM (OracleSpec.query (spec := unifSpec + hs) (.inr x')) :
            OracleComp (unifSpec + hs) (hs.Range x')) := by
      simp [Dkg.liftStreams]
    have lifted : implL (.inl (.inr (.inl x'))) = StateT.lift (liftM (OracleSpec.query
        (spec := unifSpec + StreamWorld hs C) (.inr (.inl x'))) :
          OracleComp (unifSpec + StreamWorld hs C) (hs.Range x')) := rfl
    have lifted' : implR (.inl (.inr (.inl x'))) = StateT.lift (liftM (OracleSpec.query
        (spec := unifSpec + StreamWorld hs C) (.inr (.inl x'))) :
          OracleComp (unifSpec + StreamWorld hs C) (hs.Range x')) := rfl
    dsimp only
    rw [lifted, lifted', e]
    exact transports_mainRel_lift s _ _ (fun _ => rfl) wL wR start
  · exact ht.elim
  · have lifted : (implL (.inr (.inl (.inl tree)))).run s =
        if s.held.kept.length < sessions then
          (sessionRunOf F D keys fresh pairs tree
            (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
            (F.program (gameParam D keys) tree)
          >>= fun _ => (sessionRequest publicRoles (hiddenHash real D) mode D
            sessions realProgram monitor' A.liftStreams.net tree :
            StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
              (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out)).run s
        else (sessionRequest publicRoles (hiddenHash real D) mode D
            sessions realProgram monitor' A.liftStreams.net tree :
            StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
              (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out)).run s := rfl
    have lifted' : (implR (.inr (.inl (.inl tree)))).run s = (sessionRequest publicRoles (hiddenHash real D) mode D sessions emuProgram monitor' A.liftStreams.net
        tree : StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
          (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out)).run s := rfl
    dsimp only
    rw [lifted, lifted']
    by_cases hlt : s.held.kept.length < sessions
    · refine ⟨n - 1, Nat.sub_le n 1, ?_⟩
      have hn : 1 ≤ n := by clear * - hle hlt; omega
      simp only [hlt, ↓reduceIte]
      have base := heldSession_keepsRel real K F mode input and out rerand check «open»
        «public» hashOnly D sessions monitor A.net tree s hlt keys differ shaped fresh
        pairs shifts wL wR hw later
      have kept := heldSession_keeps real K F mode hashOnly D sessions monitor
        A.net tree s hlt keys differ shaped fresh pairs shifts
      refine ThresholdLeanXmss.Mpc.transports_mono ?_ ?_ (transports_support base
        (fun z => z.1.2.held.kept = (tree, z.1.1) :: s.held.kept) (fun _ => True)
        (fun z hz => (kept wL z hz).2) (fun _ _ => trivial))
      · rw [Nat.sub_sub_self hn, Nat.cast_one, one_mul]
        exact err tree
      · rintro a b ⟨⟨h₁, h₂, h₃⟩, h₄, -⟩
        refine ⟨congrArg Prod.fst h₁, congrArg Prod.snd h₁, h₂, ?_, h₃⟩
        show sessions ≤ n - 1 + a.1.2.held.kept.length
        rw [h₄, List.length_cons]
        omega
    · refine ⟨n, le_rfl, ?_⟩
      rw [Nat.sub_self, Nat.cast_zero, zero_mul]
      simp only [hlt, ↓reduceIte]
      have readL : (sessionRequest publicRoles (hiddenHash real D) mode D sessions
          realProgram monitor' A.liftStreams.net tree :
          StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out)).run s =
          pure ((fun _ => none), s) := by
        simp [sessionRequest, hlt]
      have readR : (sessionRequest publicRoles (hiddenHash real D) mode D sessions
          emuProgram monitor' A.liftStreams.net tree :
          StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out)).run s =
          pure ((fun _ => none), s) := by
        simp [sessionRequest, hlt]
      rw [readL, readR]
      exact transports_pure _ _ _ ⟨rfl, start⟩
  · refine ⟨n, le_rfl, ?_⟩
    rw [Nat.sub_self, Nat.cast_zero, zero_mul]
    have e : (mpcAuxRequest publicRoles X.liftStreams q :
          StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld hs C)) (X.spec q)).run s =
        (fun r => (r.1, { s with aux := r.2 })) <$>
          Dkg.liftStreams (C := C) (X.answer s.held s.aux q) := by
      simp [mpcAuxRequest, publicRoles]
    have lifted : implL (.inr (.inl (.inr q))) = mpcAuxRequest publicRoles X.liftStreams q := rfl
    have lifted' : implR (.inr (.inl (.inr q))) = mpcAuxRequest publicRoles X.liftStreams q := rfl
    dsimp only
    rw [lifted, lifted', e]
    exact transports_mainRel_lift s _ _ (fun _ => rfl) wL wR start
  · refine ⟨n, le_rfl, ?_⟩
    rw [Nat.sub_self, Nat.cast_zero, zero_mul]
    have lifted : (implL (.inr (.inr .read))).run s = (pure (s.adversary, s) :
        OracleComp (unifSpec + StreamWorld hs C)
          (A.liftStreams.net.State × SessionState F A.liftStreams.net.State X.liftStreams.State)) :=
      rfl
    have lifted' : (implR (.inr (.inr .read))).run s = (pure (s.adversary, s) :
        OracleComp (unifSpec + StreamWorld hs C)
          (A.liftStreams.net.State × SessionState F A.liftStreams.net.State X.liftStreams.State)) :=
      rfl
    dsimp only
    rw [lifted, lifted']
    exact transports_pure _ _ _ ⟨rfl, start⟩
  · refine ⟨n, le_rfl, ?_⟩
    rw [Nat.sub_self, Nat.cast_zero, zero_mul]
    have lifted : (implL (.inr (.inr (.write state)))).run s =
        (pure ((), { s with adversary := state }) : OracleComp (unifSpec + StreamWorld hs C)
          (Unit × SessionState F A.liftStreams.net.State X.liftStreams.State)) := rfl
    have lifted' : (implR (.inr (.inr (.write state)))).run s =
        (pure ((), { s with adversary := state }) : OracleComp (unifSpec + StreamWorld hs C)
          (Unit × SessionState F A.liftStreams.net.State X.liftStreams.State)) := rfl
    dsimp only
    rw [lifted, lifted']
    exact transports_pure _ _ _ ⟨rfl, MainRel.of_keep start rfl hw rfl rfl⟩

/-! ## The real game and the hybrid game -/

/-- The law of a bind in the proof world. -/
private theorem law_bind {α β : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (f : α → OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C) :
    law (oa >>= f) w = (simulateQ worldImpl oa).run w >>= fun p => law (f p.1) p.2 := by
  simp only [law, StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]

/-- Two continuations with one law after each result give one law after a computation. -/
private theorem prEvent_law_bind_congr {α β : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (f g : α → OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C) (q : β → Prop)
    (h : ∀ a w', Pr{let z ← law (f a) w'}[q z] = Pr{let z ← law (g a) w'}[q z]) :
    Pr{let z ← law (oa >>= f) w}[q z] = Pr{let z ← law (oa >>= g) w}[q z] := by
  rw [law_bind, law_bind, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  exact tsum_congr fun p => by rw [h p.1 p.2]

/-- The real and hybrid games have the same law because the added reads do not affect later
outputs. -/
theorem readSessionImpl_law (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (D : Coalition C) (sessions : ℕ)
    (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    {β : Type} (main : OracleComp ((unifSpec + StreamWorld hs C) +
        ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)) β)
    (s : SessionState F A.liftStreams.net.State X.liftStreams.State) (w : World hs C)
    (q : β × SessionState F A.liftStreams.net.State X.liftStreams.State → Prop) :
    Pr{let z ← law ((simulateQ (readSessionImpl real K F mode D sessions keys fresh
        pairs shifts monitor A) main).run s) w}[q z] =
      Pr{let z ← law ((simulateQ (mpcImpl publicRoles (hiddenHash real D) mode D
        sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash real D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams) main).run s) w}[q z] := by
  set realProgram := localSessionParties fun session i =>
    sessionParty F (hiddenHash real D) K mode session i (keys i) with hReal
  set monitor' := fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs)
    with hMonitor
  set implL := readSessionImpl real K F mode D sessions keys fresh pairs shifts
    monitor A with hL
  set implR := mpcImpl publicRoles (hiddenHash real D) mode D sessions
    realProgram monitor' A.liftStreams with hR
  induction main using OracleComp.inductionOn generalizing s w with
  | pure b => rfl
  | query_bind t k ih =>
    have split : ∀ (impl : QueryImpl ((unifSpec + StreamWorld hs C) +
          ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State))
          (StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld hs C)))),
        (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
          (impl t).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 :=
      fun _ => by simp
    rw [split, split]
    have rest := prEvent_law_bind_congr ((implL t).run s)
      (fun p => (simulateQ implL (k p.1)).run p.2) (fun p => (simulateQ implR (k p.1)).run p.2) w q
      (fun p w' => ih p.1 p.2 w')
    rw [rest]
    have first : ∀ (cont : _ → OracleComp (unifSpec + StreamWorld hs C)
          (β × SessionState F A.liftStreams.net.State X.liftStreams.State)),
        Pr{let z ← law ((implL t).run s >>= cont) w}[q z] =
          Pr{let z ← law ((implR t).run s >>= cont) w}[q z] := by
      intro cont
      rcases t with ((n' | x' | x') | ((tree | q') | (_ | state)))
      · rfl
      · rfl
      · rfl
      · have lifted : (implL (.inr (.inl (.inl tree)))).run s =
            if s.held.kept.length < sessions then
              (sessionRunOf F D keys fresh pairs tree
                (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
                (F.program (gameParam D keys) tree)
              >>= fun _ => (implR (.inr (.inl (.inl tree)))).run s
            else (implR (.inr (.inl (.inl tree)))).run s := rfl
        rw [lifted]
        by_cases hlt : s.held.kept.length < sessions
        · simp only [hlt, ↓reduceIte]
          rw [bind_assoc]
          exact prEvent_law_drop_all q _ _ w
        · simp only [hlt, ↓reduceIte]
      · rfl
      · rfl
      · rfl
    exact first _

omit [∀ t, SampleableType (hs.Range t)] in
/-- The emulation error of the tree generation of each tree at each parameter is at most the
fixed error `MpcFamily.emulationError`. -/
theorem MpcFamily.program_emulationError_le [Field E] [Fintype E] (F : MpcFamily C)
    (publicParam : PublicParam) (tree : F.Request) :
    Program.emulationError E (F.program publicParam tree) ≤ MpcFamily.emulationError F E :=
  Finset.le_sup (f := fun x : PublicParam × F.Request => Program.emulationError E (F.program x.1 x.2))
    (Finset.mem_univ (publicParam, tree))

omit [∀ t, SampleableType (hs.Range t)] in
/-- The monitor of the games that never fails has the form of a monitor of the hash world. -/
theorem noMonitor_liftStreams {F : MpcFamily C} :
    (noMonitor (hs := StreamWorld hs C) (F := F)) =
      fun keys tree outputs => Dkg.liftStreams (C := C)
        ((noMonitor (hs := hs) (F := F)) keys tree outputs) := by
  funext keys tree outputs
  simp [noMonitor, Dkg.liftStreams]

/-! ## After the seed generation, with the coins of the shadow keys -/

/-- Two continuations that transport equality after each value of the coins `x` give the same
transport after the coins. Coins keep the world (`run_liftComp_coins`). -/
private theorem transports_law_liftComp {α β : Type} {ε : ℝ≥0∞} (x : ProbComp α)
    (f g : α → OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C)
    (h : ∀ a, Transports ε (· = ·) (law (f a) w) (law (g a) w)) :
    Transports ε (· = ·) (law (liftComp x (unifSpec + StreamWorld hs C) >>= f) w)
      (law (liftComp x (unifSpec + StreamWorld hs C) >>= g) w) := by
  rw [law_bind, law_bind, run_liftComp_coins, bind_map_left, bind_map_left]
  refine transports_bind_le (ThresholdLeanXmss.Mpc.transports_of_eq x) (fun a b hab => ?_)
    (by rw [zero_add])
  subst hab
  exact h a

/-! ## The oracles of `main` with a step after each ceremony -/

variable {F : MpcFamily C} in
/-- **Allowed step after a ceremony.** The step preserves the trees in the kept list and uses the
hash oracle without a stream query. -/
def PostLifts {σ α : Type}
    (post : SessionState F σ α → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F σ α) (OracleComp (unifSpec + StreamWorld hs C))
        (C.Party → Option F.Out)) : Prop :=
  ∀ s tree kept s', s'.held.kept = (tree, kept) :: s.held.kept →
    ∃ oa : OracleComp (unifSpec + hs) ((C.Party → Option F.Out) × SessionState F σ α),
      (post s tree kept).run s' = Dkg.liftStreams (C := C) oa ∧
        ∀ r ∈ support oa, r.2.held.kept.map Prod.fst = s'.held.kept.map Prod.fst

variable {F : MpcFamily C} in
omit [∀ t, SampleableType (hs.Range t)] in
/-- The count of the attempts of a tree reads only the trees of the kept list. -/
private theorem sessionAttempts_eq_of_map_fst {kept kept' : List (F.Request × (C.Party → Option F.Out))}
    (h : kept.map Prod.fst = kept'.map Prod.fst) (tree : F.Request) :
    sessionAttempts tree kept = sessionAttempts tree kept' := by
  have e : ∀ l : List (F.Request × (C.Party → Option F.Out)),
      sessionAttempts tree l = (l.map Prod.fst).countP fun t => decide (t = tree) := fun l => by
    rw [sessionAttempts, List.countP_map]
    rfl
  rw [e, e, h]

variable {F : MpcFamily C} in
/-- An allowed step after a ceremony that adds `(tree, kept)` to the kept list keeps `MainRel`
with no error. -/
private theorem post_transports {σ α : Type} (sessions m : ℕ)
    (post : SessionState F σ α → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F σ α) (OracleComp (unifSpec + StreamWorld hs C))
        (C.Party → Option F.Out)) (lifts : PostLifts post)
    (s : SessionState F σ α) (tree : F.Request)
    (a b : ((C.Party → Option F.Out) × SessionState F σ α) × World hs C)
    (hab : a.1.1 = b.1.1 ∧ MainRel sessions m (a.1.2, a.2) (b.1.2, b.2))
    (hkept : a.1.2.held.kept = (tree, a.1.1) :: s.held.kept) :
    Transports 0 (fun a b : ((C.Party → Option F.Out) × SessionState F σ α) × World hs C =>
        a.1.1 = b.1.1 ∧ MainRel sessions m (a.1.2, a.2) (b.1.2, b.2))
      ((simulateQ worldImpl ((post s tree a.1.1).run a.1.2)).run a.2)
      ((simulateQ worldImpl ((post s tree b.1.1).run b.1.2)).run b.2) := by
  obtain ⟨⟨kept, s'⟩, wL⟩ := a
  obtain ⟨⟨kept', s''⟩, wR⟩ := b
  obtain ⟨h₁, h₂, hw, hle, later⟩ := hab
  simp only at h₁ h₂ hw hle later hkept ⊢
  subst h₁ h₂
  obtain ⟨oa, hrun, hsupp⟩ := lifts s tree kept s' hkept
  rw [hrun]
  have base := transports_liftStreams (C := C) oa wL wR hw
  have inSupport : ∀ z ∈ support ((simulateQ worldImpl (Dkg.liftStreams (C := C) oa)).run wL),
      z.1 ∈ support oa := by
    intro z hz
    rw [simulateQ_liftStreams, support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have h : r.1 ∈ support ((simulateQ hashImpl oa).run' wL.1) := by
      rw [StateT.run'_eq, support_map]
      exact ⟨r, hr, rfl⟩
    exact support_simulateQ_run'_subset hashImpl oa wL.1 h
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (transports_support base (fun z => z.1 ∈ support oa) (fun _ => True) inSupport
      (fun _ _ => trivial))
  rintro ⟨⟨k₁, s₁⟩, z₁⟩ ⟨⟨k₂, s₂⟩, z₂⟩ ⟨⟨e, hz, hzL, hzR, -⟩, hmem, -⟩
  simp only [Prod.mk.injEq] at e hmem
  obtain ⟨rfl, rfl⟩ := e
  have hfst := hsupp _ hmem
  refine ⟨rfl, rfl, hz, ?_, fun tree' attempt ha => ?_⟩
  · have hlen := congrArg List.length hfst
    simp only [List.length_map] at hlen
    show sessions ≤ m + s₁.held.kept.length
    omega
  · rw [sessionAttempts_eq_of_map_fst hfst] at ha
    obtain ⟨l, r⟩ := later tree' attempt ha
    exact ⟨fun x hx => l x (hzL ▸ hx), fun x hx => r x (hzR ▸ hx)⟩

variable {F : MpcFamily C} in
/-- A transport of two sessions that keeps `MainRel` stays after an allowed step on each side,
when the left ceremony adds `(tree, kept)` to the kept list. -/
private theorem bind_post_transports {σ α : Type} {sessions m : ℕ} {ε : ℝ≥0∞}
    (post : SessionState F σ α → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F σ α) (OracleComp (unifSpec + StreamWorld hs C))
        (C.Party → Option F.Out)) (lifts : PostLifts post)
    (s : SessionState F σ α) (tree : F.Request)
    (x y : OracleComp (unifSpec + StreamWorld hs C)
      ((C.Party → Option F.Out) × SessionState F σ α)) (wL wR : World hs C)
    (first : Transports ε (fun a b : ((C.Party → Option F.Out) × SessionState F σ α) ×
        World hs C => a.1.1 = b.1.1 ∧ MainRel sessions m (a.1.2, a.2) (b.1.2, b.2))
      ((simulateQ worldImpl x).run wL) ((simulateQ worldImpl y).run wR))
    (kept : ∀ z ∈ support ((simulateQ worldImpl x).run wL),
      z.1.2.held.kept = (tree, z.1.1) :: s.held.kept) :
    Transports ε (fun a b : ((C.Party → Option F.Out) × SessionState F σ α) × World hs C =>
        a.1.1 = b.1.1 ∧ MainRel sessions m (a.1.2, a.2) (b.1.2, b.2))
      ((simulateQ worldImpl (x >>= fun p => (post s tree p.1).run p.2)).run wL)
      ((simulateQ worldImpl (y >>= fun p => (post s tree p.1).run p.2)).run wR) := by
  rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
  exact transports_bind_le (transports_support first
      (fun z => z.1.2.held.kept = (tree, z.1.1) :: s.held.kept) (fun _ => True) kept
      (fun _ _ => trivial))
    (fun a b hab => post_transports sessions m post lifts s tree a b hab.1 hab.2.1)
    (by rw [add_zero])

omit [∀ t, SampleableType (hs.Range t)] in
/-- A request below the limit adds its tree and its kept outputs to the kept list. -/
theorem sessionRequest_keptCons {α : Type} (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld hs C)
      (C.Party → PartyM (StreamWorld hs C) C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld hs C) Bool)
    (A : NetAdversary (StreamWorld hs C) C E) (tree : F.Request) (s : SessionState F A.State α)
    (h : s.held.kept.length < sessions) :
    ∀ out ∈ support ((sessionRequest publicRoles hash mode D sessions program
        monitor A tree).run s), out.2.held.kept = (tree, out.1) :: s.held.kept := by
  intro out hout
  unfold sessionRequest at hout
  simp [h] at hout
  obtain ⟨_, -, _, _, -, ⟨-, _, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ | ⟨-, _, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩⟩ := hout <;>
    simp

/-- An allowed step after each request below the limit preserves the request relation of
`readPostImpl_step`. -/
private theorem postRequest_step {α γ : Type} (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (programL programR : ℕ → F.Request → OracleComp (unifSpec + StreamWorld hs C)
      (C.Party → PartyM (StreamWorld hs C) C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld hs C) Bool)
    (A : NetAdversary (StreamWorld hs C) C E)
    (post : SessionState F A.State α → F.Request → (C.Party → Option F.Out) →
      StateT (SessionState F A.State α) (OracleComp (unifSpec + StreamWorld hs C))
        (C.Party → Option F.Out)) (lifts : PostLifts post)
    (s : SessionState F A.State α) (tree : F.Request) (clear : OracleComp (unifSpec + StreamWorld hs C) γ)
    {n : ℕ} {ε : ℝ≥0∞} (wL wR : World hs C)
    (old : ∃ m ≤ n, Transports ((n - m : ℕ) * ε)
      (fun a b : ((C.Party → Option F.Out) × SessionState F A.State α) × World hs C =>
        a.1.1 = b.1.1 ∧ MainRel sessions m (a.1.2, a.2) (b.1.2, b.2))
      ((simulateQ worldImpl (if s.held.kept.length < sessions then clear >>= fun _ =>
          (sessionRequest publicRoles hash mode D sessions programL monitor A
            tree).run s
        else (sessionRequest publicRoles hash mode D sessions programL monitor A
            tree).run s)).run wL)
      ((simulateQ worldImpl ((sessionRequest publicRoles hash mode D sessions
          programR monitor A tree).run s)).run wR)) :
    ∃ m ≤ n, Transports ((n - m : ℕ) * ε)
      (fun a b : ((C.Party → Option F.Out) × SessionState F A.State α) × World hs C =>
        a.1.1 = b.1.1 ∧ MainRel sessions m (a.1.2, a.2) (b.1.2, b.2))
      ((simulateQ worldImpl (if s.held.kept.length < sessions then clear >>= fun _ =>
          (postRequest publicRoles hash F mode D sessions programL monitor A post
            tree).run s
        else (postRequest publicRoles hash F mode D sessions programL monitor A post
            tree).run s)).run wL)
      ((simulateQ worldImpl ((postRequest publicRoles hash F mode D sessions
          programR monitor A post tree).run s)).run wR) := by
  simp only [postRequest, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hlt : s.held.kept.length < sessions
  · simp only [hlt, ↓reduceIte] at old ⊢
    obtain ⟨m, hm, first⟩ := old
    rw [← bind_assoc]
    refine ⟨m, hm, bind_post_transports post lifts s tree _ _ wL wR first fun z hz => ?_⟩
    have hz' : z.1 ∈ support (clear >>= fun _ => (sessionRequest publicRoles hash mode
        D sessions programL monitor A tree).run s) := by
      have h : z.1 ∈ support ((simulateQ worldImpl (clear >>= fun _ => (sessionRequest publicRoles hash mode D sessions programL monitor A tree).run s)).run' wL) := by
        rw [StateT.run'_eq, support_map]
        exact ⟨z, hz, rfl⟩
      exact support_simulateQ_run'_subset _ _ _ h
    rw [mem_support_bind_iff] at hz'
    obtain ⟨_, -, hz'⟩ := hz'
    exact sessionRequest_keptCons hash F mode D sessions programL monitor A tree s hlt
      _ hz'
  · simp only [hlt, ↓reduceIte, StateT.run_pure, Prod.mk.eta, bind_pure] at old ⊢
    exact old

section HybridPost

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
  (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
  (shifts : List (List Bit))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- The oracles of `main` in the hybrid game with the step `post` after each ceremony below the
limit. -/
private def readPostImpl {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out)) :
    QueryImpl ((unifSpec + StreamWorld hs C) +
        ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State))
      (StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld hs C))) := fun t =>
  match t with
  | .inr (.inl (.inl tree)) => StateT.mk fun s =>
      let request := postRequest publicRoles (hiddenHash real D) F mode D sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash real D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams.net post tree
      if s.held.kept.length < sessions then
        (sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
          (F.program (gameParam D keys) tree)
        >>= fun _ => request.run s
      else request.run s
  | t => readSessionImpl real K F mode D sessions keys fresh pairs shifts monitor A t

end HybridPost

/-- `readSessionImpl_step` with an allowed step `post` after each ceremony below the limit. -/
private theorem readPostImpl_step (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Fintype E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (input : InputContract real K mode F.Pub)
    (and : AndContract real K mode F.Pub) (out : OutContract real K mode F.Pub)
    (rerand : RerandContract real K mode F.Pub)
    (check : CheckContract real K mode F.Pub)
    («open» : OpenContract real K mode F.Pub)
    («public» : PublicContract real K mode F.Pub)
    (hashOnly : HashOnly hs C real.toHash)
    (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out))
    (lifts : PostLifts post)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) (ε : ℝ≥0∞)
    (err : ∀ tree, Program.emulationError E
      (F.program (gameParam D keys) tree) ≤ ε)
    (t : ((unifSpec + StreamWorld hs C) +
        ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)).Domain)
    (ht : IsNoStreamCall t) (n : ℕ)
    (x y : SessionState F A.liftStreams.net.State X.liftStreams.State × World hs C)
    (h : MainRel sessions n x y) :
    ∃ m ≤ n, Transports ((n - m : ℕ) * ε)
      (fun a b => a.1.1 = b.1.1 ∧ MainRel sessions m (a.1.2, a.2) (b.1.2, b.2))
      ((simulateQ worldImpl ((readPostImpl real K F mode D sessions keys fresh
          pairs shifts monitor A post t).run x.1)).run x.2)
      ((simulateQ worldImpl ((postImpl publicRoles (hiddenHash real D) F mode D
          sessions
          (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
            (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
            fun i => (keys i).map (hiddenKeys D fresh pairs i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          A.liftStreams post t).run y.1)).run y.2) := by
  have old := readSessionImpl_step real K F mode input and out rerand check «open»
    «public» hashOnly D sessions monitor A keys differ shaped fresh pairs shifts ε err
  rcases t with t | ((tree | q) | t)
  · exact old _ ht n x y h
  swap
  · exact old _ ht n x y h
  swap
  · exact old _ ht n x y h
  obtain ⟨s, wL⟩ := x
  obtain ⟨s', wR⟩ := y
  have hs : s = s' := h.1
  subst hs
  have first := old (.inr (.inl (.inl tree))) ht n (s, wL) (s, wR) h
  have oldL : (readSessionImpl real K F mode D sessions keys fresh pairs shifts
      monitor A (.inr (.inl (.inl tree)))).run s =
      if s.held.kept.length < sessions then
        (sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
          (F.program (gameParam D keys) tree)
        >>= fun _ => (sessionRequest publicRoles (hiddenHash real D) mode D sessions
          (localSessionParties fun session i =>
            sessionParty F (hiddenHash real D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          A.liftStreams.net tree).run s
      else (sessionRequest publicRoles (hiddenHash real D) mode D sessions
          (localSessionParties fun session i =>
            sessionParty F (hiddenHash real D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          A.liftStreams.net tree).run s := rfl
  have stepL : (readPostImpl real K F mode D sessions keys fresh pairs shifts monitor A
      post (.inr (.inl (.inl tree)))).run s =
      if s.held.kept.length < sessions then
        (sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
          (F.program (gameParam D keys) tree)
        >>= fun _ => (postRequest publicRoles (hiddenHash real D) F mode D sessions
          (localSessionParties fun session i =>
            sessionParty F (hiddenHash real D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          A.liftStreams.net post tree).run s
      else (postRequest publicRoles (hiddenHash real D) F mode D sessions
          (localSessionParties fun session i =>
            sessionParty F (hiddenHash real D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          A.liftStreams.net post tree).run s := rfl
  have stepR : (postImpl publicRoles (hiddenHash real D) F mode D sessions
      (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
        (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
        fun i => (keys i).map (hiddenKeys D fresh pairs i))
      (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
      A.liftStreams post (.inr (.inl (.inl tree)))).run s =
      (postRequest publicRoles (hiddenHash real D) F mode D sessions
        (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
          (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
          fun i => (keys i).map (hiddenKeys D fresh pairs i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams.net post tree).run s := rfl
  have oldR : (mpcImpl publicRoles (hiddenHash real D) mode D sessions
      (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
        (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
        fun i => (keys i).map (hiddenKeys D fresh pairs i))
      (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
      A.liftStreams (.inr (.inl (.inl tree)))).run s =
      (sessionRequest publicRoles (hiddenHash real D) mode D sessions
        (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
          (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
          fun i => (keys i).map (hiddenKeys D fresh pairs i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams.net tree).run s := rfl
  dsimp only at first ⊢
  rw [oldL, oldR] at first
  rw [stepL, stepR]
  refine postRequest_step (hiddenHash real D) F mode D sessions
    (localSessionParties fun session i =>
      sessionParty F (hiddenHash real D) K mode session i (keys i))
    (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
      (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
      fun i => (keys i).map (hiddenKeys D fresh pairs i))
    (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
    A.liftStreams.net post lifts s tree
    ((sessionRunOf F D keys fresh pairs tree
      (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
      (F.program (gameParam D keys) tree))
    wL wR first

/-- `readMain_transports` with an allowed step `post` after each ceremony below the limit. -/
private theorem readPostMain_transports (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Fintype E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (input : InputContract real K mode F.Pub)
    (and : AndContract real K mode F.Pub) (out : OutContract real K mode F.Pub)
    (rerand : RerandContract real K mode F.Pub)
    (check : CheckContract real K mode F.Pub)
    («open» : OpenContract real K mode F.Pub)
    («public» : PublicContract real K mode F.Pub)
    (hashOnly : HashOnly hs C real.toHash)
    (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out))
    (lifts : PostLifts post)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) (ε : ℝ≥0∞)
    (err : ∀ tree, Program.emulationError E
      (F.program (gameParam D keys) tree) ≤ ε)
    {β : Type} (main : OracleComp ((unifSpec + StreamWorld hs C) +
        ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)) β)
    (allowed : AllQueriesSatisfy main (IsNoStreamCall (hs := hs) (C := C)
      (spec := (SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)))
    (s : SessionState F A.liftStreams.net.State X.liftStreams.State) (wL wR : World hs C)
    (hw : wL.1 = wR.1)
    (later : ∀ tree attempt, sessionAttempts tree s.held.kept ≤ attempt →
      WindowFresh (F.session tree attempt) wL ∧ WindowFresh (F.session tree attempt) wR) :
    Transports (sessions * ε) (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1)
      ((simulateQ worldImpl ((simulateQ (readPostImpl real K F mode D sessions
          keys fresh pairs shifts monitor A post) main).run s)).run wL)
      ((simulateQ worldImpl ((simulateQ (postImpl publicRoles (hiddenHash real D) F
          mode D sessions
          (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
            (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
            fun i => (keys i).map (hiddenKeys D fresh pairs i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          A.liftStreams post) main).run s)).run wR) := by
  have budget := transports_simulateQ_budget worldImpl _ _ _ (MainRel sessions) ε
    (fun t ht n x y hxy => readPostImpl_step real K F mode input and out rerand check
      «open» «public» hashOnly D sessions monitor A post lifts keys differ shaped fresh
      pairs shifts ε err t ht n x y hxy) main allowed sessions (s, wL) (s, wR)
    ⟨rfl, hw, Nat.le_add_right _ _, later⟩
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_ budget
  rintro ⟨⟨r, s₁⟩, z⟩ ⟨⟨r', s₂⟩, z'⟩ ⟨h₁, m, h₂, h₃, -⟩
  exact ⟨Prod.ext h₁ h₂, h₃⟩

/-- `readSessionImpl_law` with a step `post` after each ceremony below the limit. -/
private theorem readPostImpl_law (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (D : Coalition C) (sessions : ℕ)
    (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out))
    {β : Type} (main : OracleComp ((unifSpec + StreamWorld hs C) +
        ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)) β)
    (s : SessionState F A.liftStreams.net.State X.liftStreams.State) (w : World hs C)
    (q : β × SessionState F A.liftStreams.net.State X.liftStreams.State → Prop) :
    Pr{let z ← law ((simulateQ (readPostImpl real K F mode D sessions keys fresh
        pairs shifts monitor A post) main).run s) w}[q z] =
      Pr{let z ← law ((simulateQ (postImpl publicRoles (hiddenHash real D) F mode D
        sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash real D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams post) main).run s) w}[q z] := by
  set implL := readPostImpl real K F mode D sessions keys fresh pairs shifts
    monitor A post with hL
  set implR := postImpl publicRoles (hiddenHash real D) F mode D sessions
    (localSessionParties fun session i =>
      sessionParty F (hiddenHash real D) K mode session i (keys i))
    (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
    A.liftStreams post with hR
  induction main using OracleComp.inductionOn generalizing s w with
  | pure b => rfl
  | query_bind t k ih =>
    have split : ∀ (impl : QueryImpl ((unifSpec + StreamWorld hs C) +
          ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State))
          (StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld hs C)))),
        (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
          (impl t).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 :=
      fun _ => by simp
    rw [split, split]
    have rest := prEvent_law_bind_congr ((implL t).run s)
      (fun p => (simulateQ implL (k p.1)).run p.2) (fun p => (simulateQ implR (k p.1)).run p.2) w q
      (fun p w' => ih p.1 p.2 w')
    rw [rest]
    have first : ∀ (cont : _ → OracleComp (unifSpec + StreamWorld hs C)
          (β × SessionState F A.liftStreams.net.State X.liftStreams.State)),
        Pr{let z ← law ((implL t).run s >>= cont) w}[q z] =
          Pr{let z ← law ((implR t).run s >>= cont) w}[q z] := by
      intro cont
      rcases t with ((n' | x' | x') | ((tree | q') | (_ | state)))
      · rfl
      · rfl
      · rfl
      · have lifted : (implL (.inr (.inl (.inl tree)))).run s =
            if s.held.kept.length < sessions then
              (sessionRunOf F D keys fresh pairs tree
                (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
                (F.program (gameParam D keys) tree)
              >>= fun _ => (implR (.inr (.inl (.inl tree)))).run s
            else (implR (.inr (.inl (.inl tree)))).run s := rfl
        rw [lifted]
        by_cases hlt : s.held.kept.length < sessions
        · simp only [hlt, ↓reduceIte]
          rw [bind_assoc]
          exact prEvent_law_drop_all q _ _ w
        · simp only [hlt, ↓reduceIte]
      · rfl
      · rfl
      · rfl
    exact first _

/-- `realMain_transports` with an allowed step `post` after each ceremony below the limit. -/
private theorem postMain_transports (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Fintype E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (input : InputContract real K mode F.Pub)
    (and : AndContract real K mode F.Pub) (out : OutContract real K mode F.Pub)
    (rerand : RerandContract real K mode F.Pub)
    (check : CheckContract real K mode F.Pub)
    («open» : OpenContract real K mode F.Pub)
    («public» : PublicContract real K mode F.Pub)
    (hashOnly : HashOnly hs C real.toHash)
    (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out))
    (lifts : PostLifts post)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (ε : ℝ≥0∞)
    (err : ∀ tree, Program.emulationError E
      (F.program (gameParam D keys) tree) ≤ ε)
    (s : SessionState F A.liftStreams.net.State X.liftStreams.State) (w : World hs C)
    (later : ∀ tree attempt, sessionAttempts tree s.held.kept ≤ attempt →
      WindowFresh (F.session tree attempt) w) :
    Transports (sessions * ε) (· = ·)
      (law ((simulateQ (postImpl publicRoles (hiddenHash real D) F mode D
        sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash real D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams post) A.liftStreams.main).run s) w)
      (law ((simulateQ (postImpl publicRoles (hiddenHash real D) F mode D
          sessions
          (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
            (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
            fun i => (keys i).map (hiddenKeys D fresh pairs i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          A.liftStreams post) A.liftStreams.main).run s) w) := by
  have hybrid : Transports 0 (· = ·)
      (law ((simulateQ (postImpl publicRoles (hiddenHash real D) F mode D
        sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash real D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams post) A.liftStreams.main).run s) w)
      (law ((simulateQ (readPostImpl real K F mode D sessions keys fresh pairs []
        monitor A post) A.liftStreams.main).run s) w) :=
    transports_of_prEvent_eq fun a =>
      (readPostImpl_law real K F mode D sessions keys fresh pairs [] monitor A post
        A.liftStreams.main s w (· = a)).symm
  have emulated := readPostMain_transports real K F mode input and out rerand check
    «open» «public» hashOnly D sessions monitor A post lifts keys differ shaped fresh
    pairs [] ε err A.liftStreams.main (liftStreams_main_noStreamCall A) s w w rfl
    (fun tree attempt h => ⟨later tree attempt h, later tree attempt h⟩)
  refine transports_trans_eq hybrid ?_
  simp only [law, StateT.run'_eq]
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_ (transports_map_map emulated _ _)
  rintro a b ⟨a₀, b₀, ⟨h, -⟩, rfl, rfl⟩
  exact h

/-- `shadowRest_transports` with an allowed step `post` after each ceremony below the limit. -/
theorem postShadowRest_transports (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Fintype E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (input : InputContract real K mode F.Pub)
    (and : AndContract real K mode F.Pub) (out : OutContract real K mode F.Pub)
    (rerand : RerandContract real K mode F.Pub)
    (check : CheckContract real K mode F.Pub)
    («open» : OpenContract real K mode F.Pub)
    («public» : PublicContract real K mode F.Pub)
    (hashOnly : HashOnly hs C real.toHash)
    (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld hs C)) (C.Party → Option F.Out))
    (lifts : PostLifts post) (state : A.liftStreams.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool)
    (differ : seedsDiffer D (committed ok keys) = false) (shaped : KeysShaped D (committed ok keys))
    (w : World hs C) (empty : ∀ x, w.2 x = none) :
    Transports (sessions * MpcFamily.emulationError F E) (· = ·)
      (law ((simulateQ (postImpl publicRoles (hiddenHash real D) F mode D
        sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash real D) K mode session i (committed ok keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams post) A.liftStreams.main).run
          (seedGenState D state keys ok X.liftStreams.init)) w)
      (law (do
        let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld hs C)
        let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld hs C)
        let shadow : C.Party → Option (Tsig.Keys C) := fun i =>
          (keys i).map (hiddenKeys D fresh pairs i)
        (simulateQ (postImpl publicRoles (hiddenHash real D) F mode D sessions
          (emulatedSessionParties F (hiddenHash real D) K mode D
            (gameSeeds D (committed ok keys)) (gameSeeds D (committed ok shadow))
            (committed ok shadow))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          A.liftStreams post) A.liftStreams.main).run
            (seedGenState D state keys ok X.liftStreams.init))
        w) := by
  set realRun := (simulateQ (postImpl publicRoles (hiddenHash real D) F mode D
    sessions
    (localSessionParties fun session i =>
      sessionParty F (hiddenHash real D) K mode session i (committed ok keys i))
    (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
    A.liftStreams post) A.liftStreams.main).run (seedGenState D state keys ok X.liftStreams.init)
    with hRealRun
  refine transports_trans_eq
    (y := law (liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld hs C) >>= fun _ =>
      liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld hs C) >>= fun _ => realRun) w)
    (transports_of_prEvent_eq fun a => ((prEvent_law_drop_all (· = a) _ _ w).trans
      (prEvent_law_drop_all (· = a) _ realRun w)).symm) ?_
  refine transports_law_liftComp _ _ _ w fun fresh => ?_
  refine transports_law_liftComp _ _ _ w fun pairs => ?_
  have shadow : committed ok (fun i => (keys i).map (hiddenKeys D fresh pairs i)) =
      fun i => (committed ok keys i).map (hiddenKeys D fresh pairs i) := by
    funext i
    cases ok <;> rfl
  dsimp only
  rw [shadow]
  exact postMain_transports real K F mode input and out rerand check «open» «public»
    hashOnly D sessions monitor A post lifts (committed ok keys) differ shaped fresh pairs
    _ (fun tree => MpcFamily.program_emulationError_le F
      (gameParam D (committed ok keys)) tree)
    (seedGenState D state keys ok X.liftStreams.init) w
    (fun _ _ _ x hx => absurd hx (by simp [empty x]))

end ThresholdLeanXmss.Mpc

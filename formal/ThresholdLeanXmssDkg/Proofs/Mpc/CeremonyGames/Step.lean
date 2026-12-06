module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Run
public import ThresholdLeanXmssDkg.Proofs.Mpc.RunWindow

/-!
# One ceremony keeps the relation of the two games

The relation of the game with the real runs and of the game with the emulated runs on shadow keys
between two sessions, and one ceremony with its vote that keeps it.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
  [∀ t, SampleableType (hs.Range t)]

/-! ## The relation of the two games between two sessions -/

/-- **Fresh session window.** The stream cache has no input with a round label in the session
window. -/
def WindowFresh (j : ℕ) (w : World hs C) : Prop :=
  ∀ x : StreamInput C, (w.2 x).isSome → ¬ (j * labelSpace ≤ x.2.1 ∧ x.2.1 < (j + 1) * labelSpace)

variable {F : MpcFamily C} in
/-- **Relation between sessions.** The runs agree on the result, game state and hash cache. Future
session windows are fresh in both worlds. -/
def SessionRel {β σ α : Type} (x y : (β × SessionState F σ α) × World hs C) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧
    ∀ tree attempt, sessionAttempts tree x.1.2.held.kept ≤ attempt →
      WindowFresh (F.session tree attempt) x.2 ∧ WindowFresh (F.session tree attempt) y.2

omit [∀ t, SampleableType (hs.Range t)] in
/-- A round label is in the window of at most one session. -/
theorem session_eq_of_windows {j j' ρ : ℕ} (h : j * labelSpace ≤ ρ ∧ ρ < (j + 1) * labelSpace)
    (h' : j' * labelSpace ≤ ρ ∧ ρ < (j' + 1) * labelSpace) : j = j' := by
  have a : j < j' + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h.1 h'.2)
  have b : j' < j + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h'.1 h.2)
  omega

variable {F : MpcFamily C} in
omit [∀ t, SampleableType (hs.Range t)] in
/-- The vote steps of a ceremony add the tree and the kept outputs to the kept list. -/
private theorem sessionVote_kept {α : Type} (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F A.State α) (state : A.State)
    (outputs : C.Party → Option F.Out)
    (z : (C.Party → Option F.Out) × SessionState F A.State α)
    (hz : z ∈ support ((sessionVote publicRoles real D monitor A tree s state outputs).run s)) :
    z.2.held.kept = (tree, z.1) :: s.held.kept := by
  rw [sessionVote_run] at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  rfl

variable {F : MpcFamily C} in
/-- The lifted vote steps of a ceremony keep each cached stream input, and they add the tree and
the kept outputs to the kept list. -/
private theorem sessionVote_keeps {α : Type} (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F A.State α) (state : A.State)
    (outputs : C.Party → Option F.Out) (win : ℕ → Prop) :
    StateKeeps win (simulateQ worldImpl (Dkg.liftStreams (C := C)
        ((sessionVote publicRoles real D monitor A tree s state outputs).run s)))
      fun z => z.2.held.kept = (tree, z.1) :: s.held.kept := by
  intro w z hz
  refine ⟨keepsOutside_liftStreams win _ w z hz, sessionVote_kept real D monitor A tree s state
    outputs z.1 ?_⟩
  have h₁ : z.1 ∈ support ((simulateQ worldImpl (Dkg.liftStreams (C := C)
      ((sessionVote publicRoles real D monitor A tree s state outputs).run s))).run' w) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨z, hz, rfl⟩
  exact support_simulateQ_subset _ _ (support_simulateQ_run'_subset worldImpl _ w h₁)

omit [∀ t, SampleableType (hs.Range t)] in
/-- The computation of the shifts calls only the hash oracles. -/
private theorem shifts_allQueries {P : Type} (real : Hash C (OracleComp (unifSpec + hs)))
    (hashOnly : HashOnly hs C real.toHash) (D : Coalition C) (dealer seeds : C.Term → Seed)
    (p : Program P) (pub : P) :
    AllQueriesSatisfy (p.shifts (hiddenHash real D).toHash dealer seeds pub) (IsWorldHash hs C) := by
  unfold Program.shifts
  exact allQueriesSatisfy_bind (allQueries_clearFrom _
    (fun input => allQueries_liftStreams (hashOnly.1 input))
    (fun seed x => allQueries_liftStreams (hashOnly.2 seed x)) _ _ p _)
    fun _ => allQueriesSatisfy_pure _ _

/-- One real ceremony on the held keys after the read of the clear evaluation keeps each cached
stream input outside the window of its session, and it adds the tree and the kept outputs to the
kept list. -/
theorem heldSession_keeps {α : Type} (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (hashOnly : HashOnly hs C real.toHash)
    (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F (liftNet (C := C) A).State α)
    (hlen : s.held.kept.length < sessions)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) :
    StateKeeps (sessionRunOf F D keys fresh pairs tree
        (F.session tree (sessionAttempts tree s.held.kept)) shifts).window
      (simulateQ worldImpl ((sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
          (F.program (gameParam D keys) tree)
        >>= fun _ =>
        (sessionRequest publicRoles (hiddenHash real D) mode D sessions
          (localSessionParties fun session i =>
            sessionParty F (hiddenHash real D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          (liftNet (C := C) A) tree).run s))
      fun z => z.2.held.kept = (tree, z.1) :: s.held.kept := by
  rw [simulateQ_bind]
  refine stateKeeps_bind (Q := fun _ => True) (fun w z hz => ⟨fun x _ => by
      rw [(replays_of_allQueries (Run.allQueries_clear real hashOnly _ _) w z hz).1], trivial⟩)
    fun _ _ => ?_
  intro w z hz
  rw [heldSession_run (hiddenHash real D) K F mode D sessions _ (liftNet (C := C) A)
    tree s hlen w keys differ shaped fresh pairs shifts] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨c, hc, hz⟩ := hz
  have h₁ := (runsStayInWindow real K mode (P := F.Pub)
    _ (sessionRunOf_proper F D keys fresh pairs tree _ shifts) A keys
    s.adversary w _).1 c hc
  rw [sessionVote_hiddenHash real D monitor A tree s c.1.1 _ s] at hz
  obtain ⟨h₂, h₃⟩ := sessionVote_keeps real D monitor A tree s c.1.1 _ _ c.2 z hz
  exact ⟨fun x hx => (h₂ x hx).trans (h₁ x hx), h₃⟩

/-- One emulated ceremony on the keys `hiddenKeys` of the held keys keeps each cached stream input
outside the window of its session, and it adds the tree and the kept outputs to the kept list. -/
private theorem shadowSession_keeps {α : Type} (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (hashOnly : HashOnly hs C real.toHash)
    (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F (liftNet (C := C) A).State α)
    (hlen : s.held.kept.length < sessions)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) :
    StateKeeps (sessionRunOf F D keys fresh pairs tree
        (F.session tree (sessionAttempts tree s.held.kept)) shifts).window
      (simulateQ worldImpl ((sessionRequest publicRoles (hiddenHash real D) mode
          D sessions
          (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
            (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
            fun i => (keys i).map (hiddenKeys D fresh pairs i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          (liftNet (C := C) A) tree).run s))
      fun z => z.2.held.kept = (tree, z.1) :: s.held.kept := by
  intro w z hz
  rw [shadowSession_run (hiddenHash real D) K F mode D sessions _ (liftNet (C := C) A)
    tree s hlen w keys differ shaped fresh pairs _ (fun _ => rfl) _ _ shifts] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, c, hc, hz⟩ := hz
  have h₀ := (replays_of_allQueries (shifts_allQueries real hashOnly D _ _ _ _) w y hy).1
  have h₁ := (runsStayInWindow real K mode (P := F.Pub)
    { sessionRunOf F D keys fresh pairs tree
        (F.session tree (sessionAttempts tree s.held.kept)) shifts with shifts := y.1 }
    (sessionRunOf_proper F D keys fresh pairs tree
      (F.session tree (sessionAttempts tree s.held.kept)) shifts) A
    (fun i => (keys i).map (hiddenKeys D fresh pairs i)) s.adversary y.2
    (F.fuel mode)).2 c hc
  rw [sessionVote_hiddenHash real D monitor A tree s c.1.1 _ s] at hz
  obtain ⟨h₂, h₃⟩ := sessionVote_keeps real D monitor A tree s c.1.1 _ _ c.2 z hz
  exact ⟨fun x hx => by rw [h₂ x hx, h₁ x hx, h₀], h₃⟩

variable {F : MpcFamily C} in
omit [∀ t, SampleableType (hs.Range t)] in
/-- A ceremony of one tree adds no attempt to another tree. -/
theorem sessionAttempts_le_cons (tree : F.Request) (x : F.Request × (C.Party → Option F.Out))
    (rest : List (F.Request × (C.Party → Option F.Out))) :
    sessionAttempts tree rest ≤ sessionAttempts tree (x :: rest) := by
  simp only [sessionAttempts, List.countP_cons]
  split <;> omega

/-- From related states, a real ceremony with the clear read and an emulated ceremony on shadow
keys preserve the relation through the vote, up to the program's emulation error. In particular,
later session windows remain fresh. -/
theorem heldSession_keepsRel {α : Type} (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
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
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F (liftNet (C := C) A).State α)
    (hlen : s.held.kept.length < sessions)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) (wL wR : World hs C) (hw : wL.1 = wR.1)
    (later : ∀ tree' attempt, sessionAttempts tree' s.held.kept ≤ attempt →
      WindowFresh (F.session tree' attempt) wL ∧ WindowFresh (F.session tree' attempt) wR) :
    Transports (Program.emulationError E
        (F.program (gameParam D keys) tree))
      SessionRel
      ((simulateQ worldImpl ((sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
          (F.program (gameParam D keys) tree)
        >>= fun _ =>
        (sessionRequest publicRoles (hiddenHash real D) mode D sessions
          (localSessionParties fun session i =>
            sessionParty F (hiddenHash real D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          (liftNet (C := C) A) tree).run s)).run wL)
      ((simulateQ worldImpl ((sessionRequest publicRoles (hiddenHash real D) mode
          D sessions
          (emulatedSessionParties F (hiddenHash real D) K mode D (gameSeeds D keys)
            (gameSeeds D fun i => (keys i).map (hiddenKeys D fresh pairs i))
            fun i => (keys i).map (hiddenKeys D fresh pairs i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          (liftNet (C := C) A) tree).run s)).run wR) := by
  have freshOf : ∀ w : World hs C, WindowFresh (F.session tree (sessionAttempts tree s.held.kept)) w →
      FreshFrom (sessionRunOf F D keys fresh pairs tree
        (F.session tree (sessionAttempts tree s.held.kept)) shifts)
        (F.session tree (sessionAttempts tree s.held.kept) * labelSpace) w :=
    fun w h x hx win => absurd win (h x hx)
  have base := heldSession_transports real K F mode input and out rerand check «open»
    «public» hashOnly D sessions monitor A tree s hlen keys differ shaped fresh pairs shifts
    wL wR hw (freshOf wL (later tree _ le_rfl).1) (freshOf wR (later tree _ le_rfl).2)
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_ (transports_support base _ _
    (fun z hz => heldSession_keeps real K F mode hashOnly D sessions monitor A
      tree s hlen keys differ shaped fresh pairs shifts wL z hz)
    (fun z hz => shadowSession_keeps real K F mode hashOnly D sessions monitor
      A tree s hlen keys differ shaped fresh pairs shifts wR z hz))
  rintro a b ⟨⟨h₁, h₂⟩, ⟨keepL, keptL⟩, ⟨keepR, -⟩⟩
  refine ⟨h₁, h₂, fun tree' attempt hle => ?_⟩
  rw [keptL] at hle
  have hne : F.session tree' attempt ≠ F.session tree (sessionAttempts tree s.held.kept) := by
    intro e
    obtain ⟨rfl, rfl⟩ := F.session_injective e
    rw [sessionAttempts_cons] at hle
    omega
  obtain ⟨freshL, freshR⟩ := later tree' attempt (le_trans (sessionAttempts_le_cons _ _ _) hle)
  have keep : ∀ w w' : World hs C, SameOutside (sessionRunOf F D keys fresh pairs tree
      (F.session tree (sessionAttempts tree s.held.kept)) shifts).window w w' →
      WindowFresh (F.session tree' attempt) w → WindowFresh (F.session tree' attempt) w' := by
    intro w w' same hf x hx win
    have outside : ¬ (sessionRunOf F D keys fresh pairs tree
        (F.session tree (sessionAttempts tree s.held.kept)) shifts).window x.2.1 :=
      fun h => hne (session_eq_of_windows win h)
    rw [same x outside] at hx
    exact hf x hx win
  exact ⟨keep wL a.2 keepL freshL, keep wR b.2 keepR freshR⟩

end ThresholdLeanXmss.Mpc

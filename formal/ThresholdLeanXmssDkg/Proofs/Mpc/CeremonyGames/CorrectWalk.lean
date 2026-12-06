module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CorrectStep

/-!
# Correctness across ceremony requests

Each ceremony below the session limit spends one unit of the budget. Iteration bounds the
probability that the monitor flags a wrong tree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open ThresholdLeanXmss.Mpc (Transports)

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- A bound on the loss of `G` is a transport of a computation to itself along equality and `G`. -/
private theorem transports_diag {α : Type} {x : ProbComp α} {G : α → Prop} {δ : ℝ≥0∞}
    (h : Pr{let a ← x}[¬ G a] ≤ δ) : Transports δ (fun a b => a = b ∧ G a) x x := by
  intro p q hpq
  calc Pr{let a ← x}[p a] ≤ Pr{let a ← x}[q a ∨ ¬ G a] :=
        prEvent_mono_of_support x _ _ fun a _ hp => by
          by_cases hg : G a
          · exact Or.inl (hpq a a ⟨rfl, hg⟩ hp)
          · exact Or.inr hg
    _ ≤ Pr{let a ← x}[q a] + Pr{let a ← x}[¬ G a] := prEvent_or_le _ _ _
    _ ≤ Pr{let a ← x}[q a] + δ := by gcongr

variable {F : MpcFamily C} in
/-- **Good state of the walk.** The held keys and cached table agree with the initial data. The
remaining budget covers later sessions, their stream windows are fresh, and a raised flag implies
a copy hash collision. -/
def CorrectGood (aes : Aes) (Th : HashInput → HashOutput) (sessions : ℕ)
    (keys : C.Party → Option (Tsig.Keys C)) {σ α : Type} (n : ℕ)
    (x : SessionState F σ α × World HashSpec C) : Prop :=
  x.1.held.keys = keys ∧ baseCache Th ≤ x.2.1 ∧ sessions ≤ n + x.1.held.kept.length ∧
    (∀ tree attempt, sessionAttempts tree x.1.held.kept ≤ attempt →
      WindowFresh (F.session tree attempt) x.2) ∧
    (x.1.flag = true → ¬ NoCopyCollision (romHash C aes) x.2)

variable {F : MpcFamily C} in
/-- A step that keeps the held state and the flag, that keeps each cached stream input and that
adds only cells to the hash cache keeps the good states. -/
private theorem CorrectGood.of_keep {aes : Aes} {Th : HashInput → HashOutput} {sessions : ℕ}
    {keys : C.Party → Option (Tsig.Keys C)} {σ α : Type} {n : ℕ} {s s₂ : SessionState F σ α}
    {w w₂ : World HashSpec C} (h : CorrectGood aes Th sessions keys n (s, w))
    (held : s₂.held = s.held) (flag : s₂.flag = s.flag) (cache : w.1 ≤ w₂.1)
    (streams : SameOutside (fun _ => False) w w₂) :
    CorrectGood aes Th sessions keys n (s₂, w₂) := by
  obtain ⟨hk, hb, hle, later, hf⟩ := h
  have keys₂ : s₂.held.keys = keys := by rw [held]; exact hk
  have base₂ : baseCache Th ≤ w₂.1 := le_trans hb cache
  have budget₂ : sessions ≤ n + s₂.held.kept.length := by rw [held]; exact hle
  have later₂ : ∀ tree attempt, sessionAttempts tree s₂.held.kept ≤ attempt →
      WindowFresh (F.session tree attempt) w₂ := by
    intro tree attempt ha x hx
    rw [held] at ha
    rw [streams x id] at hx
    exact later tree attempt ha x hx
  have flag₂ : s₂.flag = true → ¬ NoCopyCollision (romHash C aes) w₂ := by
    intro hf₂ hno
    rw [flag] at hf₂
    exact hf hf₂ (noCopyCollision_of_le aes cache hno)
  exact ⟨keys₂, base₂, budget₂, later₂, flag₂⟩

variable {F : MpcFamily C} in
/-- A lifted computation of the hash world keeps the good states, when it keeps the held state and
the flag. -/
private theorem correctGood_lift {aes : Aes} {Th : HashInput → HashOutput} {sessions : ℕ}
    {keys : C.Party → Option (Tsig.Keys C)} {σ α β γ : Type} {n : ℕ} (s : SessionState F σ α)
    (oa : OracleComp (unifSpec + HashSpec) β) (f : β → γ × SessionState F σ α)
    (held : ∀ b, (f b).2.held = s.held) (flag : ∀ b, (f b).2.flag = s.flag) (w : World HashSpec C)
    (h : CorrectGood aes Th sessions keys n (s, w)) :
    ∀ z ∈ support ((simulateQ worldImpl (f <$> Dkg.liftStreams (C := C) oa)).run w),
      CorrectGood aes Th sessions keys n (z.1.2, z.2) := by
  intro z hz
  have cache : w.1 ≤ z.2.1 := cache_le_of_mem_support (f <$> Dkg.liftStreams (C := C) oa) w z hz
  rw [simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨r, hr, hrz⟩ := hz
  have streams : SameOutside (fun _ => False) w z.2 := by
    rw [← hrz]
    intro x _
    rw [simulateQ_liftStreams] at hr
    simp only [support_map, Set.mem_image] at hr
    obtain ⟨r', _, rfl⟩ := hr
    rfl
  have heldz : z.1.2.held = s.held := by rw [← hrz]; exact held r.1
  have flagz : z.1.2.flag = s.flag := by rw [← hrz]; exact flag r.1
  exact h.of_keep heldz flagz cache streams

/-- `heldSession_keeps` for each instance of the equality of the hash inputs. -/
private theorem heldSession_keeps_decEq {ι : Type} [inst : DecidableEq ι] {hs : OracleSpec ι}
    [∀ t, SampleableType (hs.Range t)] {α : Type} (real : Hash C (OracleComp (unifSpec + hs)))
    [Field E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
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
      (simulateQ (worldImpl (hs := hs) (C := C)) ((sessionRunOf F D keys fresh pairs
          tree (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
          (F.program (gameParam D keys) tree)
        >>= fun _ =>
        (sessionRequest publicRoles (hiddenHash real D) mode D sessions
          (localSessionParties fun session i =>
            sessionParty F (hiddenHash real D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          (liftNet (C := C) A) tree).run s))
      fun z => z.2.held.kept = (tree, z.1) :: s.held.kept := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact heldSession_keeps real K F mode hashOnly D sessions monitor A tree s
    hlen keys differ shaped fresh pairs shifts

variable {F : MpcFamily C} in
/-- The vote steps of a ceremony keep the held keys and add the tree and the kept outputs to the
kept list. -/
private theorem sessionVote_held {ι : Type} {hs : OracleSpec ι} {α : Type}
    (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F A.State α) (state : A.State)
    (outputs : C.Party → Option F.Out)
    (z : (C.Party → Option F.Out) × SessionState F A.State α)
    (hz : z ∈ support ((sessionVote publicRoles real D monitor A tree s state outputs).run s)) :
    z.2.held = ⟨s.held.keys, (tree, z.1) :: s.held.kept⟩ := by
  rw [sessionVote_run] at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  rfl

/-- The steps of a ceremony in the game with the read keep the held keys. -/
private theorem heldSession_heldKeys {α : Type} (real : Hash C (OracleComp (unifSpec + HashSpec)))
    [Field E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + HashSpec) Bool)
    (A : NetAdversary HashSpec C E) (tree : F.Request) (s : SessionState F (liftNet (C := C) A).State α)
    (hlen : s.held.kept.length < sessions)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) (w : World HashSpec C) :
    ∀ z ∈ support ((simulateQ worldImpl ((sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear real
          (F.program (gameParam D keys) tree)
        >>= fun _ =>
        (sessionRequest publicRoles (hiddenHash real D) mode D sessions
          (localSessionParties fun session i =>
            sessionParty F (hiddenHash real D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          (liftNet (C := C) A) tree).run s)).run w),
      z.1.2.held = ⟨s.held.keys, (tree, z.1.1) :: s.held.kept⟩ := by
  intro z hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨x, -, hz⟩ := hz
  rw [heldSession_run (hiddenHash real D) K F mode D sessions _ (liftNet (C := C) A)
    tree s hlen x.2 keys differ shaped fresh pairs shifts, mem_support_bind_iff] at hz
  obtain ⟨c, -, hz⟩ := hz
  rw [sessionVote_hiddenHash real D monitor A tree s c.1.1 _ s] at hz
  have h₁ : z.1 ∈ support ((simulateQ worldImpl (Dkg.liftStreams (C := C)
      ((sessionVote publicRoles real D monitor A tree s c.1.1
        fun i => (c.1.2 i).map F.outOf).run s))).run' c.2) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨z, hz, rfl⟩
  have h₂ := support_simulateQ_subset _ _ (support_simulateQ_run'_subset worldImpl _ c.2 h₁)
  exact sessionVote_held real D monitor A tree s c.1.1 _ z.1 h₂

/-- A computation of the world after which each state is good has no bad state. -/
private theorem prEvent_not_le_of_forall {α : Type} (x : ProbComp α) (G : α → Prop) (ε : ℝ≥0∞)
    (h : ∀ z ∈ support x, G z) : Pr{let z ← x}[¬ G z] ≤ ε :=
  le_trans (le_of_eq ((prEvent_eq_zero_iff _ _).2 fun z hz hn => hn (h z hz))) bot_le

/-- **One ceremony of the walk below the limit.** In the game with the read, a ceremony from a good
state with the budget `n` ends in a good state with the budget `n - 1`, but with probability at
most the run bound of its tree. -/
private theorem readSession_good [Field E] [Fintype E] [Algebra Bit E] (aes : Aes)
    {Th : HashInput → HashOutput} (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)

    (check : CheckContract (romHash C aes) K mode F.Pub)
    (Bounded : NetAdversary (StreamWorld HashSpec C) C E → Prop) (err : Sym → Instr F.Pub → ℝ≥0∞)
    (D : Coalition C) (sessions : ℕ) (A : NetAdversary HashSpec C E)
    (hA : Bounded (liftNet (C := C) A)) (tree : F.Request) {α : Type}
    (s : SessionState F (liftNet (C := C) A).State α) (hlt : s.held.kept.length < sessions)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) (n : ℕ) (w : World HashSpec C)
    (h : CorrectGood aes Th sessions keys n (s, w)) :
    Pr{let z ← (simulateQ worldImpl ((sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear (romHash C aes)
          (F.program (gameParam D keys) tree)
        >>= fun _ => (sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D
          sessions (localSessionParties fun session i =>
            sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) (liftNet (C := C) A) tree).run s)).run w}[
        ¬ CorrectGood aes Th sessions keys (n - 1) (z.1.2, z.2)] ≤
      Program.emulationError E (F.program (gameParam D keys) tree) +
        Program.sumFrom err Sym.start (F.program (gameParam D keys) tree) := by
  obtain ⟨hk, hb, hle, later, hf⟩ := h
  simp only at hk hb hle later hf
  have facts : ∀ z ∈ support ((simulateQ worldImpl ((sessionRunOf F D keys fresh
      pairs tree (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear (romHash C aes)
      (F.program (gameParam D keys) tree)
      >>= fun _ => (sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D
        sessions (localSessionParties fun session i =>
          sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) (liftNet (C := C) A) tree).run s)).run w),
      ¬ CorrectGood aes Th sessions keys (n - 1) (z.1.2, z.2) →
        s.flag = false ∧ z.1.2.flag = true ∧ NoCopyCollision (romHash C aes) z.2 := by
    intro z hz hbad
    have held := heldSession_heldKeys (romHash C aes) K F mode D sessions
      (wrongOutput (romHash C aes).toHash D) A tree s hlt keys differ shaped fresh pairs
      shifts w z hz
    obtain ⟨keep, -⟩ := heldSession_keeps_decEq (romHash C aes) K F mode
      (romHash_hashOnly aes) D sessions (wrongOutput (romHash C aes).toHash D) A
      tree s hlt keys differ shaped fresh pairs shifts w z hz
    have cache := cache_le_of_mem_support _ w z hz
    have keys₂ : z.1.2.held.keys = keys := by rw [held]; exact hk
    have base₂ : baseCache Th ≤ z.2.1 := le_trans hb cache
    have budget₂ : sessions ≤ n - 1 + z.1.2.held.kept.length := by
      rw [held, List.length_cons]
      omega
    have later₂ : ∀ tree' attempt, sessionAttempts tree' z.1.2.held.kept ≤ attempt →
        WindowFresh (F.session tree' attempt) z.2 := by
      intro tree' attempt ha x hx win
      rw [held] at ha
      have hne : F.session tree' attempt ≠ F.session tree (sessionAttempts tree s.held.kept) := by
        intro e
        obtain ⟨rfl, rfl⟩ := F.session_injective e
        simp only at ha
        rw [sessionAttempts_cons] at ha
        omega
      have outside : ¬ (sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).window x.2.1 :=
        fun h => hne (session_eq_of_windows win h)
      rw [keep x outside] at hx
      exact later tree' attempt (le_trans (sessionAttempts_le_cons _ _ _) ha) x hx win
    by_cases hs : s.flag = true
    · exact absurd ⟨keys₂, base₂, budget₂, later₂,
        fun _ hno => hf hs (noCopyCollision_of_le aes cache hno)⟩ hbad
    · refine ⟨Bool.eq_false_iff.2 hs, ?_⟩
      by_contra hgood
      exact hbad ⟨keys₂, base₂, budget₂, later₂, fun hz₁ hno => hgood ⟨hz₁, hno⟩⟩
  by_cases hs : s.flag = true
  · exact prEvent_not_le_of_forall _ _ _ fun z hz => by_contra fun hbad => by
      have := (facts z hz hbad).1
      rw [hs] at this
      exact Bool.noConfusion this
  · have hflag : s.flag = false := Bool.eq_false_iff.2 hs
    refine le_trans (prEvent_mono_of_support _ _
      (fun z => z.1.2.flag = true ∧ NoCopyCollision (romHash C aes) z.2)
      fun z hz hbad => (facts z hz hbad).2) ?_
    exact heldSession_correct aes K F sep mode check Bounded err
      D sessions A hA tree s hlt hflag keys hk differ shaped fresh pairs shifts w
      (fun x hx win => absurd win (later tree _ le_rfl x hx))

/-- **One call of `main` in the walk.** A call that is no call of the streams keeps the good
states. A ceremony below the limit spends one unit of the budget, and it loses the good states with
probability at most `ε`, a bound of the run bound of each tree. -/
private theorem readSessionImpl_correctStep [Field E] [Fintype E] [Algebra Bit E] (aes : Aes)
    {Th : HashInput → HashOutput} (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)

    (check : CheckContract (romHash C aes) K mode F.Pub)
    (Bounded : NetAdversary (StreamWorld HashSpec C) C E → Prop) (err : Sym → Instr F.Pub → ℝ≥0∞)
    (D : Coalition C) (sessions : ℕ) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) (hA : Bounded (liftNet (C := C) A.net))
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) (ε : ℝ≥0∞)
    (hε : ∀ tree, Program.emulationError E
        (F.program (gameParam D keys) tree) +
      Program.sumFrom err Sym.start
        (F.program (gameParam D keys) tree) ≤ ε)
    (t : ((unifSpec + StreamWorld HashSpec C) +
        ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)).Domain)
    (ht : IsNoStreamCall t) (n : ℕ)
    (x : SessionState F A.liftStreams.net.State X.liftStreams.State × World HashSpec C)
    (h : CorrectGood aes Th sessions keys n x) :
    ∃ m ≤ n, Pr{let z ← (simulateQ worldImpl ((readSessionImpl (romHash C aes) K F mode D
        sessions keys fresh pairs shifts (wrongOutput (romHash C aes).toHash D) A t).run
          x.1)).run x.2}[¬ CorrectGood aes Th sessions keys m (z.1.2, z.2)] ≤ (n - m : ℕ) * ε := by
  obtain ⟨s, w⟩ := x
  set realProgram := localSessionParties fun session i =>
    sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i) with hReal
  set implL := readSessionImpl (romHash C aes) K F mode D sessions keys fresh pairs
    shifts (wrongOutput (romHash C aes).toHash D) A with hL
  rcases t with ((n' | x' | x') | ((tree | q) | (_ | state)))
  · refine ⟨n, le_rfl, prEvent_not_le_of_forall _ _ _ ?_⟩
    have e : (StateT.lift (liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C)
          (.inl n')) : OracleComp (unifSpec + StreamWorld HashSpec C) (Fin (n' + 1))) :
          StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld HashSpec C)) (Fin (n' + 1))).run s =
        (fun a => (a, s)) <$> Dkg.liftStreams (C := C)
          (liftM (OracleSpec.query (spec := unifSpec + HashSpec) (.inl n')) :
            OracleComp (unifSpec + HashSpec) (Fin (n' + 1))) := by
      simp [Dkg.liftStreams]
    have lifted : implL (.inl (.inl n')) = StateT.lift (liftM (OracleSpec.query
        (spec := unifSpec + StreamWorld HashSpec C) (.inl n')) :
          OracleComp (unifSpec + StreamWorld HashSpec C) (Fin (n' + 1))) := rfl
    dsimp only
    rw [lifted, e]
    exact correctGood_lift s _ _ (fun _ => rfl) (fun _ => rfl) w h
  · refine ⟨n, le_rfl, prEvent_not_le_of_forall _ _ _ ?_⟩
    have e : (StateT.lift (liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C)
          (.inr (.inl x'))) : OracleComp (unifSpec + StreamWorld HashSpec C) (HashSpec.Range x')) :
          StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld HashSpec C)) (HashSpec.Range x')).run s =
        (fun a => (a, s)) <$> Dkg.liftStreams (C := C)
          (liftM (OracleSpec.query (spec := unifSpec + HashSpec) (.inr x')) :
            OracleComp (unifSpec + HashSpec) (HashSpec.Range x')) := by
      simp [Dkg.liftStreams]
    have lifted : implL (.inl (.inr (.inl x'))) = StateT.lift (liftM (OracleSpec.query
        (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl x'))) :
          OracleComp (unifSpec + StreamWorld HashSpec C) (HashSpec.Range x')) := rfl
    dsimp only
    rw [lifted, e]
    exact correctGood_lift s _ _ (fun _ => rfl) (fun _ => rfl) w h
  · exact ht.elim
  · have lifted : (implL (.inr (.inl (.inl tree)))).run s =
        if s.held.kept.length < sessions then
          (sessionRunOf F D keys fresh pairs tree
            (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear (romHash C aes)
            (F.program (gameParam D keys) tree)
          >>= fun _ => (sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode
            D sessions realProgram (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) A.liftStreams.net tree :
            StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
              (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out)).run s
        else (sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D
            sessions realProgram (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) A.liftStreams.net tree :
            StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
              (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out)).run s :=
      rfl
    dsimp only
    rw [lifted]
    by_cases hlt : s.held.kept.length < sessions
    · refine ⟨n - 1, Nat.sub_le n 1, ?_⟩
      have hn : 1 ≤ n := by have := h.2.2.1; simp only at this; omega
      rw [Nat.sub_sub_self hn, Nat.cast_one, one_mul]
      simp only [hlt, ↓reduceIte]
      exact le_trans (readSession_good aes K F sep mode check Bounded err
        D sessions A.net hA tree s hlt keys differ shaped fresh pairs shifts n w h) (hε tree)
    · refine ⟨n, le_rfl, prEvent_not_le_of_forall _ _ _ ?_⟩
      have readL : (sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D
          sessions realProgram (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) A.liftStreams.net tree :
          StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out)).run s =
          pure ((fun _ => none), s) := by
        simp [sessionRequest, hlt]
      simp only [hlt, ↓reduceIte]
      rw [readL]
      intro z hz
      simp at hz
      subst hz
      exact h
  · refine ⟨n, le_rfl, prEvent_not_le_of_forall _ _ _ ?_⟩
    have e : (mpcAuxRequest publicRoles X.liftStreams q :
          StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
            (OracleComp (unifSpec + StreamWorld HashSpec C)) (X.spec q)).run s =
        (fun r => (r.1, { s with aux := r.2 })) <$>
          Dkg.liftStreams (C := C) (X.answer s.held s.aux q) := by
      simp [mpcAuxRequest, publicRoles]
    have lifted : implL (.inr (.inl (.inr q))) = mpcAuxRequest publicRoles X.liftStreams q := rfl
    dsimp only
    rw [lifted, e]
    exact correctGood_lift s _ _ (fun _ => rfl) (fun _ => rfl) w h
  · refine ⟨n, le_rfl, prEvent_not_le_of_forall _ _ _ ?_⟩
    have lifted : (implL (.inr (.inr .read))).run s = (pure (s.adversary, s) :
        OracleComp (unifSpec + StreamWorld HashSpec C)
          (A.liftStreams.net.State × SessionState F A.liftStreams.net.State X.liftStreams.State)) :=
      rfl
    dsimp only
    rw [lifted]
    intro z hz
    simp at hz
    subst hz
    exact h
  · refine ⟨n, le_rfl, prEvent_not_le_of_forall _ _ _ ?_⟩
    have lifted : (implL (.inr (.inr (.write state)))).run s =
        (pure ((), { s with adversary := state }) : OracleComp (unifSpec + StreamWorld HashSpec C)
          (Unit × SessionState F A.liftStreams.net.State X.liftStreams.State)) := rfl
    dsimp only
    rw [lifted]
    intro z hz
    simp at hz
    subst hz
    exact h.of_keep rfl rfl le_rfl fun _ _ => rfl

/-- **The walk over `main`.** In the game with the read of the clear evaluation before each
ceremony, `main` from a good state ends with the flag of `wrongOutput` and no collision of the copy
hash with probability at most `ε` for each ceremony below the limit. -/
private theorem readMain_correct [Field E] [Fintype E] [Algebra Bit E] (aes : Aes)
    {Th : HashInput → HashOutput} (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)

    (check : CheckContract (romHash C aes) K mode F.Pub)
    (Bounded : NetAdversary (StreamWorld HashSpec C) C E → Prop) (err : Sym → Instr F.Pub → ℝ≥0∞)
    (D : Coalition C) (sessions : ℕ) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) (hA : Bounded (liftNet (C := C) A.net))
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) (ε : ℝ≥0∞)
    (hε : ∀ tree, Program.emulationError E
        (F.program (gameParam D keys) tree) +
      Program.sumFrom err Sym.start
        (F.program (gameParam D keys) tree) ≤ ε)
    {β : Type} (main : OracleComp ((unifSpec + StreamWorld HashSpec C) +
        ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)) β)
    (allowed : AllQueriesSatisfy main (IsNoStreamCall (hs := HashSpec) (C := C)
      (spec := (SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)))
    (s : SessionState F A.liftStreams.net.State X.liftStreams.State) (w : World HashSpec C)
    (h : CorrectGood aes Th sessions keys sessions (s, w)) :
    Pr{let z ← (simulateQ worldImpl ((simulateQ (readSessionImpl (romHash C aes) K F
        mode D sessions keys fresh pairs shifts (wrongOutput (romHash C aes).toHash D) A)
        main).run s)).run w}[z.1.2.flag = true ∧ NoCopyCollision (romHash C aes) z.2] ≤
      sessions * ε := by
  have budget := transports_simulateQ_budget worldImpl
    (readSessionImpl (romHash C aes) K F mode D sessions keys fresh pairs shifts
      (wrongOutput (romHash C aes).toHash D) A)
    (readSessionImpl (romHash C aes) K F mode D sessions keys fresh pairs shifts
      (wrongOutput (romHash C aes).toHash D) A) _
    (fun n x y => x = y ∧ CorrectGood aes Th sessions keys n x) ε
    (fun t ht n x y hxy => by
      obtain ⟨rfl, good⟩ := hxy
      obtain ⟨m, hm, hpr⟩ := readSessionImpl_correctStep aes K F sep mode
        check Bounded err D sessions A hA keys differ shaped fresh pairs shifts ε hε t ht n x
        good
      refine ⟨m, hm, ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_ (transports_diag hpr)⟩
      rintro a b ⟨rfl, hg⟩
      exact ⟨rfl, rfl, hg⟩)
    main allowed sessions (s, w) (s, w) ⟨rfl, h⟩
  refine le_trans (prEvent_mono_of_support _ _ _ fun a _ hbad => ?_) (transports_left budget)
  rintro ⟨b, -, -, m, -, hg⟩
  exact hg.2.2.2.2 hbad.1 hbad.2

/-- `readSessionImpl_law` for each instance of the equality of the hash inputs. -/
private theorem readSessionImpl_law_decEq {ι : Type} [inst : DecidableEq ι] {hs : OracleSpec ι}
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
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
    Pr{let z ← (simulateQ (worldImpl (hs := hs) (C := C)) ((simulateQ (readSessionImpl real K
        F mode D sessions keys fresh pairs shifts monitor A) main).run s)).run' w}[q z] =
      Pr{let z ← (simulateQ (worldImpl (hs := hs) (C := C)) ((simulateQ (mpcImpl publicRoles (hiddenHash real D) mode D sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash real D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        A.liftStreams) main).run s)).run' w}[q z] := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact readSessionImpl_law real K F mode D sessions keys fresh pairs shifts monitor A
    main s w q

variable {F : MpcFamily C} in
/-- The monitor `wrongOutput` of the hidden hash is the lifted monitor of the byte oracle. -/
private theorem wrongOutput_hiddenHash (aes : Aes) (D : Coalition C) :
    (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D) = (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) := by
  funext keys tree outputs
  rw [liftedWrongTree_eq]
  rfl

/-- **The flag of `main` in the game with the real runs.** From a good state, `main` raises the
flag of `wrongOutput` with probability at most `ε` for each ceremony below the limit and the
probability of a collision of the copy hash at the end of the game with the read. -/
theorem realMain_flag_le [Field E] [Fintype E] [Algebra Bit E] (aes : Aes)
    {Th : HashInput → HashOutput} (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)

    (check : CheckContract (romHash C aes) K mode F.Pub)
    (Bounded : NetAdversary (StreamWorld HashSpec C) C E → Prop) (err : Sym → Instr F.Pub → ℝ≥0∞)
    (D : Coalition C) (sessions : ℕ) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) (hA : Bounded (liftNet (C := C) A.net))
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (ε : ℝ≥0∞)
    (hε : ∀ tree, Program.emulationError E
        (F.program (gameParam D keys) tree) +
      Program.sumFrom err Sym.start
        (F.program (gameParam D keys) tree) ≤ ε)
    (s : SessionState F A.liftStreams.net.State X.liftStreams.State) (w : World HashSpec C)
    (h : CorrectGood aes Th sessions keys sessions (s, w)) :
    Pr{let z ← law ((simulateQ (mpcImpl publicRoles (hiddenHash (romHash C aes) D) mode D sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i))
        (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D) A.liftStreams)
        A.liftStreams.main).run s) w}[z.2.flag = true] ≤
      sessions * ε + Pr{let z ← (simulateQ worldImpl ((simulateQ (readSessionImpl (romHash C aes)
        K F mode D sessions keys fresh pairs [] (wrongOutput (romHash C aes).toHash D)
        A) A.liftStreams.main).run s)).run w}[¬ NoCopyCollision (romHash C aes) z.2] := by
  unfold law
  rw [wrongOutput_hiddenHash aes D, ← readSessionImpl_law_decEq (romHash C aes) K F mode D
    sessions keys fresh pairs [] (wrongOutput (romHash C aes).toHash D) A A.liftStreams.main s w
    fun z => z.2.flag = true]
  rw [StateT.run'_eq, prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _
    (fun z => (z.1.2.flag = true ∧ NoCopyCollision (romHash C aes) z.2) ∨
      ¬ NoCopyCollision (romHash C aes) z.2) fun z _ hz => ?_) (le_trans (prEvent_or_le _ _ _) ?_)
  · by_cases hno : NoCopyCollision (romHash C aes) z.2
    · exact Or.inl ⟨hz, hno⟩
    · exact Or.inr hno
  · gcongr
    exact readMain_correct aes K F sep mode check Bounded err D
      sessions A hA keys differ shaped fresh pairs [] ε hε A.liftStreams.main
      (liftStreams_main_noStreamCall A) s w h

end ThresholdLeanXmss.Mpc

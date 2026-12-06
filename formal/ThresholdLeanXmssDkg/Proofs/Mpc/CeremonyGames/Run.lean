module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Hops
public import ThresholdLeanXmssDkg.Proofs.Mpc.RunKeys
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Facts

/-!
# One ceremony as a run

The phase of one ceremony in the game with the real runs and in the game with the emulated runs is
the phase of a run of the frame from the start cut of the held keys.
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

/-! ## The output of an operator -/

/-- The output of the last registers of a run of a program of the family. -/
def MpcFamily.outOf (F : MpcFamily C) (s : ExecState C F.Pub) : F.Out := F.output s.pub

/-- An operator that ends its program keeps the output of its last registers. -/
private theorem party_outOf [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + hs)))
    (K : Constants C E) (mode : ReshareMode) (em : Option (Emulation C)) (F : MpcFamily C)
    (p : Program F.Pub) (ctx : Context C) (session : ℕ) :
    Program.party hash K mode em p (some ∘ F.output) ctx F.start session =
      F.outOf <$> (Program.exec hash K mode em p).runFrom (ExecState.start ctx F.start session) := by
  simp only [Program.party, Function.comp_apply, map_eq_bind_pure_comp]
  rfl

/-! ## The phase of a ceremony -/

/-- The outputs of a phase under a map of the outputs of each program. -/
theorem executePhase_publicRoles_map {κ : Type} {spec : OracleSpec κ} {α β : Type}
    (D : Coalition C) (A : NetAdversary spec C E) (fuel : ℕ) (state : A.State) (f : α → β)
    (program : C.Party → PartyM spec C E RealSpec α) :
    executePhase publicRoles D A fuel state (fun i => f <$> program i) =
      (fun r => (r.1, fun i => (r.2 i).map f)) <$>
        executePhase publicRoles D A fuel state program := by
  unfold executePhase
  rw [ThresholdLeanXmss.Dkg.startSteps_map publicRoles (fun _ _ => rfl) D f program,
    bind_map_left, map_bind]
  refine bind_congr fun steps => ?_
  exact ThresholdLeanXmss.Dkg.executeRounds_map publicRoles (fun _ _ => rfl) D A f fuel state
    steps

/-! ## The steps of a ceremony around its phase -/

section Request

variable {m : Type → Type} [Monad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

variable {F} in
/-- After the ceremony phase, run the monitor and the vote and update the held state. -/
def sessionVote {α : Type} (A : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F A.State α) (state : A.State) (outputs : C.Party → Option F.Out) :
    StateT (SessionState F A.State α) m (C.Party → Option F.Out) := do
  let bad ← StateT.lift (Ro.honest (monitor s.held.keys tree outputs))
  let (state, ok) ← StateT.lift (voteRound Ro D A state fun i =>
    (outputs i).bind fun t => (s.held.keys i).map fun keys =>
      F.runVote hash keys.publicParam tree t)
  let kept := committed ok outputs
  set { s with
    adversary := state
    held := ⟨s.held.keys, (tree, kept) :: s.held.kept⟩
    flag := s.flag || bad || split D kept }
  pure kept

/-- A ceremony is the step before the phase, the phase and the steps after it. -/
private theorem sessionRequest_eq {α : Type} (A : NetAdversary hs C E) (tree : F.Request) :
    sessionRequest (α := α) Ro hash mode D sessions program monitor A tree = (do
      let s ← get
      if s.held.kept.length < sessions then do
        let parties ← StateT.lift
          (Ro.honest (program (F.session tree (sessionAttempts tree s.held.kept)) tree))
        let r ← StateT.lift
          (executePhase Ro D A (F.fuel mode) s.adversary parties)
        sessionVote Ro hash D monitor A tree s r.1 r.2
      else pure fun _ => none) := rfl

variable {F} in
/-- The steps after the phase run as the monitor, the vote and the new held state. -/
theorem sessionVote_run [LawfulMonad m] {α : Type} (A : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F A.State α) (state : A.State) (outputs : C.Party → Option F.Out)
    (s' : SessionState F A.State α) :
    (sessionVote Ro hash D monitor A tree s state outputs).run s' = (do
      let bad ← Ro.honest (monitor s.held.keys tree outputs)
      let r ← voteRound Ro D A state fun i =>
        (outputs i).bind fun t => (s.held.keys i).map fun keys =>
          F.runVote hash keys.publicParam tree t
      pure (committed r.2 outputs, { s with
        adversary := r.1
        held := ⟨s.held.keys, (tree, committed r.2 outputs) :: s.held.kept⟩
        flag := s.flag || bad || split D (committed r.2 outputs) })) := by
  simp [sessionVote]

end Request

/-- Keys with the same parameter at each operator give the same parameter of the game. -/
private theorem gameParam_map (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C))
    (g : C.Party → Tsig.Keys C → Tsig.Keys C) (hg : ∀ i k, (g i k).publicParam = k.publicParam) :
    gameParam D (fun i => (keys i).map (g i)) = gameParam D keys := by
  unfold gameParam
  have e : (fun i => decide (i ∉ D.1 ∧ ((keys i).map (g i)).isSome = true)) =
      fun i => decide (i ∉ D.1 ∧ (keys i).isSome = true) := by
    funext i
    simp [Option.isSome_map]
  rw [e]
  split <;> simp_all [Option.map_map, Function.comp_def]

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-! ## The run of a ceremony on the keys of the seed generation -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The pair of an honest operator with operator `j` is hidden when `j` is honest. -/
theorem hidden_pairOf (D : Coalition C) {i j : C.Party} (h : i ≠ j) (hi : i ∉ D.1) :
    Hidden D (.pair (C.pairOf i j h)) ↔ j ∉ D.1 := by
  unfold Hidden Committee.pairOf
  split_ifs <;> simp [hi]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The keys `hiddenKeys` of an honest operator with the keys on some seeds and pair keys are the
keys on the seeds of the emulation and on the pair keys `pairs` at the honest pairs. -/
theorem hiddenKeys_keysOn (D : Coalition C) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (param : PublicParam) (seeds : C.Term → Seed) (pair : C.Pair → Seed) {i : C.Party}
    (hi : i ∉ D.1) :
    hiddenKeys D fresh pairs i (keysOn param seeds pair i) =
      keysOn param (fun T => if KnownTo D.1 T then seeds T else fresh T)
        (fun p => if Hidden D (.pair p) then pairs p else pair p) i := by
  unfold hiddenKeys dealtKeys keysOn
  dsimp only
  congr 1
  · funext T
    by_cases hT : i ∈ C.holders T <;> by_cases hK : KnownTo D.1 T <;> simp [hT, hK]
  · funext j
    by_cases h : j = i
    · subst h
      simp
    · have e := hidden_pairOf D (Ne.symm h) hi
      by_cases hj : j ∉ D.1
      · simp [h, hi, hj, e.2 hj]
      · have : ¬ Hidden D (.pair (C.pairOf i j (Ne.symm h))) := fun hh => hj (e.1 hh)
        simp [h, hj, this]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The keys `hiddenKeys` keep the game seed of a term that the coalition knows. -/
private theorem gameSeeds_hiddenKeys_known (D : Coalition C) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) {T : C.Term} (hT : KnownTo D.1 T) :
    gameSeeds D (fun i => (keys i).map (hiddenKeys D fresh pairs i)) T = gameSeeds D keys T := by
  unfold gameSeeds
  have e : (fun i => decide (i ∈ C.holders T ∧ i ∉ D.1 ∧
      ((keys i).map (hiddenKeys D fresh pairs i)).isSome = true)) =
      fun i => decide (i ∈ C.holders T ∧ i ∉ D.1 ∧ (keys i).isSome = true) := by
    funext i
    simp [Option.isSome_map]
  rw [e]
  split
  · rename_i j _
    cases hkj : keys j <;> simp [hkj, hiddenKeys, dealtKeys, hT]
  · rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The game seed of the keys `hiddenKeys` at a term that the coalition lacks and that an honest
operator with keys holds is the fresh seed. -/
private theorem gameSeeds_hiddenKeys_lacked (D : Coalition C) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) {T : C.Term} (hT : ¬ KnownTo D.1 T) {i : C.Party}
    {k : Tsig.Keys C} (hiT : i ∈ C.holders T) (hi : i ∉ D.1) (hk : keys i = some k) :
    gameSeeds D (fun i => (keys i).map (hiddenKeys D fresh pairs i)) T = fresh T := by
  unfold gameSeeds
  split
  · rename_i j hj
    obtain ⟨hjT, -, hjk⟩ : j ∈ C.holders T ∧ j ∉ D.1 ∧ (keys j).isSome := by
      simpa [Option.isSome_map] using List.find?_some hj
    obtain ⟨kj, hkj⟩ := Option.isSome_iff_exists.1 hjk
    simp [hkj, hiddenKeys, dealtKeys, hT, hjT]
  · rename_i hn
    exact absurd (List.find?_eq_none.1 hn i (List.mem_finRange i)) (by simp [hiT, hi, hk])

/-- **Ceremony run.** The held keys give the game seeds, pair keys and parameter. The emulation
uses fresh hidden seeds, fresh honest pair keys and the given shifts. -/
def sessionRunOf (F : MpcFamily C) (D : Coalition C)
    (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (tree : F.Request) (session : ℕ) (shifts : List (List Bit)) : Run C F.Pub :=
  ⟨D, ⟨gameSeeds D keys, gameSeeds D (fun i => (keys i).map (hiddenKeys D fresh pairs i)),
    gamePairs D keys⟩, gameParam D keys,
    F.program (gameParam D keys) tree,
    F.start, session, shifts, pairs⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The held keys agree with the real run of a ceremony. -/
theorem sessionRunOf_keysAgree (F : MpcFamily C) (D : Coalition C)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (tree : F.Request)
    (session : ℕ) (shifts : List (List Bit)) :
    (sessionRunOf F D keys fresh pairs tree session shifts).KeysAgree
      (sessionRunOf F D keys fresh pairs tree session shifts).dealing.seed keys :=
  Run.keysAgree_game _ differ shaped rfl rfl rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The keys `hiddenKeys` of the held keys agree with the emulated run of a ceremony. -/
theorem sessionRunOf_emuKeysAgree (F : MpcFamily C) (D : Coalition C)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (tree : F.Request)
    (session : ℕ) (shifts : List (List Bit)) :
    (sessionRunOf F D keys fresh pairs tree session shifts).EmuKeysAgree
      fun i => (keys i).map (hiddenKeys D fresh pairs i) := by
  intro i k' hi hk'
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hk'
  rw [keysOn_game D keys differ shaped hi hk, hiddenKeys_keysOn D fresh pairs _ _ _ hi]
  unfold keysOn
  congr 1
  funext T
  by_cases hiT : i ∈ C.holders T
  · by_cases hK : KnownTo D.1 T
    · simp [hiT, hK, Run.emuSeeds, Dealing.emuSeeds, sessionRunOf]
    · simp [hiT, hK, Run.emuSeeds, Dealing.emuSeeds, sessionRunOf,
        gameSeeds_hiddenKeys_lacked D fresh pairs keys hK hiT hi hk]
  · simp [hiT]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The seeds of the emulated run of a ceremony are the game seeds of the keys `hiddenKeys`. -/
private theorem sessionRunOf_emuSeeds (F : MpcFamily C) (D : Coalition C)
    (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (tree : F.Request) (session : ℕ) (shifts : List (List Bit)) :
    (sessionRunOf F D keys fresh pairs tree session shifts).emuSeeds =
      gameSeeds D (fun i => (keys i).map (hiddenKeys D fresh pairs i)) := by
  funext T
  by_cases hK : KnownTo D.1 T
  · simp [Run.emuSeeds, Dealing.emuSeeds, sessionRunOf, hK,
      gameSeeds_hiddenKeys_known D fresh pairs keys hK]
  · simp [Run.emuSeeds, Dealing.emuSeeds, sessionRunOf, hK]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The held keys have the parameter of the game. -/
theorem publicParam_of_keysAgree {D : Coalition C} {keys : C.Party → Option (Tsig.Keys C)}
    (differ : seedsDiffer D keys = false) (shaped : KeysShaped D keys) :
    ∀ i k, i ∉ D.1 → keys i = some k → k.publicParam = gameParam D keys := by
  intro i k hi hk
  rw [keysOn_game D keys differ shaped hi hk]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The keys `hiddenKeys` keep the parameter. -/
private theorem hiddenKeys_publicParam (D : Coalition C) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (i : C.Party) (k : Tsig.Keys C) : (hiddenKeys D fresh pairs i k).publicParam = k.publicParam :=
  rfl

/-- A ceremony from the state `s` below the limit, in the world. -/
private theorem sessionRequest_run {α : Type} [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (F : MpcFamily C)
    (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (program : ℕ → F.Request →
      OracleComp (unifSpec + StreamWorld hs C) (C.Party → PartyM (StreamWorld hs C) C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld hs C) Bool)
    (A : NetAdversary (StreamWorld hs C) C E) (tree : F.Request) (s : SessionState F A.State α)
    (hlen : s.held.kept.length < sessions) (w : World hs C) :
    (simulateQ worldImpl ((sessionRequest publicRoles hash mode D sessions program
        monitor A tree).run s)).run w =
      (simulateQ worldImpl (program (F.session tree (sessionAttempts tree s.held.kept)) tree)).run w >>=
        fun z => (simulateQ worldImpl (executePhase publicRoles D A (F.fuel mode)
          s.adversary z.1)).run z.2 >>= fun r =>
            (simulateQ worldImpl ((sessionVote publicRoles hash D monitor A tree s r.1.1 r.1.2).run
              s)).run r.2 := by
  rw [sessionRequest_eq]
  simp [hlen, publicRoles, StateT.run_bind, StateT.run_lift, simulateQ_bind, StateT.run_bind]

/-- The phase of a ceremony of `tree` with the real runs, on keys with the parameter of the run, is
the phase of the run from the start cut of these keys. Each output is the tree of the last
registers. -/
theorem sessionPhase_eq_startCutOf [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (R : Run C F.Pub) (tree : F.Request)
    (keys : C.Party → Option (Tsig.Keys C))
    (param : ∀ i k, i ∉ R.D.1 → keys i = some k → k.publicParam = R.param)
    (program : R.program =
      F.program R.param tree)
    (pub : R.pub = F.start) (A : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (state : A.State) (w : World hs C) :
    (simulateQ worldImpl (executePhase publicRoles R.D A fuel state fun i =>
        sessionParty F hash K mode R.session i (keys i) tree)).run w =
      (fun c => ((c.1.1, fun i => (c.1.2 i).map F.outOf), c.2)) <$>
        phase worldRoles R.D A fuel (R.program.run hash K mode)
          (R.startCutOf keys state w) := by
  have h : ∀ i, i ∉ R.D.1 → sessionParty F hash K mode R.session i (keys i) tree =
      F.outOf <$> (match keys i with
        | some k => (R.program.run hash K mode).runFrom
            (ExecState.start (contextOf i k) R.pub R.session)
        | none => failure) := by
    intro i hi
    rcases hk : keys i with _ | k
    · apply OptionT.ext
      simp [sessionParty]
    · simp only [sessionParty]
      rw [param i k hi hk, party_outOf, program, pub]
      rfl
  rw [executePhase_congr_honest publicRoles R.D A fuel state _ _ h, executePhase_publicRoles_map,
    simulateQ_map, StateT.run_map]
  have e := closedPhase_eq_startCutOf (E := E) R keys A.State A.start A.start A.round fuel
    (R.program.run hash K mode) state w
  exact congrArg (Functor.map _) e

/-- The phase of a ceremony of `tree` with the emulated runs and the shifts of the run, on keys
with the parameter of the run, is the phase of the emulated run from the start cut of these
keys. -/
private theorem emulatedSessionPhase_eq_startCutOf [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (R : Run C F.Pub) (tree : F.Request)
    (keys : C.Party → Option (Tsig.Keys C))
    (param : ∀ i k, i ∉ R.D.1 → keys i = some k → k.publicParam = R.param)
    (program : R.program =
      F.program R.param tree)
    (pub : R.pub = F.start) (A : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (state : A.State) (w : World hs C) :
    (simulateQ worldImpl (executePhase publicRoles R.D A fuel state fun i =>
        emulatedSessionParty F hash K mode R.D R.shifts R.session i (keys i) tree)).run
        w =
      (fun c => ((c.1.1, fun i => (c.1.2 i).map F.outOf), c.2)) <$>
        phase worldRoles R.D A fuel (R.program.emulate hash K mode ⟨R.D, R.shifts⟩)
          (R.startCutOf keys state w) := by
  have h : ∀ i, i ∉ R.D.1 →
      emulatedSessionParty F hash K mode R.D R.shifts R.session i (keys i) tree =
      F.outOf <$> (match keys i with
        | some k => (R.program.emulate hash K mode ⟨R.D, R.shifts⟩).runFrom
            (ExecState.start (contextOf i k) R.pub R.session)
        | none => failure) := by
    intro i hi
    rcases hk : keys i with _ | k
    · apply OptionT.ext
      simp [emulatedSessionParty]
    · simp only [emulatedSessionParty]
      rw [param i k hi hk, party_outOf, program, pub]
      rfl
  rw [executePhase_congr_honest publicRoles R.D A fuel state _ _ h, executePhase_publicRoles_map,
    simulateQ_map, StateT.run_map]
  have e := closedPhase_eq_startCutOf (E := E) R keys A.State A.start A.start A.round fuel
    (R.program.emulate hash K mode ⟨R.D, R.shifts⟩) state w
  exact congrArg (Functor.map _) e

/-! ## The steps around the phase in the two worlds -/

/-- A computation that calls only the hash oracles, from two worlds with one cache of the hash
oracles, gives one result and one cache of the hash oracles, and it keeps each cache of the
streams. -/
private theorem transports_worldHash {α : Type} {oa : OracleComp (unifSpec + StreamWorld hs C) α}
    (h : AllQueriesSatisfy oa (IsWorldHash hs C)) :
    ∀ (wL wR : World hs C), wL.1 = wR.1 →
      Transports 0
        (fun a b : α × World hs C => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = wL.2 ∧ b.2.2 = wR.2)
        ((simulateQ worldImpl oa).run wL) ((simulateQ worldImpl oa).run wR) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro wL wR hw
    simp only [simulateQ_pure, StateT.run_pure]
    exact transports_pure _ _ _ ⟨rfl, hw, rfl, rfl⟩
  | query_bind t k ih =>
    intro wL wR hw
    rw [allQueriesSatisfy_query_bind_iff] at h
    have split : ∀ w' : World hs C,
        (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w' =
          (worldImpl t).run w' >>= fun p => (simulateQ worldImpl (k p.1)).run p.2 :=
      fun _ => by simp
    rw [split, split]
    rcases t with n | x | x
    · exact (h.1 : False).elim
    · have e : ∀ w : World hs C, (worldImpl (C := C) (.inr (.inl x))).run w =
          (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := fun _ => rfl
      rw [e, e, hw, bind_map_left, bind_map_left]
      refine transports_bind_le (ε' := 0) (ThresholdLeanXmss.Mpc.transports_of_eq _)
        (fun p q hpq => ?_) (by simp)
      subst hpq
      refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_ (ih p.1 (h.2 p.1) _ _ rfl)
      rintro a b ⟨e1, e2, e3, e4⟩
      exact ⟨e1, e2, e3, e4⟩
    · exact (h.1 : False).elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The hash of the honest operators in the world with the stream oracle is the image of the real
hash. -/
theorem hiddenHash_toHash (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) :
    (hiddenHash real D).toHash =
      ThresholdLeanXmss.Reduction.MapMonad.mapHash (Dkg.liftStreams (C := C)) real.toHash := rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The vote round of a lifted adversary on lifted votes is the lift of the vote round. -/
theorem voteRound_liftNet (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    voteRound publicRoles D (liftNet (C := C) A) state
        (fun i => (vote i).map (Dkg.liftStreams (C := C))) =
      Dkg.liftStreams (C := C) (voteRound publicRoles D A state vote) := by
  unfold Dkg.liftStreams
  rw [ThresholdLeanXmss.Dkg.simulateQ_voteRound]
  unfold voteRound
  congr 1
  · congr 1
    funext j
    beta_reduce
    cases vote j with
    | none => rfl
    | some hashed =>
      simp only [Option.map_some]
      split_ifs
      · rfl
      · simp [publicRoles, Roles.through, simulateQ_map]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The steps after the phase of a ceremony in the world with the stream oracle are the lift of
the steps of the real hash, for a lifted adversary and a lifted monitor. -/
theorem sessionVote_hiddenHash {α : Type} {F : MpcFamily C}
    (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F A.State α) (state : A.State)
    (outputs : C.Party → Option F.Out) (s' : SessionState F A.State α) :
    (sessionVote publicRoles (hiddenHash real D) D
        (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
        (liftNet (C := C) A) tree s state outputs).run s' =
      Dkg.liftStreams (C := C) ((sessionVote publicRoles real D monitor A tree s state outputs).run
        s') := by
  have hv : (fun i => (outputs i).bind fun t => (s.held.keys i).map fun keys =>
      F.runVote (hiddenHash real D) keys.publicParam tree t) =
      fun i => ((outputs i).bind fun t => (s.held.keys i).map fun keys =>
        F.runVote real keys.publicParam tree t).map (Dkg.liftStreams (C := C)) := by
    funext i
    cases outputs i <;> cases s.held.keys i <;> simp [F.runVote_hiddenHash]
  refine (sessionVote_run publicRoles (hiddenHash real D) D _ (liftNet (C := C) A) tree s state
    outputs s').trans ?_
  rw [sessionVote_run, hv, voteRound_liftNet]
  simp only [publicRoles, Dkg.liftStreams, simulateQ_bind, simulateQ_pure]
  rfl

/-- A ceremony of the game with the real runs, from a state below the limit, is the phase of the
run from the start cut of the held keys and then the steps after the phase. -/
private theorem realSession_run {α : Type} [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld hs C) Bool)
    (A : NetAdversary (StreamWorld hs C) C E) (tree : F.Request) (s : SessionState F A.State α)
    (hlen : s.held.kept.length < sessions) (w : World hs C) (R : Run C F.Pub)
    (keys : C.Party → Option (Tsig.Keys C))
    (session : R.session = F.session tree (sessionAttempts tree s.held.kept))
    (param : ∀ i k, i ∉ R.D.1 → keys i = some k → k.publicParam = R.param)
    (program : R.program =
      F.program R.param tree)
    (pub : R.pub = F.start) :
    (simulateQ worldImpl ((sessionRequest publicRoles hash mode R.D sessions
        (localSessionParties fun session i => sessionParty F hash K mode session i (keys i))
        monitor A tree).run s)).run w =
      phase worldRoles R.D A (F.fuel mode) (R.program.run hash K mode)
          (R.startCutOf keys s.adversary w) >>= fun c =>
        (simulateQ worldImpl ((sessionVote publicRoles hash R.D monitor A tree s c.1.1
          fun i => (c.1.2 i).map F.outOf).run s)).run c.2 := by
  rw [sessionRequest_run hash F mode R.D sessions _ monitor A tree s hlen w]
  simp only [localSessionParties, simulateQ_pure, StateT.run_pure, pure_bind]
  rw [← session, sessionPhase_eq_startCutOf hash K F mode R tree keys param program pub,
    bind_map_left]

/-- A ceremony of the game with the emulated runs, from a state below the limit, is the clear
evaluation for the shifts, the phase of the emulated run with these shifts from the start cut of
the keys of the ceremony, and then the steps after the phase. -/
private theorem emulatedSession_run {α : Type} [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld hs C) Bool)
    (A : NetAdversary (StreamWorld hs C) C E) (tree : F.Request) (s : SessionState F A.State α)
    (hlen : s.held.kept.length < sessions) (w : World hs C) (R : Run C F.Pub)
    (dealer seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (session : R.session = F.session tree (sessionAttempts tree s.held.kept))
    (game : gameParam R.D keys = R.param)
    (param : ∀ i k, i ∉ R.D.1 → keys i = some k → k.publicParam = R.param)
    (program : R.program =
      F.program R.param tree)
    (pub : R.pub = F.start) :
    (simulateQ worldImpl ((sessionRequest publicRoles hash mode R.D sessions
        (emulatedSessionParties F hash K mode R.D dealer seeds keys)
        monitor A tree).run s)).run w =
      (simulateQ worldImpl (R.program.shifts hash.toHash dealer seeds R.pub)).run w >>= fun z =>
        phase worldRoles R.D A (F.fuel mode)
            (R.program.emulate hash K mode ⟨R.D, z.1⟩)
            (R.startCutOf keys s.adversary z.2) >>= fun c =>
          (simulateQ worldImpl ((sessionVote publicRoles hash R.D monitor A tree s c.1.1
            fun i => (c.1.2 i).map F.outOf).run s)).run c.2 := by
  rw [sessionRequest_run hash F mode R.D sessions _ monitor A tree s hlen w]
  simp only [emulatedSessionParties, game, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, bind_assoc, pure_bind]
  rw [← program, ← pub]
  refine bind_congr fun z => ?_
  rw [← session]
  have e := emulatedSessionPhase_eq_startCutOf hash K F mode { R with shifts := z.1 }
    tree keys param program pub A (F.fuel mode) s.adversary z.2
  rw [e, bind_map_left]
  rfl

/-- A ceremony of the game with the real runs on the held keys of a passed seed generation is the
phase of the real run of the ceremony from the start cut of the held keys, and then the steps after
the phase. -/
theorem heldSession_run {α : Type} [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld hs C) Bool)
    (A : NetAdversary (StreamWorld hs C) C E) (tree : F.Request) (s : SessionState F A.State α)
    (hlen : s.held.kept.length < sessions) (w : World hs C)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shifts : List (List Bit)) :
    (simulateQ worldImpl ((sessionRequest publicRoles hash mode D sessions
        (localSessionParties fun session i => sessionParty F hash K mode session i (keys i))
        monitor A tree).run s)).run w =
      phase worldRoles D A (F.fuel mode)
          ((sessionRunOf F D keys fresh pairs tree
            (F.session tree (sessionAttempts tree s.held.kept)) shifts).program.run hash K mode)
          ((sessionRunOf F D keys fresh pairs tree
            (F.session tree (sessionAttempts tree s.held.kept)) shifts).startCutOf keys s.adversary w) >>=
        fun c => (simulateQ worldImpl ((sessionVote publicRoles hash D monitor A tree s c.1.1
          fun i => (c.1.2 i).map F.outOf).run s)).run c.2 :=
  realSession_run hash K F mode sessions monitor A tree s hlen w
    (sessionRunOf F D keys fresh pairs tree
      (F.session tree (sessionAttempts tree s.held.kept)) shifts) keys rfl
    (publicParam_of_keysAgree differ shaped) rfl rfl

/-- A ceremony of the game with the emulated runs on shadow keys, after a passed seed generation,
is the clear evaluation for the shifts, the phase of the emulated run of the ceremony from the
start cut of the shadow keys, and then the steps after the phase. -/
theorem shadowSession_run {α : Type} [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld hs C) Bool)
    (A : NetAdversary (StreamWorld hs C) C E) (tree : F.Request) (s : SessionState F A.State α)
    (hlen : s.held.kept.length < sessions) (w : World hs C)
    (keys : C.Party → Option (Tsig.Keys C)) (differ : seedsDiffer D keys = false)
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (shadow : C.Party → Option (Tsig.Keys C))
    (hshadow : ∀ i, shadow i = (keys i).map (hiddenKeys D fresh pairs i))
    (dealer seeds : C.Term → Seed) (shifts : List (List Bit)) :
    (simulateQ worldImpl ((sessionRequest publicRoles hash mode D sessions
        (emulatedSessionParties F hash K mode D dealer seeds shadow)
        monitor A tree).run s)).run w =
      (simulateQ worldImpl ((sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).program.shifts hash.toHash dealer
          seeds F.start)).run w >>= fun z =>
        phase worldRoles D A (F.fuel mode)
            ((sessionRunOf F D keys fresh pairs tree
              (F.session tree (sessionAttempts tree s.held.kept)) shifts).program.emulate hash K
              mode ⟨D, z.1⟩)
            ((sessionRunOf F D keys fresh pairs tree
              (F.session tree (sessionAttempts tree s.held.kept)) shifts).startCutOf shadow s.adversary
              z.2) >>= fun c =>
          (simulateQ worldImpl ((sessionVote publicRoles hash D monitor A tree s c.1.1
            fun i => (c.1.2 i).map F.outOf).run s)).run c.2 := by
  have e : shadow = fun i => (keys i).map (hiddenKeys D fresh pairs i) := funext hshadow
  have game : gameParam D shadow = gameParam D keys := by
    rw [e]
    exact gameParam_map D keys _ (hiddenKeys_publicParam D fresh pairs)
  have param : ∀ i k, i ∉ D.1 → shadow i = some k → k.publicParam = gameParam D keys := by
    intro i k hi hk
    rw [hshadow i] at hk
    obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact publicParam_of_keysAgree differ shaped i k₀ hi hk₀
  exact emulatedSession_run hash K F mode sessions monitor A tree s hlen w
    (sessionRunOf F D keys fresh pairs tree
      (F.session tree (sessionAttempts tree s.held.kept)) shifts) dealer seeds shadow rfl game param rfl
    rfl

/-! ## One ceremony in the two games -/

section Fuel

attribute [local irreducible] Finset.univ

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rounds of each generated tree are at most the fuel of a ceremony. -/
theorem rounds_le_baseTreeFuel (F : MpcFamily C) (mode : ReshareMode)
    (publicParam : PublicParam) (tree : F.Request) :
    Program.rounds mode Sym.start
        (F.program publicParam tree) ≤
      F.fuel mode :=
  Finset.le_sup (f := fun x : PublicParam × F.Request => Program.rounds mode Sym.start
    (F.program x.1 x.2)) (Finset.mem_univ (publicParam, tree))

end Fuel

/-- One ceremony of a run `R` in the two games, from a state below the limit and from two worlds
with one cache of the hash oracles. The real ceremony after the read of the clear evaluation and
the emulated ceremony give the same kept outputs, the same state of the game and the same cache of
the hash oracles, with the error of the program. -/
private theorem session_transports {α : Type} (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Fintype E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C)
    (mode : ReshareMode)
    (input : InputContract real K mode F.Pub)
    (and : AndContract real K mode F.Pub) (out : OutContract real K mode F.Pub)
    (rerand : RerandContract real K mode F.Pub)
    (check : CheckContract real K mode F.Pub)
    («open» : OpenContract real K mode F.Pub)
    («public» : PublicContract real K mode F.Pub)
    (hashOnly : HashOnly hs C real.toHash) (sessions : ℕ)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool)
    (A : NetAdversary hs C E) (tree : F.Request) (s : SessionState F (liftNet (C := C) A).State α)
    (hlen : s.held.kept.length < sessions) (R : Run C F.Pub)
    (keys shadow : C.Party → Option (Tsig.Keys C))
    (session : R.session = F.session tree (sessionAttempts tree s.held.kept))
    (game : gameParam R.D shadow = R.param)
    (paramL : ∀ i k, i ∉ R.D.1 → keys i = some k → k.publicParam = R.param)
    (paramR : ∀ i k, i ∉ R.D.1 → shadow i = some k → k.publicParam = R.param)
    (program : R.program =
      F.program R.param tree)
    (pub : R.pub = F.start) (proper : R.Proper)
    (agreeL : R.KeysAgree R.dealing.seed keys) (agreeR : R.EmuKeysAgree shadow)
    (same : ∀ i, i ∉ R.D.1 → (keys i).isSome = (shadow i).isSome)
    (wL wR : World hs C) (hw : wL.1 = wR.1) (freshL : FreshFrom R (R.session * labelSpace) wL)
    (freshR : FreshFrom R (R.session * labelSpace) wR) :
    Transports (Program.emulationError E R.program) (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1)
      ((simulateQ worldImpl (R.clear real R.program >>= fun _ =>
        (sessionRequest publicRoles (hiddenHash real R.D) mode R.D sessions
          (localSessionParties fun session i =>
            sessionParty F (hiddenHash real R.D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          (liftNet (C := C) A) tree).run s)).run wL)
      ((simulateQ worldImpl ((sessionRequest publicRoles (hiddenHash real R.D) mode
          R.D sessions
          (emulatedSessionParties F (hiddenHash real R.D) K mode R.D R.dealing.seed
            R.emuSeeds shadow)
          (fun keys tree outputs => Dkg.liftStreams (C := C) (monitor keys tree outputs))
          (liftNet (C := C) A) tree).run s)).run wR) := by
  have hshifts : ∀ w : World hs C, (simulateQ worldImpl
      (R.program.shifts (hiddenHash real R.D).toHash R.dealing.seed R.emuSeeds R.pub)).run w =
      (fun z => (z.1.openings.map fun o => List.zipWith (· + ·) o.1 o.2, z.2)) <$>
        (simulateQ worldImpl (R.clear real R.program)).run w := fun w => by
    simp [Program.shifts, Run.clear, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp]
  rw [simulateQ_bind, StateT.run_bind,
    emulatedSession_run (hiddenHash real R.D) K F mode sessions _ (liftNet (C := C) A)
      tree s hlen wR R R.dealing.seed R.emuSeeds shadow session game paramR program pub,
    hshifts, bind_map_left]
  have replays := replays_of_allQueries (Run.allQueries_clear real hashOnly R R.program)
  refine transports_bind_le (transports_support
    (transports_worldHash (Run.allQueries_clear real hashOnly R R.program) wL wR hw)
    (· ∈ support ((simulateQ worldImpl (R.clear real R.program)).run wL))
    (· ∈ support ((simulateQ worldImpl (R.clear real R.program)).run wR))
    (fun _ h => h) (fun _ h => h)) ?_ (le_of_eq (zero_add _))
  rintro ⟨full, w₁⟩ ⟨full', w₂⟩ ⟨⟨e₁, e₂, e₃, e₄⟩, hz₁, hz₂⟩
  obtain rfl : full = full' := e₁
  dsimp only at e₂ e₃ e₄ ⊢
  rw [realSession_run (hiddenHash real R.D) K F mode sessions _ (liftNet (C := C) A)
    tree s hlen w₁ R keys session paramL program pub]
  let R' : Run C F.Pub := { R with shifts := full.openings.map fun o => List.zipWith (· + ·) o.1 o.2 }
  have rel : R'.Rel real (liftNet (C := C) A).State []
      (R'.startCutOf keys s.adversary w₁) (R'.startCutOf shadow s.adversary w₂) :=
    R'.rel_startCutOf_worlds real keys shadow agreeL agreeR same s.adversary w₁ w₂ e₂ full
      (replays wL _ hz₁).2 (replays wR _ hz₂).2 rfl
      (fun x hx => freshL x (e₃ ▸ hx)) (fun x hx => freshR x (e₄ ▸ hx))
  have fuel : R'.program.rounds mode Sym.start ≤ F.fuel mode := by
    show R.program.rounds mode Sym.start ≤ _
    rw [program]
    exact rounds_le_baseTreeFuel F mode R.param tree
  have emulates := Run.emulates_of_contracts real K mode input and out rerand check
    «open» «public» R' proper
  refine transports_bind_le (emulates (List.prefix_refl _) rfl (liftNet (C := C) A) ⟨A, rfl⟩ _ _
    rel _ fuel) ?_ (le_of_eq (add_zero _))
  rintro ⟨⟨stL, oL⟩, w₁'⟩ ⟨⟨stR, oR⟩, w₂'⟩ ⟨sym, -, related⟩
  have hst : stL = stR := related.adversary
  subst hst
  have ho : (fun i => (oL i).map F.outOf) = (fun i => (oR i).map F.outOf) := by
    funext i
    have hl : (oL i).isSome = (oR i).isSome := related.live i
    cases ha : oL i with
    | none =>
      cases hb : oR i with
      | none => rfl
      | some b => simp [ha, hb] at hl
    | some a =>
      cases hb : oR i with
      | none => simp [ha, hb] at hl
      | some b => simp [MpcFamily.outOf, related.registers i a b ha hb]
  dsimp only
  rw [ho, sessionVote_hiddenHash real R.D monitor A tree s stL (fun i => (oR i).map F.outOf) s]
  exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b h => ⟨h.1, h.2.1⟩)
    (transports_liftStreams _ w₁' w₂' related.hash)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The run of a ceremony is proper, for F with the bounds of `RowCircuitsBounded`. -/
theorem sessionRunOf_proper (F : MpcFamily C) (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C))
    (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (tree : F.Request) (session : ℕ)
    (shifts : List (List Bit)) :
    (sessionRunOf F D keys fresh pairs tree session shifts).Proper :=
  F.proper (gameParam D keys) tree

/-- Suppose the held keys pass seed generation and the worlds share a hash cache with fresh
session windows. The real ceremony with the clear read and the emulated ceremony on shadow keys
preserve the same outputs, game state and hash cache up to the program's emulation error. -/
theorem heldSession_transports {α : Type} (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Fintype E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C)
    (mode : ReshareMode)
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
    (freshL : FreshFrom (sessionRunOf F D keys fresh pairs tree
      (F.session tree (sessionAttempts tree s.held.kept)) shifts)
      (F.session tree (sessionAttempts tree s.held.kept) * labelSpace) wL)
    (freshR : FreshFrom (sessionRunOf F D keys fresh pairs tree
      (F.session tree (sessionAttempts tree s.held.kept)) shifts)
      (F.session tree (sessionAttempts tree s.held.kept) * labelSpace) wR) :
    Transports (Program.emulationError E
        (F.program (gameParam D keys) tree))
      (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1)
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
  have paramR : ∀ i k, i ∉ D.1 → (keys i).map (hiddenKeys D fresh pairs i) = some k →
      k.publicParam = gameParam D keys := by
    intro i k hi hk
    obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact publicParam_of_keysAgree differ shaped i k₀ hi hk₀
  rw [← sessionRunOf_emuSeeds F D keys fresh pairs tree
    (F.session tree (sessionAttempts tree s.held.kept)) shifts]
  exact session_transports real K F mode input and out rerand check «open» «public»
    hashOnly sessions monitor A tree s hlen
    (sessionRunOf F D keys fresh pairs tree
      (F.session tree (sessionAttempts tree s.held.kept)) shifts)
    keys (fun i => (keys i).map (hiddenKeys D fresh pairs i)) rfl
    (gameParam_map D keys _ (hiddenKeys_publicParam D fresh pairs))
    (publicParam_of_keysAgree differ shaped) paramR rfl rfl
    (sessionRunOf_proper F D keys fresh pairs tree _ shifts)
    (sessionRunOf_keysAgree F D keys differ shaped fresh pairs tree _ shifts)
    (sessionRunOf_emuKeysAgree F D keys differ shaped fresh pairs tree _ shifts)
    (fun i _ => by simp [Option.isSome_map]) wL wR hw freshL freshR

end ThresholdLeanXmss.Mpc

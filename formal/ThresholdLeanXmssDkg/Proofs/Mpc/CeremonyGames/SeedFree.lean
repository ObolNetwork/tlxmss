module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.SeedSwap

/-!
# Separation from seed generation queries

The byte encodings separate seed generation cells from lane, PRF and copy queries. This bounds
seed generation queries during a ceremony by the adversary's rounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

section Bytes

variable {C : Committee}

/-- Concatenation adds the byte lengths of the seeds. -/
theorem length_seedsBytes (parts : List Seed) : (seedsBytes parts).length = 32 * parts.length := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
    simp only [seedsBytes, List.flatMap_cons, List.length_append, Vector.length_toList,
      List.length_cons] at ih ⊢
    omega

/-- The commit, derivation and shared key tags fix the respective byte lengths modulo eight
because each encoded seed contributes a whole number of eight-byte words. -/
private theorem seedGenCell_length {b : HashInput} (h : SeedGenCell C b) :
    b.length % 8 = 1 ∨ b.length % 8 = 2 ∨ b.length % 8 = 3 := by
  rcases h with ⟨i, j, reveal, rfl⟩ | ⟨kind, parts, rfl⟩ | ⟨keys, rfl⟩
  · simp only [commitBytes, List.length_append, Tsig.length_tag "thlxmss-commit" (by decide),
      List.length_cons,
      List.length_nil, length_seedsBytes]
    omega
  · simp only [deriveBytes, List.length_append, Tsig.length_tag "thlxmss-derive" (by decide),
      List.length_cons,
      List.length_nil, length_seedsBytes]
    omega
  · simp only [sharedKeysBytes, List.length_append,
      Tsig.length_tag "thlxmss-shared-keys" (by decide),
      List.length_cons, List.length_nil, length_seedsBytes]
    omega

/-- No lane input is a cell of the seed generation. -/
theorem lanesBytes_not_seedGenCell (x : Array UInt64) : ¬ SeedGenCell C (lanesBytes x) := by
  intro h
  have length := seedGenCell_length h
  rw [EthLib.Cryptography.Hash.Keccak.length_lanesBytes] at length
  omega

/-- A setup input of no point of the seed generation is no cell of the seed generation. -/
theorem not_seedGenCell_setupBytes {q : SetupQuery C} (hq : ¬ SeedGenQuery q) :
    ¬ SeedGenCell C (setupBytes q) := fun cell =>
  seedGenCell_not_sessionOrSigningInput cell (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩))))

/-- No copy input is a cell of the seed generation. -/
private theorem not_seedGenCell_of_copyCell {b : HashInput} (h : CopyCell b) : ¬ SeedGenCell C b := by
  obtain ⟨v, rfl⟩ := h
  exact not_seedGenCell_setupBytes (q := .copy v) fun h => h

end Bytes

section Rom

variable {C : Committee} {E P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode) (aes : Aes) (D : Coalition C)

private theorem copy_seedGenFree (x : List Bit) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).copy x)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  change IsQueryBoundP (Dkg.liftStreams (C := C) ((romHash C aes).copy x)) _ 0
  rw [liftStreams_copy, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (not_seedGenCell_of_copyCell ⟨x, rfl⟩), fun _ => isQueryBoundP_pure _ _ _⟩

/-- An opening `OpenRep` calls no cell of the seed generation. -/
private theorem openRepHeld_seedGenFree (ctx : Context C) (v : Shares C Bit) (count : ℕ) :
    IsQueryBoundP (openRepHeld (hiddenHash (romHash C aes) D) K ctx v count).run
      (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C)) 0 := by
  have digests : ∀ (c : C.Term → Prop) [DecidablePred c] (y z : C.Term →
      OracleComp (unifSpec + StreamWorld HashSpec C) Seed),
      (∀ T, IsQueryBoundP (y T) (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0) →
      (∀ T, IsQueryBoundP (z T) (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0) →
      IsQueryBoundP (C.terms.mapM fun T => if c T then y T else z T)
        (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 :=
    fun c _ y z hy hz => isQueryBoundP_mapM_zero _ (fun T => by
      split_ifs
      · exact hy T
      · exact hz T) _
  have copies := fun (y : C.Term → List Bit) T => copy_seedGenFree aes D (y T)
  have pures := fun (_ : C.Term) => (isQueryBoundP_pure _ _ _ : IsQueryBoundP
    (pure zeroSeed : OracleComp (unifSpec + StreamWorld HashSpec C) Seed)
    (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0)
  unfold openRepHeld
  refine optionT_bind_bound (n := 0) (m := 0)
    (localStep_bound (digests _ _ _ (copies _) pures)) (fun _ => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun _ => ?_) (by omega)
  dsimp only
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound (digests _ _ _ pures (copies _)))
    (fun _ => ?_) (by omega)
  exact optionT_bind_bound (require_bound _) (fun _ => isQueryBoundP_pure _ _ 0) le_rfl

private theorem open_seedGenFree (em : Option (Emulation C)) (store : List (List Bit) → P → P) :
    ExecBound (SeedGenCell C) ((Instr.open store : Instr P).exec (hiddenHash (romHash C aes) D) K
      mode em) 0 := by
  simp only [Instr.exec]
  exact (execBound_bind execBound_get fun s => execBound_bind (execBound_party
    (openRepHeld_seedGenFree K aes D _ _ _)) fun _ => execBound_set _).mono (by omega)

/-- A public step calls no cell of the seed generation. -/
private theorem publicImpl_seedGenFree {α : Type} :
    ∀ oa : OracleComp PublicSpec α,
      IsQueryBoundP (simulateQ (publicImpl (hiddenHash (romHash C aes) D).toHash) oa)
        (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t f ih =>
    rw [simulateQ_query_bind]
    change IsQueryBoundP (Dkg.liftStreams (C := C) ((romHash C aes).lanes t) >>= _) _ 0
    rw [liftStreams_lanes, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (lanesBytes_not_seedGenCell t), fun u => ?_⟩
    rw [pure_bind]
    exact (ih _).mono (by split_ifs <;> omega)

private theorem public_seedGenFree (em : Option (Emulation C)) (step : P → OracleComp PublicSpec (Option P)) :
    ExecBound (SeedGenCell C) ((Instr.public step : Instr P).exec (hiddenHash (romHash C aes) D)
      K mode em) 0 := by
  simp only [Instr.exec]
  refine execBound_bind (n := 0) (m := 0) execBound_get fun s => ?_
  refine execBound_bind (n := 0) (m := 0) (execBound_party (localStep_bound
    (publicImpl_seedGenFree aes D _))) fun o => ?_
  rcases o with _ | pub
  · exact execBound_failure
  · exact execBound_set _

/-- The real instructions `input`, `and`, `rerand` and `check` make no query to a seed generation
cell. -/
def SeedGenFreeSteps : Prop :=
  ∀ D : Coalition C,
    (∀ (block : Block) (select : P → ℕ), ExecBound (SeedGenCell C)
      ((Instr.input block select : Instr P).exec (hiddenHash (romHash C aes) D) K mode none) 0) ∧
    ExecBound (SeedGenCell C) ((Instr.and : Instr P).exec (hiddenHash (romHash C aes) D) K mode
      none) 0 ∧
    ExecBound (SeedGenCell C) ((Instr.rerand : Instr P).exec (hiddenHash (romHash C aes) D) K mode
      none) 0 ∧
    ExecBound (SeedGenCell C) ((Instr.check : Instr P).exec (hiddenHash (romHash C aes) D) K mode
      none) 0

/-- No stream key and no PRF input is a cell of the seed generation. -/
private theorem keyPrfFree_seedGenCell : KeyPrfFree C (SeedGenCell C) :=
  ⟨fun key => not_seedGenCell_setupBytes (q := .streamKey key) fun h => h, fun seed x cell =>
    seedGenCell_not_sessionOrSigningInput cell (Or.inr (Or.inr (Or.inl ⟨seed, x, rfl⟩)))⟩

/-- **No call of a cell of the seed generation** in `input`, `and`, `rerand` and `check`. -/
theorem seedGenFreeSteps : SeedGenFreeSteps K mode (P := P) aes :=
  freeSteps K aes mode keyPrfFree_seedGenCell

/-- A real or emulated program calls no cell of the seed generation when its steps `input`,
`and`, `rerand` and `check` call none. Only an opening reads the emulation. -/
private theorem program_seedGenFree (free : SeedGenFreeSteps K mode (P := P) aes) (em : Option (Emulation C))
    (program : Program P) :
    ExecBound (SeedGenCell C) (program.exec (hiddenHash (romHash C aes) D) K mode em) 0 := by
  have steps : ∀ i ∈ program, ExecBound (SeedGenCell C)
      (i.exec (hiddenHash (romHash C aes) D) K mode em) 0 := fun i _ => by
    cases i with
    | input block select => exact (free D).1 block select
    | and => exact (free D).2.1
    | out => exact out_execBound _ K mode em
    | rerand => exact (free D).2.2.1
    | check => exact (free D).2.2.2
    | «open» store => exact open_seedGenFree K mode aes D em store
    | «public» step => exact public_seedGenFree K mode aes D em step
  exact (program_execBound _ K mode em (fun _ => 0) program steps).mono (by simp)

/-- The program of an operator calls no cell of the seed generation. -/
theorem party_seedGenFree (free : SeedGenFreeSteps K mode (P := P) aes) (em : Option (Emulation C))
    (program : Program P) {α : Type} (decode : P → Option α) (ctx : Context C) (pub : P)
    (session : ℕ) :
    IsQueryBoundP (Program.party (hiddenHash (romHash C aes) D) K mode em program decode ctx pub
      session).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C)) 0 := by
  unfold Program.party
  refine optionT_bind_bound (n := 0) (m := 0)
    (runFrom_bound (program_seedGenFree K mode aes D free em program) _) (fun s => ?_) le_rfl
  split
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- The program of an operator in an emulated ceremony calls no cell of the seed generation. -/
theorem emulatedSessionParty_seedGenFree (F : MpcFamily C) (mode : ReshareMode)
    (free : SeedGenFreeSteps K mode (P := F.Pub) aes) (shifts : List (List Bit))
    (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : F.Request) :
    IsQueryBoundP (emulatedSessionParty F (hiddenHash (romHash C aes) D) K mode D shifts
      session i keys tree).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C)) 0 := by
  unfold emulatedSessionParty
  split
  · exact isQueryBoundP_pure _ _ _
  · exact party_seedGenFree K mode aes D free _ _ _ _ _ _

end Rom

section Clear

variable {C : Committee} {P : Type} (aes : Aes) (D : Coalition C)

/-- A PRF query reads no cell of the seed generation. -/
theorem prf_seedGenFree (seed : Seed) (x : Tsig.Point) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).prf seed x)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  refine liftStreams_bound ?_
  rw [romHash_prf_eq]
  exact isQueryBoundP_map_of _ ((isQueryBoundP_query_iff _ _ 0).2 fun h => absurd h fun cell =>
    seedGenCell_not_sessionOrSigningInput cell (Or.inr (Or.inr (Or.inl ⟨seed, x, rfl⟩))))

private theorem F_seedGenFree (seeds : C.Term → Seed) (x : Tsig.Point) :
    IsQueryBoundP (Tsig.F (hiddenHash (romHash C aes) D).toHash seeds x)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  unfold Tsig.F
  exact (isQueryBoundP_bind (isQueryBoundP_mapM_zero _ (fun T => prf_seedGenFree aes D (seeds T) x)
    _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

/-- Clear evaluation of an instruction reads no cell of the seed generation. -/
theorem clear_seedGenFree (seeds : C.Term → Seed) (second : Option (C.Term → Seed))
    (s : ClearState P) (i : Instr P) :
    IsQueryBoundP (i.clear (hiddenHash (romHash C aes) D).toHash seeds second s)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  cases i with
  | input block select =>
    simp only [Instr.clear]
    refine (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_mapM_zero _ (fun x => F_seedGenFree aes D seeds x) _) fun _ _ => ?_).mono
      (by omega)
    split
    · exact (isQueryBoundP_bind (isQueryBoundP_mapM_zero _ (fun x => F_seedGenFree aes D _ x) _)
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
    · rw [pure_bind]
      exact isQueryBoundP_pure _ _ _
  | «public» step =>
    simp only [Instr.clear]
    exact (isQueryBoundP_bind (publicImpl_seedGenFree aes D _) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)
  | and => exact isQueryBoundP_pure _ _ _
  | out => exact isQueryBoundP_pure _ _ _
  | rerand => exact isQueryBoundP_pure _ _ _
  | check => exact isQueryBoundP_pure _ _ _
  | «open» store => exact isQueryBoundP_pure _ _ _

/-- Clear evaluation of a program reads no cell of the seed generation. -/
theorem clearFrom_seedGenFree (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) :
    ∀ (program : Program P) (s : ClearState P),
      IsQueryBoundP (program.clearFrom (hiddenHash (romHash C aes) D).toHash seeds second s)
        (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0
  | [], _ => isQueryBoundP_pure _ _ _
  | i :: program, s => by
    simp only [Program.clearFrom, List.foldlM_cons]
    refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ fun s' _ =>
      clearFrom_seedGenFree seeds second program s').mono (by omega)
    unfold Instr.clearStep
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · refine (isQueryBoundP_bind (n := 0) (m := 0) (clear_seedGenFree aes D seeds second s i)
        fun o _ => ?_).mono (by omega)
      split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _

/-- The shifts of an emulated run, computed in the clear on the seeds of the dealer and of the
emulation, call no cell of the seed generation. -/
private theorem shifts_seedGenFree (dealer seeds : C.Term → Seed) (program : Program P) (pub : P) :
    IsQueryBoundP (program.shifts (hiddenHash (romHash C aes) D).toHash dealer seeds pub)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  unfold Program.shifts
  exact (isQueryBoundP_bind (clearFrom_seedGenFree aes D dealer (some seeds) program _) fun _ _ =>
    isQueryBoundP_pure _ _ 0).mono (by omega)

/-- The emulated ceremony prepares its shifts by clear evaluation, which reads no seed generation
cell. -/
theorem emulatedSessionParties_seedGenFree {E : Type} [Field E] [Algebra Bit E]
    (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
    (dealer seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ)
    (tree : F.Request) :
    IsQueryBoundP (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D
        dealer seeds keys session tree)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  unfold emulatedSessionParties
  exact (isQueryBoundP_bind (shifts_seedGenFree aes D dealer seeds _ _) fun _ _ =>
    isQueryBoundP_pure _ _ 0).mono (by omega)

/-- A lane hash reads no cell of the seed generation. -/
theorem lanes_seedGenFree (x : Array UInt64) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).lanes x)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  change IsQueryBoundP (Dkg.liftStreams (C := C) ((romHash C aes).lanes x)) _ 0
  rw [liftStreams_lanes, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (lanesBytes_not_seedGenCell x), fun _ => isQueryBoundP_pure _ _ _⟩

/-- Computations in index order with no counted call make no counted call. -/
theorem isQueryBoundP_hashSigSequenceFin_zero {κ α : Type} {spec : OracleSpec κ} {p : κ → Prop} :
    ∀ {n : ℕ} (X : Fin n → OracleComp spec α), (∀ i, IsQueryBoundP (X i) p 0) →
      IsQueryBoundP (HashSig.sequenceFin X) p 0
  | 0, _, _ => isQueryBoundP_pure _ _ _
  | n + 1, X, h => by
    unfold HashSig.sequenceFin
    exact isQueryBoundP_bind_zero _ _ (h 0) fun _ => isQueryBoundP_bind_zero _ _
      (isQueryBoundP_hashSigSequenceFin_zero (fun i : Fin n => X i.succ) fun i => h i.succ)
      fun _ => isQueryBoundP_pure _ _ _

/-- With `noMonitor` and no seed generation queries in program selection, honest programs or local
votes, only adversary rounds contribute. The ceremony and vote round budgets give the request
bound. -/
theorem sessionRequest_seedGenCount {E α : Type} (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)
    (sessions : ℕ)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C))
        0)
    (net : NetAdversary (StreamWorld HashSpec C) C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) step)
    (tree : F.Request) (s : SessionState F net.State α) :
    IsQueryBoundP ((sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D
        sessions program noMonitor net tree).run s)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      ((F.fuel mode + 1) * step) := by
  unfold sessionRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine (isQueryBoundP_bind (n := 0) (m := (F.fuel mode + 1) * step)
      (hprogram _ _) fun parties hp => ?_).mono (by omega)
    refine (isQueryBoundP_bind (n := F.fuel mode * step) (m := step) ?_
      fun out _ => ?_).mono (by rw [Nat.add_one_mul])
    · simpa using AnySpec.executePhase_bound_steps (WorldCounted (SeedGenCell C)) D net step hr _ _ parties (fun _ => 0)
        (hparties _ _ parties hp)
    · refine (isQueryBoundP_bind (p := WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
        (n := 0) (m := step) (isQueryBoundP_pure _ _ _) fun _ _ => ?_).mono (by omega)
      refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_bound D net step hr _ _ ?_)
        fun _ _ => ?_).mono (by omega)
      · intro j hashed hj
        obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp hj
        obtain ⟨keys, -, rfl⟩ := Option.map_eq_some_iff.mp ht
        exact sep.vote_seedGenFree aes D _ _ _
      · simp only [StateT.run_set, StateT.run_pure, pure_bind]
        exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

end Clear

end ThresholdLeanXmss.Mpc

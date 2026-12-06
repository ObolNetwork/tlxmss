module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CopyManyGame
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.TailSteps

/-!
# The copy calls of `main` with the read

The clear evaluation, the tree of the dealer and the votes call no copy cell.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance 10] Classical.propDecidable

variable {C : Committee}

/-- The ceremony budget adds the query allowance of each adversary round, including the vote, and
the honest program allowance for each operator. Program selection, monitoring and voting locally
make no counted queries. -/
private theorem sessionRequest_count {E α : Type} (Pd : HashInput → Prop) (aes : Aes) (D : Coalition C)
    (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (B : ℕ)
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree)
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := HashSpec) (C := C) (E := E) Pd) B)
    (hmonitor : ∀ keys tree outputs, IsQueryBoundP (monitor keys tree outputs)
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0)
    (hvote : ∀ publicParam tree t, IsQueryBoundP
      (F.runVote (hiddenHash (romHash C aes) D) publicParam tree t)
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0)
    (net : NetAdversary (StreamWorld HashSpec C) C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent)
      (WorldCounted (hs := HashSpec) (C := C) Pd) step)
    (tree : F.Request) (s : SessionState F net.State α) :
    IsQueryBoundP ((sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D
        sessions program monitor net tree).run s)
      (WorldCounted (hs := HashSpec) (C := C) Pd)
      ((F.fuel mode + 1) * step + C.n * B) := by
  unfold sessionRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine (isQueryBoundP_bind (n := 0)
      (m := (F.fuel mode + 1) * step + C.n * B)
      (hprogram _ _) fun parties hp => ?_).mono (by omega)
    refine (isQueryBoundP_bind (n := F.fuel mode * step + C.n * B) (m := step)
      ?_ fun out _ => ?_).mono (by rw [Nat.add_one_mul]; omega)
    · simpa [sum_const_party] using AnySpec.executePhase_bound_steps (WorldCounted Pd) D net step hr _ _ parties
        (fun _ => B) (hparties _ _ parties hp)
    · refine (isQueryBoundP_bind (n := 0) (m := step) (hmonitor _ _ _) fun _ _ => ?_).mono
        (by omega)
      refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_bound D net step hr _ _ ?_)
        fun _ _ => ?_).mono (by omega)
      · intro j hashed hj
        obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp hj
        obtain ⟨keys, -, rfl⟩ := Option.map_eq_some_iff.mp ht
        exact hvote _ _ _
      · simp only [StateT.run_set, StateT.run_pure, pure_bind]
        exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

end ThresholdLeanXmss.Mpc

end

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance 10] Classical.propDecidable

section Free

variable {C : Committee} {P : Type} (aes : Aes) (D : Coalition C)

/-- A lane hash makes no copy query. -/
theorem lanes_copyFree (x : Array UInt64) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).lanes x)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0 := by
  change IsQueryBoundP (Dkg.liftStreams (C := C) ((romHash C aes).lanes x)) _ 0
  rw [liftStreams_lanes, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (lanesBytes_not_copyCell x), fun _ => isQueryBoundP_pure _ _ _⟩

private theorem F_copyFree (seeds : C.Term → Seed) (x : Tsig.Point) :
    IsQueryBoundP (Tsig.F (hiddenHash (romHash C aes) D).toHash seeds x)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0 := by
  unfold Tsig.F
  exact (isQueryBoundP_bind (isQueryBoundP_mapM_zero _
    (fun T => prf_copyFree aes D keyPrfFree_copyCell (seeds T) x) _) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)

/-- A public step calls no copy cell. -/
private theorem publicImpl_copyFree {α : Type} :
    ∀ oa : OracleComp PublicSpec α,
      IsQueryBoundP (simulateQ (publicImpl (hiddenHash (romHash C aes) D).toHash) oa)
        (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t f ih =>
    rw [simulateQ_query_bind]
    change IsQueryBoundP (Dkg.liftStreams (C := C) ((romHash C aes).lanes t) >>= _) _ 0
    rw [liftStreams_lanes, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (lanesBytes_not_copyCell t), fun u => ?_⟩
    rw [pure_bind]
    exact (ih _).mono (by split_ifs <;> omega)

private theorem clear_copyFree (seeds : C.Term → Seed) (second : Option (C.Term → Seed))
    (s : ClearState P) (i : Instr P) :
    IsQueryBoundP (i.clear (hiddenHash (romHash C aes) D).toHash seeds second s)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0 := by
  cases i with
  | input block select =>
    simp only [Instr.clear]
    refine (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_mapM_zero _ (fun x => F_copyFree aes D seeds x) _) fun _ _ => ?_).mono
      (by omega)
    split
    · exact (isQueryBoundP_bind (isQueryBoundP_mapM_zero _ (fun x => F_copyFree aes D _ x) _)
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
    · rw [pure_bind]
      exact isQueryBoundP_pure _ _ _
  | «public» step =>
    simp only [Instr.clear]
    exact (isQueryBoundP_bind (publicImpl_copyFree aes D _) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)
  | and => exact isQueryBoundP_pure _ _ _
  | out => exact isQueryBoundP_pure _ _ _
  | rerand => exact isQueryBoundP_pure _ _ _
  | check => exact isQueryBoundP_pure _ _ _
  | «open» store => exact isQueryBoundP_pure _ _ _

/-- The clear evaluation calls no copy cell. -/
private theorem clearFrom_copyFree (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) :
    ∀ (program : Program P) (s : ClearState P),
      IsQueryBoundP (program.clearFrom (hiddenHash (romHash C aes) D).toHash seeds second s)
        (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0
  | [], _ => isQueryBoundP_pure _ _ _
  | i :: program, s => by
    simp only [Program.clearFrom, List.foldlM_cons]
    refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ fun s' _ =>
      clearFrom_copyFree seeds second program s').mono (by omega)
    unfold Instr.clearStep
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · refine (isQueryBoundP_bind (n := 0) (m := 0) (clear_copyFree aes D seeds second s i)
        fun o _ => ?_).mono (by omega)
      split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _

variable {F : MpcFamily C} in
/-- The clear evaluation on the hidden hash calls no copy cell. -/
private theorem evaluate_copyFree (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : F.Request) :
    IsQueryBoundP (F.evaluate (hiddenHash (romHash C aes) D).toHash publicParam seeds tree)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0 := by
  unfold MpcFamily.evaluate Program.clear
  exact (isQueryBoundP_map_iff _ _ _).2 (clearFrom_copyFree aes D seeds none _ _)

end Free

section Main

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (aes : Aes) (K : Constants C E)
  (D : Coalition C) (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)

omit [Field E] [Algebra Bit E] in
/-- The program of a session has at most `F.batches` batches. -/
private theorem MpcFamily.program_batches_le (publicParam : PublicParam) (tree : F.Request) :
    (F.program publicParam tree).batches ≤ F.batches :=
  Finset.le_sup (f := fun x : PublicParam × F.Request => (F.program x.1 x.2).batches)
    (Finset.mem_univ (publicParam, tree))

/-- An honest operator of a ceremony calls the copy hash at most two times for each term at each
opening, at most the most batches of `treeGenProgram`. -/
private theorem sessionParty_copyBound (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C))
    (tree : F.Request) :
    IsQueryBoundP (sessionParty F (hiddenHash (romHash C aes) D) K mode session i keys
        tree).run (PartyCounted (hs := HashSpec) (C := C) (E := E) CopyCell)
      (F.batches *
        (2 * C.terms.length)) := by
  unfold sessionParty
  split
  · exact isQueryBoundP_pure _ _ _
  · unfold Program.party
    refine optionT_bind_bound (m := 0) (runFrom_bound ((program_copyBound K mode aes
      (copyFreeSteps K aes mode) D _).mono (Nat.mul_le_mul_right _
        (MpcFamily.program_batches_le F _ tree))) _) (fun s => ?_) (by omega)
    split
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

variable {F} in
/-- Each result of a computation after a first draw that it ignores is a result of the
computation alone. -/
private theorem forall_support_bind_const {κ α β : Type} {spec : OracleSpec κ} (x : OracleComp spec α)
    (y : OracleComp spec β) (P : β → Prop) (h : ∀ b ∈ support y, P b) :
    ∀ b ∈ support (x >>= fun _ => y), P b := by
  intro b hb
  rw [mem_support_bind_iff] at hb
  obtain ⟨_, -, hb⟩ := hb
  exact h b hb

/-- Below the session limit, a ceremony with the clear read charges the adversary rounds and
openings and adds a kept ceremony. Above the limit it costs no copy query. -/
private theorem readTree_copyStep {X : MpcAux HashSpec F} (sep : F.Separated) (A : MpcAdversary HashSpec F E X)
    (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.liftStreams.net.round state sent)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) step)
    (Φ : SessionState F A.liftStreams.net.State X.liftStreams.State → ℕ)
    (hΦ : ∀ s, Φ s = (sessions - s.held.kept.length) *
      ((F.fuel mode + 1) * step +
        F.batches * termHashes C))
    (tree : F.Request) (s : SessionState F A.liftStreams.net.State X.liftStreams.State) :
    let request : StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out) :=
      sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i))
        (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) A.liftStreams.net tree
    let run := if s.held.kept.length < sessions then
        (sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) []).clear (romHash C aes)
          (F.program (gameParam D keys) tree)
        >>= fun _ => request.run s
      else request.run s
    ∃ c ≤ Φ s, IsQueryBoundP run (WorldCounted (hs := HashSpec) (C := C) CopyCell) c ∧
      ∀ out ∈ support run, Φ out.2 ≤ Φ s - c := by
  dsimp only
  have count := sessionRequest_count CopyCell aes D F mode sessions
    (localSessionParties fun session i =>
      sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i))
    (fun keys tree outputs => Dkg.liftStreams (C := C)
      ((wrongOutput (romHash C aes).toHash D) keys tree outputs))
    (F.batches *
      (2 * C.terms.length))
    (fun _ _ => isQueryBoundP_pure _ _ _)
    (fun session tree parties hp j _ => by
      rw [localSessionParties, mem_support_pure_iff] at hp
      subst hp
      exact sessionParty_copyBound aes K D F mode session j (keys j) tree)
    (fun keys tree outputs => by
      rw [liftedWrongTree_eq]
      exact isQueryBoundP_bind_zero _ _ (evaluate_copyFree aes D _ _ _) fun _ =>
        isQueryBoundP_pure _ _ _)
    (fun publicParam tree t => sep.vote_copyFree aes D publicParam tree t)
    A.liftStreams.net step hr tree s
  have openings : C.n * (F.batches *
      (2 * C.terms.length)) =
      F.batches * termHashes C := by
    rw [← terms_length_mul]
    ring
  rw [openings] at count
  by_cases h : s.held.kept.length < sessions
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, sessions - s.held.kept.length = k + 1 :=
      ⟨sessions - s.held.kept.length - 1, by omega⟩
    refine ⟨(F.fuel mode + 1) * step +
        F.batches * termHashes C, ?_,
      (isQueryBoundP_bind (n := 0) (m := (F.fuel mode + 1) * step +
        F.batches * termHashes C) ?_
        fun _ _ => ?_).mono (by omega), forall_support_bind_const _ _ _ fun out hout => ?_⟩
    · simp only [hΦ, hk, Nat.add_mul, one_mul]
      omega
    · unfold Run.clear
      exact clearFrom_copyFree aes _ _ _ _ _
    · exact count
    · have hkept := sessionRequest_kept (hiddenHash (romHash C aes) D) F mode D
        sessions _ _ A.liftStreams.net tree s h out hout
      obtain ⟨k, hk, hk'⟩ : ∃ k, sessions - s.held.kept.length = k + 1 ∧
          sessions - (s.held.kept.length + 1) = k :=
        ⟨sessions - s.held.kept.length - 1, by omega, by omega⟩
      simp only [hΦ, hkept, hk, hk', Nat.add_mul, one_mul]
      omega
  · simp only [h, ↓reduceIte]
    refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · exact sessionRequest_bound_of_not_lt (hiddenHash (romHash C aes) D) F mode D
        sessions _ _ A.liftStreams.net tree s h _
    · rw [sessionRequest_state_of_not_lt (hiddenHash (romHash C aes) D) F mode D
        sessions _ _ A.liftStreams.net tree s h out hout]
      omega

/-- A hash query costs at most one copy query, and an auxiliary query costs at most `answer`. A
ceremony charges its rounds and openings against the remaining session budget. The state cell is
free. -/
private theorem readSessionImpl_copyStep {X : MpcAux HashSpec F} (sep : F.Separated) (A : MpcAdversary HashSpec F E X)
    (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (step answer : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.liftStreams.net.round state sent)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) step)
    (hanswer : ∀ held state x, IsQueryBoundP (X.liftStreams.answer held state x)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) answer)
    (Φ : SessionState F A.liftStreams.net.State X.liftStreams.State → ℕ)
    (hΦ : ∀ s, Φ s = (sessions - s.held.kept.length) *
      ((F.fuel mode + 1) * step +
        F.batches * termHashes C))
    (t : ((unifSpec + StreamWorld HashSpec C) +
      ((SessionSpec F + X.liftStreams.spec) + StateSpec A.liftStreams.net.State)).Domain)
    (s : SessionState F A.liftStreams.net.State X.liftStreams.State) :
    ∃ c ≤ Φ s + ((if IsMpcMainHash (StreamWorld HashSpec C) F X.liftStreams A.liftStreams.net.State t
          then 1 else 0) +
        if IsMpcAuxQuery (StreamWorld HashSpec C) F X.liftStreams A.liftStreams.net.State t
          then answer else 0),
      IsQueryBoundP ((readSessionImpl (romHash C aes) K F mode D sessions keys fresh
          pairs [] (wrongOutput (romHash C aes).toHash D) A t).run s)
        (WorldCounted (hs := HashSpec) (C := C) CopyCell) c ∧
      ∀ out ∈ support ((readSessionImpl (romHash C aes) K F mode D sessions keys fresh
          pairs [] (wrongOutput (romHash C aes).toHash D) A t).run s),
        Φ out.2 ≤ Φ s + ((if IsMpcMainHash (StreamWorld HashSpec C) F X.liftStreams
            A.liftStreams.net.State t then 1 else 0) +
          if IsMpcAuxQuery (StreamWorld HashSpec C) F X.liftStreams A.liftStreams.net.State t
            then answer else 0) - c := by
  rcases t with (n | x) | ((tree | x) | (_ | state))
  · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · simp only [readSessionImpl, mpcImpl, publicRoles, StateT.run_lift,
        isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl fun h => h, fun _ => isQueryBoundP_pure _ _ _⟩
    · simp only [readSessionImpl, mpcImpl, publicRoles, StateT.run_lift,
        mem_support_bind_iff] at hout
      obtain ⟨u, -, hu⟩ := hout
      rw [mem_support_pure_iff] at hu
      subst hu
      simp [IsMpcMainHash, IsMpcAuxQuery]
  · refine ⟨1, ?_, ?_, fun out hout => ?_⟩
    · simp [IsMpcMainHash, IsMpcAuxQuery]
    · simp only [readSessionImpl, mpcImpl, publicRoles, StateT.run_lift,
        isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩
    · simp only [readSessionImpl, mpcImpl, publicRoles, StateT.run_lift,
        mem_support_bind_iff] at hout
      obtain ⟨u, -, hu⟩ := hout
      rw [mem_support_pure_iff] at hu
      subst hu
      simp [IsMpcMainHash, IsMpcAuxQuery]
  · have lifted : (readSessionImpl (romHash C aes) K F mode D sessions keys fresh
        pairs [] (wrongOutput (romHash C aes).toHash D) A (.inr (.inl (.inl tree)))).run s =
        if s.held.kept.length < sessions then
          (sessionRunOf F D keys fresh pairs tree
            (F.session tree (sessionAttempts tree s.held.kept)) []).clear (romHash C aes)
            (F.program (gameParam D keys) tree)
          >>= fun _ => (sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode
            D sessions (localSessionParties fun session i =>
              sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i))
            (fun keys tree outputs => Dkg.liftStreams (C := C)
              ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) A.liftStreams.net tree :
            StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
              (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out)).run s
        else (sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D
            sessions (localSessionParties fun session i =>
              sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i))
            (fun keys tree outputs => Dkg.liftStreams (C := C)
              ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) A.liftStreams.net tree :
            StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
              (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out)).run s :=
      rfl
    have main : IsMpcMainHash (StreamWorld HashSpec C) F X.liftStreams A.liftStreams.net.State
        (.inr (.inl (.inl tree))) = False := rfl
    have aux : IsMpcAuxQuery (StreamWorld HashSpec C) F X.liftStreams A.liftStreams.net.State
        (.inr (.inl (.inl tree))) = False := rfl
    simp only [main, aux, ite_false, Nat.add_zero]
    rw [lifted]
    obtain ⟨c, hc, hb, hs⟩ := readTree_copyStep (sep := sep) aes K D F mode sessions A keys fresh
      pairs step hr Φ hΦ tree s
    exact ⟨c, hc, hb, fun out hout => hs out hout⟩
  · refine ⟨answer, ?_, ?_, fun out hout => ?_⟩
    · simp [IsMpcMainHash, IsMpcAuxQuery]
    · simp only [readSessionImpl, mpcImpl, mpcAuxRequest, publicRoles, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, bind_assoc]
      refine (isQueryBoundP_bind (hanswer _ _ _) fun _ _ => ?_).mono (Nat.add_zero _).le
      simp
    · simp only [readSessionImpl, mpcImpl, mpcAuxRequest, publicRoles, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, bind_assoc] at hout
      simp only [mem_support_bind_iff] at hout
      obtain ⟨a, -, ha⟩ := hout
      simp at ha
      subst ha
      simp [hΦ, IsMpcMainHash, IsMpcAuxQuery]
  · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · exact isQueryBoundP_pure _ _ _
    · simp [readSessionImpl, mpcImpl] at hout
      subst hout
      simp
  · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · exact isQueryBoundP_pure _ _ _
    · simp [readSessionImpl, mpcImpl] at hout
      subst hout
      simp [hΦ]

/-- The query budgets for the oracles of `main` give `ReadMainCopyCount` for the game with the
clear read. -/
theorem readMainCopyCount (sep : F.Separated) : ReadMainCopyCount aes K F mode sessions := by
  intro D X A step main asked answer hround hmain hasked hanswer keys fresh pairs s
  have counted : ∀ t, HashCounted CopyCell t → IsNetHash HashSpec t := by
    rintro (_ | _) h
    · exact absurd h id
    · trivial
  exact isQueryBoundP_simulateQ_run_potential _ _ _ _ answer
    (fun s => (sessions - s.held.kept.length) *
      ((F.fuel mode + 1) * step +
        F.batches * termHashes C))
    (readSessionImpl_copyStep (sep := sep) aes K D F mode sessions A keys fresh pairs step answer
      (fun state sent => liftStreams_bound ((hround state sent).of_imp counted))
      (fun held state x => liftStreams_bound ((hanswer held state x).of_imp counted)) _ fun _ => rfl)
    A.liftStreams.main main asked s (liftStreams_mainHash_bound A hmain)
    (liftStreams_auxQuery_bound A hasked)

end Main

end ThresholdLeanXmss.Mpc

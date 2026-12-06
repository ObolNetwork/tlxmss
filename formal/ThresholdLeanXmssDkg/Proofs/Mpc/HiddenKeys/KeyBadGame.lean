module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadGuess
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadFresh

/-!
# Hits of hidden stream cells in the ceremony games

Seed generation establishes the keys used by the next phase. Linked stream calls let the guess
run bound the byte-world flag.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E P : Type}

/-! ## The guess run -/

section Guess

variable (aes : Aes)

/-- **Guess run**. After the first phase, return the hit flag of the second phase if the key
condition holds and the hidden stream cells are empty. Otherwise return true. -/
def guessRun {α β : Type} (mx : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (f : α → OracleComp (unifSpec + StreamWorld HashSpec C) β) (Hid : α → KeyName C → Prop)
    (valOf : α → KeyName C → Seed) (G : α → Prop) (s : KeyState C) : ProbComp Bool := do
  let z ← (simulateQ (byteKeyImpl aes) mx).run s
  if G z.1 ∧ ∀ n, Hid z.1 n → z.2.hash (streamCell (C := C) (valOf z.1 n)) = none then
    (fun w => w.2.2) <$> (simulateQ (hitImpl aes (Hid z.1) (valOf z.1)) (f z.1)).run (z.2, false)
  else pure true

/-- **The flag from the guess run**. -/
theorem bad_le_guessRun {α β : Type} (mx : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (f : α → OracleComp (unifSpec + StreamWorld HashSpec C) β) (Hid : α → KeyName C → Prop)
    (valOf : α → KeyName C → Seed) (G : α → Prop)
    (hmx : Reach NoStreamQuery (fun _ => True) mx)
    (hf : ∀ x, G x → (∀ n n', Hid x n → Hid x n' → valOf x n = valOf x n' → n = n') ∧
      Reach (StreamLinked (Hid x) (valOf x)) (fun _ => True) (f x))
    (s : KeyState C) (hu : ∀ k, s.used k = none) (hb : s.bad = false) :
    Pr{let z ← (simulateQ (byteKeyImpl aes) (mx >>= f)).run s}[z.2.bad = true] ≤
      Pr{let b ← guessRun aes mx f Hid valOf G s}[b = true] := by
  rw [simulateQ_bind, StateT.run_bind]
  unfold guessRun
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz => ?_
  split_ifs with hg
  · obtain ⟨hinj, hreach⟩ := hf z.1 hg.1
    have h1 := simulateQ_byteKeyImpl_noStream aes mx hmx s hu hb z hz
    rw [prEvent_map]
    exact bad_le_hit aes (Hid z.1) (valOf z.1) hinj (f z.1) hreach z.2 h1.1 hg.2 h1.2
  · simp

end Guess

/-! ## Calls with no stream and calls with linked streams -/

/-- A lifted base computation respects any query predicate that allows coins and byte calls. -/
theorem reach_liftStreams_of {Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop}
    (hcoin : ∀ n, Pl (.inl n)) (hbyte : ∀ x, Pl (.inr (.inl x))) {β : Type}
    (oa : OracleComp (unifSpec + HashSpec) β) :
    Reach Pl (fun _ => True) (Dkg.liftStreams (C := C) oa) := by
  refine reach_of_allQueries _ ?_
  induction oa using OracleComp.inductionOn with
  | pure b => simp [Dkg.liftStreams]
  | query_bind t k ih =>
    unfold Dkg.liftStreams at ih ⊢
    rw [simulateQ_bind, simulateQ_query]
    rcases t with n | x
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 (hcoin n)) fun u => ih u
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 (hbyte x)) fun u => ih u

private theorem pOk_mono {Pl Pl' : (unifSpec + StreamWorld HashSpec C).Domain → Prop}
    (hP : ∀ t, Pl t → Pl' t) {α : Type} {y : PartyM (StreamWorld HashSpec C) C E RealSpec α}
    (h : POk Pl y) : POk Pl' y :=
  reach_mono (fun _ ht q e => hP _ (ht q e)) (fun _ h => h) _ h

/-- The calls with streams linked to `val` allow the streams of the hidden names of `Hid` under
their keys, and the streams of the other names on the byte oracle. -/
theorem callsOk_streamLinked (aes : Aes) (D : Coalition C) (Hid : KeyName C → Prop)
    (val : KeyName C → Seed) :
    CallsOk aes D (StreamLinked (fun n => Hidden D n ∧ Hid n) val)
      (fun n k => Hidden D n → Hid n ∧ k = val n) := by
  refine ⟨fun _ => trivial, fun _ _ => trivial, fun name key hk ρ idx position => ?_⟩
  show Reach _ _ (if Hidden D name then _ else _)
  split_ifs with hn
  · exact (reach_query_bind (spec := unifSpec + StreamWorld HashSpec C)
      (Pq := StreamLinked (fun n => Hidden D n ∧ Hid n) val) (Q := fun _ => True)
      (.inr (.inr ((name, key), ρ, idx, position))) pure ⟨⟨hn, (hk hn).1⟩, (hk hn).2⟩
      fun _ => trivial : _)
  · exact reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _

/-! ## The seed phase with a network adversary -/

section Seed

variable (aes : Aes)

/-- The seed phase calls no stream, when the network adversary calls none. -/
theorem seedPhase_noStream (D : Coalition C) (net : NetAdversary (StreamWorld HashSpec C) C E)
    (hstart : Reach NoStreamQuery (fun _ => True) net.start)
    (hnet : ∀ state sent, Reach NoStreamQuery (fun _ => True) (net.round state sent)) :
    Reach NoStreamQuery (fun _ => True) (seedPhase (hiddenHash (romHash C aes) D) D net) := by
  unfold seedPhase
  refine reach_bind _ _ hstart fun state _ => ?_
  refine reach_bind _ _ (executePhase_reach D net hnet _ _ _ fun i _ =>
    pOk_mono (keyQuery_noStream fun _ => zeroSeed)
      (seedGen_ok aes (fun _ => False) (fun _ => zeroSeed) D i)) fun r _ => ?_
  rcases r with ⟨state', keys⟩
  refine reach_bind _ _ (voteRound_reach D net hnet _ _ fun j x hx => ?_) fun r' _ => ?_
  · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact reach_mono (keyQuery_noStream fun _ => zeroSeed) (fun _ h => h) _
      (reach_setupCall aes (fun _ => False) (fun _ => zeroSeed) (.voteSeed _) _ rfl)
  · rcases r' with ⟨_, _⟩
    exact reach_pure trivial

end Seed

/-! ## The calls of the sessions, of `Aux` and of `main` -/

section Main

variable (aes : Aes) (D : Coalition C) (Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop)
  (Ok : KeyName C → Seed → Prop) (hok : CallsOk aes D Pl Ok) [fieldE : Field E] [bitAlgebra : Algebra Bit E]
  (K : Constants C E)

include hok in
private theorem sessionParty_ok (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode) (session : ℕ)
    (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : F.Request)
    (h : ∀ k, keys = some k → CtxOk Ok (contextOf i k)) :
    POk Pl (sessionParty F (hiddenHash (romHash C aes) D) K mode session i keys tree) := by
  cases keys with
  | none => exact pOk_failure
  | some k =>
    unfold sessionParty Program.party
    refine POk.bind (exec_ok aes D Pl Ok hok K _ _ _ (keyed.program_lanesOff _ _) _ (h k rfl)) fun s => ?_
    split
    · exact pOk_pure _
    · exact pOk_failure

include hok in
/-- Honest ceremony programs respect the local query predicate when their keys satisfy the
context condition and clear inputs avoid stream cells. -/
theorem localParties_ok (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode)
    (keys : C.Party → Option (Tsig.Keys C))
    (hkeys : ∀ i k, i ∉ D.1 → keys i = some k → CtxOk Ok (contextOf i k)) :
    ProgramOk D Pl (localSessionParties fun session i =>
      sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i)) :=
  fun _ tree => reach_pure fun i hi =>
    sessionParty_ok aes D Pl Ok hok K F keyed mode _ i (keys i) tree fun k hk =>
      hkeys i k hi hk

/-- The calls of one ceremony request with honest programs whose calls have `Pl`. -/
private theorem sessionRequest_ok
    {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)
    (Pl : (unifSpec + StreamWorld HashSig.HashSpec C).Domain → Prop)
    (Ok : KeyName C → Seed → Prop) (hok : CallsOk aes D Pl Ok) [Field E] [Algebra Bit E] {α : Type} (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode)
    (sessions : ℕ)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (hprog : ProgramOk D Pl program)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hmon : ∀ keys tree outputs, Reach Pl (fun _ => True) (monitor keys tree outputs))
    (net : NetAdversary (StreamWorld HashSpec C) C E)
    (hnet : ∀ state sent, Reach Pl (fun _ => True) (net.round state sent)) (tree : F.Request)
    (st : SessionState F net.State α) :
    Reach Pl (fun _ => True)
      ((sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D sessions
        program monitor net tree).run st) := by
  unfold sessionRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, publicRoles]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine reach_bind _ _ (hprog _ _) fun parties hp => ?_
    refine reach_bind _ _ (executePhase_reach D net hnet _ _ _ hp) fun r _ => ?_
    rcases r with ⟨state, outputs⟩
    refine reach_bind _ _ (hmon _ _ _) fun bad _ => ?_
    simp only 
    refine reach_bind _ _ (voteRound_reach D net hnet _ _ fun j x hx => ?_) fun r' _ => ?_
    · obtain ⟨t, -, hx⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      rw [F.runVote_hiddenHash]
      exact reach_liftStreams_ok aes D Pl Ok hok _ (keyed.vote_offCells aes _ _ _)
    · rcases r' with ⟨_, _⟩
      simp only [StateT.run_set, StateT.run_pure, pure_bind]
      exact reach_pure trivial
  · simp only [StateT.run_pure]
    exact reach_pure trivial

end Main

variable {F : MpcFamily C} in
/-- A call of `main` that is no stream. -/
def MainOk {X : MpcAux (StreamWorld HashSpec C) F} {σ : Type} :
    ((unifSpec + StreamWorld HashSpec C) + ((SessionSpec F + X.spec) + StateSpec σ)).Domain → Prop
  | .inl (.inr (.inr _)) => False
  | _ => True

variable {F : MpcFamily C} in
/-- Lifting the adversary's main computation preserves its allowed query types. -/
theorem reach_liftStreams_main {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) :
    Reach (MainOk (X := X.liftStreams) (σ := A.net.State)) (fun _ => True) A.liftStreams.main := by
  unfold MpcAdversary.liftStreams
  dsimp only
  refine reach_of_allQueries _ ?_
  induction A.main using OracleComp.inductionOn with
  | pure b => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_query]
    rcases t with (n | x) | t
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) fun u => ih u
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) fun u => ih u
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 (by rcases t with t | t <;> trivial)) fun u => ih u

/-! ## The ceremony game -/

variable {F : MpcFamily C} in
private theorem reach_auxRequest {σ : Type} {Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop}
    (X : MpcAux (StreamWorld HashSpec C) F) (x : X.Query)
    (hX : ∀ held state, Reach Pl (fun _ => True) (X.answer held state x))
    (st : SessionState F σ X.State) :
    Reach Pl (fun _ => True) ((mpcAuxRequest publicRoles X x).run st) := by
  unfold mpcAuxRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc, publicRoles]
  refine reach_bind _ _ (hX _ _) fun r _ => ?_
  simp only [StateT.run_set, StateT.run_pure, pure_bind]
  exact reach_pure trivial

section Real

/-- The keys of the honest operators agree with `val` at each hidden name. -/
def KeysAgree (D : Coalition C) (val : KeyName C → Seed) (keys : C.Party → Option (Tsig.Keys C)) :
    Prop :=
  ∀ i k, i ∉ D.1 → keys i = some k → CtxOk (fun n k' => Hidden D n → k' = val n) (contextOf i k)

/-- The keys of the honest operators agree with `val` at each hidden name, and each hidden name of
their keys has `Hid`. -/
def KeysOk (D : Coalition C) (Hid : KeyName C → Prop)
    (val : KeyName C → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∀ i k, i ∉ D.1 → keys i = some k →
    CtxOk (fun n k' => Hidden D n → Hid n ∧ k' = val n) (contextOf i k)

/-- **Live name**. An honest operator with keys holds the name. -/
def LiveName (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) (n : KeyName C) : Prop :=
  ∃ i k, i ∉ D.1 ∧ keys i = some k ∧
    ((∃ T, i ∈ C.holders T ∧ n = .term T) ∨ ∃ j, ∃ h : ¬ j = i, n = .pair (C.pairOf i j (Ne.symm h)))

/-- **Honest key agreement**. A single table agrees with the honest operators' keys and assigns
distinct values to distinct live hidden names. -/
def HonestAgree (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∃ val : KeyName C → Seed, (∀ n n', Hidden D n ∧ LiveName D keys n →
    Hidden D n' ∧ LiveName D keys n' → val n = val n' → n = n') ∧ KeysAgree D val keys

/-- The table of `HonestAgree`, or zero. -/
def agreeVal (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) : KeyName C → Seed :=
  if h : HonestAgree D keys then Classical.choose h else fun _ => zeroSeed

/-- Honest agreement gives a table consistent with the held keys and injective on live hidden
names. -/
theorem agreeVal_spec {D : Coalition C} {keys : C.Party → Option (Tsig.Keys C)}
    (h : HonestAgree D keys) :
    (∀ n n', Hidden D n ∧ LiveName D keys n → Hidden D n' ∧ LiveName D keys n' →
      agreeVal D keys n = agreeVal D keys n' → n = n') ∧
      KeysAgree D (agreeVal D keys) keys := by
  unfold agreeVal
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Keys that agree with the table link each held hidden key to a live name. -/
theorem keysAgree_live {D : Coalition C} {val : KeyName C → Seed}
    {keys : C.Party → Option (Tsig.Keys C)} (h : KeysAgree D val keys) :
    KeysOk D (LiveName D keys) val keys := fun i k hi hk => by
  have h' := h i k hi hk
  unfold CtxOk at h' ⊢
  exact ⟨fun T hT hn => ⟨⟨i, k, hi, hk, .inl ⟨T, hT, rfl⟩⟩, h'.1 T hT hn⟩,
    fun j hj hn => ⟨⟨i, k, hi, hk, .inr ⟨j, hj, rfl⟩⟩, h'.2 j hj hn⟩⟩

variable [fieldE : Field E] [finiteField : Fintype E] [fieldDecEq : DecidableEq E] [bitAlgebra : Algebra Bit E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
  (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode) (sessions : ℕ)

/-- Each call of `main` in a ceremony game, from each state, makes only calls with streams linked
to `val`, when the honest programs and the monitor do. -/
theorem mpcImpl_streamLinked
    {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes)
    (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode) (sessions : ℕ) (D : Coalition C) (Hid : KeyName C → Prop)
    (val : KeyName C → Seed)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (hprog : ProgramOk D (StreamLinked (fun n => Hidden D n ∧ Hid n) val) program)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hmon : ∀ keys tree outputs,
      Reach (StreamLinked (fun n => Hidden D n ∧ Hid n) val) (fun _ => True) (monitor keys tree outputs))
    {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    (t : ((unifSpec + StreamWorld HashSpec C) +
      ((SessionSpec F + X.liftStreams.spec) + StateSpec A.net.State)).Domain)
    (ht : MainOk t) (st : SessionState F A.net.State X.State) :
    Reach (StreamLinked (fun n => Hidden D n ∧ Hid n) val) (fun _ => True)
      ((mpcImpl publicRoles (hiddenHash (romHash C aes) D) mode D sessions
        program monitor A.liftStreams t).run st) := by
  rcases t with t | (tree | x) | (_ | state)
  · simp only [mpcImpl, publicRoles]
    refine reach_query_bind _ _ ?_ fun _ => reach_pure trivial
    rcases t with n | x | x
    · trivial
    · trivial
    · exact ht.elim
  · exact sessionRequest_ok aes D _ _ (callsOk_streamLinked aes D Hid val) F keyed mode
      sessions program hprog monitor hmon (net := A.liftStreams.net) (α := X.State)
      (fun _ _ => reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _) tree st
  · exact reach_auxRequest X.liftStreams x
      (fun _ _ => reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _) st
  · simp only [mpcImpl, ]
    exact reach_pure trivial
  · simp only [mpcImpl]
    exact reach_pure trivial

/-- The second phase of the ceremony game after the seed phase, with the monitor `monitor`. -/
def sessionMainPhase (D : Coalition C)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    OracleComp (unifSpec + StreamWorld HashSpec C)
      (Bool × SessionState F A.liftStreams.net.State X.liftStreams.State) :=
  (simulateQ (mpcImpl publicRoles (hiddenHash (romHash C aes) D) mode D sessions
    (localSessionParties fun session i => sessionParty F (hiddenHash (romHash C aes) D) K mode
      session i (committed x.2.2 x.2.1 i))
    monitor A.liftStreams) A.liftStreams.main).run
      (seedGenState (F := F) D x.1 x.2.1 x.2.2 X.liftStreams.init)

variable {F} in
omit [Fintype E] [DecidableEq E] in
/-- The flag of the byte world does not see a map of the output. -/
private theorem bad_map_eq {α β : Type} (g : α → β) (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (s : KeyState C) :
    Pr{let z ← (simulateQ (byteKeyImpl aes) (g <$> oa)).run s}[z.2.bad = true] =
      Pr{let z ← (simulateQ (byteKeyImpl aes) oa).run s}[z.2.bad = true] := by
  rw [simulateQ_map, StateT.run_map, prEvent_map]

include keyed in
/-- The flag of a map of the run of a ceremony game is at most the guess run, when the monitor
makes only calls with linked streams. -/
theorem bad_le_guessRun_session {β : Type} (D : Coalition C)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hmon : ∀ Hid val keys tree outputs,
      Reach (StreamLinked Hid val) (fun _ => True) (monitor keys tree outputs))
    (X : KeyedAux HashSpec F) (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (g : Bool × SessionState F A.liftStreams.net.State
      (X.toAux (romHash C aes).toHash).liftStreams.State → β) :
    Pr{let z ← (simulateQ (byteKeyImpl aes) (g <$> mpcGameRun F (hiddenHash (romHash C aes) D) K mode D sessions A.liftStreams monitor)).run
          (KeyState.init (baseCache Th))}[z.2.bad = true] ≤
      Pr{let b ← guessRun aes (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
          (sessionMainPhase aes K F mode sessions D monitor A)
          (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
          (fun x => agreeVal D (committed x.2.2 x.2.1))
          (fun x => HonestAgree D (committed x.2.2 x.2.1))
          (KeyState.init (baseCache Th))}[b = true] := by
  rw [bad_map_eq]
  have heq : mpcGameRun F (hiddenHash (romHash C aes) D) K mode D sessions
      A.liftStreams monitor = seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net >>=
        sessionMainPhase aes K F mode sessions D monitor A := rfl
  rw [heq]
  refine bad_le_guessRun aes _ _ _ _ _ ?_ (fun x hx => ?_) _ (fun _ => rfl) rfl
  · exact seedPhase_noStream aes D _ (reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _)
      fun _ _ => reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _
  · obtain ⟨hinj, hagree⟩ := agreeVal_spec hx
    exact ⟨hinj, reach_simulateQ_run MainOk _ (fun t ht s =>
      mpcImpl_streamLinked aes F keyed mode sessions D _ _ _
        (localParties_ok aes D _ _ (callsOk_streamLinked aes D _ _) K F keyed mode _
          (keysAgree_live hagree)) monitor (hmon _ _) A t ht s)
      _ (reach_liftStreams_main A) _⟩

variable {F} in
/-- The monitor of wrong trees on the hidden hash makes no stream call. -/
theorem wrongOutput_streamLinked (D : Coalition C) (Hid : KeyName C → Prop)
    (val : KeyName C → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (tree : F.Request) (outputs : C.Party → Option F.Out) :
    Reach (StreamLinked Hid val) (fun _ => True)
      ((wrongOutput (hiddenHash (romHash C aes) D).toHash D) keys tree outputs) := by
  refine reach_bind _ _ (reach_of_allQueries _ ?_) fun _ _ => reach_pure trivial
  refine AllQueriesSatisfy.mono
    (MpcFamily.evaluate_allQueries _ _ _ (liftedHash_lanesQ aes) (liftedHash_prfQ aes) _ _ _) ?_
  intro t ht
  rcases t with n | x | x
  · exact (ht : False).elim
  · trivial
  · exact (ht : False).elim

/-! ## The games with the emulated runs -/

variable {F} in
private theorem reach_streamLinked_of_world {β : Type} {Hid : KeyName C → Prop} {val : KeyName C → Seed}
    {oa : OracleComp (unifSpec + StreamWorld HashSpec C) β}
    (h : AllQueriesSatisfy oa (IsWorldHash HashSpec C)) :
    Reach (StreamLinked Hid val) (fun _ => True) oa :=
  reach_of_allQueries _ (h.mono fun t ht => by
    rcases t with n | x | x
    · exact (ht : False).elim
    · trivial
    · exact (ht : False).elim)

variable {F} in
/-- Lifting a probabilistic computation introduces no stream call. -/
theorem reach_liftComp_noStream {β : Type} (x : ProbComp β) :
    Reach NoStreamQuery (fun _ => True) (liftComp x (unifSpec + StreamWorld HashSpec C)) :=
  reach_mono (fun t ht => keyQuery_noStream (fun _ => zeroSeed) t ht) (fun _ h => h) _
    (reach_liftComp_keyQuery (fun _ => False) (fun _ => zeroSeed) x)

omit [Fintype E] [DecidableEq E] in
include keyed in
private theorem emulatedParty_streamLinked (D : Coalition C) (Hid : KeyName C → Prop)
    (val : KeyName C → Seed)
    (shifts : List (List Bit)) (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C))
    (tree : F.Request)
    (h : ∀ k, keys = some k → CtxOk (fun n k' => Hidden D n → Hid n ∧ k' = val n) (contextOf i k)) :
    POk (StreamLinked (fun n => Hidden D n ∧ Hid n) val)
      (emulatedSessionParty F (hiddenHash (romHash C aes) D) K mode D shifts session i
        keys tree) := by
  cases keys with
  | none => exact pOk_failure
  | some k =>
    unfold emulatedSessionParty Program.party
    refine POk.bind (exec_ok aes D _ _ (callsOk_streamLinked aes D Hid val) K _ _ _ (keyed.program_lanesOff _ _) _ (h k rfl)) fun s => ?_
    split
    · exact pOk_pure _
    · exact pOk_failure

include keyed in
omit [Fintype E] [DecidableEq E] in
/-- With consistent operator keys, streams in the dealer's ceremony programs use the keys of
their hidden names. -/
theorem dealerParties_streamLinked (D : Coalition C) (Hid : KeyName C → Prop)
    (val : KeyName C → Seed)
    (dealer seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (hkeys : KeysOk D Hid val keys) :
    ProgramOk D (StreamLinked (fun n => Hidden D n ∧ Hid n) val)
      (dealerSessionParties F (hiddenHash (romHash C aes) D) K mode D dealer seeds
        keys) := by
  intro session tree
  unfold dealerSessionParties simulatedSessionParties Program.clear
  refine reach_bind _ _ (reach_streamLinked_of_world
    (MpcFamily.evaluate_allQueries _ _ _ (liftedHash_lanesQ aes) (liftedHash_prfQ aes) _ _ _))
    fun publicTree _ => ?_
  exact reach_bind _ _ (reach_streamLinked_of_world
    (allQueries_clearFrom _ (liftedHash_lanesQ aes) (liftedHash_prfQ aes) _ _ _ _)) fun clear _ =>
      reach_pure fun i hi => emulatedParty_streamLinked aes K F keyed mode D Hid val _ session i
        (keys i) tree fun k hk => hkeys i k hi hk

variable {F} in
/-- The seed phase and the fresh values of the games with the dealt keys. -/
def dealtSeedPhase (D : Coalition C) (net : NetAdversary (StreamWorld HashSpec C) C E) :
    OracleComp (unifSpec + StreamWorld HashSpec C)
      ((net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) × (C.Pair → Seed)) :=
  do
  let x ← seedPhase (hiddenHash (romHash C aes) D) D net
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C)
  pure (x, fresh, pairs)

variable {F} in
omit [Fintype E] [DecidableEq E] in
/-- Seed generation followed by the dealer's draws makes no stream call. -/
theorem dealtSeedPhase_noStream
    {C : Committee} {E : Type} [Field E] [Algebra Bit E] (aes : Aes) {F : MpcFamily C} (D : Coalition C) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) :
    Reach NoStreamQuery (fun _ => True) (dealtSeedPhase aes D A.liftStreams.net) := by
  unfold dealtSeedPhase
  refine reach_bind _ _ (seedPhase_noStream aes D _
    (reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _)
    fun _ _ => reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _) fun _ _ => ?_
  generalize (sampleSeeds (C := C)) = fresh
  generalize (samplePairKeys (C := C)) = pairs
  exact reach_bind _ _ (reach_liftComp_noStream fresh) fun _ _ =>
    reach_bind _ _ (reach_liftComp_noStream pairs) fun _ _ => reach_pure trivial

variable {F} in
/-- The dealt keys of the honest operators from the result of `dealtSeedPhase`. -/
def dealtOf (D : Coalition C) {σ : Type}
    (y : (σ × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) × (C.Pair → Seed)) :
    C.Party → Option (Tsig.Keys C) :=
  fun i => (y.1.2.1 i).map (hiddenKeys D y.2.1 y.2.2 i)

variable {F} in
/-- The kept shadow keys agree with the table of the fresh values at each hidden name. -/
theorem keysAgree_dealt (D : Coalition C) {σ : Type}
    (y : (σ × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) × (C.Pair → Seed))
    (c : C.Party → C.Party → Seed) :
    KeysAgree D (privVal ⟨c, y.2.1, y.2.2⟩) (committed y.1.2.2 (dealtOf D y)) := by
  intro i k hi hk
  unfold committed at hk
  split_ifs at hk
  obtain ⟨keys, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  unfold CtxOk
  refine ⟨fun T hT hn => ?_, fun j hj hn => ?_⟩
  · change ¬ KnownTo D.1 T at hn
    change i ∈ C.holders T at hT
    show (if KnownTo D.1 T ∨ i ∉ C.holders T then keys.seed T else y.2.1 T) = y.2.1 T
    rw [ite_eq_right (not_or.2 ⟨hn, not_not.2 hT⟩)]
  · change ¬ j = i at hj
    show (if h : j = i then keys.pairKey j
      else if i ∉ D.1 ∧ j ∉ D.1 then y.2.2 (C.pairOf i j (Ne.symm h)) else keys.pairKey j) =
        y.2.2 (C.pairOf i j (Ne.symm hj))
    rw [dite_eq_right hj, ite_eq_left ⟨hi, (hidden_pairOf D (Ne.symm hj) hi).1 hn⟩]

variable {F} in
/-- The kept shadow keys agree with one table at each hidden name, when the table of the fresh
values takes two values on two hidden names. -/
theorem honestAgree_dealt (D : Coalition C) {σ : Type}
    (y : (σ × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) × (C.Pair → Seed))
    (c : C.Party → C.Party → Seed)
    (hinj : ∀ n n', Hidden D n → Hidden D n' →
      privVal ⟨c, y.2.1, y.2.2⟩ n = privVal ⟨c, y.2.1, y.2.2⟩ n' → n = n') :
    HonestAgree D (committed y.1.2.2 (dealtOf D y)) :=
  ⟨privVal ⟨c, y.2.1, y.2.2⟩, fun n n' hn hn' => hinj n n' hn.1 hn'.1, keysAgree_dealt D y c⟩

variable {F} in
/-- Two tables that agree with the keys of the honest operators agree at each live hidden name. -/
theorem keysAgree_live_eq {D : Coalition C} {val val' : KeyName C → Seed}
    {keys : C.Party → Option (Tsig.Keys C)} (h : KeysAgree D val keys)
    (h' : KeysAgree D val' keys) {n : KeyName C} (hn : Hidden D n) (hl : LiveName D keys n) :
    val n = val' n := by
  obtain ⟨i, k, hi, hk, ⟨T, hT, rfl⟩ | ⟨j, hj, rfl⟩⟩ := hl
  · exact ((h i k hi hk).1 T hT hn).symm.trans ((h' i k hi hk).1 T hT hn)
  · exact ((h i k hi hk).2 j hj hn).symm.trans ((h' i k hi hk).2 j hj hn)

variable {F} in
omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- Coins keep the state of the byte world. -/
theorem simulateQ_byteKeyImpl_liftComp {β : Type} (x : ProbComp β) (s : KeyState C) :
    (simulateQ (byteKeyImpl aes) (liftComp x (unifSpec + StreamWorld HashSpec C))).run s =
      (fun b => (b, s)) <$> x := by
  induction x using OracleComp.inductionOn generalizing s with
  | pure b => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, StateT.run_bind]
    simp only [ih]
    have hq : (simulateQ (byteKeyImpl aes) (liftComp (liftM (OracleSpec.query t) : ProbComp _)
        (unifSpec + StreamWorld HashSpec C))).run s =
          (fun a => (a, s)) <$> (liftM (OracleSpec.query t) : ProbComp _) := rfl
    rw [hq, bind_map_left, map_bind]

variable {F} in
private theorem reach_run_bind {σ α β : Type} {Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop}
    (x : StateT σ (OracleComp (unifSpec + StreamWorld HashSpec C)) α)
    (f : α → StateT σ (OracleComp (unifSpec + StreamWorld HashSpec C)) β) (s : σ)
    (hx : Reach Pl (fun _ => True) (x.run s))
    (hf : ∀ a s', Reach Pl (fun _ => True) ((f a).run s')) :
    Reach Pl (fun _ => True) ((x >>= f).run s) := by
  rw [StateT.run_bind]
  exact reach_bind _ _ hx fun p _ => hf p.1 p.2

include keyed in
omit [Fintype E] [DecidableEq E] in
private theorem deliveredRequest_streamLinked (D : Coalition C) (Hid : KeyName C → Prop)
    (val : KeyName C → Seed)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (hprog : ProgramOk D (StreamLinked (fun n => Hidden D n ∧ Hid n) val) program)
    {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X) (tree : F.Request)
    (st : SessionState F A.liftStreams.net.State X.liftStreams.State) :
    Reach (StreamLinked (fun n => Hidden D n ∧ Hid n) val) (fun _ => True)
      ((deliveredRequest publicRoles (hiddenHash (romHash C aes) D) mode D sessions
        program noMonitor A.liftStreams.net tree).run st) := by
  refine reach_run_bind _ _ st ?_ fun s st1 => ?_
  · exact reach_pure trivial
  refine reach_run_bind _ _ st1 (sessionRequest_ok aes D _ _ (callsOk_streamLinked aes D Hid val)
    F keyed mode sessions program hprog noMonitor (fun _ _ _ => reach_pure trivial)
    (net := A.liftStreams.net) (α := X.liftStreams.State)
    (fun _ _ => reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _) tree st1)
    fun kept st2 => ?_
  split_ifs
  · refine reach_run_bind _ _ st2 ?_ fun reference st3 => ?_
    · exact reach_bind _ _ (reach_streamLinked_of_world
        (MpcFamily.evaluate_allQueries _ _ _ (liftedHash_lanesQ aes) (liftedHash_prfQ aes) _ _ _))
        fun _ _ => reach_pure trivial
    refine reach_run_bind _ _ st3 ?_ fun _ st4 => ?_
    · exact reach_pure trivial
    · exact reach_pure trivial
  · exact reach_pure trivial

include keyed in
/-- Each call of `main` in the game with the delivery of the tree of the dealer makes only calls
with streams linked to `val`, when the honest programs do. -/
theorem deliveredImpl_streamLinked (D : Coalition C) (Hid : KeyName C → Prop)
    (val : KeyName C → Seed)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (hprog : ProgramOk D (StreamLinked (fun n => Hidden D n ∧ Hid n) val) program)
    {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    (t : ((unifSpec + StreamWorld HashSpec C) +
      ((SessionSpec F + X.liftStreams.spec) + StateSpec A.net.State)).Domain)
    (ht : MainOk t) (st : SessionState F A.net.State X.State) :
    Reach (StreamLinked (fun n => Hidden D n ∧ Hid n) val) (fun _ => True)
      ((deliveredImpl publicRoles (hiddenHash (romHash C aes) D) mode D sessions
        program noMonitor A.liftStreams t).run st) := by
  rcases t with t | (tree | x) | (_ | state)
  · exact mpcImpl_streamLinked aes F keyed mode sessions D Hid val program hprog
      noMonitor (fun _ _ _ => reach_pure trivial) A (.inl t) ht st
  · exact deliveredRequest_streamLinked aes F keyed mode sessions D Hid val program hprog A tree st
  · exact mpcImpl_streamLinked aes F keyed mode sessions D Hid val program hprog
      noMonitor (fun _ _ _ => reach_pure trivial) A (.inr (.inl (.inr x))) ht st
  · exact mpcImpl_streamLinked aes F keyed mode sessions D Hid val program hprog
      noMonitor (fun _ _ _ => reach_pure trivial) A (.inr (.inr .read)) ht st
  · exact mpcImpl_streamLinked aes F keyed mode sessions D Hid val program hprog
      noMonitor (fun _ _ _ => reach_pure trivial) A (.inr (.inr (.write state))) ht st

/-- The second phase of the ideal game. -/
def idealMainPhase (D : Coalition C) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X)
    (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
      (C.Pair → Seed)) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  Prod.fst <$> (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) mode D sessions
    (dealerSessionParties F (hiddenHash (romHash C aes) D) K mode D
      (gameSeeds D (committed y.1.2.2 (dealtOf D y))) (gameSeeds D (committed y.1.2.2 y.1.2.1))
      (committed y.1.2.2 y.1.2.1))
    noMonitor A.liftStreams) A.liftStreams.main).run
      (seedGenState (F := F) D y.1.1 (dealtOf D y) y.1.2.2 X.liftStreams.init)

end Real

end ThresholdLeanXmss.Mpc

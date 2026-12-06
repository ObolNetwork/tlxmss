module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningCount
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableEncodeRun

/-!
# The trace of an honest operator through the seed rounds

At the end of `setupPrefix` each honest operator waits for the reveals, with the commitment of each
corrupt sender as the adversary sent it (`coupleOpenRevealStage_setupPrefix`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

/-- The bytes of a derive input fix its kind. -/
theorem coupleOpen_deriveBytes_kind {k k' : KeyKind} {L L' : List Seed}
    (h : deriveBytes .seedGen k L = deriveBytes .seedGen k' L') : k = k' := by
  simp only [deriveBytes, List.append_assoc, List.append_cancel_left_eq, List.cons_append,
    List.nil_append, List.cons.injEq] at h
  cases k <;> cases k' <;> simp_all [kindByte]

private theorem coupleOpen_foldl_keep {σ α : Type} (Inv : σ → Prop) (f : σ → α → σ)
    (h : ∀ s a, Inv s → Inv (f s a)) : ∀ (l : List α) (s : σ), Inv s → Inv (l.foldl f s)
  | [], _, hs => hs
  | a :: l, s, hs => coupleOpen_foldl_keep Inv f h l (f s a) (h s a hs)

/-- A property that holds after each write of the parameter from `s` and that each write of
another kind keeps holds after the programming. -/
private theorem coupleOpen_programKeys_inv_param (Inv : TableState C → Prop) (s : TableState C)
    (h0 : ∀ parts value, Inv (writeTable s .seedGen .parameter parts value))
    (hw : ∀ s kind parts value, kind ≠ .parameter → Inv s →
      Inv (writeTable s .seedGen kind parts value))
    (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed)
    (view : C.Party → C.Party → Parts C) :
    Inv (programKeys (byteWorld (C := C) aes) D publicParam corrupt high view s) := by
  unfold programKeys
  refine coupleOpen_foldl_keep Inv _ (fun s j hs => coupleOpen_foldl_keep Inv _ (fun s i hs => ?_) _ s
    hs) _ _ (coupleOpen_foldl_keep Inv _ (fun s T hs => ?_) _ _ (h0 _ _))
  · split_ifs
    · exact hw _ .pair _ _ (by decide) hs
    · exact hs
  · split
    · exact hw _ .term _ _ (by decide) hs
    · exact hs

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

/-- A post-condition of each computation of `sequenceFin` that depends on the index holds for
each entry. -/
theorem coupleOpen_sequenceFin_post {ι σ α : Type} {spec : OracleSpec ι} :
    ∀ {n : ℕ} (Q : Fin n → α → Prop) (f : Fin n → StateT σ (OracleComp spec) α),
      (∀ i s, ∀ z ∈ support ((f i).run s), Q i z.1) →
        ∀ s, ∀ z ∈ support ((OverPermutation.sequenceFin f).run s), ∀ i, Q i (z.1 i)
  | 0, _, _, _, _, _, _, i => i.elim0
  | n + 1, Q, f, hf, s, z, hz, i => by
    simp only [OverPermutation.sequenceFin, StateT.run_bind, mem_support_bind_iff,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, w', hw', rfl⟩ := hz
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hf 0 s w hw
    · exact coupleOpen_sequenceFin_post (fun i : Fin n => Q i.succ) (fun i : Fin n => f i.succ)
        (fun i => hf i.succ) _ w' hw' i

/-- In one round, the next step of a waiting honest operator is a result of its continuation on
the mail of that round, with the message of each corrupt sender as the adversary sent it. -/
theorem coupleOpen_stepRound_wait (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) (s : TableState C) :
    ∀ z ∈ support ((stepRound (byteWorld (C := C) aes).roles D A state steps).run s),
      ∀ j, j ∉ D.1 → ∀ outbox resume, steps j = .wait outbox resume →
        z.1.2.1 j ∈ support (advance (resume fun k =>
          if k ∈ D.1 then z.1.2.2 k j else (steps k).delivered j)) := by
  intro z hz
  unfold stepRound at hz
  simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨r, -, w, hw, rfl⟩ := hz
  refine coupleOpen_sequenceFin_post (fun j step => j ∉ D.1 → ∀ outbox resume,
    steps j = .wait outbox resume → step ∈ support (advance (resume fun k =>
      if k ∈ D.1 then r.1.2 k j else (steps k).delivered j))) _ (fun j s z hz => ?_) r.2 w hw
  intro hj outbox resume hs
  simp only [hs, hj, ite_false] at hz
  exact mem_support_of_mem_support_simulateQ_run _ _ s hz

/-- In one round, a finished step stays finished with its output. -/
private theorem coupleOpen_stepRound_done (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) (s : TableState C) :
    ∀ z ∈ support ((stepRound (byteWorld (C := C) aes).roles D A state steps).run s),
      ∀ j out, steps j = .done out → z.1.2.1 j = .done out := by
  intro z hz
  unfold stepRound at hz
  simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨r, -, w, hw, rfl⟩ := hz
  refine coupleOpen_sequenceFin_post (fun j step => ∀ out, steps j = .done out → step = .done out)
    _ (fun j s z hz out hs => ?_) r.2 w hw
  simp only [hs, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

/-- After the first steps, each honest operator waits for the commitments. -/
private theorem coupleOpen_startSteps_wait (parts : C.Party → Parts C) (s : TableState C) :
    ∀ z ∈ support ((startSteps (byteWorld (C := C) aes).roles D fun i =>
      (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))).run s),
      ∀ i, i ∉ D.1 → ∃ outbox, z.1 i = .wait outbox (exchangeResume fun committed =>
        exchange (revealOutbox .seedGen i (parts i)) >>= fun revealed =>
          ThresholdLeanXmss.Dkg.setupRest ((byteWorld (C := C) aes).emulatedHash D) .seedGen i
            (parts i) committed revealed >>= coupleOpenKeys) := by
  refine coupleOpen_sequenceFin_post (fun i (step : Step (StreamWorld HashSpec C) C E RealSpec
    (Tsig.Keys C)) => i ∉ D.1 → ∃ outbox, step = .wait outbox
    (exchangeResume fun committed => exchange (revealOutbox .seedGen i (parts i)) >>= fun revealed =>
      ThresholdLeanXmss.Dkg.setupRest ((byteWorld (C := C) aes).emulatedHash D) .seedGen i
        (parts i) committed revealed >>= coupleOpenKeys)) _ (fun i s z hz hi => ?_) s
  simp only [hi, ite_false] at hz
  have hsg : (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) =
      commitRevealEcho ((byteWorld (C := C) aes).emulatedHash D) .seedGen i (parts i) >>=
        coupleOpenKeys := rfl
  rw [hsg, advance_setup_start] at hz
  simp only [ForgerWorld.roles, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, -, rfl⟩ := hz
  exact ⟨_, rfl⟩

/-- **The reveal stage** of operator `i` with its own parts `own` and the received commitments
`committed`. The step aborted or waits for the reveals. -/
def CoupleOpenRevealStage (i : C.Party) (own : Parts C) (committed : Mail C E)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) : Prop :=
  step = .done none ∨ step = .wait (revealOutbox .seedGen i own) (exchangeResume fun revealed =>
    ThresholdLeanXmss.Dkg.setupRest ((byteWorld (C := C) aes).emulatedHash D) .seedGen i own
      committed revealed >>= coupleOpenKeys)

/-- Each honest operator is in its reveal stage, with the commitment of each corrupt sender as
the adversary sent it in the commit round. -/
theorem coupleOpenRevealStage_setupPrefix (A : NetAdversary (StreamWorld HashSpec C) C E)
    (s : TableState C) :
    ∀ z ∈ support ((setupPrefix aes D A).run s), ∀ i, i ∉ D.1 →
      ∃ committed : Mail C E, (∀ j ∈ D.1, committed j = z.1.2.1.2.2 j i) ∧
        CoupleOpenRevealStage aes D i (z.1.1 i) committed (z.1.2.1.2.1 i) := by
  intro z hz i hi
  unfold setupPrefix at hz
  simp only [byteWorld_honest_liftComp, StateT.run_bind, mem_support_bind_iff, StateT.run_lift,
    StateT.run_get, StateT.run_pure, support_pure, Set.mem_singleton_iff, bind_assoc, pure_bind]
    at hz
  obtain ⟨x, -, x1, -, x2, hx2, x3, hx3, rfl⟩ := hz
  obtain ⟨outbox, hout⟩ := coupleOpen_startSteps_wait aes D x1 x.2 x2 hx2 i hi
  have hstep := coupleOpen_stepRound_wait aes D A x.1 x2.1 x2.2 x3 hx3 i hi outbox _ hout
  refine ⟨fun k => if k ∈ D.1 then x3.1.2.2 k i else (x2.1 k).delivered i,
    fun j hj => by simp only [hj, ite_true], ?_⟩
  unfold exchangeResume at hstep
  split_ifs at hstep
  · rw [coupleOpen_advance_pure, support_pure, Set.mem_singleton_iff] at hstep
    exact .inl hstep
  · rw [advance_setup_reveal, support_pure, Set.mem_singleton_iff] at hstep
    exact .inr hstep

/-- **The echo stage** of operator `i` with its own parts `own`, the received commitments
`committed` and the received reveals `revealed`. The step aborted, or the open check holds
and the step waits for the echoes of the keys of its view. -/
def CoupleOpenEchoStage (i : C.Party) (own : Parts C) (committed revealed : Mail C E)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) : Prop :=
  step = .done none ∨ (C.parties.any fun k => Msg.isAbort (revealed k)) = false ∧
    ∃ opens ∈ support (openQueries ((byteWorld (C := C) aes).emulatedHash D) .seedGen i revealed),
      ThresholdLeanXmss.Dkg.openCheck .seedGen i own committed revealed opens ∧
      ∃ keys ∈ support (deriveKeys ((byteWorld (C := C) aes).emulatedHash D) .seedGen i
        (setupView .seedGen i own revealed)), ∃ shared outbox, step = .wait outbox
          (exchangeResume fun received =>
            require (echoCheck .seedGen i keys shared received) >>= fun _ => coupleOpenKeys keys)

/-- **The state extends** `t`. Each cell of the table of `t` holds the same value in the table
of `s`, and each entry of the log of `t` is an entry of the log of `s`. -/
def CoupleOpenExtends (t s : TableState C) : Prop :=
  (∀ x y, t.table x = some y → s.table x = some y) ∧ ∀ e ∈ t.log, e ∈ s.log

/-- A call of the world on bytes changes no cell that holds a value. -/
private theorem coupleOpen_streamCall_extends (logged : Bool) (t : TableState C)
    (q : (unifSpec + StreamWorld HashSpec C).Domain) :
    StateT.PreservesInv ((byteWorld (C := C) aes).streamCall logged q) (CoupleOpenExtends t) := by
  rcases q with n | x | x
  · exact StateT.PreservesInv.lift' _ _
  · change StateT.PreservesInv (byteCall logged (.inr x)) (CoupleOpenExtends t)
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · intro s hs z hz
      obtain ⟨-, hother, hlog⟩ := coupleOpen_byteCall_support logged x hset s z hz
      refine ⟨fun x' y hx' => ?_, fun e he => ?_⟩
      · have h := hs.1 x' y hx'
        cases hx : s.table x with
        | some u =>
          rw [coupleOpen_byteCall_cached logged x hset s u hx z hz]
          exact h
        | none =>
          have hne : x' ≠ x := by
            rintro rfl
            rw [hx] at h
            cases h
          rw [hother x' hne]
          exact h
      · have h := hs.2 e he
        rw [hlog]
        split_ifs
        · exact List.mem_append_left _ h
        · exact h
    · simp only [byteCall, hset, ite_false]
      exact StateT.PreservesInv.lift' _ _
  · intro s hs z hz
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hs

/-- A simulation in the world on bytes changes no cell that holds a value. -/
private theorem coupleOpen_simulateQ_extends (logged : Bool) (t : TableState C) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    StateT.PreservesInv (simulateQ ((byteWorld (C := C) aes).streamCall logged) oa)
      (CoupleOpenExtends t) :=
  OracleComp.simulateQ_run_preservesInv _ _ (coupleOpen_streamCall_extends aes logged t) oa

/-- A round changes no cell that holds a value. -/
private theorem coupleOpen_stepRound_extends (t : TableState C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) :
    StateT.PreservesInv (stepRound (byteWorld (C := C) aes).roles D A state steps)
      (CoupleOpenExtends t) := by
  unfold stepRound
  refine StateT.PreservesInv.bind' (coupleOpen_simulateQ_extends aes true t _) fun r => ?_
  obtain ⟨state', sent⟩ := r
  refine StateT.PreservesInv.bind' (sequenceFin_preservesInv _ fun j => ?_) fun _ =>
    StateT.PreservesInv.pure' _ _
  split
  · exact StateT.PreservesInv.pure' _ _
  · split_ifs
    · exact StateT.PreservesInv.pure' _ _
    · exact coupleOpen_simulateQ_extends aes false t _
  · exact StateT.PreservesInv.pure' _ _

/-- The rounds change no cell that holds a value. -/
theorem coupleOpen_executeRounds_extends (t : TableState C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) :
    ∀ (fuel : ℕ) (state : A.State)
      (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)),
      StateT.PreservesInv (executeRounds (byteWorld (C := C) aes).roles D A fuel state steps)
        (CoupleOpenExtends t)
  | 0, state, steps => by
    simp only [executeRounds]
    exact StateT.PreservesInv.pure' _ _
  | fuel + 1, state, steps => by
    simp only [executeRounds]
    split_ifs
    · exact StateT.PreservesInv.pure' _ _
    · exact StateT.PreservesInv.bind' (coupleOpen_stepRound_extends aes D t A state steps) fun z =>
        coupleOpen_executeRounds_extends t A fuel z.1 z.2.1

/-- The programming changes no cell that holds a value. -/
theorem coupleOpen_programKeys_extends (t : TableState C) (s : TableState C)
    (hs : CoupleOpenExtends t s) (publicParam : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) (high : Seed)
    (view : C.Party → C.Party → Parts C) :
    CoupleOpenExtends t
      (programKeys (byteWorld (C := C) aes) D publicParam coalition high view s) := by
  have hw : ∀ (s : TableState C) kind parts value, CoupleOpenExtends t s →
      CoupleOpenExtends t (writeTable s .seedGen kind parts value) := by
    intro s kind parts value hs
    refine ⟨fun x y hx => ?_, fun e he => ?_⟩
    · have hxy := hs.1 x y hx
      unfold writeTable
      dsimp only
      split_ifs with h
      · exact hxy
      · have hne : x ≠ deriveBytes .seedGen kind parts := by
          rintro rfl
          simp [hxy] at h
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hxy
    · unfold writeTable
      dsimp only
      split_ifs
      · exact hs.2 e he
      · exact hs.2 e he
  exact coupleOpen_programKeys_inv_param aes D _ s (fun parts value => hw s .parameter parts value hs)
    (fun s kind parts value _ hs => hw s kind parts value hs) publicParam coalition high view

/-- An honest operator in its reveal stage moves to its echo stage on the reveals of this
round, with the reveal of each corrupt sender as the adversary sent it. -/
theorem coupleOpenEchoStage_stepRound (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (s : TableState C) (i : C.Party) (hi : i ∉ D.1) (own : Parts C) (committed : Mail C E)
    (hstage : CoupleOpenRevealStage aes D i own committed (steps i)) :
    ∀ z ∈ support ((stepRound (byteWorld (C := C) aes).roles D A state steps).run s),
      CoupleOpenEchoStage aes D i own committed
        (fun k => if k ∈ D.1 then z.1.2.2 k i else (steps k).delivered i) (z.1.2.1 i) := by
  intro z hz
  rcases hstage with hdone | hout
  · exact .inl (coupleOpen_stepRound_done aes D A state steps s z hz i none hdone)
  have hstep := coupleOpen_stepRound_wait aes D A state steps s z hz i hi _ _ hout
  unfold exchangeResume at hstep
  split_ifs at hstep with habort
  · rw [coupleOpen_advance_pure, support_pure, Set.mem_singleton_iff] at hstep
    exact .inl hstep
  · rw [advance_setupRest] at hstep
    simp only [mem_support_bind_iff] at hstep
    obtain ⟨opens, hopens, hstep⟩ := hstep
    split_ifs at hstep with hcheck
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hstep
      obtain ⟨keys, hkeys, shared, -, hst⟩ := hstep
      exact .inr ⟨by simpa only [Bool.not_eq_true] using habort, opens, hopens, hcheck, keys, hkeys,
        shared, _, hst⟩
    · rw [support_pure, Set.mem_singleton_iff] at hstep
      exact .inl hstep

/-- **Opened commitment cells**. For each other sender, the receiver's revealed input hashes to
the seed in the received commitment. -/
def CoupleOpenOpened (i : C.Party) (committed revealed : Mail C E)
    (table : HashSpec.QueryCache) : Prop :=
  ∀ j, j ≠ i → ∃ y, table (commitBytes .seedGen j i (Msg.hashesOf (revealed j))) = some y ∧
    [seedOfOutput y] = Msg.hashesOf (committed j)

private theorem coupleOpen_findSome_getD {α β : Type} (l : List α) (g : α → Option β) (d : β)
    (a : α) (ha : a ∈ l) (b : β) (hb : g a = some b)
    (huniq : ∀ e ∈ l, ∀ b', g e = some b' → b' = b) : (l.findSome? g).getD d = b := by
  cases h : l.findSome? g with
  | none => rw [List.findSome?_eq_none_iff.1 h a ha] at hb; cases hb
  | some b' =>
    obtain ⟨e, he, hge⟩ := List.exists_of_findSome?_eq_some h
    exact huniq e he b' hge

/-- If the final table records the opening, extraction reads the same reveal from the commit
prefix provided the corrupt cells were logged, the log had unique openings and no late hit
occurred. -/
private theorem coupleOpen_extract_eq_of_cell {s s' : TableState C}
    (sent : C.Party → C.Party → Option (Msg E)) {j i : C.Party} (hj : j ∈ D.1) (hi : i ∉ D.1)
    (r : List Seed) (y : HashOutput) (hcell : s'.table (commitBytes .seedGen j i r) = some y)
    (hcommit : [seedOfOutput y] = Msg.hashesOf (sent j i))
    (hlate : ¬ CoupleOpenLateHit D s.table sent s'.table) (hext : CoupleOpenExtends s s')
    (hlog : CoupleOpenCommitLogged D s) (htwo : ¬ TwoOpenings C s.log) :
    (byteWorld (C := C) aes).extract s .seedGen (Msg.hashesOf (sent j i)) j i = r := by
  have hdec := decodeCommit_commitBytes (C := C) .seedGen j i r
  obtain ⟨y', hy'⟩ : ∃ y', s.table (commitBytes .seedGen j i r) = some y' := by
    cases h : s.table (commitBytes .seedGen j i r) with
    | none => exact absurd ⟨j, hj, i, hi, _, r, y, hdec, h, hcell, hcommit⟩ hlate
    | some y' => exact ⟨y', rfl⟩
  have hyy : y' = y := by
    have h := hext.1 _ _ hy'
    rw [hcell] at h
    exact (Option.some.inj h).symm
  subst hyy
  have hmem : (commitBytes .seedGen j i r, y') ∈ s.log := hlog _ _ hy' ⟨j, hj, i, hi, r, hdec⟩
  show Dkg.extractReveal s .seedGen _ j i = r
  unfold Dkg.extractReveal
  refine coupleOpen_findSome_getD _ _ _ _ hmem r (by simp [hdec, ← hcommit]) fun e he b' hge => ?_
  split at hge
  · next reveal heq =>
    split_ifs at hge with hc
    cases hge
    by_contra hne
    exact htwo ⟨e, he, _, hmem, j, i, b', r, heq, hdec, hne,
      (List.cons.inj (hc.symm.trans hcommit.symm)).1⟩
  · cases hge

/-- Under the hypotheses of `coupleOpen_extract_eq_of_cell`, the view of an honest receiver on
reveals whose opened cells the final table holds agrees at each corrupt sender with the
view that the extraction reads. -/
theorem coupleOpen_setupView_eq_extract {s s' : TableState C}
    (sent : C.Party → C.Party → Option (Msg E)) (i : C.Party) (hi : i ∉ D.1) (own : Parts C)
    (committed revealed : Mail C E) (hcom : ∀ j ∈ D.1, committed j = sent j i)
    (hop : CoupleOpenOpened i committed revealed s'.table)
    (hlate : ¬ CoupleOpenLateHit D s.table sent s'.table) (hext : CoupleOpenExtends s s')
    (hlog : CoupleOpenCommitLogged D s) (htwo : ¬ TwoOpenings C s.log) :
    ∀ j ∈ D.1, setupView .seedGen i own revealed j = readReveal .seedGen
      ((byteWorld (C := C) aes).extract s .seedGen (Msg.hashesOf (sent j i)) j i) i j := by
  intro j hj
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  obtain ⟨y, hy, hc⟩ := hop j hji
  rw [hcom j hj] at hc
  rw [coupleOpen_extract_eq_of_cell aes D sent hj hi _ y hy hc hlate hext hlog htwo]
  simp only [setupView, hji, ↓reduceIte]

/-- `deriveKeys` reads the parameter parts, the parts of the terms of `i` from their holders, and
the pair parts of `i` and each other operator. -/
private theorem coupleOpen_deriveKeys_congr {ι : Type} {hs : OracleSpec ι}
    (hash : Hash C (OracleComp (unifSpec + hs))) (phase : Phase) (i : C.Party)
    {view view' : C.Party → Parts C} (hp : ∀ j, (view j).parameter = (view' j).parameter)
    (ht : ∀ T j, i ∈ C.holders T → j ∈ C.holders T → (view j).term T = (view' j).term T)
    (hpair : ∀ j, j ≠ i → (view i).pair j = (view' i).pair j ∧ (view j).pair i = (view' j).pair i) :
    deriveKeys hash phase i view = deriveKeys hash phase i view' := by
  unfold deriveKeys
  have e1 : (C.parties.map fun j => (view j).parameter) =
      C.parties.map fun j => (view' j).parameter :=
    List.map_congr_left fun j _ => hp j
  have e2 : (C.terms.mapM fun T => if i ∈ C.holders T then
      hash.derive phase .term ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T)
      else pure zeroSeed) = (C.terms.mapM fun T => if i ∈ C.holders T then
      hash.derive phase .term ((C.parties.filter (· ∈ C.holders T)).map fun j => (view' j).term T)
      else pure zeroSeed) := by
    congr 1
    funext T
    by_cases hi : i ∈ C.holders T
    · simp only [hi, ↓reduceIte]
      congr 1
      exact List.map_congr_left fun j hj => ht T j hi (of_decide_eq_true (List.mem_filter.1 hj).2)
    · simp only [hi, ↓reduceIte]
  have e3 : (C.parties.mapM fun j => if h : j = i then pure zeroSeed else
      hash.derive phase .pair
        [(view (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
          (view (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]) =
      (C.parties.mapM fun j => if h : j = i then pure zeroSeed else
      hash.derive phase .pair
        [(view' (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
          (view' (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]) := by
    congr 1
    funext j
    by_cases hji : j = i
    · simp only [hji, ↓reduceDIte]
    · simp only [hji, ↓reduceDIte]
      obtain ⟨a, b⟩ := hpair j hji
      rcases pairOf_cases i j (Ne.symm hji) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · rw [a, b]
      · rw [a, b]
  rw [e1, e2, e3]

/-- If the reveal of each other honest sender is its own and the view of an honest receiver
agrees with `V` at each corrupt sender, and `V` is `parts` at each honest operator, then
`deriveKeys` on the view is `deriveKeys` on `V`. -/
theorem coupleOpen_deriveKeys_setupView (parts : C.Party → Parts C) (i : C.Party) (hi : i ∉ D.1)
    (revealed : Mail C E) (V : C.Party → Parts C) (hV : ∀ j, j ∉ D.1 → V j = parts j)
    (hhonest : ∀ m, m ∉ D.1 → m ≠ i →
      revealed m = some (.hashes (revealTo .seedGen (parts m) m i)))
    (hcorrupt : ∀ j ∈ D.1, setupView .seedGen i (parts i) revealed j = V j) :
    deriveKeys ((byteWorld (C := C) aes).emulatedHash D) .seedGen i
        (setupView .seedGen i (parts i) revealed) =
      deriveKeys ((byteWorld (C := C) aes).emulatedHash D) .seedGen i V := by
  have hview : ∀ j, j ∉ D.1 → j ≠ i → setupView .seedGen i (parts i) revealed j =
      readReveal .seedGen (revealTo .seedGen (parts j) j i) i j := by
    intro j hj hji
    simp only [setupView, hji, ↓reduceIte, hhonest j hj hji, Msg.hashesOf]
  have hself : setupView .seedGen i (parts i) revealed i = V i := by
    simp only [setupView, ↓reduceIte]
    exact (hV i hi).symm
  refine coupleOpen_deriveKeys_congr _ .seedGen i (fun j => ?_) (fun T j hiT hjT => ?_)
    (fun j hji => ⟨by rw [hself], ?_⟩)
  · by_cases hj : j ∈ D.1
    · rw [hcorrupt j hj]
    by_cases hji : j = i
    · rw [hji, hself]
    rw [hview j hj hji, readReveal_parameter, hV j hj]
  · by_cases hj : j ∈ D.1
    · rw [hcorrupt j hj]
    by_cases hji : j = i
    · rw [hji, hself]
    have hT : T ∈ sharedTerms j i :=
      List.mem_filter.2 ⟨by simp [Committee.terms], by simp [hjT, hiT]⟩
    rw [hview j hj hji, readReveal_term _ i j hT, hV j hj]
  · by_cases hj : j ∈ D.1
    · rw [hcorrupt j hj]
    rw [hview j hj hji, readReveal_pair, hV j hj]

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

end

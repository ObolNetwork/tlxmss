module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningSteps

/-!
# The late hit on the core of the emulated setup

`coupleOpenRest` is the rest of `rawCore` after `setupPrefix`, with the own table after the commit
round, the commit messages and the own table at the end of the seed generation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

private theorem coupleOpen_foldl_inv {σ α : Type} (Inv : σ → Prop) (f : σ → α → σ)
    (h : ∀ s a, Inv s → Inv (f s a)) : ∀ (l : List α) (s : σ), Inv s → Inv (l.foldl f s)
  | [], _, hs => hs
  | a :: l, s, hs => coupleOpen_foldl_inv Inv f h l (f s a) (h s a hs)

/-- A property of the state that each write of a derived cell keeps holds after the programming. -/
theorem coupleOpen_programKeys_inv (Inv : TableState C → Prop)
    (hw : ∀ s kind parts value, Inv s → Inv (writeTable s .seedGen kind parts value))
    (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed)
    (view : C.Party → C.Party → Parts C) (s : TableState C) (hs : Inv s) :
    Inv (programKeys (byteWorld (C := C) aes) D publicParam corrupt high view s) := by
  unfold programKeys
  refine coupleOpen_foldl_inv Inv _ (fun s j hs => coupleOpen_foldl_inv Inv _ (fun s i hs => ?_) _ s hs)
    _ _ (coupleOpen_foldl_inv Inv _ (fun s T hs => ?_) _ _ (hw _ _ _ _ hs))
  · split_ifs
    · exact hw _ _ _ _ hs
    · exact hs
  · split
    · exact hw _ _ _ _ hs
    · exact hs

/-- A write of a derived cell makes no late hit. -/
private theorem coupleOpen_not_lateHit_writeTable (before : HashSpec.QueryCache)
    (sent : C.Party → C.Party → Option (Msg E)) (s : TableState C) (kind : KeyKind)
    (parts : List Seed) (value : Seed) (h : ¬ CoupleOpenLateHit D before sent s.table) :
    ¬ CoupleOpenLateHit D before sent (writeTable s .seedGen kind parts value).table := by
  unfold writeTable
  dsimp only
  split_ifs with hsome
  · exact h
  · refine coupleOpenLateHit_keep D before sent s.table _ _ h (Option.not_isSome_iff_eq_none.1 hsome)
      ?_
    rintro ⟨⟨j, -, i, -, r, hr⟩, -⟩
    rw [decodeCommit_eq_none .seedGen j i _ fun r' e => ?_] at hr
    · cases hr
    · exact commitBytes_ne_deriveBytes j i r' kind parts e.symm

/-- The rest of `rawCore` after `setupPrefix`, with the own table after the commit round, the commit
messages and the own table at the end of the seed generation. -/
def coupleOpenRest (publicParam : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (A : NetAdversary (StreamWorld HashSpec C) C E)
    (z : (C.Party → Parts C) × (A.State ×
      (C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) ×
      (C.Party → C.Party → Option (Msg E))) × TableState C) :
    SetupM C ((A.State × (C.Party → Option (Tsig.Keys C)) × Bool × Bool × Bool × Bool) ×
      HashSpec.QueryCache × (C.Party → C.Party → Option (Msg E)) × HashSpec.QueryCache) :=
  match z with
  | (parts, (state, steps, sent), s) => do
    let view := fun (i j : C.Party) =>
      if j ∈ D.1 then readReveal .seedGen ((byteWorld (C := C) aes).extract s .seedGen
        (Msg.hashesOf (sent j i)) j i) i j else parts j
    let high ← (byteWorld (C := C) aes).roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
    let cells := programCells D publicParam coalition (Tsig.lanes4 high) view
    modify (programKeys (byteWorld (C := C) aes) D publicParam coalition (Tsig.lanes4 high) view)
    let (state, keys) ← executeRounds (byteWorld (C := C) aes).roles D A (setupRounds - 1) state steps
    let s' ← get
    let (state, ok) ← voteRound (byteWorld (C := C) aes).roles D A state fun i =>
      (keys i).map fun _ => ((byteWorld (C := C) aes).emulatedHash D).voteSeed publicParam
    pure ((state, keys, ok, decide (TwoOpenings C s'.log), decide (EarlyCell s cells),
      decide (CellsCollide cells)), s.table, sent, s'.table)

/-- Running the commit prefix and its continuation recovers the raw setup when the extra
observations are discarded. -/
theorem coupleOpen_rawCore_eq_rest (A : NetAdversary (StreamWorld HashSpec C) C E)
    (publicParam : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) :
    rawCore aes D A publicParam coalition =
      Prod.fst <$> (setupPrefix aes D A >>= coupleOpenRest aes D publicParam coalition A) := by
  unfold rawCore seedGenEmulationFlags setupPrefix coupleOpenRest
  simp only [map_bind, map_pure, bind_assoc, pure_bind]

/-- The rounds of the seed generation in `coupleOpenRest`, up to the end of `executeRounds`. -/
private def coupleOpenSeedRounds (publicParam : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (view : C.Party → C.Party → Parts C) :
    SetupM C (BitVec 256 × A.State × (C.Party → Option (Tsig.Keys C))) := do
  let high ← (byteWorld (C := C) aes).roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
  modify (programKeys (byteWorld (C := C) aes) D publicParam coalition (Tsig.lanes4 high) view)
  let r ← executeRounds (byteWorld (C := C) aes).roles D A (setupRounds - 1) state steps
  pure (high, r)

/-- The vote after the seed generation in `coupleOpenRest`. -/
def coupleOpenVoteTail (publicParam : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (A : NetAdversary (StreamWorld HashSpec C) C E)
    (sent : C.Party → C.Party → Option (Msg E)) (s : TableState C)
    (view : C.Party → C.Party → Parts C)
    (r : BitVec 256 × A.State × (C.Party → Option (Tsig.Keys C))) :
    SetupM C ((A.State × (C.Party → Option (Tsig.Keys C)) × Bool × Bool × Bool × Bool) ×
      HashSpec.QueryCache × (C.Party → C.Party → Option (Msg E)) × HashSpec.QueryCache) := do
  let s' ← get
  let (state, ok) ← voteRound (byteWorld (C := C) aes).roles D A r.2.1 fun i =>
    (r.2.2 i).map fun _ => ((byteWorld (C := C) aes).emulatedHash D).voteSeed publicParam
  pure ((state, r.2.2, ok, decide (TwoOpenings C s'.log),
    decide (EarlyCell s (programCells D publicParam coalition (Tsig.lanes4 r.1) view)),
    decide (CellsCollide (programCells D publicParam coalition (Tsig.lanes4 r.1) view))),
    s.table, sent, s'.table)

private theorem coupleOpenRest_eq (publicParam : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (A : NetAdversary (StreamWorld HashSpec C) C E) (parts : C.Party → Parts C) (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (sent : C.Party → C.Party → Option (Msg E)) (s : TableState C) :
    coupleOpenRest aes D publicParam coalition A (parts, (state, steps, sent), s) =
      coupleOpenSeedRounds aes D publicParam coalition A state steps
          (fun i j => if j ∈ D.1 then readReveal .seedGen ((byteWorld (C := C) aes).extract s
            .seedGen (Msg.hashesOf (sent j i)) j i) i j else parts j) >>=
        coupleOpenVoteTail aes D publicParam coalition A sent s
          (fun i j => if j ∈ D.1 then readReveal .seedGen ((byteWorld (C := C) aes).extract s
            .seedGen (Msg.hashesOf (sent j i)) j i) i j else parts j) := by
  simp only [coupleOpenRest, coupleOpenSeedRounds, coupleOpenVoteTail, bind_assoc, pure_bind]

/-- The state at the end of `setupPrefix` is its last read state. -/
theorem coupleOpen_setupPrefix_state (A : NetAdversary (StreamWorld HashSpec C) C E) (s : TableState C) :
    ∀ z ∈ support ((setupPrefix aes D A).run s), z.2 = z.1.2.2 := by
  intro z hz
  unfold setupPrefix at hz
  simp only [byteWorld_honest_liftComp, StateT.run_bind, mem_support_bind_iff, StateT.run_lift,
    StateT.run_get, StateT.run_pure, support_pure, Set.mem_singleton_iff, bind_assoc, pure_bind]
    at hz
  obtain ⟨x, -, x1, -, x2, -, x3, -, rfl⟩ := hz
  rfl

/-- A bound for each output of the first computation bounds the bind. -/
theorem coupleOpen_prEvent_bind_le {α β : Type} (m : SetupM C α) (g : α → SetupM C β)
    (init : TableState C) (cache : HashSpec.QueryCache) (Q : β → Prop) (ε : ℝ≥0∞)
    (h : ∀ w ∈ support (m.run init), ∀ cache',
      Pr{let z ← (simulateQ HashSpec.romImpl ((g w.1).run' w.2)).run' cache'}[Q z] ≤ ε) :
    Pr{let z ← (simulateQ HashSpec.romImpl ((m >>= g).run' init)).run' cache}[Q z] ≤ ε := by
  have hrun : (m >>= g).run' init = m.run init >>= fun w => (g w.1).run' w.2 := by
    simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  rw [hrun, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine le_trans (prEvent_bind_le_prEvent_add_of_support _ _ (fun _ => False) _ (ε := ε)
    fun w hw _ => ?_) (by simp)
  have hw' := h w.1 (mem_support_of_mem_support_simulateQ_run _ _ cache hw) w.2
  rwa [StateT.run'_eq] at hw'

/-- The table of the output of the vote tail is the table at its start. -/
private theorem coupleOpenVoteTail_table (publicParam : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (sent : C.Party → C.Party → Option (Msg E)) (s : TableState C)
    (view : C.Party → C.Party → Parts C) (r : BitVec 256 × A.State × (C.Party → Option (Tsig.Keys C)))
    (t : TableState C) :
    ∀ z ∈ support ((coupleOpenVoteTail aes D publicParam coalition A sent s view r).run' t),
      z.2.1 = s.table ∧ z.2.2.1 = sent ∧ z.2.2.2 = t.table := by
  intro z hz
  simp only [coupleOpenVoteTail, StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind,
    support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  simp only [mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨v, -, rfl⟩ := hw
  exact ⟨rfl, rfl, rfl⟩

/-- Each late target call in the reveal and echo rounds can guess a digest sent by a corrupt
operator to an honest receiver. Summing these guesses bounds a late hit. -/
private theorem coupleOpenTableRare_seedRounds (A : NetAdversary HashSpec C E) (step : ℕ)
    (hA : ∀ state sent, IsQueryBoundP (A.round state sent) (IsNetHash HashSpec) step)
    (publicParam : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (view : C.Party → C.Party → Parts C) (before : HashSpec.QueryCache)
    (sent : C.Party → C.Party → Option (Msg E))
    (hsteps : ∀ j, CoupleOpenBudget (CoupleOpenLateTarget D before) [D.1.card, 0] (steps j)) :
    CoupleOpenTableRare (CoupleOpenLateHit D before sent)
      (coupleOpenSeedRounds aes D publicParam coalition (liftNet A) state steps view)
      ((2 * step + C.n * D.1.card) *
        (((D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by
  have hhigh : CoupleOpenTableRare (CoupleOpenLateHit D before sent)
      ((byteWorld (C := C) aes).roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))) 0 := by
    rw [show (liftM ($ᵗ BitVec 256 : ProbComp _) :
        OracleComp (unifSpec + StreamWorld HashSpec C) _) =
        liftComp ($ᵗ BitVec 256 : ProbComp _) _ from rfl, byteWorld_honest_liftComp]
    exact coupleOpenTableRare_lift _ _
  have hmod : ∀ high : BitVec 256, CoupleOpenTableRare (CoupleOpenLateHit D before sent)
      (modify (programKeys (byteWorld (C := C) aes) D publicParam coalition (Tsig.lanes4 high)
        view)) 0 := fun high =>
    coupleOpenTableRare_of_support fun s hs z hz => by
      simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact coupleOpen_programKeys_inv aes D (fun s => ¬ CoupleOpenLateHit D before sent s.table)
        (fun s kind parts value h => coupleOpen_not_lateHit_writeTable D before sent s kind parts
          value h) _ _ _ _ s hs
  have hrounds := coupleOpenTableRare_executeRounds aes D (CoupleOpenLateHit D before sent)
    (CoupleOpenLateTarget D before)
    (((D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)
    (fun table x y hP hnew ht => coupleOpenLateHit_keep D before sent table x y hP hnew ht)
    (fun table x hP hnew _ => coupleOpenLateHit_fresh D before sent table x hP hnew)
    A step hA [D.1.card, 0] state steps hsteps
  unfold coupleOpenSeedRounds
  refine coupleOpenTableRare_mono (coupleOpenTableRare_bind hhigh fun high =>
    coupleOpenTableRare_bind (hmod high) fun _ => coupleOpenTableRare_bind hrounds fun _ =>
      coupleOpenTableRare_pure _ _) (le_of_eq ?_)
  simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- The late-opening probability is bounded by the target calls after commitment times the
sender-receiver guesses per fresh answer. -/
theorem coupleOpen_prEvent_lateHit (hn : C.n ≤ 256) (A : NetAdversary HashSpec C E) (step : ℕ)
    (hA : ∀ state sent, IsQueryBoundP (A.round state sent) (IsNetHash HashSpec) step)
    (publicParam : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (init : TableState C) (cache : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl ((setupPrefix aes D (liftNet A) >>=
        coupleOpenRest aes D publicParam coalition (liftNet A)).run' init)).run' cache}[
        CoupleOpenLateHit D z.2.1 z.2.2.1 z.2.2.2] ≤
      (2 * step + C.n * D.1.card) *
        (((D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  refine coupleOpen_prEvent_bind_le _ _ init cache _ _ fun w hw cache' => ?_
  have hstate := coupleOpen_setupPrefix_state aes D (liftNet A) init w hw
  have hbudget := coupleOpenBudget_setupPrefix aes D w.1.2.2.table hn (liftNet A) init w hw
  rcases w with ⟨⟨parts, ⟨state, steps, sent⟩, s⟩, t⟩
  simp only at hstate hbudget
  subst hstate
  rw [coupleOpenRest_eq]
  set X := coupleOpenSeedRounds aes D publicParam coalition (liftNet A) state steps
    (fun i j => if j ∈ D.1 then readReveal .seedGen ((byteWorld (C := C) aes).extract t
      .seedGen (Msg.hashesOf (sent j i)) j i) i j else parts j)
  set K := coupleOpenVoteTail aes D publicParam coalition (liftNet A) sent t
    (fun i j => if j ∈ D.1 then readReveal .seedGen ((byteWorld (C := C) aes).extract t
      .seedGen (Msg.hashesOf (sent j i)) j i) i j else parts j)
  have hrun : (X >>= K).run' t = X.run t >>= fun w => (K w.1).run' w.2 := by
    simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  rw [hrun, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine le_trans (prEvent_bind_le_prEvent_add_of_support _ _
    (fun w => CoupleOpenLateHit D t.table sent w.1.2.table) _ (ε := 0) fun w _ hnot => ?_) ?_
  · refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_)
    have hz' := support_simulateQ_run'_subset HashSpec.romImpl ((K w.1.1).run' w.1.2) w.2
      (by rw [StateT.run'_eq]; exact hz)
    obtain ⟨h1, h2, h3⟩ := coupleOpenVoteTail_table aes D publicParam coalition (liftNet A) sent t _
      w.1.1 w.1.2 z hz'
    rw [h1, h2, h3]
    exact hnot
  · rw [add_zero]
    have h := coupleOpenTableRare_seedRounds aes D A step hA publicParam coalition state steps
      (fun i j => if j ∈ D.1 then readReveal .seedGen ((byteWorld (C := C) aes).extract t
        .seedGen (Msg.hashesOf (sent j i)) j i) i j else parts j)
      t.table sent hbudget t cache' (coupleOpen_not_lateHit_before D t.table sent)
    rwa [StateT.run'_eq, prEvent_map] at h

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

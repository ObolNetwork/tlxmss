module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Flat
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Spare

/-!
# Comparing the honest search with the simulator

A handler comparison up to the binding flag bounds the probability of the forgery event.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

variable {C : Committee}

section Form

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)

/-- The initial game data contains the dealer output, top tree, coalition keys, state and
corruption log. -/
structure FlagStart (C : Committee) (α : Type) where
  out : Tsig.PublicOutput
  st : Tsig.SignerState C
  top : GenTree
  values : α
  coalition : C.Party → Option (Tsig.Keys C)
  st' : Tsig.SignerState C
  log : QueryLog (Tsig.OperatorSpec C)

/-- The start of `topFlagGameWith`. -/
def flagStart {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α)) :
    OracleComp (unifSpec + HashSpec) (FlagStart C α) := do
  let (out, st) ← (Tsig.scheme C hash).keyGen
  let (top, values) ← makeTop st.dealer
  let ((coalition, st'), log) ← ((corruptCoalition hash D).run st).run
  pure ⟨out, st, top, values, coalition, st', log⟩

/-- The handler of `topFlagGameWith` on the calls of the forger. -/
def flagImpl {α : Type}
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (dealer : Tsig.Dealer C) (values : α) (top : GenTree) :
    QueryImpl ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)) (FlagM C) :=
  let forgerCalls : QueryImpl (unifSpec + HashSpec) (FlagM C) := fun t =>
    StateT.mk fun flags => (·, (flags.1 || decide (IsHiddenCall D dealer t), flags.2)) <$>
      QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) t
  let operators : QueryImpl (Tsig.OperatorSpec C) (FlagM C) := fun request =>
    StateT.lift (staticOperators hash request)
  let topOperators : QueryImpl (TopSessionSpec C) (FlagM C) := fun request =>
    StateT.mk fun flags => StateT.mk fun st => do
      let ((value, bad), st) ← liftM (answer values top st request)
      pure ((value, (flags.1, flags.2 || bad)), st)
  forgerCalls + (operators + topOperators)

/-- A game with flags in the random-oracle model is its start, one run on one state, and the
forgery test. -/
private theorem runIn_topFlagGameWith (cache : HashSpec.QueryCache) {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) :
    runIn (lazyFrom cache) (topFlagGameWith hash D makeTop answer B) =
      (simulateQ HashSpec.romImpl (flagStart hash D makeTop)).run cache >>= fun w =>
        (simulateQ (flatImpl (flagImpl hash D answer w.1.st.dealer w.1.values w.1.top))
            (B.main ⟨w.1.out.publicKey, w.1.top, w.1.coalition⟩)).run
          ((decide (KeyCollision w.1.st.dealer), false), w.1.st', w.1.log, w.2) >>= fun z =>
        (fun win => (win, z.2.1.1, z.2.1.2)) <$>
          (simulateQ HashSpec.romImpl (Tsig.checkForgery (Tsig.scheme C hash) w.1.out w.1.st
            (z.1, z.2.2.2.1))).run' z.2.2.2.2 := by
  let H : FlagStart C α → OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool) := fun w => do
    let r ← Prod.map id (w.log ++ ·) <$>
      (((simulateQ (flagImpl hash D answer w.st.dealer w.values w.top)
        (B.main ⟨w.out.publicKey, w.top, w.coalition⟩)).run
          (decide (KeyCollision w.st.dealer), false)).run w.st').run
    let win ← Tsig.checkForgery (Tsig.scheme C hash) w.out w.st (r.1.1.1, r.2)
    pure (win, r.1.1.2.1, r.1.1.2.2)
  have key : ∀ w : FlagStart C α × HashSpec.QueryCache,
      ((simulateQ (flatImpl (flagImpl hash D answer w.1.st.dealer w.1.values w.1.top))
            (B.main ⟨w.1.out.publicKey, w.1.top, w.1.coalition⟩)).run
          ((decide (KeyCollision w.1.st.dealer), false), w.1.st', w.1.log, w.2) >>= fun z =>
        (fun win => (win, z.2.1.1, z.2.1.2)) <$>
          (simulateQ HashSpec.romImpl (Tsig.checkForgery (Tsig.scheme C hash) w.1.out w.1.st
            (z.1, z.2.2.2.1))).run' z.2.2.2.2) = (simulateQ HashSpec.romImpl (H w.1)).run' w.2 := by
    intro w
    rw [← run_simulateQ_flatImpl]
    simp only [H, run'_simulateQ_romImpl_bind, bind_map_left]
    refine bind_congr fun r => ?_
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    rw [Functor.map_map, map_eq_bind_pure_comp]
    rfl
  simp only [key]
  rw [← run'_simulateQ_romImpl_bind]
  simp only [runIn, lazyFrom, pure_bind, topFlagGameWith, flagStart, flagImpl, H]
  simp only [StateT.run_bind, StateT.run_lift, WriterT.run_bind', bind_assoc, pure_bind]
  rfl

/-- A step of the handler keeps a binding flag that is set. -/
private theorem flagImpl_bound {α : Type}
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (dealer : Tsig.Dealer C) (values : α) (top : GenTree) (t : _) (hit : Bool) :
    ((flagImpl hash D answer dealer values top) t).run (hit, true) =
      Prod.map id (fun f => (f.1, true)) <$> ((flagImpl hash D answer dealer values top) t).run (hit, true) := by
  rcases t with (t | (request | request))
  · simp [flagImpl]
  · simp [flagImpl]
  · simp only [flagImpl, QueryImpl.add_apply_inr]
    refine StateT.ext fun st' => ?_
    simp only [StateT.run_map, StateT.run_mk, map_bind, map_pure, Bool.true_or]
    rfl

/-- The handler on one state keeps a binding flag that is set. -/
private theorem flatImpl_flagImpl_preserves_bound {α : Type}
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (dealer : Tsig.Dealer C) (values : α) (top : GenTree) :
    QueryImpl.PreservesInv (flatImpl (flagImpl hash D answer dealer values top))
      (fun x => x.1.2 = true) := by
  intro t x hx z hz
  obtain ⟨⟨hit, bound⟩, st, log, c⟩ := x
  simp only at hx
  subst hx
  simp only [flatImpl, StateT.run_mk] at hz
  rw [flagImpl_bound] at hz
  simp only [StateT.run_map, WriterT.run_map', simulateQ_map, support_map, Set.mem_image] at hz
  obtain ⟨r, ⟨x, -, rfl⟩, rfl⟩ := hz
  rfl

/-- A handler bound that holds until binding also bounds the game event if the larger event
includes all runs with a binding failure. -/
private theorem prEvent_topFlagGameWith_le_of_dominated (cache : HashSpec.QueryCache) {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer₁ answer₂ : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (P Q : Bool × Bool × Bool → Prop) (hPQ : ∀ y, P y → Q y)
    (hQ : ∀ y, y.2.2 = true → Q y)
    (inv : FlagStart C α → FlatState (Bool × Bool) (Tsig.SignerState C)
      ((t : (Tsig.OperatorSpec C).Domain) × (Tsig.OperatorSpec C).Range t) → Prop)
    (hdom : ∀ w ∈ support ((simulateQ HashSpec.romImpl (flagStart hash D makeTop)).run cache),
      QueryImpl.DominatedUntilBad (flatImpl (flagImpl hash D answer₁ w.1.st.dealer w.1.values w.1.top))
        (flatImpl (flagImpl hash D answer₂ w.1.st.dealer w.1.values w.1.top)) id (inv w.1)
        (fun x => x.1.2 = true))
    (hinv : ∀ w ∈ support ((simulateQ HashSpec.romImpl (flagStart hash D makeTop)).run cache),
      QueryImpl.PreservesInv (flatImpl (flagImpl hash D answer₁ w.1.st.dealer w.1.values w.1.top)) (inv w.1))
    (hstart : ∀ w ∈ support ((simulateQ HashSpec.romImpl (flagStart hash D makeTop)).run cache),
      inv w.1 ((decide (KeyCollision w.1.st.dealer), false), w.1.st', w.1.log, w.2)) :
    Pr{let y ← runIn (lazyFrom cache) (topFlagGameWith hash D makeTop answer₂ B)}[P y] ≤
      Pr{let y ← runIn (lazyFrom cache) (topFlagGameWith hash D makeTop answer₁ B)}[Q y] := by
  rw [runIn_topFlagGameWith, runIn_topFlagGameWith, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun w => ?_
  by_cases hw : w ∈ support ((simulateQ HashSpec.romImpl (flagStart hash D makeTop)).run cache)
  · refine mul_le_mul' le_rfl (prEvent_bind_le_of_dominatedUntilBad (hdom w hw) (hinv w hw)
      (flatImpl_flagImpl_preserves_bound hash D answer₁ _ _ _) _ _ (hstart w hw) _ P Q hPQ ?_)
    intro z hz y hy
    rw [support_map] at hy
    obtain ⟨win, -, rfl⟩ := hy
    exact hQ _ hz
  · have h0 : Pr{let x ← (simulateQ HashSpec.romImpl (flagStart hash D makeTop)).run cache}[x = w] = 0 :=
      (prEvent_eq_zero_iff _ _).2 fun x hx hxw => hw (hxw ▸ hx)
    rw [h0, zero_mul, zero_mul]

end Form

section Search

variable (Th : HashInput → HashOutput)

/-- **Search domination** requires an invariant at each initial state. The simulator preserves
it and bounds the honest handler until the binding flag. -/
def TopSearchDominated : Prop :=
  ∀ (D : Coalition C),
    ∃ inv : FlagStart C (CellPadIndex C → Digest) → FlatState (Bool × Bool) (Tsig.SignerState C)
        ((t : (Tsig.OperatorSpec C).Domain) × (Tsig.OperatorSpec C).Range t) → Prop,
      ∀ w ∈ support ((simulateQ HashSpec.romImpl (flagStart (Tsig.romHash C) D (fun dealer => do
          let top ← dealerTree (Tsig.romHash C) dealer.publicParam dealer.seeds .top
          let pads ← samplePads
          pure (top, pads)))).run (baseCache Th)),
        QueryImpl.DominatedUntilBad
          (flatImpl (flagImpl (Tsig.romHash C) D (fun pads => topFlagAnswerWith (Tsig.romHash C) D
            (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) (dealerSearch (Tsig.romHash C)))
            w.1.st.dealer w.1.values w.1.top))
          (flatImpl (flagImpl (Tsig.romHash C) D (fun pads => topFlagAnswerWith (Tsig.romHash C) D
            (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) (realTopSearch (Tsig.romHash C)))
            w.1.st.dealer w.1.values w.1.top))
          id (inv w.1) (fun x => x.1.2 = true) ∧
        QueryImpl.PreservesInv
          (flatImpl (flagImpl (Tsig.romHash C) D (fun pads => topFlagAnswerWith (Tsig.romHash C) D
            (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) (dealerSearch (Tsig.romHash C)))
            w.1.st.dealer w.1.values w.1.top)) (inv w.1) ∧
        inv w.1 ((decide (KeyCollision w.1.st.dealer), false), w.1.st', w.1.log, w.2)

/-- A handler bound until binding implies the game comparison for the simulated search. -/
theorem topSearchHop_of_dominated (dominated : TopSearchDominated (C := C) Th) : TopSearchHop (C := C) Th := by
  intro D B
  obtain ⟨inv, hinv⟩ := dominated D
  rw [accepts_map_eq, accepts_map_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)) ?_
  exact prEvent_topFlagGameWith_le_of_dominated (Tsig.romHash C) D (baseCache Th) _ _ _ B
    (fun y => winOrHit y = true) (fun y => anyFlag y = true)
    (fun y hy => by simp only [winOrHit, anyFlag, Bool.or_eq_true] at hy ⊢; tauto)
    (fun y hy => by simp [anyFlag, hy]) inv (fun w hw => (hinv w hw).1) (fun w hw => (hinv w hw).2.1)
    (fun w hw => (hinv w hw).2.2)

end Search

section Round2

variable (Th : HashInput → HashOutput)

/-- The handler of Game 1 or of Game 2, with the search `search`, at the start `w`. -/
abbrev searchStepImpl (D : Coalition C)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (w : FlagStart C (CellPadIndex C → Digest)) :=
  flatImpl (flagImpl (Tsig.romHash C) D (fun pads => topFlagAnswerWith (Tsig.romHash C) D
    (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) search) w.st.dealer w.values w.top)

/-- The two handlers agree on each call but a round 2 of a top session. -/
private theorem searchStepImpl_eq_of_not_round2 (D : Coalition C)
    (search₁ search₂ : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (w : FlagStart C (CellPadIndex C → Digest)) (t : _)
    (ht : ∀ i J b parts, t ≠ Sum.inr (Sum.inr (TopRequest.round2 i J b parts))) :
    searchStepImpl D search₁ w t = searchStepImpl D search₂ w t := by
  have hstep : (flagImpl (Tsig.romHash C) D (fun pads => topFlagAnswerWith (Tsig.romHash C) D
        (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) search₁) w.st.dealer w.values w.top) t =
      (flagImpl (Tsig.romHash C) D (fun pads => topFlagAnswerWith (Tsig.romHash C) D
        (idealTopPart (Tsig.romHash C) D pads (dealerTarget (Tsig.romHash C))) search₂) w.st.dealer w.values
        w.top) t := by
    rcases t with (t | (request | request))
    · simp only [flagImpl, QueryImpl.add_apply_inl]
    · simp only [flagImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
    · rcases request with ⟨i, J, b⟩ | ⟨i, J, b, parts⟩
      · simp only [flagImpl, QueryImpl.add_apply_inr, topFlagAnswerWith, topAnswerWith]
      · exact absurd rfl (ht i J b parts)
  unfold searchStepImpl flatImpl
  rw [hstep]

/-- **Second-round domination** restricts the handler comparison to top requests in the second
round. All other requests have equal handlers. -/
def TopSearchRound2 : Prop :=
  ∀ (D : Coalition C),
    ∃ inv : FlagStart C (CellPadIndex C → Digest) → FlatState (Bool × Bool) (Tsig.SignerState C)
        ((t : (Tsig.OperatorSpec C).Domain) × (Tsig.OperatorSpec C).Range t) → Prop,
      ∀ w ∈ support ((simulateQ HashSpec.romImpl (flagStart (Tsig.romHash C) D (fun dealer => do
          let top ← dealerTree (Tsig.romHash C) dealer.publicParam dealer.seeds .top
          let pads ← samplePads
          pure (top, pads)))).run (baseCache Th)),
        (∀ i J b parts s, inv w.1 s → ¬ s.1.2 = true →
          ∀ Q : (TopSessionSpec C (TopRequest.round2 i J b parts)) × _ → Prop,
            Pr{let z ← (searchStepImpl D (dealerSearch (Tsig.romHash C)) w.1
                (Sum.inr (Sum.inr (TopRequest.round2 i J b parts)))).run s}[Q (z.1, id z.2) ∧ ¬ z.2.1.2 = true] ≤
              Pr{let z ← (searchStepImpl D (realTopSearch (Tsig.romHash C)) w.1
                (Sum.inr (Sum.inr (TopRequest.round2 i J b parts)))).run (id s)}[Q z]) ∧
        QueryImpl.PreservesInv (searchStepImpl D (dealerSearch (Tsig.romHash C)) w.1) (inv w.1) ∧
        inv w.1 ((decide (KeyCollision w.1.st.dealer), false), w.1.st', w.1.log, w.2)

/-- The domination of the search step from the domination of its round 2. -/
theorem topSearchDominated_of_round2 (round2 : TopSearchRound2 (C := C) Th) :
    TopSearchDominated (C := C) Th := by
  intro D
  obtain ⟨inv, hinv⟩ := round2 D
  refine ⟨inv, fun w hw => ⟨?_, (hinv w hw).2.1, (hinv w hw).2.2⟩⟩
  intro t s hs hb Q
  by_cases ht : ∃ i J b parts, t = Sum.inr (Sum.inr (TopRequest.round2 i J b parts))
  · obtain ⟨i, J, b, parts, rfl⟩ := ht
    exact (hinv w hw).1 i J b parts s hs hb Q
  · push Not at ht
    change Pr{let z ← (searchStepImpl D (dealerSearch (Tsig.romHash C)) w.1 t).run s}[Q (z.1, id z.2) ∧ _] ≤
      Pr{let z ← (searchStepImpl D (realTopSearch (Tsig.romHash C)) w.1 t).run (id s)}[Q z]
    rw [searchStepImpl_eq_of_not_round2 D _ (realTopSearch (Tsig.romHash C)) w.1 t ht]
    exact prEvent_mono _ _ _ fun z hz => hz.1

end Round2

/-- The corruption of the coalition keeps the bottom trees of the operator state. -/
private theorem trees_of_mem_support_mapM_corrupt (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec)))
    (D : Coalition C) (L : List C.Party) (st : Tsig.SignerState C)
    {z : (List (Option (Tsig.Keys C)) × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C)}
    (hz : z ∈ support ((StateT.run (L.mapM fun i =>
      if i ∈ D.1 then Tsig.operatorOracle (Tsig.scheme C hash) (.corrupt i) else
        (pure none : GameM HashSpec C (Option (Tsig.Keys C)))) st).run)) :
    z.1.2.trees = st.trees := by
  induction L generalizing st z with
  | nil =>
      simp only [List.mapM_nil, StateT.run_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  | cons i L ih =>
      simp only [List.mapM_cons, StateT.run_bind, WriterT.run_bind', mem_support_bind_iff] at hz
      obtain ⟨x, hx, hz⟩ := hz
      have hxt : x.1.2.trees = st.trees := by
        by_cases hi : i ∈ D.1
        · simp only [hi, ↓reduceIte, Tsig.operatorOracle, Tsig.scheme, Tsig.answer] at hx
          simp only [StateT.run, StateT.mk, WriterT.run, WriterT.mk] at hx
          split_ifs at hx <;>
            simp only [map_pure, ] at hx <;> subst hx <;> rfl
        · simp only [hi, ↓reduceIte, StateT.run_pure, WriterT.run_pure', support_pure,
            Set.mem_singleton_iff] at hx
          subst hx
          rfl
      simp only [support_map, Set.mem_image, mem_support_bind_iff, StateT.run_pure, WriterT.run_pure',
        map_pure, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
      exact (ih x.1.2 hy).trans hxt

/-- The start of a game with flags has no bottom tree. -/
private theorem trees_of_mem_support_flagStart (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec)))
    (D : Coalition C) {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    {w : FlagStart C α} (hw : w ∈ support (flagStart hash D makeTop)) : w.st'.trees = fun _ => none := by
  simp only [flagStart, Tsig.scheme, bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hw
  obtain ⟨dealer, -, topValues, -, z, hz, rfl⟩ := hw
  simp only [corruptCoalition, StateT.run_bind, WriterT.run_bind', mem_support_bind_iff, StateT.run_pure, WriterT.run_pure', map_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, _, ⟨_, rfl, rfl⟩, rfl⟩ := hz
  exact trees_of_mem_support_mapM_corrupt hash D C.parties _ hy

/-- The start of a game with flags in the random-oracle model has no bottom tree. -/
theorem trees_of_mem_support_run_flagStart (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec)))
    (D : Coalition C) {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (cache : HashSpec.QueryCache) {w : FlagStart C α × HashSpec.QueryCache}
    (hw : w ∈ support ((simulateQ HashSpec.romImpl (flagStart hash D makeTop)).run cache)) :
    w.1.st'.trees = fun _ => none :=
  trees_of_mem_support_flagStart hash D makeTop (support_simulateQ_run'_subset HashSpec.romImpl _ cache
    (by rw [StateT.run'_eq, support_map]; exact ⟨w, hw, rfl⟩))

end ThresholdLeanXmss.Dkg.TreeGeneration

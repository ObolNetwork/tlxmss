module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.Rare

/-!
# The events of the emulated setup on the setup alone

`topSetupFlagsGame` runs the dealer, the corruption and the tree requests before the emulated setup.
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

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- A bound after each value and state of a prefix bounds the event of a lazy run. -/
theorem prEvent_run'_bind_le {ι σ α γ : Type} {spec : OracleSpec ι}
    (so : QueryImpl spec (StateT σ ProbComp)) (y : OracleComp spec α)
    (g : α → OracleComp spec γ) (s : σ) (p : γ → Prop) (ε : ℝ≥0∞)
    (h : ∀ a s', Pr{let z ← (simulateQ so (g a)).run' s'}[p z] ≤ ε) :
    Pr{let z ← (simulateQ so (y >>= g)).run' s}[p z] ≤ ε := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine prEvent_bind_le_of_forall_le' _ _ fun z => ?_
  have hz := h z.1 z.2
  simp only [StateT.run'_eq] at hz
  exact hz

/-- A bound after each value and state of a prefix of the monad of the forgery game bounds the
event of the value. -/
private theorem prEvent_gameM_bind_le {γ α σ : Type}
    (so : QueryImpl (unifSpec + HashSpec) (StateT σ ProbComp)) (c0 : GameM HashSpec C γ)
    (k : γ → GameM HashSpec C α) (st : Tsig.SignerState C) (s : σ) (p : α → Prop) (ε : ℝ≥0∞)
    (h : ∀ c st' s', Pr{let z ← ((fun w => w.1.1) <$> simulateQ so ((k c).run st').run).run' s'}[p z] ≤ ε) :
    Pr{let z ← ((fun w => w.1.1) <$> simulateQ so ((c0 >>= k).run st).run).run' s}[p z] ≤ ε := by
  simp only [← simulateQ_map, StateT.run_bind, WriterT.run_bind, map_bind, Functor.map_map]
  refine prEvent_run'_bind_le so _ _ s p ε fun a s' => ?_
  have ha := h a.1.1 a.1.2 s'
  simp only [← simulateQ_map] at ha
  exact ha

/-- A step lifted from the oracles of the forger leaves the table. -/
private theorem run_lift_keep {β : Type} (x : OracleComp (ForgerSpec C) β) (u : TableState C) :
    (StateT.lift x : TableM C β).run u = (fun a => (a, u)) <$> (StateT.lift x : TableM C β).run' u := by
  simp only [StateT.run'_eq, StateT.run_lift, map_bind, map_pure]

/-- A list of steps that each leave the table leaves the table. -/
private theorem run_mapM_of_keep {X β : Type} (f : X → TableM C β)
    (hf : ∀ b u, (f b).run u = (fun a => (a, u)) <$> (f b).run' u) (u : TableState C) :
    ∀ l : List X, (l.mapM f).run u = (fun a => (a, u)) <$> l.mapM fun b => (f b).run' u
  | [] => by simp
  | b :: l => by
    simp only [List.mapM_cons, StateT.run_bind, hf b u, bind_map_left, run_mapM_of_keep f hf u l,
      StateT.run_pure, map_bind, map_pure]

/-- The tree phase leaves the table of the forger. -/
private theorem run_treePhase (u : TableState C) :
    (treePhase (C := C)).run u = (fun b => (b, u)) <$> (treePhase (C := C)).run' u := by
  unfold treePhase
  simp only [StateT.run_bind, StateT.run'_eq, StateT.run_pure, map_bind, map_pure]
  rw [run_mapM_of_keep (fun b => (operatorCall (.tree b) : TableM C (Option (Tsig.BottomTree × Digest))))
    (fun b u => run_lift_keep (β := Option (Tsig.BottomTree × Digest)) _ u) u]
  simp only [bind_map_left]

/-- The tree phase leaves the table of the forger, as a step of `dkgReductionTop`. -/
private theorem run_liftTable_treePhase (u : TableState C) :
    (liftTable (treePhase (C := C))).run u =
      (fun b => (b, u)) <$> (Prod.fst <$> (liftTable (treePhase (C := C))).run u) := by
  simp only [liftTable, StateT.run_mk]
  rw [run_treePhase u]
  simp only [simulateQ_map, Functor.map_map]

/-- A computation of the emulated setup, beside the operators of the forgery game, keeps the state
and the log of the game. -/
private theorem run_simulateQ_setupLeft {κ α : Type} {X : OracleSpec κ} (ops : QueryImpl X (GameM HashSpec C))
    (m : OracleComp SetupSpec α) (st : Tsig.SignerState C) :
    ((simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) + ops)
        (simulateQ (setupLeft (X := X)) m)).run st).run = (fun a => ((a, st), ∅)) <$> m := by
  induction m using OracleComp.inductionOn generalizing st with
  | pure a => rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, setupLeft, StateT.run_bind, WriterT.run_bind,
      QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, ih, map_bind]
    simp [Functor.map_map, StateT.run_monadLift]
    rfl

section Game

variable (aes : Aes) (Th : HashInput → HashOutput) (circuits : RowCircuits) (settings : Settings)
  (ceremonies : ℕ)

/-- **Setup flags for fixed public data and bottom trees**. Run the emulated setup from an
empty table. -/
def setupFlagsRun (D : Coalition C) (A : DkgForger HashSpec C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    OracleComp (unifSpec + HashSpec) CoupleFlags :=
  setupFlags D pub <$> (forgerSetupTopFlags aes D (liftNet A.net) pub bottom).run' ⟨∅, ∅, ∅, [], []⟩

/-- A bound on a function of the flags of `setupFlagsRun` for each public data, bottom trees
and cache bounds it in `topSetupFlagsGame`. -/
private theorem prEvent_topSetupFlagsGame_le (cache : HashSpec.QueryCache) (D : Coalition C)
    (A : DkgForger HashSpec C E) (f : CoupleFlags → Bool) (ε : ℝ≥0∞)
    (h : ∀ pub bottom cache', Pr{let b ← (simulateQ HashSpec.romImpl
      (f <$> setupFlagsRun aes D A pub bottom)).run' cache'}[b = true] ≤ ε) :
    Pr{let b ← (simulateQ HashSpec.romImpl (f <$> topSetupFlagsGame aes D A)).run' cache}[b = true] ≤
      ε := by
  unfold topSetupFlagsGame
  simp only [map_bind]
  refine prEvent_run'_bind_le _ _ _ cache _ ε fun x s₁ => ?_
  refine prEvent_run'_bind_le _ _ _ s₁ _ ε fun top s₂ => ?_
  simp only [map_pure]
  rw [bind_pure_comp, map_run_gameM _ f, simulateQ_map]
  generalize (staticOperators (Tsig.romHash C) + (fun request =>
      StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request) :
        QueryImpl (TopSessionSpec C) (GameM HashSpec C))) = ops
  simp only [map_bind]
  refine prEvent_gameM_bind_le _ _ _ x.2 s₂ _ ε fun coalition st' s' => ?_
  unfold dkgReductionTopSetup
  rw [StateT.run_bind, run_liftTable_treePhase, bind_map_left]
  simp only [run_liftTable_liftSetup]
  rw [map_bind, simulateQ_bind, map_bind]
  refine prEvent_gameM_bind_le _ _ _ st' s' _ ε fun bottom st'' s'' => ?_
  simp only [simulateQ_map, StateT.run_map, WriterT.run_map, run_simulateQ_setupLeft,
    Functor.map_map]
  have hb := h ⟨x.1.publicKey, top, coalition⟩ bottom s''
  simp only [setupFlagsRun, StateT.run'_eq, Functor.map_map, simulateQ_map] at hb ⊢
  exact hb

/-- `accepts` of a flag of the game of the setup from a bound on the setup alone. -/
private theorem accepts_topSetupFlagsGame_le (D : Coalition C) (A : DkgForger HashSpec C E)
    (f : CoupleFlags → Bool) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ pub bottom cache, Pr{let b ← (simulateQ HashSpec.romImpl
      (f <$> setupFlagsRun aes D A pub bottom)).run' cache}[b = true] ≤ ENNReal.ofReal ε) :
    accepts (baseCache Th) (f <$> topSetupFlagsGame aes D A) ≤ ε := by
  rw [accepts_eq_prEvent]
  have hle := prEvent_topSetupFlagsGame_le aes (baseCache Th) D A f _ h
  calc _ ≤ (ENNReal.ofReal ε).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = ε := ENNReal.toReal_ofReal hε

/-- **Early-cell bound for emulated setup**. For each public input, choice of bottom trees and
cache, the probability that a designated cell already has a value is at most
`coupleEarlyError`. -/
def EarlyCellRunRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ pub bottom cache,
      Pr{let b ← (simulateQ HashSpec.romImpl
        ((fun fl => fl.early) <$> setupFlagsRun aes D A pub bottom)).run' cache}[b = true] ≤
        ENNReal.ofReal (coupleEarlyError D q)

/-- **Conflicting-write bound for emulated setup** on fixed public data, bottom trees and
cache. -/
def CellsCollideRunRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ pub bottom cache,
      Pr{let b ← (simulateQ HashSpec.romImpl
        ((fun fl => fl.collide) <$> setupFlagsRun aes D A pub bottom)).run' cache}[b = true] ≤
        ENNReal.ofReal (coupleCollideError D q)

/-- **Two-opening bound for emulated setup** across all headers an input can name. -/
def TwoOpeningsRunRareTargets : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ pub bottom cache,
      Pr{let b ← (simulateQ HashSpec.romImpl
        ((fun fl => fl.twoOpenings) <$> setupFlagsRun aes D A pub bottom)).run' cache}[b = true] ≤
        ENNReal.ofReal (coupleExtractTargetsError C q)

/-- A bound uniform in the public inputs, bottom trees and cache also bounds early cells in the
setup game. -/
theorem earlyCellSetupRare_of_run (h : EarlyCellRunRare aes circuits settings ceremonies (C := C) (E := E)) :
    EarlyCellSetupRare aes Th circuits settings ceremonies (C := C) (E := E) := fun D A q hq =>
  accepts_topSetupFlagsGame_le aes Th D A _ _
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) (h D A q hq)

/-- A bound uniform in the public inputs, bottom trees and cache also bounds conflicting writes
in the setup game. -/
theorem cellsCollideSetupRare_of_run
    (h : CellsCollideRunRare aes circuits settings ceremonies (C := C) (E := E)) :
    CellsCollideSetupRare aes Th circuits settings ceremonies (C := C) (E := E) := fun D A q hq =>
  accepts_topSetupFlagsGame_le aes Th D A _ _
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) (h D A q hq)

/-- The header-dependent two-opening bound for a setup run extends to the setup game. -/
theorem twoOpeningsSetupRareTargets_of_run
    (h : TwoOpeningsRunRareTargets aes circuits settings ceremonies (C := C) (E := E)) :
    TwoOpeningsSetupRareTargets aes Th circuits settings ceremonies (C := C) (E := E) :=
  fun D A q hq => accepts_topSetupFlagsGame_le aes Th D A _ _
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) (h D A q hq)

end Game

/-- Two programmed cells with one input and two values are the cells of two terms with one list
of parts, or the cells of two pairs with one list of parts. -/
private theorem cellsCollide_programCells {D : Coalition C} {publicParam : PublicParam}
    {corrupt : C.Party → Option (Tsig.Keys C)} {high : Seed} {view : C.Party → C.Party → Parts C}
    (h : CellsCollide (programCells D publicParam corrupt high view)) :
    let firstHonest := fun (S : Finset C.Party) =>
      (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD (firstParty C)
    let termParts := fun T : C.Term => (C.parties.filter (· ∈ C.holders T)).map fun k =>
      (view (firstHonest (C.holders T)) k).term T
    let pairParts := fun (i : C.Party) (p : C.Pair) =>
      [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]
    (∃ T T' : C.Term, T ≠ T' ∧ termParts T = termParts T') ∨
      ∃ (j i j' i' : C.Party) (hji : j ∈ D.1 ∧ i ∉ D.1) (hji' : j' ∈ D.1 ∧ i' ∉ D.1),
        (j, i) ≠ (j', i') ∧ pairParts i (C.pairOf i j fun e => hji.2 (e ▸ hji.1)) =
          pairParts i' (C.pairOf i' j' fun e => hji'.2 (e ▸ hji'.1)) := by
  intro firstHonest termParts pairParts
  obtain ⟨c, hc, c', hc', heq, hne⟩ := h
  simp only [programCells, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_flatMap,
    Option.map_eq_some_iff, Option.dite_none_right_eq_some, Option.some.injEq] at hc hc'
  rcases hc with rfl | ⟨T, -, j, hj, rfl⟩ | ⟨j, -, i, -, hji, rfl⟩ <;>
    rcases hc' with rfl | ⟨T', -, j', hj', rfl⟩ | ⟨j', -, i', -, hji', rfl⟩ <;>
    try first
      | exact absurd rfl hne
      | exact absurd (ThresholdLeanXmss.Dkg.SeedGeneration.deriveBytes_inj heq).1 (by decide)
  · refine .inl ⟨T, T', fun hT => ?_, (ThresholdLeanXmss.Dkg.SeedGeneration.deriveBytes_inj heq).2⟩
    subst hT
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    exact hne rfl
  · refine .inr ⟨j, i, j', i', hji, hji', fun hp => ?_, (ThresholdLeanXmss.Dkg.SeedGeneration.deriveBytes_inj heq).2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact hne rfl

/-- If the lists of parts of the pairs of `(j, i)` and of `(j', i')` are equal and each honest
entry of a view is the part of its operator, then the part of the honest `i` for `j` is the
part of `i'` for `j'`, or each of the two honest parts is the corrupt entry at its place in
the other list. -/
private theorem pairParts_collide_two {D : Coalition C} {view : C.Party → C.Party → Parts C}
    {parts : C.Party → Parts C} (hview : ∀ i j, j ∉ D.1 → view i j = parts j)
    {j i j' i' : C.Party} (hi : i ∉ D.1) (hi' : i' ∉ D.1) (hij : i ≠ j) (hij' : i' ≠ j')
    (heq : [(view i (C.pairOf i j hij).1.1).pair (C.pairOf i j hij).1.2,
        (view i (C.pairOf i j hij).1.2).pair (C.pairOf i j hij).1.1] =
      [(view i' (C.pairOf i' j' hij').1.1).pair (C.pairOf i' j' hij').1.2,
        (view i' (C.pairOf i' j' hij').1.2).pair (C.pairOf i' j' hij').1.1]) :
    (parts i).pair j = (parts i').pair j' ∨
      ((parts i).pair j = (view i' j').pair i' ∧ (parts i').pair j' = (view i j).pair i) := by
  unfold Committee.pairOf at heq
  split_ifs at heq <;> simp only [List.cons.injEq, and_true, hview i i hi, hview i' i' hi'] at heq
  · exact .inl heq.1
  · exact .inr ⟨heq.1, heq.2.symm⟩
  · exact .inr ⟨heq.2, heq.1.symm⟩
  · exact .inl heq.2

/-- If the lists of parts of two terms are equal and each honest entry of a view is the part of
its operator, then at each place with two honest holders the two fresh parts are equal, and
with no such place an honest part of each list is the corrupt entry at its place in the
other list. -/
private theorem termParts_eq_cases {D : Coalition C} {view : C.Party → C.Party → Parts C}
    {parts : C.Party → Parts C} (hview : ∀ i j, j ∉ D.1 → view i j = parts j) {h h' : C.Party}
    {T T' : C.Term}
    (heq : (C.parties.filter (· ∈ C.holders T)).map (fun k => (view h k).term T) =
      (C.parties.filter (· ∈ C.holders T')).map (fun k => (view h' k).term T')) :
    let L := C.parties.filter (· ∈ C.holders T)
    let L' := C.parties.filter (· ∈ C.holders T')
    (∀ m < C.t, L.getD m (firstParty C) ∉ D.1 → L'.getD m (firstParty C) ∉ D.1 →
      (parts (L.getD m (firstParty C))).term T = (parts (L'.getD m (firstParty C))).term T') ∧
    ((∀ m < C.t, L.getD m (firstParty C) ∈ D.1 ∨ L'.getD m (firstParty C) ∈ D.1) →
      ∃ m < C.t, ∃ m' < C.t, L.getD m (firstParty C) ∉ D.1 ∧ L'.getD m (firstParty C) ∈ D.1 ∧
        L'.getD m' (firstParty C) ∉ D.1 ∧ L.getD m' (firstParty C) ∈ D.1 ∧
        (parts (L.getD m (firstParty C))).term T = (view h' (L'.getD m (firstParty C))).term T' ∧
        (parts (L'.getD m' (firstParty C))).term T' = (view h (L.getD m' (firstParty C))).term T) := by
  intro L L'
  have hpos : ∀ m < C.t, (view h (L.getD m (firstParty C))).term T =
      (view h' (L'.getD m (firstParty C))).term T' := fun m hm => by
    have hmL : m < (C.parties.filter (· ∈ C.holders T)).length := (length_holderList T).symm ▸ hm
    have hmL' : m < (C.parties.filter (· ∈ C.holders T')).length :=
      (length_holderList T').symm ▸ hm
    have hget := congrArg (fun l => l[m]?) heq
    simp only [List.getElem?_map, List.getElem?_eq_getElem hmL, List.getElem?_eq_getElem hmL',
      Option.map_some, Option.some.injEq] at hget
    simp only [L, L', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmL,
      List.getElem?_eq_getElem hmL', Option.getD_some]
    exact hget
  have honest : ∀ (U : C.Term), ∃ m < C.t,
      (C.parties.filter (· ∈ C.holders U)).getD m (firstParty C) ∉ D.1 := fun U => by
    obtain ⟨k, hk, hkU⟩ := exists_honest_holder D U
    have hkL : k ∈ C.parties.filter (· ∈ C.holders U) :=
      List.mem_filter.2 ⟨by simp [Committee.parties], by simpa using hkU⟩
    have hidx := List.idxOf_lt_length_of_mem hkL
    refine ⟨_, (length_holderList U) ▸ hidx, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
      List.getElem_idxOf]
    exact hk
  refine ⟨fun m hm hL hL' => ?_, fun hnone => ?_⟩
  · have e := hpos m hm
    rwa [hview h _ hL, hview h' _ hL'] at e
  · obtain ⟨m, hm, hL⟩ := honest T
    obtain ⟨m', hm', hL'⟩ := honest T'
    have hc : L'.getD m (firstParty C) ∈ D.1 := (hnone m hm).resolve_left hL
    have hc' : L.getD m' (firstParty C) ∈ D.1 := (hnone m' hm').resolve_right hL'
    refine ⟨m, hm, m', hm', hL, hc, hL', hc', ?_, ?_⟩
    · rw [← hview h _ hL]
      exact hpos m hm
    · rw [← hview h' _ hL']
      exact (hpos m' hm').symm

/-- When honest views use the sampled parts, conflicting writes require matching term lists,
matching honest pair parts or cross-matches between honest parts and corrupt entries. -/
private theorem cellsCollide_programCells_honest {D : Coalition C} {publicParam : PublicParam}
    {corrupt : C.Party → Option (Tsig.Keys C)} {high : Seed} {view : C.Party → C.Party → Parts C}
    {parts : C.Party → Parts C} (hview : ∀ i j, j ∉ D.1 → view i j = parts j)
    (h : CellsCollide (programCells D publicParam corrupt high view)) :
    let firstHonest := fun (S : Finset C.Party) =>
      (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD (firstParty C)
    let termParts := fun T : C.Term => (C.parties.filter (· ∈ C.holders T)).map fun k =>
      (view (firstHonest (C.holders T)) k).term T
    (∃ T T' : C.Term, T ≠ T' ∧ termParts T = termParts T') ∨
      ∃ j i j' i' : C.Party, j ∈ D.1 ∧ i ∉ D.1 ∧ j' ∈ D.1 ∧ i' ∉ D.1 ∧ (j, i) ≠ (j', i') ∧
        ((parts i).pair j = (parts i').pair j' ∨
          ((parts i).pair j = (view i' j').pair i' ∧ (parts i').pair j' = (view i j).pair i)) := by
  intro firstHonest termParts
  have hslots := cellsCollide_programCells h
  dsimp only at hslots
  rcases hslots with hterm | ⟨j, i, j', i', hji, hji', hne, heq⟩
  · exact .inl hterm
  · exact .inr ⟨j, i, j', i', hji.1, hji.2, hji'.1, hji'.2, hne,
      pairParts_collide_two hview hji.2 hji'.2 _ _ heq⟩

/-- **A collision of fresh honest parts**. Two terms with a place of two honest holders whose
term parts are equal at each such place, or two pairs of the coalition with an honest
operator whose honest pair parts are equal. -/
def CollideHonest (D : Coalition C) (parts : C.Party → Parts C) : Prop :=
  (∃ T T' : C.Term, T ≠ T' ∧
    (∃ m < C.t, (C.parties.filter (· ∈ C.holders T)).getD m (firstParty C) ∉ D.1 ∧
      (C.parties.filter (· ∈ C.holders T')).getD m (firstParty C) ∉ D.1) ∧
    ∀ m < C.t, (C.parties.filter (· ∈ C.holders T)).getD m (firstParty C) ∉ D.1 →
      (C.parties.filter (· ∈ C.holders T')).getD m (firstParty C) ∉ D.1 →
        (parts ((C.parties.filter (· ∈ C.holders T)).getD m (firstParty C))).term T =
          (parts ((C.parties.filter (· ∈ C.holders T')).getD m (firstParty C))).term T') ∨
  ∃ j i j' i' : C.Party, j ∈ D.1 ∧ i ∉ D.1 ∧ j' ∈ D.1 ∧ i' ∉ D.1 ∧ (j, i) ≠ (j', i') ∧
    (parts i).pair j = (parts i').pair j'

/-- **Two fresh honest parts in corrupt entries**. Two terms with no place of two honest
holders, or two pairs, where a fresh honest part of each side is the corrupt entry at its
place on the other side. -/
def CollideGuess (D : Coalition C) (parts : C.Party → Parts C)
    (view : C.Party → C.Party → Parts C) : Prop :=
  (∃ T T' : C.Term, T ≠ T' ∧ ∃ m < C.t, ∃ m' < C.t,
    (C.parties.filter (· ∈ C.holders T)).getD m (firstParty C) ∉ D.1 ∧
    (C.parties.filter (· ∈ C.holders T')).getD m (firstParty C) ∈ D.1 ∧
    (C.parties.filter (· ∈ C.holders T')).getD m' (firstParty C) ∉ D.1 ∧
    (C.parties.filter (· ∈ C.holders T)).getD m' (firstParty C) ∈ D.1 ∧
    (parts ((C.parties.filter (· ∈ C.holders T)).getD m (firstParty C))).term T =
      (view ((C.parties.find? fun i => i ∈ C.holders T' ∧ i ∉ D.1).getD (firstParty C))
        ((C.parties.filter (· ∈ C.holders T')).getD m (firstParty C))).term T' ∧
    (parts ((C.parties.filter (· ∈ C.holders T')).getD m' (firstParty C))).term T' =
      (view ((C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1).getD (firstParty C))
        ((C.parties.filter (· ∈ C.holders T)).getD m' (firstParty C))).term T) ∨
  ∃ j i j' i' : C.Party, j ∈ D.1 ∧ i ∉ D.1 ∧ j' ∈ D.1 ∧ i' ∉ D.1 ∧ (j, i) ≠ (j', i') ∧
    (parts i).pair j = (view i' j').pair i' ∧ (parts i').pair j' = (view i j).pair i

/-- When honest views contain the sampled parts, conflicting writes require a collision of
honest parts or guesses of honest parts in corrupt entries. -/
private theorem cellsCollide_split {D : Coalition C} {publicParam : PublicParam}
    {corrupt : C.Party → Option (Tsig.Keys C)} {high : Seed} {view : C.Party → C.Party → Parts C}
    {parts : C.Party → Parts C} (hview : ∀ i j, j ∉ D.1 → view i j = parts j)
    (h : CellsCollide (programCells D publicParam corrupt high view)) :
    CollideHonest D parts ∨ CollideGuess D parts view := by
  have hcases := cellsCollide_programCells_honest hview h
  dsimp only at hcases
  rcases hcases with ⟨T, T', hT, heq⟩ | ⟨j, i, j', i', hj, hi, hj', hi', hne, hpair | hguess⟩
  · have hsplit := termParts_eq_cases hview heq
    dsimp only at hsplit
    by_cases hboth : ∃ m < C.t, (C.parties.filter (· ∈ C.holders T)).getD m (firstParty C) ∉ D.1 ∧
        (C.parties.filter (· ∈ C.holders T')).getD m (firstParty C) ∉ D.1
    · exact .inl (.inl ⟨T, T', hT, hboth, hsplit.1⟩)
    · refine .inr (.inl ⟨T, T', hT, hsplit.2 fun m hm => ?_⟩)
      by_contra hc
      exact hboth ⟨m, hm, not_or.1 hc⟩
  · exact .inl (.inr ⟨j, i, j', i', hj, hi, hj', hi', hne, hpair⟩)
  · exact .inr (.inr ⟨j, i, j', i', hj, hi, hj', hi', hne, hguess⟩)

/-- Seed generation records honest-part collisions and guesses in corrupt entries as separate
flags. -/
def seedGenEmulationSplit (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) :
    SetupM C (A.State × (C.Party → Option (Tsig.Keys C)) × Bool × Bool × Bool × Bool × Bool) := do
  let parts ← (byteWorld (C := C) aes).roles.honest
    (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps (byteWorld (C := C) aes).roles D fun i =>
    (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
  let (state, steps, sent) ← stepRound (byteWorld (C := C) aes).roles D A state steps
  let s ← get
  let view := fun (i j : C.Party) =>
    if j ∈ D.1 then readReveal .seedGen ((byteWorld (C := C) aes).extract s .seedGen
      (Msg.hashesOf (sent j i)) j i) i j else parts j
  let high ← (byteWorld (C := C) aes).roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
  let cells := programCells D publicParam corrupt (Tsig.lanes4 high) view
  modify (programKeys (byteWorld (C := C) aes) D publicParam corrupt (Tsig.lanes4 high) view)
  let (state, keys) ← executeRounds (byteWorld (C := C) aes).roles D A (setupRounds - 1) state steps
  let s' ← get
  pure (state, keys, decide (TwoOpenings C s'.log), decide (EarlyCell s cells),
    decide (CellsCollide cells), decide (CollideHonest D parts), decide (CollideGuess D parts view))

private theorem seedGenEmulationSplit_map (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) :
    (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1,
        r.2.2.2.2.1 && (r.2.2.2.2.2.1 || r.2.2.2.2.2.2))) <$>
        seedGenEmulationSplit aes D publicParam corrupt A state =
      seedGenEmulationFlags aes D publicParam corrupt A state := by
  unfold seedGenEmulationSplit seedGenEmulationFlags
  simp only [map_bind, map_pure]
  refine bind_congr fun parts => bind_congr fun steps => bind_congr fun r => bind_congr fun s =>
    bind_congr fun high => bind_congr fun _ => bind_congr fun r' => bind_congr fun s' => ?_
  have key : ∀ b c : Bool, (b = true → c = true) → (b && c) = b := by decide
  refine congrArg pure (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
  refine key _ _ fun hcc => ?_
  simp only [decide_eq_true_eq, Bool.or_eq_true] at hcc ⊢
  exact cellsCollide_split (fun i j hj => by simp [hj]) hcc

/-- `forgerSetupTopFlags` with the flags of `seedGenEmulationSplit`. -/
def forgerSetupTopSplit (aes : Aes) (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (pub : TopPublic C) (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    SetupM C ((Dealt C × (C.Term → Seed) × (C.Party → Option (Tsig.Keys C)) ×
      CeremonyState C A.State Unit) × Bool × Bool × Bool × Bool × Bool) := do
  let data : Dealt C := ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let (state, keys, flags) ← seedGenEmulationSplit aes D pub.publicKey.publicParam pub.coalition A
    state
  let (state, ok) ← voteRound (byteWorld (C := C) aes).roles D A state fun i =>
    (keys i).map fun _ => ((byteWorld (C := C) aes).emulatedHash D).voteSeed pub.publicKey.publicParam
  let held := committed ok keys
  pure ((data, gameSeeds D held, held, ceremonySeedState D state keys ok ()), flags)

/-- Combining the detailed collision flags recovers the original setup flags. -/
theorem forgerSetupTopSplit_map (aes : Aes) (D : Coalition C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1 && (r.2.2.2.2.1 || r.2.2.2.2.2))) <$>
        forgerSetupTopSplit aes D A pub bottom =
      forgerSetupTopFlags aes D A pub bottom := by
  unfold forgerSetupTopSplit forgerSetupTopFlags
  simp only [map_bind, map_pure]
  refine bind_congr fun state => ?_
  rw [← seedGenEmulationSplit_map, bind_map_left]

/-- Matching a fresh part from a different term costs one guess of a uniform seed. -/
theorem prEvent_termPart_eq_le {k k' : C.Party} {T T' : C.Term} (hT : T ≠ T') :
    Pr{let own ← allParts (C := C)}[(own k).term T = (own k').term T'] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  prEvent_allParts_set_eq_le k (fun c v => setTermPart c T v) (sampleParts_setTerm T)
    (fun c => c.term T) (fun c v => by simp [setTermPart]) (fun own => (own k').term T')
    fun own v => term_update_setTermPart own k k' (Ne.symm hT) v

section Split

variable (aes : Aes) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **The flags of `forgerSetupTopSplit` on the setup alone**, from an empty table. -/
def setupSplitRun (D : Coalition C) (A : DkgForger HashSpec C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool × Bool × Bool) :=
  Prod.snd <$> (forgerSetupTopSplit aes D (liftNet A.net) pub bottom).run' ⟨∅, ∅, ∅, [], []⟩

private theorem collide_setupFlagsRun (D : Coalition C) (A : DkgForger HashSpec C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    (fun fl => fl.collide) <$> setupFlagsRun aes D A pub bottom =
      (fun f => f.2.2.1 && (f.2.2.2.1 || f.2.2.2.2)) <$> setupSplitRun aes D A pub bottom := by
  unfold setupFlagsRun setupSplitRun
  rw [← forgerSetupTopSplit_map]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
  rfl

private theorem prEvent_and_or_le {α : Type} (mx : ProbComp α) (c h g : α → Bool) :
    Pr{let a ← mx}[(c a && (h a || g a)) = true] ≤
      Pr{let a ← mx}[h a = true] + Pr{let a ← mx}[g a = true] :=
  (prEvent_mono _ _ (fun a => h a = true ∨ g a = true) fun a ha => by simp_all).trans
    (prEvent_or_le _ _ _)

/-- The event of `CellsCollideRunRare` is at most a collision of fresh honest parts plus two fresh
honest parts in corrupt entries, on `setupSplitRun`. -/
private theorem prEvent_collide_le_split (D : Coalition C) (A : DkgForger HashSpec C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest))
    (cache : HashSpec.QueryCache) :
    Pr{let b ← (simulateQ HashSpec.romImpl
        ((fun fl => fl.collide) <$> setupFlagsRun aes D A pub bottom)).run' cache}[b = true] ≤
      Pr{let b ← (simulateQ HashSpec.romImpl
        ((fun f => f.2.2.2.1) <$> setupSplitRun aes D A pub bottom)).run' cache}[b = true] +
      Pr{let b ← (simulateQ HashSpec.romImpl
        ((fun f => f.2.2.2.2) <$> setupSplitRun aes D A pub bottom)).run' cache}[b = true] := by
  rw [collide_setupFlagsRun]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  exact prEvent_and_or_le (α := (Bool × Bool × Bool × Bool × Bool) × HashSpec.QueryCache) _
    (fun a => a.1.2.2.1) (fun a => a.1.2.2.2.1) (fun a => a.1.2.2.2.2)

variable (C) in
/-- The bound charges one match of fresh honest parts per unordered pair of term cells or pair
cells. -/
def collideHonestError : ℝ := ((termCount C ^ 2 + C.n ^ 4 : ℕ) : ℝ) / 2 ^ 257

/-- The portion of `coupleCollideError` allocated to guesses in corrupt entries. -/
def collideGuessError (D : Coalition C) (q : ℕ) : ℝ :=
  ((1 + 2 * termCount C * (1 + C.n ^ 2) + 2 * C.n ^ 2 + 2 * q * D.1.card : ℕ) : ℝ) / 2 ^ 257

private theorem collideErrors_eq (D : Coalition C) (q : ℕ) :
    collideHonestError C + collideGuessError D q = coupleCollideError D q := by
  unfold collideHonestError collideGuessError coupleCollideError
  rw [← add_div]
  congr 1
  push_cast
  ring

/-- **A collision of fresh honest parts on the setup alone**. For each public data, bottom
trees and cache, `CollideHonest` holds on `setupSplitRun` with probability at most
`collideHonestError`. -/
def CollideHonestRunRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) pub bottom cache,
    Pr{let b ← (simulateQ HashSpec.romImpl
      ((fun f => f.2.2.2.1) <$> setupSplitRun aes D A pub bottom)).run' cache}[b = true] ≤
      ENNReal.ofReal (collideHonestError C)

/-- **Two fresh honest parts in corrupt entries on the setup alone**. For each public data,
bottom trees and cache, `CollideGuess` holds on `setupSplitRun` with probability at most
`collideGuessError`. -/
def CollideGuessRunRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ pub bottom cache,
      Pr{let b ← (simulateQ HashSpec.romImpl
        ((fun f => f.2.2.2.2) <$> setupSplitRun aes D A pub bottom)).run' cache}[b = true] ≤
        ENNReal.ofReal (collideGuessError D q)

/-- The honest-part collision bound and the bound for guesses in corrupt entries together bound
conflicting writes. -/
theorem cellsCollideRunRare_of_split (h1 : CollideHonestRunRare aes (C := C) (E := E))
    (h2 : CollideGuessRunRare aes circuits settings ceremonies (C := C) (E := E)) :
    CellsCollideRunRare aes circuits settings ceremonies (C := C) (E := E) :=
  fun D A q hq pub bottom cache => by
    refine (prEvent_collide_le_split aes D A pub bottom cache).trans ?_
    rw [← collideErrors_eq, ENNReal.ofReal_add (by unfold collideHonestError; positivity)
      (by unfold collideGuessError; positivity)]
    exact add_le_add (h1 D A pub bottom cache) (h2 D A q hq pub bottom cache)

end Split

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

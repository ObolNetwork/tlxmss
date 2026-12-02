module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.DistinguisherBudgetWalk
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.DistinguisherBudget
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MapMonad
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ProgramFacts

/-!
# The tree of the staged hop, the left side

The left side of a first build of bottom tree `b` is `Tsig.bottomTree (hashD C)` in the ideal
experiment over `deferredSource`. Under the answers it samples one pad slice and is fixed by it.
From a state with the slice of tree `b`, each query of the build is a read of the state, so the
build is the build over a fixed hash `keyHash` (`bottomTree_filled`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedTreeProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedCoupling
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point BottomTree)

variable {C : Committee}

-- Unfolding the tree height would build the whole tree when a bound is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## Runs under the answers with no record -/

/-- The answers of the common completion with no record. -/
def answersPure (answers : Answers) : QueryImpl (unifSpec + HashSpec) ProbComp
  | .inl n => (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr input => pure (Id.run (answers input))

/-- The values of a run under the answers from an agreeing record are a run with no record. -/
theorem fst_answersRun (answers : Answers) {α : Type} (oa : RomComp α) (c : Cache) (hc : c.AgreesWithFn answers) :
    Prod.fst <$> answersRun answers oa c = simulateQ (answersPure answers) oa := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => simp [answersRun]
  | query_bind t k ih =>
    simp only [answersRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind] at ih ⊢
    rcases t with n | input
    · rw [answersImpl_coin_run]
      simp only [bind_map_left]
      exact bind_congr fun u => ih u c hc
    · obtain ⟨next, hrun, hnext, -, -⟩ := answersImpl_hash_run answers input c hc
      rw [hrun, pure_bind]
      exact ih _ next hnext

/-- A program with no coin has its value under the fixed oracle. -/
theorem answersPure_noCoin (answers : Answers) {α : Type} (oa : RomComp α)
    (h : IsQueryBoundP oa (fun t => t.isLeft) 0) :
    simulateQ (answersPure answers) oa = pure (simulateQ (answersId answers) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with n | input
    · exact absurd h.1 (by simp)
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at h
      rw [show answersPure answers (.inr input) = pure (Id.run (answers input)) from rfl, pure_bind,
        ih _ (h.2 _)]
      rfl

/-- The ideal experiment over `deferredSource` under the answers, with no record. -/
def idealPure (answers : Answers) :
    QueryImpl (DistinguisherSpec C) (StateT (Log C × DeferredState × SimulatorState C) ProbComp) :=
  fun t => StateT.mk fun st => simulateQ (answersPure answers) (idealStepOver deferredSource st t)

/-- The values of the left side, with no record. -/
theorem leftRun_values (answers : Answers) {α : Type} (m : MonitorM C α) (s : LeftWorld C)
    (hs : s.cache.AgreesWithFn answers) :
    (fun z => (z.1, z.2.monitor, z.2.ideal)) <$> leftRun answers m s =
      (fun z => (z.1.1, z.1.2, z.2)) <$> (simulateQ (idealPure answers) (m.run s.monitor)).run s.ideal := by
  have h := fst_answersRun answers ((simulateQ idealImpl (m.run s.monitor)).run s.ideal) s.cache hs
  rw [simulateQ_StateT_compose idealImpl (answersPure answers) (idealPure answers) (fun _ _ => rfl)] at h
  rw [← h, leftRun, Functor.map_map, Functor.map_map]

/-! ## A run that only reads the state -/

/-- If each query that the program can make leaves the state and has the answer of a fixed oracle,
the run only reads the state, and it is the program under that oracle. -/
theorem run_reader {ι : Type} {spec : OracleSpec ι} {S : Type} (impl : QueryImpl spec (StateT S ProbComp))
    (p : ι → Prop) [DecidablePred p] (key : QueryImpl spec Id) (s : S)
    (h : ∀ t, ¬p t → (impl t).run s = pure (key t, s)) {α : Type} (oa : OracleComp spec α)
    (hoa : IsQueryBoundP oa p 0) : (simulateQ impl oa).run s = pure (simulateQ key oa, s) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : ¬p t := by simpa using hoa.1
    have hk : ∀ u, IsQueryBoundP (k u) p 0 := fun u => by simpa [ht] using hoa.2 u
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, h t ht, pure_bind, ih _ (hk _)]
    rfl

/-! ## The queries of a build of bottom tree `b` -/

/-- The queries that a build of bottom tree `b` never makes, namely a coin, a tagged hash call, a
share, a corruption, and a read at position 1 or 2 of a chain of another bottom tree. -/
def Avoided (b : Fin (2 ^ LAYER_HEIGHT)) : (DistinguisherSpec C).Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr input) => Tagged input
  | .inr (.value (.chain .bottom e _ mu)) => 0 < mu.val ∧ mu.val ≤ 2 ∧ Tsig.treeOf e ≠ b
  | .inr (.value _) => False
  | .inr (.corrupt _) => True
  | .inr (.eval ..) => True

instance (b : Fin (2 ^ LAYER_HEIGHT)) : DecidablePred (Avoided (C := C) b) := fun _ => Classical.dec _

theorem treeOf_bottomKey (b k : Fin (2 ^ LAYER_HEIGHT)) : Tsig.treeOf (Tsig.bottomKey b k) = b := by
  have hb := b.isLt
  have hk := k.isLt
  have hsize : 2 ^ LAYER_HEIGHT * b.val + k.val < UInt32.size := by
    simp only [LAYER_HEIGHT, UInt32.size] at *
    omega
  apply Fin.ext
  simp only [Tsig.treeOf, Tsig.bottomKey, UInt32.toNat_ofNat_of_lt' hsize]
  simp only [LAYER_HEIGHT] at *
  omega

theorem lanes_avoids (b : Fin (2 ^ LAYER_HEIGHT)) (input : Array UInt64) (h : input[3]? = some 0) :
    IsQueryBoundP ((hashD C).lanes input) (Avoided b) 0 := by
  simp only [hashD, lanesRom, HashSig.queryLanes, HashSig.oracleHash, _root_.liftM_map, isQueryBoundP_map_iff]
  change IsQueryBoundP (liftM (OracleSpec.query (spec := DistinguisherSpec C) (.inl (.inr (Hash.Keccak.lanesBytes input)))) :
    OracleComp (DistinguisherSpec C) _) _ 0
  rw [isQueryBoundP_query_iff]
  exact fun htag => absurd htag (DistinguisherBudget.untagged_lanes input h)

theorem F_avoids {b : Fin (2 ^ LAYER_HEIGHT)} (x : Point) (hx : ¬Avoided (C := C) b (.inr (.value x))) :
    IsQueryBoundP (Tsig.F (hashD C) (valueSeeds C) x) (Avoided b) 0 := by
  rw [F_hashD]
  exact (isQueryBoundP_query_iff (spec := DistinguisherSpec C) _ (.inr (.value x)) 0).2 fun h => absurd h hx

theorem thresholdPrf_avoids (b : Fin (2 ^ LAYER_HEIGHT)) (publicParam : PublicParam) (a : Address)
    (suffix : Array UInt64) :
    IsQueryBoundP (Tsig.thresholdPrf (hashD C) (valueSeeds C) publicParam a suffix) (Avoided b) 0 := by
  cases a with
  | prf layer e j =>
      exact isQueryBoundP_bind_zero _ _ (F_avoids _ (by cases layer <;> simp [Avoided])) fun _ =>
        isQueryBoundP_bind_zero _ _ (F_avoids _ (by cases layer <;> simp [Avoided])) fun _ =>
          isQueryBoundP_pure _ _ _
  | rnd layer e =>
      exact isQueryBoundP_bind_zero _ _ (F_avoids _ (by simp [Avoided])) fun _ =>
        lanes_avoids b _ (DistinguisherBudget.lane3_thInput _ _ _)
  | _ => exact isQueryBoundP_pure _ _ _

theorem chainRow_avoids (b k : Fin (2 ^ LAYER_HEIGHT)) (publicParam : PublicParam) (i : Fin V) :
    IsQueryBoundP (Tsig.chainRow (hashD C) publicParam (valueSeeds C) (Tsig.bottomKey b k) i) (Avoided b) 0 := by
  have hx : ∀ mu, ¬Avoided (C := C) b (.inr (.value (.chain .bottom (Tsig.bottomKey b k) i mu))) := fun mu => by
    simp [Avoided, treeOf_bottomKey]
  have hth := fun address payload => DistinguisherBudget.th_zero (Avoided (C := C) b) (lanes_avoids b) publicParam
    address payload
  exact isQueryBoundP_bind_zero _ _ (F_avoids _ (hx _)) fun _ =>
    isQueryBoundP_bind_zero _ _ (F_avoids _ (hx _)) fun _ =>
      isQueryBoundP_bind_zero _ _ (F_avoids _ (hx _)) fun _ =>
        isQueryBoundP_bind_zero _ _ (hth _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (hth _ _) fun _ =>
            isQueryBoundP_bind_zero _ _ (hth _ _) fun _ => isQueryBoundP_pure _ _ _

/-- A build of bottom tree `b` makes no avoided query. -/
theorem bottomTree_avoids (publicParam : PublicParam) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    IsQueryBoundP (Tsig.bottomTree (hashD C) publicParam (valueSeeds C) top b) (Avoided b) 0 := by
  have hl := lanes_avoids (C := C) b
  unfold Tsig.bottomTree
  refine isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => chainRow_avoids b _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        isQueryBoundP_bind_zero _ _ (F_avoids _ (by simp [Avoided])) fun _ =>
          DistinguisherBudget.commitment_zero _ hl _ _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (DistinguisherBudget.treeRoot_zero _ hl _ _ _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (DistinguisherBudget.otsSign_zero _ hl (thresholdPrf_avoids b) _ _ _ _)
            fun r => ?_
  rcases r with _ | ⟨randomizer, chainValues⟩
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (DistinguisherBudget.treePath_zero _ hl _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (DistinguisherBudget.layerRoot_zero _ hl _ _ _ _ _) fun _ => ?_
    split <;> exact isQueryBoundP_pure _ _ _

/-! ## The reads of the state -/

/-- The state of the ideal experiment. -/
abbrev IdealState (C : Committee) := Log C × DeferredState × SimulatorState C

/-- The state with the slice `g` at bottom tree `b`. -/
def withSlice (b : Fin (2 ^ LAYER_HEIGHT)) (g : PadSlice) (st : IdealState C) : IdealState C :=
  (st.1, { st.2.1 with rows := Function.update st.2.1.rows b (some g) }, st.2.2)

/-- The fixed oracle of a build. The hash is the answers, and `f` is `rowRead` from the key, the
rest and the rows of the slice `g`. -/
def keyImpl (answers : Answers) (g : PadSlice) (table : DeferredState) : QueryImpl (DistinguisherSpec C) Id
  | .inl t => answersId answers t
  | .inr (.value x) => simulateQ (answersId answers) (rowRead ⟨table.key, padRows g, table.rest⟩ x)
  | .inr (.corrupt _) => (none : Option (OperatorKeys C))
  | .inr (.eval ..) => (none : Option Digest)

theorem agrees_empty (answers : Answers) : (∅ : Cache).AgreesWithFn answers := fun _ _ ht => by simp at ht

theorem answersPure_liftM (answers : Answers) {α : Type} (pc : ProbComp α) :
    simulateQ (answersPure answers) (liftM pc : RomComp α) = pc := by
  rw [← fst_answersRun answers _ ∅ (agrees_empty answers), answersRun, answersImpl, roSim.run_liftM, Functor.map_map]
  exact id_map pc

theorem rowRead_value (answers : Answers) (st : RowState) (x : Point) :
    simulateQ (answersPure answers) (rowRead st x) = pure (simulateQ (answersId answers) (rowRead st x)) :=
  answersPure_noCoin answers _ (rowRead_noCoin st x)

/-- A query of a build from a state with the slice of tree `b` leaves the state and has the
answer of the fixed oracle. -/
theorem idealPure_reader (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) (g : PadSlice) (st : IdealState C)
    (t : (DistinguisherSpec C).Domain)
    (hst : ∀ e i mu, t = .inr (.value (.chain .bottom e i mu)) → 0 < mu.val → mu.val ≤ 2 → Tsig.treeOf e = b →
      st.2.1.rows b = some g)
    (ht : ¬Avoided b t) :
    (idealPure answers t).run st = pure (keyImpl answers g st.2.1 t, st) := by
  rcases t with (n | input) | (i | ⟨i, J, x, ec⟩ | x)
  · exact absurd trivial ht
  · have hu : ¬Tagged input := ht
    simp only [idealPure, StateT.run_mk, idealStepOver, hu, ite_false]
    rfl
  · exact absurd trivial ht
  · exact absurd trivial ht
  · obtain ⟨log, ⟨key, rows, rest⟩, sim⟩ := st
    have hzero : ∀ y, (∀ e i mu, y = .chain .bottom e i mu → ¬(0 < mu.val ∧ mu.val ≤ 2)) →
        rowRead ⟨key, fun _ => 0, rest⟩ y = rowRead ⟨key, padRows g, rest⟩ y := fun y hy =>
      RunCommon.rowRead_congr key rest y fun e i mu _ hxy h1 h2 => absurd ⟨h1, h2⟩ (hy e i mu hxy)
    rcases x with ⟨_ | _, e, i, mu⟩ | ⟨layer, e⟩
    · simp only [idealPure, StateT.run_mk, idealStepOver, deferredSource, deferredRead, StateT.run_bind,
        StateT.run_get, pure_bind]
      split_ifs with hmu
      · have he : Tsig.treeOf e = b := by
          by_contra hne
          exact ht ⟨hmu.1, hmu.2, hne⟩
        have hrows := hst e i mu rfl hmu.1 hmu.2 he
        simp only at hrows
        subst he
        simp only [hrows, RunCommon.run_liftM, simulateQ_bind, simulateQ_map, simulateQ_pure, rowRead_value,
          map_pure, pure_bind]
        rfl
      · rw [hzero _ fun e' i' mu' h => by cases h; exact hmu]
        simp only [RunCommon.run_liftM, simulateQ_bind, simulateQ_map, simulateQ_pure, rowRead_value,
          map_pure, pure_bind]
        rfl
    · simp only [idealPure, StateT.run_mk, idealStepOver, deferredSource, deferredRead, StateT.run_bind,
        StateT.run_get, pure_bind]
      rw [hzero _ fun e' i' mu' h => by cases h]
      simp only [RunCommon.run_liftM, simulateQ_bind, simulateQ_map, simulateQ_pure, rowRead_value, map_pure,
        pure_bind]
      rfl
    · simp only [idealPure, StateT.run_mk, idealStepOver, deferredSource, deferredRead, StateT.run_bind,
        StateT.run_get, pure_bind]
      rw [hzero _ fun e' i' mu' h => by cases h]
      simp only [RunCommon.run_liftM, simulateQ_bind, simulateQ_map, simulateQ_pure, rowRead_value, map_pure,
        pure_bind]
      rfl

/-! ## The first read samples the slice -/

theorem keyImpl_withSlice (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) (g g' : PadSlice) (st : IdealState C) :
    keyImpl (C := C) answers g (withSlice b g' st).2.1 = keyImpl answers g st.2.1 := rfl

theorem withSlice_rows (b : Fin (2 ^ LAYER_HEIGHT)) (g : PadSlice) (st : IdealState C) :
    (withSlice b g st).2.1.rows b = some g := by
  simp [withSlice]

/-- A program whose run from `st` samples the slice of tree `b` first. -/
def Draws (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) {α : Type} (oa : OracleComp (DistinguisherSpec C) α)
    (st : IdealState C) : Prop :=
  (simulateQ (idealPure answers) oa).run st =
    $ᵗ PadSlice >>= fun g => (simulateQ (idealPure answers) oa).run (withSlice b g st)

theorem Draws.bind {answers : Answers} {b : Fin (2 ^ LAYER_HEIGHT)} {α β : Type}
    {oa : OracleComp (DistinguisherSpec C) α} {st : IdealState C} (h : Draws answers b oa st)
    (f : α → OracleComp (DistinguisherSpec C) β) : Draws answers b (oa >>= f) st := by
  unfold Draws at h ⊢
  simp only [simulateQ_bind, StateT.run_bind, h, bind_assoc]

/-- A read that the slice does not change, then a program that samples. -/
theorem Draws.read {answers : Answers} {b : Fin (2 ^ LAYER_HEIGHT)} {α : Type} {st : IdealState C}
    (x : Point) (v : (DistinguisherSpec C).Range (.inr (.value x)))
    (h₀ : (idealPure answers (.inr (.value x))).run st = pure (v, st))
    (h₁ : ∀ g, (idealPure answers (.inr (.value x))).run (withSlice b g st) = pure (v, withSlice b g st))
    {k : (DistinguisherSpec C).Range (.inr (.value x)) → OracleComp (DistinguisherSpec C) α}
    (hk : Draws answers b (k v) st) :
    Draws answers b (askB (.value x) >>= k) st := by
  unfold Draws at hk ⊢
  rw [askB, simulateQ_bind, StateT.run_bind, simulateQ_spec_query, h₀, pure_bind, hk]
  simp only [StateT.run_bind]
  refine bind_congr fun g => ?_
  rw [h₁, pure_bind]

/-- The first read of position 1 or 2 in tree `b` samples its slice. -/
theorem draws_fresh (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) (st : IdealState C) (hst : st.2.1.rows b = none)
    (e : UInt32) (i : Fin V) (mu : Fin CHAIN_LENGTH) (he : Tsig.treeOf e = b) (hmu : 0 < mu.val ∧ mu.val ≤ 2) :
    Draws answers b (askB (C := C) (.value (.chain .bottom e i mu))) st := by
  have hfill : ∀ g, (idealPure answers (.inr (.value (.chain .bottom e i mu)))).run (withSlice b g st) =
      pure (keyImpl answers g st.2.1 (.inr (.value (.chain .bottom e i mu))), withSlice b g st) := fun g =>
    idealPure_reader answers b g _ _ (fun _ _ _ _ _ _ _ => withSlice_rows b g st) fun h => by
      simp only [Avoided, he] at h
      exact h.2.2 rfl
  unfold Draws
  simp only [askB, simulateQ_spec_query, hfill]
  obtain ⟨log, ⟨key, rows, rest⟩, sim⟩ := st
  simp only at hst
  subst he
  simp only [idealPure, StateT.run_mk, idealStepOver, deferredSource, deferredRead, StateT.run_bind,
    StateT.run_get, pure_bind, hmu, and_self, ite_true, hst, RunCommon.run_liftM, StateT.run_set, simulateQ_bind,
    simulateQ_map, simulateQ_pure, answersPure_liftM, rowRead_value, map_pure, bind_map_left, pure_bind,
    bind_assoc]
  rfl

theorem draws_ofFnInOrder {answers : Answers} {b : Fin (2 ^ LAYER_HEIGHT)} {β : Type} {st : IdealState C}
    {n : ℕ} (hn : 0 < n) (f : Fin n → OracleComp (DistinguisherSpec C) β) (h : Draws answers b (f ⟨0, hn⟩) st) :
    Draws answers b (HashSig.ofFnInOrder n f) st := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [HashSig.ofFnInOrder_succ]
  exact h.bind _

/-- A read at position 0 of a bottom chain is the start of the key, from each state. -/
theorem idealPure_start (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) (g : PadSlice) (st : IdealState C)
    (e : UInt32) (i : Fin V) :
    (idealPure answers (.inr (.value (.chain .bottom e i ⟨0, by decide⟩)))).run st =
      pure (keyImpl answers g st.2.1 (.inr (.value (.chain .bottom e i ⟨0, by decide⟩))), st) :=
  idealPure_reader answers b g st _ (fun _ _ _ h h1 _ _ => by cases h; exact absurd h1 (by decide))
    (by simp [Avoided])

theorem draws_chainRow (answers : Answers) (b k : Fin (2 ^ LAYER_HEIGHT)) (st : IdealState C)
    (hst : st.2.1.rows b = none) (publicParam : PublicParam) (i : Fin V) :
    Draws answers b (Tsig.chainRow (hashD C) publicParam (valueSeeds C) (Tsig.bottomKey b k) i) st := by
  unfold Tsig.chainRow
  simp only [F_hashD]
  refine Draws.read _ _ (idealPure_start answers b 0 st _ i) (fun g => ?_) ?_
  · rw [idealPure_start answers b g, keyImpl_withSlice]
    rfl
  · exact (draws_fresh answers b st hst _ i ⟨1, by decide⟩ (treeOf_bottomKey b k) (by decide)).bind _

/-- A first build of bottom tree `b` samples its slice first. -/
theorem draws_bottomTree (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) (st : IdealState C)
    (hst : st.2.1.rows b = none) (publicParam : PublicParam) (top : Tsig.TopTree) :
    Draws answers b (Tsig.bottomTree (hashD C) publicParam (valueSeeds C) top b) st := by
  unfold Tsig.bottomTree
  refine Draws.bind (draws_ofFnInOrder (Nat.two_pow_pos _) _ (draws_ofFnInOrder (by decide) _ ?_)) _
  exact draws_chainRow answers b _ st hst publicParam _

/-- The left side of a first build, with no record, samples the slice of tree `b`. Its result is
the build under the fixed oracle of that slice. -/
theorem bottomTree_fresh (answers : Answers) (b : Fin (2 ^ LAYER_HEIGHT)) (st : IdealState C)
    (hst : st.2.1.rows b = none) (publicParam : PublicParam) (top : Tsig.TopTree) :
    (simulateQ (idealPure answers) (Tsig.bottomTree (hashD C) publicParam (valueSeeds C) top b)).run st =
      (fun g => (simulateQ (keyImpl answers g st.2.1) (Tsig.bottomTree (hashD C) publicParam (valueSeeds C) top b),
        withSlice b g st)) <$> ($ᵗ PadSlice) := by
  rw [draws_bottomTree answers b st hst publicParam top, map_eq_bind_pure_comp]
  refine bind_congr fun g => ?_
  rw [run_reader (idealPure answers) (Avoided b) (keyImpl answers g (withSlice b g st).2.1) (withSlice b g st)
    (fun t ht => idealPure_reader answers b g _ t (fun _ _ _ _ _ _ _ => withSlice_rows b g st) ht) _
    (bottomTree_avoids publicParam top b)]
  rfl

end ThresholdLeanXmss.Reduction.StagedTreeProof

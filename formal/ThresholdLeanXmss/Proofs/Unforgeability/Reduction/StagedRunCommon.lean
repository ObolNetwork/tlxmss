module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingStateLift
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.DistinguisherBudget

/-!
# The common laws of the runs of the staged hop

The handler files of the staged hop use these laws. No handler file imports the file of another
handler. The laws are on the runs of `leftRun`, `rightRun` and `answersRun`, the left reads of the
threshold-PRF experiment, the requests of `R`, the operator logs, relational maps and rows.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput)
open LeanXmssStaged (PublicKeyA IdealKey RequestA answerA schemeA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The run laws of the state parts -/

theorem leftRun_get (answers : Answers) (s : LeftWorld C) :
    leftRun answers (get : MonitorM C (MonitorState C)) s = pure (s.monitor, s) := by
  simp [leftRun, answersRun]

theorem leftRun_modify (answers : Answers) (f : MonitorState C → MonitorState C) (s : LeftWorld C) :
    leftRun answers (modify f : MonitorM C Unit) s = pure ((), { s with monitor := f s.monitor }) := by
  simp [leftRun, answersRun]

theorem leftRun_liftM (answers : Answers) {β : Type} (oa : OracleComp (DistinguisherSpec C) β) (s : LeftWorld C) :
    leftRun answers (liftM oa : MonitorM C β) s =
      (fun z => (z.1.1, { s with ideal := z.1.2, cache := z.2 })) <$>
        answersRun answers ((simulateQ idealImpl oa).run s.ideal) s.cache := by
  simp [leftRun, answersRun]

theorem leftRun_map (answers : Answers) {α β : Type} (f : α → β) (m : MonitorM C α) (s : LeftWorld C) :
    leftRun answers (f <$> m) s = (fun z => (f z.1, z.2)) <$> leftRun answers m s := by
  rw [map_eq_bind_pure_comp, leftRun_bind]
  simp [leftRun_pure, map_eq_bind_pure_comp]

theorem rightRun_get (answers : Answers) (w : StagedRun.World C) :
    rightRun answers (get : RM C (RState C)) w = pure (w.r, w) := by
  simp [rightRun, answersRun]

theorem rightRun_modify (answers : Answers) (g : RState C → RState C) (w : StagedRun.World C) :
    rightRun answers (modify g : RM C Unit) w = pure ((), { w with r := g w.r }) := by
  simp [rightRun, answersRun]

theorem rightRun_map (answers : Answers) {α β : Type} (f : α → β) (m : RM C α) (w : StagedRun.World C) :
    rightRun answers (f <$> m) w = (fun z => (f z.1, z.2)) <$> rightRun answers m w := by
  rw [map_eq_bind_pure_comp, rightRun_bind]
  simp [rightRun_pure, map_eq_bind_pure_comp]

/-! ## Runs under the answers -/

theorem answersRun_pure (answers : Answers) {α : Type} (a : α) (cache : HashSpec.QueryCache) :
    answersRun answers (pure a : RomComp α) cache = pure (a, cache) := by
  simp [answersRun]

theorem answersRun_bind (answers : Answers) {α β : Type} (oa : RomComp α) (f : α → RomComp β)
    (cache : HashSpec.QueryCache) :
    answersRun answers (oa >>= f) cache = answersRun answers oa cache >>= fun z => answersRun answers (f z.1) z.2 := by
  simp only [answersRun, simulateQ_bind, StateT.run_bind]

theorem answersRun_map (answers : Answers) {α β : Type} (f : α → β) (oa : RomComp α) (cache : HashSpec.QueryCache) :
    answersRun answers (f <$> oa) cache = (fun z => (f z.1, z.2)) <$> answersRun answers oa cache := by
  simp only [answersRun, simulateQ_map, StateT.run_map]

/-- A lifted computation with coins only under the answers keeps the record. -/
theorem answersRun_liftProb (answers : Answers) {α : Type} (oa : ProbComp α) (cache : HashSpec.QueryCache) :
    answersRun answers (liftM oa : RomComp α) cache = (fun x => (x, cache)) <$> oa :=
  roSim.run_liftM _ oa cache

/-- A computation of hash calls under the answers gives its value under the answers, and the record
after it agrees with the answers. -/
theorem answersRun_hash (answers : Answers) {β : Type} (oa : OracleComp HashSpec β) (cache : HashSpec.QueryCache)
    (hcache : cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache, answersRun answers (liftM oa : RomComp β) cache =
      pure (evalWithAnswerFn answers oa, next) ∧ next.AgreesWithFn answers := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => exact ⟨cache, by simp [answersRun], hcache⟩
  | query_bind t k ih =>
    obtain ⟨next, hrun, hnext, -⟩ := answersImpl_hash_run answers t cache hcache
    obtain ⟨last, hlast, hagrees⟩ := ih (Id.run (answers t)) next hnext
    refine ⟨last, ?_, hagrees⟩
    have hq : (simulateQ (answersImpl answers)
        (liftM (liftM (HashSpec.query t) : OracleComp HashSpec _) : RomComp _)).run cache =
          pure (Id.run (answers t), next) := by
      rw [← hrun]
      show (simulateQ (answersImpl answers) (liftComp (liftM (HashSpec.query t)) _)).run cache = _
      rw [liftComp_liftM_query]
      erw [simulateQ_spec_query]
      rfl
    simp only [answersRun] at hlast ⊢
    rw [liftM_bind, simulateQ_bind, StateT.run_bind, hq, pure_bind]
    exact hlast

/-- A run under the answers from an agreeing record is a run on the random oracle, and its record
agrees with the answers. -/
theorem rightRun_support {answers : Answers} {α : Type} (m : RM C α) (w : StagedRun.World C)
    (hw : w.cache.AgreesWithFn answers) (z : α × StagedRun.World C) (hz : z ∈ support (rightRun answers m w)) :
    z ∈ support (runW m w) ∧ z.2.cache.AgreesWithFn answers := by
  simp only [rightRun, support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨hrom, hagrees⟩ := answersSupport answers _ _ w.cache hw y hy
  refine ⟨?_, hagrees⟩
  simp only [runW, support_map, Set.mem_image]
  exact ⟨y, hrom, rfl⟩

/-! ## The left reads of the threshold-PRF experiment -/

/-- A query of the threshold-PRF experiment in the ideal experiment. -/
theorem simulateQ_askB (request : Tprf.Request C) :
    simulateQ (idealImpl (C := C)) (askB request) = idealImpl (.inr request) :=
  simulateQ_spec_query _ _

/-- The left world after a read of `f`, with the table and the record of the read. -/
def afterRead (s : LeftWorld C) (table : DeferredState) (cache : HashSpec.QueryCache) : LeftWorld C :=
  ⟨s.monitor, (s.log, table, s.sim), cache⟩

/-- A query of the code of `D` to the threshold-PRF experiment on the left side. -/
theorem leftRun_askB (answers : Answers) (request : Tprf.Request C) (s : LeftWorld C) :
    leftRun answers (liftM (askB (C := C) request) : MonitorM C _) s =
      (fun z => (z.1.1, (⟨s.monitor, z.1.2, z.2⟩ : LeftWorld C))) <$>
        answersRun answers ((idealImpl (C := C) (.inr request)).run s.ideal) s.cache := by
  have h : (liftM (askB (C := C) request) : MonitorM C _).run s.monitor =
      (fun a => (a, s.monitor)) <$> askB (C := C) request := rfl
  rw [leftRun, h, simulateQ_map, askB, simulateQ_spec_query]
  simp only [StateT.run_map, answersRun, simulateQ_map, Functor.map_map]
  rfl

/-- The read of `f` on the left side is `deferredRead` on the table of the left side. -/
theorem leftRun_value (answers : Answers) (x : Point) (s : LeftWorld C) :
    leftRun answers (liftM (askB (C := C) (.value x)) : MonitorM C Digest) s =
      (fun z => (z.1.1, afterRead s z.1.2 z.2)) <$> answersRun answers ((deferredRead x).run s.table) s.cache := by
  refine (leftRun_askB answers (.value x) s).trans ?_
  change _ <$> answersRun answers (do
    let (value, table) ← (deferredRead x).run s.table
    pure (value, s.log, table, s.sim)) s.cache = _
  simp only [answersRun, bind_pure_comp, simulateQ_map, StateT.run_map]
  erw [Functor.map_map]
  rfl

/-- The left read of `f` at a randomizer point is the seed of the key, with no hash call. -/
theorem leftRun_seed (answers : Answers) (s : LeftWorld C) (layer : Layer) (e : UInt32) :
    leftRun answers (liftM (askB (C := C) (.value (.randomizer layer e))) : MonitorM C Digest) s =
      pure (s.table.key.seed layer e, s) := by
  erw [leftRun_liftM, simulateQ_askB]
  simp [idealImpl, idealStepOver, deferredSource, deferredRead, rowRead, answersRun]
  rfl

/-- The left side of a step of the simulator keeps the operators and writes the log. -/
theorem leftSim_support {answers : Answers} {α : Type} {next : Log C}
    {step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α} {s : LeftWorld C} {a : α × LeftWorld C}
    (ha : a ∈ support (leftSim answers next step s)) : a.2.monitor = s.monitor ∧ a.2.log = next := by
  simp only [leftSim, support_map, Set.mem_image] at ha
  obtain ⟨z, -, rfl⟩ := ha
  exact ⟨rfl, rfl⟩

/-! ## The requests of `R` -/

/-- A request of `R` runs the staged signer under the answers and adds one entry to the log. -/
theorem rightRun_requestA (answers : Answers) (request : RequestA) (w : StagedRun.World C)
    (hw : w.cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache, rightRun answers (requestA request) w =
      pure ((evalWithAnswerFn answers (answerA Unforgeability.H w.signer request)).1,
        { w with signer := (evalWithAnswerFn answers (answerA Unforgeability.H w.signer request)).2,
                 log := w.log ++ [⟨request, (evalWithAnswerFn answers (answerA Unforgeability.H w.signer request)).1⟩],
                 cache := next }) ∧ next.AgreesWithFn answers := by
  obtain ⟨next, hrun, hnext⟩ := answersRun_hash answers (answerA Unforgeability.H w.signer request) w.cache hw
  refine ⟨next, ?_, hnext⟩
  simp [rightRun, StagedRun.signerImpl, requestA, SufCma.signingOracle]
  rw [answersRun_map, show schemeA.sign w.signer request = liftM (answerA Unforgeability.H w.signer request) from rfl,
    hrun]
  simp

/-- A kept `opening`. -/
theorem rightRun_askOpening_kept (answers : Answers) (w : StagedRun.World C) {e : LeafIndex} {seed : Option Digest}
    (hopen : w.r.openings e = some seed) : rightRun answers (askOpening e) w = pure (seed, w) := by
  simp [askOpening, rightRun_bind, rightRun_get, hopen, rightRun_pure]

/-! ## The operator logs -/

/-- The same operator request and reply on the two operator logs keep `SharedAt` and `Synced`. -/
theorem append_shared_synced {answers : Answers} {pk : PublicKeyA} {s : LeftWorld C} {w : StagedRun.World C}
    (hsh : SharedAt answers pk s w) (hsy : Synced s w) (request : Tsig.Request C)
    (reply : Tsig.OperatorSpec C request) :
    SharedAt answers pk { s with monitor := { s.monitor with log := s.monitor.log ++ [⟨request, reply⟩] } }
        { w with r := { w.r with operatorLog := w.r.operatorLog ++ [⟨request, reply⟩] } } ∧
      Synced { s with monitor := { s.monitor with log := s.monitor.log ++ [⟨request, reply⟩] } }
        { w with r := { w.r with operatorLog := w.r.operatorLog ++ [⟨request, reply⟩] } } :=
  ⟨⟨{ hsh.1 with }, hsh.2⟩, ⟨hsy.sim, hsy.log, hsy.guard, by rw [hsy.operatorLog], hsy.stop⟩⟩

/-! ## Relational maps -/

theorem relTriple_map_left {α β γ : Type} {oa : ProbComp α} {ob : ProbComp β} {f : α → γ} {R : γ → β → Prop}
    (h : RelTriple oa ob fun a b => R (f a) b) : RelTriple (f <$> oa) ob R := by
  have := relTriple_map (f := f) (g := id) (R := R) h
  rwa [id_map] at this

theorem relTriple_map_right {α β γ : Type} {oa : ProbComp α} {ob : ProbComp β} {g : β → γ} {R : α → γ → Prop}
    (h : RelTriple oa ob fun a b => R a (g b)) : RelTriple oa (g <$> ob) R := by
  have := relTriple_map (f := id) (g := g) (R := R) h
  rwa [id_map] at this

/-! ## Rows -/

/-- `rowRead` at a point reads the rows only at position 1 or 2 of a bottom chain, at its own
key. -/
theorem rowRead_congr (key : IdealKey) (rest : Point → BitVec 128) {rows rows' : RowTable} (x : Point)
    (h : ∀ e i mu b, x = .chain .bottom e i mu → 0 < mu.val → mu.val ≤ 2 → rows (e.toFin, i, b) = rows' (e.toFin, i, b)) :
    rowRead ⟨key, rows, rest⟩ x = rowRead ⟨key, rows', rest⟩ x := by
  rcases x with ⟨layer, e, i, mu⟩ | ⟨layer, e⟩
  · by_cases hx : layer = .bottom ∧ 0 < mu.val ∧ mu.val ≤ 2
    · obtain ⟨rfl, h1, h2⟩ := hx
      simp only [rowRead, h e i mu false rfl h1 h2, h e i mu true rfl h1 h2]
    · simp only [rowRead]
      split_ifs with h0 h1 <;> first | rfl | exact absurd ⟨h1.1, Nat.pos_of_ne_zero h0, h1.2⟩ hx
  · rfl

theorem run_liftM {σ α : Type} (m : RomComp α) (s : σ) :
    (liftM m : StateT σ RomComp α).run s = (fun a => (a, s)) <$> m := by
  simp only [liftM, StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp, Function.comp_def]

/-- The answers as a fixed oracle. A coin is zero. -/
def answersId (answers : Answers) : QueryImpl (unifSpec + HashSpec) Id
  | .inl n => (0 : Fin (n + 1))
  | .inr input => answers input

theorem lanesRom_noCoin (input : Array UInt64) : IsQueryBoundP (lanesRom input) (fun t => t.isLeft) 0 := by
  simp only [lanesRom, HashSig.queryLanes, HashSig.oracleHash, _root_.liftM_map, isQueryBoundP_map_iff]
  change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + HashSpec) (.inr (Hash.Keccak.lanesBytes input))) :
    OracleComp (unifSpec + HashSpec) _) _ 0
  rw [isQueryBoundP_query_iff]
  simp

theorem rowRead_noCoin (st : RowState) (x : Point) : IsQueryBoundP (rowRead st x) (fun t => t.isLeft) 0 := by
  have hth := fun publicParam address payload => DistinguisherBudget.th_zero
    (fun t : (unifSpec + HashSpec).Domain => t.isLeft) (fun input _ => lanesRom_noCoin input) publicParam address
    payload
  rcases x with ⟨layer, e, i, mu⟩ | ⟨layer, e⟩
  · simp only [rowRead, chainStep]
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind_zero _ _ (hth _ _ _) fun _ => isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind_zero _ _ (hth _ _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (hth _ _ _) fun _ => isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

end ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon

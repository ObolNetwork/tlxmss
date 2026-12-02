module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.DistinguisherBudget
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MapMonad

/-!
# The terminal check, the left side

Take a computation of the code of `D` with no coin, no tagged hash call, no share and no
corruption. On the left side under the answers, it has the value of a fixed oracle
(`leftRun_fixed`). This oracle answers a hash call by the answers and a read of `f` by `valueOf` of
a table. The pads of a slice that the run samples are part of the fixed oracle. So each value that
depends only on the start of the key and on its seeds is the same for each such oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.TerminalProof

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

-- Unfolding the tree height would build the whole tree when a bound is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## The support of a run -/

/-- Each step from a state with `inv` keeps `inv`, and its answer is the answer of each fixed oracle
that fits the state after it, which then fits the state before it. Then the value of the run is the
value under each fixed oracle that fits the state at its end. -/
theorem support_reader {ι : Type} {spec : OracleSpec ι} {S : Type} (impl : QueryImpl spec (StateT S ProbComp))
    (p : ι → Prop) [DecidablePred p] (inv : S → Prop) (fits : S → QueryImpl spec Id → Prop)
    (h : ∀ t, ¬p t → ∀ s, inv s → ∀ z ∈ support ((impl t).run s),
      inv z.2 ∧ ∀ key, fits z.2 key → fits s key ∧ key t = z.1)
    {α : Type} (oa : OracleComp spec α) (hoa : IsQueryBoundP oa p 0) :
    ∀ s, inv s → ∀ z ∈ support ((simulateQ impl oa).run s),
      inv z.2 ∧ ∀ key, fits z.2 key → fits s key ∧ simulateQ key oa = z.1 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, fun key hkey => ⟨hkey, rfl⟩⟩
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : ¬p t := by simpa using hoa.1
    have hk : ∀ u, IsQueryBoundP (k u) p 0 := fun u => by simpa [ht] using hoa.2 u
    intro s hs z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hy₁, hy₂⟩ := h t ht s hs y hy
    obtain ⟨hz₁, hz₂⟩ := ih y.1 (hk y.1) y.2 hy₁ z hz
    refine ⟨hz₁, fun key hkey => ?_⟩
    obtain ⟨hfit, hval⟩ := hz₂ key hkey
    obtain ⟨hfit', hkt⟩ := hy₂ key hfit
    refine ⟨hfit', ?_⟩
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rw [← hval, ← hkt]
    rfl

/-! ## Hash computations with no coin -/

/-- A computation with no coin under the answers has its value under the fixed oracle, and the
record after it agrees with the answers. -/
theorem answersRun_noCoin (answers : Answers) {α : Type} (oa : RomComp α)
    (h : IsQueryBoundP oa (fun t => t.isLeft) 0) (cache : HashSpec.QueryCache) (hcache : cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache, answersRun answers oa cache = pure (simulateQ (answersId answers) oa, next) ∧
      next.AgreesWithFn answers := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => exact ⟨cache, by simp [answersRun]; rfl, hcache⟩
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with n | input
    · exact absurd h.1 (by simp)
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at h
      obtain ⟨mid, hrun, hmid, -, -⟩ := answersImpl_hash_run answers input cache hcache
      obtain ⟨next, hnext, hagrees⟩ := ih (Id.run (answers input)) (h.2 _) mid hmid
      refine ⟨next, ?_, hagrees⟩
      simp only [answersRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind] at hnext ⊢
      rw [hrun, pure_bind, hnext]
      rfl

/-! ## The values of a table -/

/-- The rows of a table, with each missing pad slice zero. -/
def rowsOf (table : DeferredState) : RowTable :=
  fun y => padRows ((table.rows (Tsig.treeOf (UInt32.ofFin y.1))).getD 0) y

/-- `f` from a table, under the answers, with each missing pad slice zero. -/
def valueOf (answers : Answers) (table : DeferredState) (x : Point) : Digest :=
  simulateQ (answersId answers) (rowRead ⟨table.key, rowsOf table, table.rest⟩ x)

/-- A table with the key, the rest and each pad slice of another. -/
def Extends (table table' : DeferredState) : Prop :=
  table'.key = table.key ∧ table'.rest = table.rest ∧ ∀ b slice, table.rows b = some slice → table'.rows b = some slice

theorem Extends.refl (table : DeferredState) : Extends table table :=
  ⟨rfl, rfl, fun _ _ h => h⟩

theorem Extends.trans {a b c : DeferredState} (hab : Extends a b) (hbc : Extends b c) : Extends a c :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, fun t g h => hbc.2.2 t g (hab.2.2 t g h)⟩

/-- A table has the pad slice of a point at position 1 or 2 of a bottom chain. -/
def Covered (table : DeferredState) (x : Point) : Prop :=
  ∀ e i mu, x = .chain .bottom e i mu → 0 < mu.val → mu.val ≤ 2 → table.rows (Tsig.treeOf e) ≠ none

/-- The value of a read from rows that agree with the rows of a table at the read. -/
theorem rowRead_valueOf (answers : Answers) (table : DeferredState) (rows : RowTable) (x : Point)
    (h : ∀ e i mu b, x = .chain .bottom e i mu → 0 < mu.val → mu.val ≤ 2 →
      rows (e.toFin, i, b) = rowsOf table (e.toFin, i, b)) :
    simulateQ (answersId answers) (rowRead ⟨table.key, rows, table.rest⟩ x) = valueOf answers table x := by
  rw [valueOf, RunCommon.rowRead_congr table.key table.rest x h]

/-- A table that extends a table with the slice of a point has the same value there. -/
theorem valueOf_extends (answers : Answers) {table table' : DeferredState} (hext : Extends table table') (x : Point)
    (hcov : Covered table x) : valueOf answers table' x = valueOf answers table x := by
  rw [← rowRead_valueOf answers table (rowsOf table') x fun e i mu b hx h1 h2 => ?_]
  · simp only [valueOf, hext.1, hext.2.1]
  · obtain ⟨slice, hslice⟩ := Option.ne_none_iff_exists'.mp (hcov e i mu hx h1 h2)
    simp only [rowsOf, UInt32.ofFin_toFin, hslice, hext.2.2 _ _ hslice]

/-- A read from fixed rows under the answers. -/
theorem rowRead_support (answers : Answers) (st : RowState) (table : DeferredState) (x : Point)
    (cache : HashSpec.QueryCache) (hcache : cache.AgreesWithFn answers)
    (z : (Digest × DeferredState) × HashSpec.QueryCache)
    (hz : z ∈ support ((fun z => ((z.1, table), z.2)) <$> answersRun answers (rowRead st x) cache)) :
    z.2.AgreesWithFn answers ∧ z.1.2 = table ∧ z.1.1 = simulateQ (answersId answers) (rowRead st x) := by
  obtain ⟨next, hrun, hnext⟩ := answersRun_noCoin answers _ (rowRead_noCoin st x) cache hcache
  rw [hrun, map_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨hnext, rfl, rfl⟩

/-- A read with no pad of the left side. -/
theorem zeroRead_support (answers : Answers) (table : DeferredState) (x : Point)
    (hx : ∀ e i mu, x = .chain .bottom e i mu → ¬(0 < mu.val ∧ mu.val ≤ 2))
    (cache : HashSpec.QueryCache) (hcache : cache.AgreesWithFn answers)
    (z : (Digest × DeferredState) × HashSpec.QueryCache)
    (hz : z ∈ support (answersRun answers ((fun value => (value, table)) <$>
      rowRead ⟨table.key, fun _ => 0, table.rest⟩ x) cache)) :
    z.2.AgreesWithFn answers ∧ Extends table z.1.2 ∧ Covered z.1.2 x ∧ z.1.1 = valueOf answers z.1.2 x := by
  rw [answersRun_map] at hz
  obtain ⟨hnext, htable, hvalue⟩ := rowRead_support answers _ table x cache hcache z hz
  rw [htable, hvalue]
  refine ⟨hnext, Extends.refl _, fun e i mu h h1 h2 => absurd ⟨h1, h2⟩ (hx e i mu h), ?_⟩
  exact rowRead_valueOf answers table _ x fun e i mu _ h h1 h2 => absurd ⟨h1, h2⟩ (hx e i mu h)

/-- A read of the left side gives the value of the table after it, which extends the table before
it and has the slice of the point. -/
theorem deferredRead_support (answers : Answers) (x : Point) (table : DeferredState)
    (cache : HashSpec.QueryCache) (hcache : cache.AgreesWithFn answers)
    (z : (Digest × DeferredState) × HashSpec.QueryCache)
    (hz : z ∈ support (answersRun answers ((deferredRead x).run table) cache)) :
    z.2.AgreesWithFn answers ∧ Extends table z.1.2 ∧ Covered z.1.2 x ∧ z.1.1 = valueOf answers z.1.2 x := by
  rcases x with ⟨_ | _, e, i, mu⟩ | ⟨layer, e⟩
  · simp only [deferredRead, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hmu
    · cases hrows : table.rows (Tsig.treeOf e) with
      | some slice =>
        simp only [hrows, RunCommon.run_liftM, answersRun_map] at hz
        obtain ⟨hnext, htable, hvalue⟩ := rowRead_support answers _ _ _ cache hcache z hz
        rw [htable, hvalue]
        refine ⟨hnext, Extends.refl _, fun e' i' mu' h _ _ => ?_, ?_⟩
        · cases h
          simp [hrows]
        · refine rowRead_valueOf answers _ _ _ fun e' i' mu' b h _ _ => ?_
          cases h
          simp [rowsOf, hrows]
      | none =>
        simp only [hrows, StateT.run_bind, RunCommon.run_liftM, StateT.run_set, pure_bind, answersRun_bind,
          answersRun_map, answersRun_liftProb, bind_map_left, mem_support_bind_iff] at hz
        obtain ⟨slice, -, hz⟩ := hz
        obtain ⟨hnext, htable, hvalue⟩ := rowRead_support answers _ _ _ cache hcache z hz
        rw [htable, hvalue]
        refine ⟨hnext, ⟨rfl, rfl, fun b g hb => ?_⟩, fun e' i' mu' h _ _ => ?_, ?_⟩
        · have hne : b ≠ Tsig.treeOf e := fun h => by rw [h, hrows] at hb; cases hb
          simp only [Function.update_of_ne hne, hb]
        · cases h
          simp
        · refine rowRead_valueOf answers
            ⟨table.key, Function.update table.rows (Tsig.treeOf e) (some slice), table.rest⟩
            (padRows slice) _ fun e' i' mu' b h _ _ => ?_
          cases h
          simp [rowsOf]
    · simp only [RunCommon.run_liftM] at hz
      exact zeroRead_support answers table _ (fun e' i' mu' h => by cases h; exact hmu) cache hcache z hz
  · simp only [deferredRead, StateT.run_bind, StateT.run_get, pure_bind, RunCommon.run_liftM] at hz
    exact zeroRead_support answers table _ (fun e' i' mu' h => by cases h) cache hcache z hz
  · simp only [deferredRead, StateT.run_bind, StateT.run_get, pure_bind, RunCommon.run_liftM] at hz
    exact zeroRead_support answers table _ (fun e' i' mu' h => by cases h) cache hcache z hz

/-! ## The left side as a run of queries -/

/-- One query of the code of `D` on the left side. -/
def leftImplD (answers : Answers) : QueryImpl (DistinguisherSpec C) (StateT (LeftWorld C) ProbComp) :=
  fun t => StateT.mk (leftRun answers
    (liftM (liftM ((DistinguisherSpec C).query t) : OracleComp (DistinguisherSpec C) _) : MonitorM C _))

/-- The left run of a computation of the code of `D` is the run of its queries. -/
theorem leftRun_liftM_simulateQ (answers : Answers) {α : Type} (oa : OracleComp (DistinguisherSpec C) α)
    (s : LeftWorld C) :
    leftRun answers (liftM oa : MonitorM C α) s = (simulateQ (leftImplD answers) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simpa using leftRun_pure answers a s
  | query_bind t k ih =>
    rw [liftM_bind, leftRun_bind]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    exact bind_congr fun z => ih z.1 z.2

/-! ## The fixed oracle of the left side -/

/-- The queries that the terminal check never makes, namely a coin, a tagged hash call, a share and
a corruption. -/
def Blocked : (DistinguisherSpec C).Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr input) => Tagged input
  | .inr (.value _) => False
  | .inr (.corrupt _) => True
  | .inr (.eval ..) => True

instance : DecidablePred (Blocked (C := C)) := fun _ => Classical.dec _

/-- The fixed oracle with the answers and the values `f`. -/
def termImpl (answers : Answers) (f : Point → Digest) : QueryImpl (DistinguisherSpec C) Id
  | .inl t => answersId answers t
  | .inr (.value x) => f x
  | .inr (.corrupt _) => (none : Option (OperatorKeys C))
  | .inr (.eval ..) => (none : Option Digest)

/-- A fixed oracle that fits a left state. Its values are those of a table that extends the table of
the state. -/
def Fits (answers : Answers) (s : LeftWorld C) (key : QueryImpl (DistinguisherSpec C) Id) : Prop :=
  ∃ table, Extends s.table table ∧ key = termImpl answers (valueOf answers table)

/-- One query of the terminal check on the left side. -/
theorem leftImplD_step (answers : Answers) (t : (DistinguisherSpec C).Domain) (ht : ¬Blocked t) (s : LeftWorld C)
    (hs : s.cache.AgreesWithFn answers) (z : _) (hz : z ∈ support ((leftImplD answers t).run s)) :
    z.2.cache.AgreesWithFn answers ∧
      ∀ key, Fits answers z.2 key → Fits answers s key ∧ key t = z.1 := by
  rcases t with (n | input) | (i | ⟨i, J, x, ec⟩ | x)
  · exact absurd trivial ht
  · have hu : ¬Tagged input := ht
    obtain ⟨next, hrun, hnext, -, -⟩ := answersImpl_hash_run answers input s.cache hs
    have h : (leftImplD answers (.inl (.inr input))).run s =
        pure (Id.run (answers input), { s with cache := next }) := by
      simp [leftImplD, leftRun, answersRun, idealImpl_untagged hu, hrun]
    rw [h, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hnext, fun key hkey => ⟨hkey, by obtain ⟨table, -, rfl⟩ := hkey; rfl⟩⟩
  · exact absurd trivial ht
  · exact absurd trivial ht
  · change z ∈ support (leftRun answers (liftM (askB (C := C) (.value x)) : MonitorM C Digest) s) at hz
    rw [leftRun_value, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨hnext, hext, hcov, hvalue⟩ := deferredRead_support answers x s.table s.cache hs y hy
    refine ⟨hnext, fun key hkey => ?_⟩
    obtain ⟨table, htable, rfl⟩ := hkey
    exact ⟨⟨table, hext.trans htable, rfl⟩, (valueOf_extends answers htable x hcov).trans hvalue.symm⟩

/-- The terminal check on the left side has the value of a fixed oracle. A computation of the code
of `D` with no blocked query, from an agreeing record, has the value under the answers and the
values of a table that extends the table of the start. -/
theorem leftRun_fixed (answers : Answers) {α : Type} (oa : OracleComp (DistinguisherSpec C) α)
    (hoa : IsQueryBoundP oa Blocked 0) (s : LeftWorld C) (hs : s.cache.AgreesWithFn answers) (z : α × LeftWorld C)
    (hz : z ∈ support (leftRun answers (liftM oa : MonitorM C α) s)) :
    ∃ table, Extends s.table table ∧ z.1 = simulateQ (termImpl answers (valueOf answers table)) oa := by
  rw [leftRun_liftM_simulateQ] at hz
  obtain ⟨-, hfit⟩ := support_reader (leftImplD answers) Blocked (fun s => s.cache.AgreesWithFn answers)
    (Fits answers) (fun t ht s hs z hz => leftImplD_step answers t ht s hs z hz) oa hoa s hs z hz
  obtain ⟨⟨table, hext, hkey⟩, hval⟩ := hfit _ ⟨z.2.table, Extends.refl _, rfl⟩
  exact ⟨table, hext, by rw [← hval, hkey]⟩

/-! ## The fixed hash -/

/-- The hash of the code of `D` under the fixed oracle of a table. -/
def termHash (answers : Answers) (table : DeferredState) : Tsig.Hash C Id :=
  MapMonad.mapHash (fun {β} (x : OracleComp (DistinguisherSpec C) β) =>
    (simulateQ (termImpl answers (valueOf answers table)) x : Id β)) (hashD C)

/-- A hash computation under the fixed oracle is its value under the answers. -/
theorem termImpl_hash (answers : Answers) (f : Point → Digest) {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ (termImpl (C := C) answers f) (liftM (liftM oa : OracleComp (unifSpec + HashSpec) α)) =
      evalWithAnswerFn answers oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind y k ih =>
    rw [evalWithAnswerFn_bind, DeterministicSigning.eval_liftM_query, ← ih]
    simp only [liftM_bind, simulateQ_bind]
    erw [simulateQ_spec_query]
    rfl

theorem termHash_lanes (answers : Answers) (table : DeferredState) (x : Array UInt64) :
    (termHash (C := C) answers table).lanes x = evalWithAnswerFn answers (Unforgeability.H x) := by
  simp only [termHash, MapMonad.mapHash, hashD, lanesRom]
  exact termImpl_hash answers _ _

theorem termHash_F (answers : Answers) (table : DeferredState) (x : Point) :
    (Tsig.F (termHash (C := C) answers table) (valueSeeds C) x).run =
      simulateQ (answersId answers) (rowRead ⟨table.key, rowsOf table, table.rest⟩ x) := by
  rw [termHash, ← MapMonad.F_map_monad _ (fun _ => rfl) (fun x f => simulateQ_bind _ x f), F_hashD]
  rfl

/-- The PRF of the fixed hash is the PRF of the key of the table. -/
theorem termHash_prf (answers : Answers) (table : DeferredState) (pk : LeanXmssStaged.PublicKeyA)
    (hP : pk.publicKey.publicParam = table.key.publicParam) :
    Tsig.dealerPrf (termHash answers table) (dealerOf (C := C) pk) =
      table.key.prf (termHash (C := C) answers table).lanes := by
  funext publicParam a suffix
  cases a with
  | prf layer e j =>
    simp only [Tsig.dealerPrf, Tsig.thresholdPrf, LeanXmssStaged.IdealKey.prf]
    change pure (⟨(Tsig.F (termHash answers table) (valueSeeds C) _).run.lo,
      (Tsig.F (termHash answers table) (valueSeeds C) _).run.hi,
      (Tsig.F (termHash answers table) (valueSeeds C) _).run.lo,
      (Tsig.F (termHash answers table) (valueSeeds C) _).run.hi⟩ : Hash.Keccak.Lanes4) = _
    have h₀ : (2 * j.val) / 2 = j.val := by omega
    have h₁ : (2 * j.val + 1) / 2 = j.val := by omega
    simp only [termHash_F, rowRead, keyStart, halfOf, ite_true, simulateQ_pure, Nat.mul_mod_right, h₀, h₁,
      Nat.add_mod, Nat.zero_add, Nat.one_mod]
    rfl
  | rnd layer e =>
    simp only [Tsig.dealerPrf, Tsig.thresholdPrf, LeanXmssStaged.IdealKey.prf]
    change (termHash answers table).lanes (thInput publicParam (Address.rnd layer e)
      (Hash.Keccak.Lanes2.toArray (Tsig.F (termHash answers table) (valueSeeds C) _).run ++ suffix)) = _
    rw [termHash_F]
    rfl
  | param => simp [Tsig.dealerPrf, LeanXmssStaged.IdealKey.prf, dealerOf, hP]
  | _ => rfl

/-! ## The terminal check makes no blocked query -/

theorem lanes_blocked (input : Array UInt64) (h : input[3]? = some 0) :
    IsQueryBoundP ((hashD C).lanes input) Blocked 0 := by
  simp only [hashD, lanesRom, HashSig.queryLanes, HashSig.oracleHash, _root_.liftM_map, isQueryBoundP_map_iff]
  change IsQueryBoundP (liftM (OracleSpec.query (spec := DistinguisherSpec C)
    (.inl (.inr (Hash.Keccak.lanesBytes input)))) : OracleComp (DistinguisherSpec C) _) _ 0
  rw [isQueryBoundP_query_iff]
  exact fun htag => absurd htag (DistinguisherBudget.untagged_lanes input h)

theorem prf_blocked (seed : Seed) (x : Point) : IsQueryBoundP ((hashD C).prf seed x) Blocked 0 := by
  by_cases hs : seed = ⟨1, 0, 0, 0⟩
  · rw [show (hashD C).prf seed x = askB (.value x) from ite_eq_left_of_eq_true _ _ (eq_true hs)]
    exact (isQueryBoundP_query_iff (spec := DistinguisherSpec C) _ (.inr (.value x)) 0).2 fun h => h.elim
  · rw [show (hashD C).prf seed x = pure ⟨0, 0⟩ from ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact isQueryBoundP_pure _ _ _

/-- The verification and the honest result of the terminal check, as one computation of the code
of `D`. -/
def terminalD (pk : LeanXmssStaged.PublicKeyA) (forgery : Tsig.Forgery) :
    OracleComp (DistinguisherSpec C) (Bool × Option Signature) := do
  let verified ← verifyWith (hashD C).lanes pk.publicKey forgery.message forgery.signature
  let honest ← Tsig.honestSignature (hashD C) (dealerOf pk) forgery.signature.leafIndex forgery.message
  pure (verified, honest)

theorem terminalD_blocked (pk : LeanXmssStaged.PublicKeyA) (forgery : Tsig.Forgery) :
    IsQueryBoundP (terminalD (C := C) pk forgery) Blocked 0 :=
  isQueryBoundP_bind_zero _ _ (DistinguisherBudget.verifyWith_zero _ lanes_blocked _ _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (DistinguisherBudget.honestSignature_zero _ lanes_blocked prf_blocked _ _ _) fun _ =>
      isQueryBoundP_pure _ _ _

/-- The terminal check under a fixed oracle is the verification under the answers and the honest
result over the fixed hash. -/
theorem terminalD_fixed (answers : Answers) (table : DeferredState) (pk : LeanXmssStaged.PublicKeyA) (forgery : Tsig.Forgery) :
    simulateQ (termImpl answers (valueOf answers table)) (terminalD (C := C) pk forgery) =
      (evalWithAnswerFn answers (verifyWith Unforgeability.H pk.publicKey forgery.message forgery.signature),
        (Tsig.honestSignature (termHash (C := C) answers table) (dealerOf pk) forgery.signature.leafIndex
          forgery.message).run) := by
  have map_pure : ∀ {β : Type} (b : β),
      simulateQ (termImpl (C := C) answers (valueOf answers table)) (pure b : OracleComp _ β) = pure b :=
    fun b => simulateQ_pure _ b
  have map_bind : ∀ {β γ : Type} (x : OracleComp (DistinguisherSpec C) β) (f : β → OracleComp _ γ),
      simulateQ (termImpl answers (valueOf answers table)) (x >>= f) =
        simulateQ (termImpl answers (valueOf answers table)) x >>= fun b =>
          simulateQ (termImpl answers (valueOf answers table)) (f b) :=
    fun x f => simulateQ_bind _ x f
  have hverify := Xmss.verifyWith_map_monad (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn answers x : Id β))
    (fun _ => rfl) (fun x f => evalWithAnswerFn_bind answers x f) Unforgeability.H pk.publicKey forgery.message
    forgery.signature
  rw [terminalD, map_bind, Xmss.verifyWith_map_monad _ map_pure map_bind]
  simp only [map_bind, map_pure, MapMonad.honestSignature_map_monad _ map_pure map_bind]
  have hlanes : (fun x => simulateQ (termImpl (C := C) answers (valueOf answers table)) ((hashD C).lanes x)) =
      fun x => evalWithAnswerFn answers (Unforgeability.H x) := funext (termHash_lanes answers table)
  rw [hlanes, ← hverify]
  rfl

end ThresholdLeanXmss.Reduction.StagedCoupling.TerminalProof

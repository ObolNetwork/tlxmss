module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.CouplingRelation
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ProgramFacts

/-!
# The run of the ideal experiment as one handler

The ideal threshold-PRF experiment in the random-oracle model is one handler `full`. Its state is
the state of the threshold-PRF experiment and the cache of the random oracle. The table of `f` only
grows in a run of `full`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.MonitorErasureProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open ThresholdLeanXmss.Tprf
open Tsig (Point PublicOutput OperatorSpec SignerState Dealer)

-- Unfolding the tree height would build the whole tree.
attribute [local irreducible] LAYER_HEIGHT

variable {C : Committee}

/-- The state of the ideal threshold-PRF experiment. -/
abbrev IdealState (C : Committee) := Log C × Table × SimulatorState C

/-- The state of the ideal experiment and the cache of the random oracle. -/
abbrev FullState (C : Committee) := IdealState C × HashSpec.QueryCache

/-- The oracle of the ideal threshold-PRF experiment with `simulator C`. -/
def idealOracle : QueryImpl (DistinguisherSpec C) (StateT (IdealState C) RomComp) :=
  fun t => StateT.mk fun st => idealStep true (simulator C) st t

/-- The oracle of the ideal experiment in the random-oracle model, as one handler. -/
def full : QueryImpl (DistinguisherSpec C) (StateT (FullState C) ProbComp) :=
  (HashSpec.romImpl.mapStateTBase (idealOracle (C := C))).flattenStateT

theorem run_full {α : Type} (d : OracleComp (DistinguisherSpec C) α) (st : IdealState C)
    (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl ((simulateQ idealOracle d).run st)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ full d).run (st, c) :=
  simulateQ_mapStateTBase_run_eq_map_flattenStateT _ _ _ _ _

theorem full_apply_run (t : (DistinguisherSpec C).Domain) (st : IdealState C) (c : HashSpec.QueryCache) :
    (full t).run (st, c) =
      (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ HashSpec.romImpl ((idealOracle t).run st)).run c :=
  rfl

/-- The table of `f` in a state. -/
def tableOf (s : FullState C) : Table := s.1.2.1

/-- A table that keeps each value of another. -/
def Extends (T T' : Table) : Prop := ∀ x v, T x = some v → T' x = some v

theorem Extends.trans {T T' T'' : Table} (h : Extends T T') (h' : Extends T' T'') : Extends T T'' :=
  fun x v hx => h' x v (h x v hx)

/-! ## The table only grows -/

theorem snd_of_mem_support_lift {ι : Type} {spec : OracleSpec ι} {σ α : Type} (x : OracleComp spec α) (s : σ)
    {y : α × σ} (hy : y ∈ support ((monadLift x : StateT σ (OracleComp spec) α).run s)) : y.2 = s := by
  rw [StateT.run_monadLift, mem_support_bind_iff] at hy
  obtain ⟨a, -, hy⟩ := hy
  rw [support_pure, Set.mem_singleton_iff] at hy
  rw [hy]

theorem readTable_extends (x : Point) (T : Table) :
    ∀ z ∈ support ((readTable x).run T), Extends T z.2 ∧ z.2 x = some z.1 := by
  intro z hz
  cases hT : T x with
  | some v =>
      simp only [readTable, StateT.run_bind, StateT.run_get, pure_bind, hT, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ _ h => h, hT⟩
  | none =>
      simp only [readTable, StateT.run_bind, StateT.run_get, pure_bind, hT] at hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      obtain ⟨y₁, y₂⟩ := y
      obtain rfl : y₂ = T := snd_of_mem_support_lift _ _ hy
      simp only [StateT.run_modify, StateT.run_pure, support_pure, Set.mem_singleton_iff, bind_pure_comp,
        support_map, Set.mem_image] at hz
      obtain ⟨_, rfl, rfl⟩ := hz
      refine ⟨fun x' v h => ?_, by simp⟩
      by_cases hx : x' = x
      · subst hx; rw [hT] at h; cases h
      · simpa [Function.update_of_ne hx] using h

theorem runSimulator_extends {σ α : Type} (log : Log C) (step : StateT σ (OracleComp SimulatorSpec) α)
    (state : σ) (T : Table) : ∀ z ∈ support ((runSimulator log step state).run T), Extends T z.2 := by
  intro z hz
  refine simulateQ_run_preservesInv _ (fun T' => Extends T T') ?_ _ T (fun _ _ h => h) z hz
  rintro (n | x) T' hT' y hy
  · simp only [QueryImpl.add_apply_inl, QueryImpl.ofLift_apply] at hy
    rw [snd_of_mem_support_lift _ _ hy]
    exact hT'
  · simp only [QueryImpl.add_apply_inr, exposedValue] at hy
    split_ifs at hy
    · rw [StateT.run_map, support_map] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact hT'.trans (readTable_extends x T' w hw).1
    · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hT'

theorem idealStep_extends (st : Log C × Table × (simulator C).State) (t : (DistinguisherSpec C).Domain) :
    ∀ y ∈ support (idealStep true (simulator C) st t), Extends st.2.1 y.2.2.1 := by
  intro y hy
  rcases t with (n | input) | (i | ⟨i, J, x, ec⟩ | x)
  · simp only [idealStep, support_map] at hy
    obtain ⟨_, -, rfl⟩ := hy
    exact fun _ _ h => h
  · simp only [idealStep] at hy
    split_ifs at hy
    · rw [mem_support_bind_iff] at hy
      obtain ⟨w, hw, hy⟩ := hy
      rw [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact runSimulator_extends _ _ _ _ w hw
    · rw [support_map] at hy
      obtain ⟨_, -, rfl⟩ := hy
      exact fun _ _ h => h
  · simp only [idealStep] at hy
    split at hy
    · rw [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact fun _ _ h => h
    · rw [mem_support_bind_iff] at hy
      obtain ⟨w, hw, hy⟩ := hy
      rw [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact runSimulator_extends _ _ _ _ w hw
  · simp only [idealStep] at hy
    split at hy
    · rw [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact fun _ _ h => h
    · rw [mem_support_bind_iff] at hy
      obtain ⟨w, hw, hy⟩ := hy
      rw [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact runSimulator_extends _ _ _ _ w hw
  · simp only [idealStep] at hy
    rw [mem_support_bind_iff] at hy
    obtain ⟨w, hw, hy⟩ := hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact (readTable_extends x _ w hw).1

theorem fst_mem_support_of_rom {α : Type} (x : RomComp α) (c : HashSpec.QueryCache) {y : α × HashSpec.QueryCache}
    (hy : y ∈ support ((simulateQ HashSpec.romImpl x).run c)) : y.1 ∈ support x := by
  refine support_simulateQ_run'_subset (n := ProbComp) HashSpec.romImpl x c ?_
  rw [StateT.run'_eq, support_map]
  exact ⟨y, hy, rfl⟩

/-- The table only grows, in each run of the ideal experiment. -/
theorem full_extends {α : Type} (d : OracleComp (DistinguisherSpec C) α) (s : FullState C) :
    ∀ z ∈ support ((simulateQ full d).run s), Extends (tableOf s) (tableOf z.2) := by
  intro z hz
  refine simulateQ_run_preservesInv _ (fun s' => Extends (tableOf s) (tableOf s')) ?_ d s
    (fun _ _ h => h) z hz
  rintro t ⟨st, c⟩ hs y hy
  rw [full_apply_run, support_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  exact hs.trans (idealStep_extends st t w.1 (fst_mem_support_of_rom _ c hw))

/-! ## Single steps -/

theorem full_query (t : (DistinguisherSpec C).Domain) (s : FullState C) :
    (simulateQ full (liftM ((DistinguisherSpec C).query t) : OracleComp (DistinguisherSpec C) _)).run s =
      (full t).run s := by
  rw [simulateQ_spec_query]

theorem readTable_run_some {x : Point} {T : Table} {v : Digest} (h : T x = some v) :
    (readTable x).run T = pure (v, T) := by
  simp [readTable, h]

/-- A read of `f` at a point with a value in the table is a table hit. -/
theorem full_value_hit {x : Point} {s : FullState C} {v : Digest} (h : tableOf s x = some v) :
    (simulateQ full (askB (.value x))).run s = (pure (v, s) : ProbComp (RequestSpec C (.value x) × FullState C)) := by
  obtain ⟨⟨log, T, state⟩, c⟩ := s
  rw [askB, full_query, full_apply_run]
  change (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ HashSpec.romImpl (do
    let (value, table) ← (readTable x).run T
    pure (value, log, table, state))).run c = _
  rw [readTable_run_some (T := T) h]
  simp
  rfl

/-- After a read of `f`, the table has the value at that point. -/
theorem full_value_fills (x : Point) (s : FullState C) :
    ∀ z ∈ support ((simulateQ full (askB (.value x))).run s), tableOf z.2 x = some z.1 := by
  obtain ⟨⟨log, T, state⟩, c⟩ := s
  intro z hz
  rw [askB, full_query, full_apply_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' := fst_mem_support_of_rom _ c hw
  change w.1 ∈ support (do
    let (value, table) ← (readTable x).run T
    pure (value, log, table, state)) at hw'
  rw [mem_support_bind_iff] at hw'
  obtain ⟨r, hr, hw'⟩ := hw'
  rw [support_pure, Set.mem_singleton_iff] at hw'
  have := (readTable_extends x T r hr).2
  simp only [tableOf, hw']
  exact this

/-- A hash query with no tag goes to the random oracle and keeps the state of the threshold-PRF
experiment. -/
theorem full_untagged {bytes : HashSig.HashInput} (h : ¬Tagged bytes) (st : IdealState C) (c : HashSpec.QueryCache) :
    (full (.inl (.inr bytes))).run (st, c) =
      (fun z => (z.1, (st, z.2))) <$> (HashSpec.randomOracle bytes).run c := by
  rw [full_apply_run]
  simp only [idealOracle, idealStep, h, ite_false]
  change (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ HashSpec.romImpl
    ((fun u => (u, st)) <$> liftM ((unifSpec + HashSpec).query (.inr bytes)))).run c = _
  rw [simulateQ_map, StateT.run_map, simulateQ_spec_query, OracleSpec.romImpl_apply_inr, Functor.map_map]
  rfl

/-- A coin of the distinguisher is a coin, and it keeps the state. -/
theorem full_liftM_prob {α : Type} (pc : ProbComp α) (s : FullState C) :
    (simulateQ full (liftM pc : OracleComp (DistinguisherSpec C) α)).run s = (·, s) <$> pc := by
  induction pc using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind n k ih =>
    simp only [liftM_bind, simulateQ_bind, StateT.run_bind, ih]
    obtain ⟨st, c⟩ := s
    change ((simulateQ full (liftM ((DistinguisherSpec C).query (.inl (.inl n))))).run (st, c) >>=
      fun p => (fun x => (x, p.2)) <$> k p.1) = _
    rw [full_query, full_apply_run]
    change ((fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ HashSpec.romImpl
      ((fun u => (u, st)) <$> liftM ((unifSpec + HashSpec).query (.inl n)))).run c >>= _) = _
    rw [simulateQ_map, StateT.run_map, simulateQ_spec_query, Functor.map_map]
    simp [unifFwdImpl, map_bind]

/-- A hash call of `D` on lanes is one hash query on the bytes of the lanes. -/
theorem hashD_lanes (input : Array UInt64) :
    (hashD C).lanes input = (fun u => HashSig.ofOutputLanes u) <$>
      (liftM ((DistinguisherSpec C).query (.inl (.inr (Hash.Keccak.lanesBytes input)))) :
        OracleComp (DistinguisherSpec C) _) := by
  simp only [hashD, lanesRom, HashSig.queryLanes, HashSig.oracleHash, _root_.liftM_map]
  rfl

/-! ## The bottom tree reads `f` at each randomizer point of its keys -/

theorem mem_full_bind {α β : Type} {x : OracleComp (DistinguisherSpec C) α} {f : α → OracleComp (DistinguisherSpec C) β}
    {s : FullState C} {z : β × FullState C} (hz : z ∈ support ((simulateQ full (x >>= f)).run s)) :
    ∃ y ∈ support ((simulateQ full x).run s), z ∈ support ((simulateQ full (f y.1)).run y.2) := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  exact hz

/-- The table has a value at a point. -/
def Filled (x : Point) (s : FullState C) : Prop := (tableOf s x).isSome

theorem Filled.mono {x : Point} {s s' : FullState C} (h : Filled x s) (h' : Extends (tableOf s) (tableOf s')) :
    Filled x s' := by
  unfold Filled at *
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [h' x v hv]
  rfl

theorem ofFnInOrder_fills {β : Type} {n : ℕ} (f : Fin n → OracleComp (DistinguisherSpec C) β) (p : Fin n → Point)
    (hf : ∀ i s, ∀ z ∈ support ((simulateQ full (f i)).run s), Filled (p i) z.2) :
    ∀ s, ∀ z ∈ support ((simulateQ full (HashSig.ofFnInOrder n f)).run s), ∀ i, Filled (p i) z.2 := by
  suffices h : ∀ (r : ℕ) (acc : Array β) (hr : acc.size + r = n) (s : FullState C),
      (∀ i : Fin n, i.val < acc.size → Filled (p i) s) →
      ∀ z ∈ support ((simulateQ full (HashSig.ofFnInOrder.go n f r acc hr)).run s), ∀ i, Filled (p i) z.2 from
    fun s z hz => h n _ _ s (fun i hi => absurd hi (by simp)) z hz
  intro r
  induction r with
  | zero =>
      intro acc hr s hs z hz i
      rw [HashSig.ofFnInOrder.go, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hs i (by omega)
  | succ r ih =>
      intro acc hr s hs z hz
      rw [HashSig.ofFnInOrder.go] at hz
      obtain ⟨y, hy, hz⟩ := mem_full_bind hz
      refine ih _ _ y.2 (fun i hi => ?_) z hz
      rw [Array.size_push] at hi
      by_cases hlt : i.val < acc.size
      · exact (hs i hlt).mono (full_extends _ s y hy)
      · have hi' : i.val = acc.size := by omega
        rw [show i = ⟨acc.size, by omega⟩ from Fin.ext hi']
        exact hf _ s y hy

theorem bottomTree_fills (publicParam : PublicParam) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT))
    (s : FullState C) :
    ∀ z ∈ support ((simulateQ full (Tsig.bottomTree (hashD C) publicParam (valueSeeds C) top b)).run s),
      ∀ k, Filled (.randomizer .bottom (Tsig.bottomKey b k)) z.2 := by
  intro z hz k
  unfold Tsig.bottomTree at hz
  obtain ⟨y₁, -, hz⟩ := mem_full_bind hz
  obtain ⟨y₂, hy₂, hz⟩ := mem_full_bind hz
  refine (ofFnInOrder_fills _ (fun k => .randomizer .bottom (Tsig.bottomKey b k)) ?_ y₁.2 y₂ hy₂ k).mono
    (full_extends _ _ z hz)
  intro i s' w hw
  rw [F_hashD] at hw
  obtain ⟨v, hv, hw⟩ := mem_full_bind hw
  exact Filled.mono (s := v.2) (Option.isSome_iff_exists.mpr ⟨v.1, full_value_fills _ s' v hv⟩)
    (full_extends _ _ w hw)

end ThresholdLeanXmss.Reduction.MonitorErasureProof

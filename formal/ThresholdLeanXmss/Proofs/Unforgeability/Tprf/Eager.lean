module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.EagerPrefill
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LayoutProof

/-!
# Hop 2: the eager term slots

`eagerHop` proves `EagerHop C`. The split world is the real world by `splitWorld_run_eq`.

So the proof compares the real world and the eager world for each master key.

With distinct seeds, `eagerAt m u` runs as the real world, and `prefill` removes the values `u`.

The argument follows VCVio `OracleComp/QueryTracking/RandomOracle/EagerTable.lean`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open EthLib.Base (listEquivByteArray)
open Tsig (Point Hash prfInput)

variable {C : Committee}

/-! ## The term slots of a hash input -/

theorem slotOf_spec {seeds : C.Term → Seed} {input : HashInput} {slot : C.Term × Point}
    (h : slotOf seeds input = some slot) : listEquivByteArray.symm (prfInput (seeds slot.1) slot.2) = input := by
  unfold slotOf at h
  split at h
  · next hex =>
    cases h
    exact hex.choose_spec
  · cases h

/-- A hash input with a term slot is tagged. -/
theorem tagged_of_slotOf {seeds : C.Term → Seed} {input : HashInput} {slot : C.Term × Point}
    (h : slotOf seeds input = some slot) : Tagged input :=
  slotOf_spec h ▸ Layout.prf_tagged _ _

/-- One term slot has one hash input. -/
theorem slotOf_decode (seeds : C.Term → Seed) (input input' : HashInput) (slot : C.Term × Point)
    (h : slotOf seeds input = some slot) (h' : slotOf seeds input' = some slot) : input = input' :=
  (slotOf_spec h).symm.trans (slotOf_spec h')

/-! ## The eager world with a fixed master key and fixed slots -/

/-- The eager world with the master key `m` and the slots `u`. Its state is the table of the other
tagged inputs. -/
abbrev eagerAt (m : MasterKey C) (u : C.Term × Point → HashOutput) : TableWorld C where
  State := HashInput → Option HashOutput
  init := pure fun _ => none
  master _ := m
  read input := StateT.mk fun table =>
    match slotOf m.seeds input with
    | some slot => pure (u slot, table)
    | none => sampleAt table input
  value _ x := pure (termSum fun T => lowHalf (u (T, x)))
  expose _ _ := pure ()

/-- The eager world from its start is `eagerAt`. -/
theorem eager_reduce (m : MasterKey C) (f : Point → BitVec 128) (u : C.Term × Point → HashOutput) {α : Type}
    (distinguisher : OracleComp (DistinguisherSpec C) α) :
    (simulateQ HashSpec.romImpl ((eagerWorld C false).world.stoppedFrom distinguisher
        (eagerState false m f u, Log.empty))).run' ∅ =
      (simulateQ HashSpec.romImpl ((eagerAt m u).world.stoppedFrom distinguisher (fun _ => none, Log.empty))).run' ∅ :=
  TableWorld.stoppedFrom_map (eagerAt m u) (eagerWorld C false)
    (fun table => ⟨m, fun x => Tsig.lanes2 (f x), u, table⟩) (fun _ => rfl)
    (fun input table => by
      simp only [eagerWorld, StateT.run_mk]
      cases slotOf m.seeds input with
      | some slot => simp
      | none => simp only [map_eq_bind_pure_comp]; rfl)
    (fun x table => by simp [eagerWorld])
    (fun _ _ _ => by simp [eagerWorld]) distinguisher _ _ _

/-! ## `eagerAt` runs as the real world -/

/-- The cache of the real world from the slots `u`, the table of the other tagged inputs, and the
cache of the inputs with no tag. -/
def slotCache (m : MasterKey C) (u : C.Term × Point → HashOutput) (table : HashInput → Option HashOutput)
    (cache : Cache) : Cache :=
  QueryCache.ofFn fun input =>
    match slotOf m.seeds input with
    | some slot => some (u slot)
    | none => if Tagged input then table input else cache input

/-- The flat state of the real world from the flat state of `eagerAt`. -/
def eagerAtMap (m : MasterKey C) (u : C.Term × Point → HashOutput) (p : (HashInput → Option HashOutput) × Cache) :
    MasterKey C × Cache :=
  (m, slotCache m u p.1 p.2)

theorem slotCache_update_table {m : MasterKey C} {u : C.Term × Point → HashOutput} {table : HashInput → Option HashOutput}
    {cache : Cache} {input : HashInput} (hs : slotOf m.seeds input = none) (htag : Tagged input) (v : HashOutput) :
    slotCache m u (Function.update table input (some v)) cache = (slotCache m u table cache).cacheQuery input v := by
  ext input'
  by_cases he : input' = input
  · subst he
    simp [slotCache, hs, htag]
  · simp only [slotCache, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ he, Function.update_of_ne he]

theorem slotCache_update_cache {m : MasterKey C} {u : C.Term × Point → HashOutput} {table : HashInput → Option HashOutput}
    {cache : Cache} {input : HashInput} (htag : ¬Tagged input) (v : HashOutput) :
    slotCache m u table (cache.cacheQuery input v) = (slotCache m u table cache).cacheQuery input v := by
  have hs : slotOf m.seeds input = none := Option.eq_none_iff_forall_ne_some.mpr fun slot h => htag (tagged_of_slotOf h)
  ext input'
  by_cases he : input' = input
  · subst he
    simp [slotCache, hs, htag]
  · simp only [slotCache, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ he]

/-- A run of a list of steps that each give a fixed value and keep the state. -/
theorem mapM_run_const {σ β γ : Type} (f : γ → StateT σ ProbComp β) (g : γ → β) (s : σ)
    (h : ∀ a, (f a).run s = pure (g a, s)) : ∀ l : List γ, (l.mapM f).run s = pure (l.map g, s)
  | [] => by simp
  | a :: l => by simp [List.mapM_cons, StateT.run_bind, h, mapM_run_const f g s h l]

/-- `eagerAt m u` runs as the real world from the cache with `u` at the bytes of each term slot.

It needs `Layout` and distinct seeds for `value`, by `Layout.slotOf_eq`. -/
theorem eager_to_real (m : MasterKey C) (hm : Function.Injective m.seeds) (u : C.Term × Point → HashOutput)
    {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) :
    (simulateQ HashSpec.romImpl ((realTable C).world.stoppedFrom distinguisher (m, Log.empty))).run'
        (overlay (slotOf m.seeds) ∅ u) =
      (simulateQ HashSpec.romImpl ((eagerAt m u).world.stoppedFrom distinguisher (fun _ => none, Log.empty))).run' ∅ := by
  have hstart : overlay (slotOf m.seeds) ∅ u = slotCache m u (fun _ => none) ∅ := by
    ext input
    simp only [overlay_apply, slotCache, QueryCache.ofFn_apply, QueryCache.empty_apply, Option.none_or]
    cases slotOf m.seeds input <;> simp
  rw [hstart]
  refine TableWorld.stoppedFrom_flatMap (eagerAt m u) (realTable C) (eagerAtMap m u) (fun _ => rfl) ?_ ?_ ?_
    (fun _ _ => by simpa [flat_pure] using StateMap.pure ()) distinguisher (fun _ => none) Log.empty ∅
  · rintro input htag ⟨table, cache⟩
    rw [flat_run, flat_run]
    simp only [eagerAtMap, realTable, lift_run, simulateQ_map, StateT.run_map, romImpl_query_run, StateT.run_mk]
    cases hs : slotOf m.seeds input with
    | some slot => simp [slotCache, hs, eagerAtMap]
    | none =>
      have hc : slotCache m u table cache input = table input := by simp [slotCache, hs, htag]
      simp only [hc, sampleAt]
      cases table input with
      | some v => simp [eagerAtMap]
      | none => simp [OracleSpec.simulateQ_romImpl_liftM_run, eagerAtMap, slotCache_update_table hs htag]
  · rintro input htag ⟨table, cache⟩
    have hs : slotOf m.seeds input = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun slot h => htag (tagged_of_slotOf h)
    have hc : slotCache m u table cache input = cache input := by simp [slotCache, hs, htag]
    rw [flat_run, flat_run, lift_run, lift_run, simulateQ_map, simulateQ_map, StateT.run_map, StateT.run_map,
      romImpl_query_run, romImpl_query_run]
    simp only [eagerAtMap, hc]
    cases cache input with
    | some v => simp [eagerAtMap]
    | none => simp [eagerAtMap, slotCache_update_cache htag]
  · rintro x ⟨table, cache⟩
    have hcall : ∀ T, ((mapHash flat (realTable C).hash).prf (m.seeds T) x).run (m, slotCache m u table cache) =
        pure (lowHalf (u (T, x)), (m, slotCache m u table cache)) := fun T => by
      have hc : slotCache m u table cache (listEquivByteArray.symm (prfInput (m.seeds T) x)) = some (u (T, x)) := by
        simp [slotCache, Layout.slotOf_eq layout hm T x]
      simp only [mapHash, TableWorld.hash, Tsig.Hash.ofBytes]
      erw [flat_map, flat_map, StateT.run_map, StateT.run_map, flat_run, lift_run, simulateQ_map, StateT.run_map]
      erw [romImpl_query_run]
      simp only [hc]
      rfl
    refine (flat_get_bind (fun st : MasterKey C => Tsig.F (realTable C).hash st.seeds x) _).trans ?_
    rw [F_map flat_isMonadHom]
    simp only [Tsig.F, StateT.run_bind, eagerAtMap]
    rw [mapM_run_const _ (fun T => lowHalf (u (T, x))) _ hcall]
    simp only [pure_bind, StateT.run_pure, flat_pure, map_pure]
    rfl

/-! ## Two terms with one seed stop the run at the start

Both worlds stop at the start, so no event before the stop has a weight. -/

/-- With two terms of one seed, each output of the stopped run has the cause `collision`. -/
theorem World.stoppedFrom_collision (world : World C) {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α)
    (s : world.State) (hs : ¬Function.Injective (world.seeds s)) (c : Cache) :
    ∀ z ∈ support ((simulateQ HashSpec.romImpl (world.stoppedFrom distinguisher s)).run' c), z.2 = some .collision := by
  rw [World.stoppedFrom_eq, StateT.run'_eq, simulateQ_map, StateT.run_map, simulateQ_flat]
  simp only [hs, ↓reduceIte, support_map, Set.mem_image, Functor.map_map]
  rintro _ ⟨z, hz, rfl⟩
  refine support_simulateQ_inv _ (fun q : (world.State × Option (Stop C)) × Cache => q.1.2 = some .collision)
    (fun t q hq w hw => ?_) distinguisher _ rfl z hz
  simp only [flat_run, World.stoppedOracle, StateT.run_mk, World.stoppedStep, hq, Option.isSome_some, ite_true,
    simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  exact hq

/-! ## Hop 2 -/

/-- The real world and the eager world agree before the stop. -/
theorem real_agrees_eager (C : Committee) : (realWorld C).AgreesBeforeStop (eagerWorld C false).world := by
  intro α distinguisher p
  have hreal : (realWorld C).run distinguisher = sampleMasterKey >>= fun m =>
      (simulateQ HashSpec.romImpl ((realTable C).world.stoppedFrom distinguisher (m, Log.empty))).run' ∅ := by
    rw [realWorld_eq, World.run, EthLib.Cryptography.SufCma.runIn_randomOracleModel]
    simp [TableWorld.world, StateT.run'_eq, OracleSpec.simulateQ_romImpl_liftM_run]
  have heager : (eagerWorld C false).world.run distinguisher = sampleMasterKey >>= fun m =>
      $ᵗ (Point → BitVec 128) >>= fun f => $ᵗ (C.Term × Point → HashOutput) >>= fun u =>
        (simulateQ HashSpec.romImpl ((eagerWorld C false).world.stoppedFrom distinguisher
          (eagerState false m f u, Log.empty))).run' ∅ := by
    rw [World.run, EthLib.Cryptography.SufCma.runIn_randomOracleModel]
    simp [TableWorld.world, eagerWorld, StateT.run'_eq, OracleSpec.simulateQ_romImpl_liftM_run]
  let _ : MeasurableSpace (MasterKey C) := ⊤
  rw [hreal, heager, map_bind, map_bind, prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  refine MeasureTheory.lintegral_congr fun m => ?_
  by_cases hm : Function.Injective m.seeds
  · have h : (simulateQ HashSpec.romImpl ((realTable C).world.stoppedFrom distinguisher (m, Log.empty))).run' ∅ =ᵈ
        ($ᵗ (Point → BitVec 128) >>= fun f => $ᵗ (C.Term × Point → HashOutput) >>= fun u =>
          (simulateQ HashSpec.romImpl ((eagerWorld C false).world.stoppedFrom distinguisher
            (eagerState false m f u, Log.empty))).run' ∅) := by
      simp_rw [eager_reduce, ← eager_to_real m hm]
      exact (prefill (slotOf m.seeds) (slotOf_decode m.seeds) _ ∅).trans (evalDistEq_bind_const _ _).symm
    exact h.prEvent_eq _
  · have hstop : ∀ z : α × Option (Stop C), z.2 = some .collision → ¬(p z.1 ∧ z.2 = none) :=
      fun z hz h => by simp [hz] at h
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
        hstop z (World.stoppedFrom_collision (realTable C).world distinguisher (m, Log.empty) hm ∅ z hz),
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_]
    simp only [mem_support_bind_iff] at hz
    obtain ⟨f, -, u, -, hz⟩ := hz
    exact hstop z (World.stoppedFrom_collision (eagerWorld C false).world distinguisher
      (eagerState false m f u, Log.empty) hm ∅ z hz)

/-- Hop 2 holds. -/
theorem eagerHop (C : Committee) : EagerHop C := fun distinguisher p => by
  rw [splitWorld_run_eq]
  exact real_agrees_eager C distinguisher p

end ThresholdLeanXmss.Tprf

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.SplitBase

/-!
# Hop 1: the split of the random oracle

`splitHop` proves `SplitHop C`. The real world and the split world give one stopped run, with no
probability step.

Each step of the split world runs as the step of `realTable` through `merge`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open Tsig (Point Hash)

variable {C : Committee}

/-! ## The real world with a private table -/

/-- The real world as a world with a private table. A tagged read is a query to the random
oracle. -/
abbrev realTable (C : Committee) : TableWorld C where
  State := MasterKey C
  init := liftM (sampleMasterKey (C := C))
  master := id
  read input := StateT.lift (liftM ((unifSpec + HashSpec).query (.inr input)))
  value hash x := do Tsig.F hash (← get).seeds x
  expose _ _ := pure ()

theorem stateTLift_isMonadHom {σ : Type} :
    Cslib.IsMonadHom RomComp (StateT σ RomComp) (fun mx => StateT.lift mx) :=
  Cslib.IsMonadHom.mk' (fun a => StateT.ext fun s => by simp)
    (fun mx f => StateT.ext fun s => by simp [StateT.run_bind])

/-- The hash calls of the scheme in the state of `realTable`. -/
theorem realTable_hash_prf (seed : Seed) (x : Point) :
    (mapHash (fun mx => StateT.lift mx) (hashRom C)).prf seed x = (realTable C).hash.prf seed x := by
  simp only [mapHash, hashRom, Tsig.Hash.ofBytes, TableWorld.hash, realTable, stateTLift_isMonadHom.map_map]
  rfl

theorem realTable_hash_mask (key : Seed) (x : Point) (message : Message) (J : C.Quorum) :
    (mapHash (fun mx => StateT.lift mx) (hashRom C)).mask key x message J = (realTable C).hash.mask key x message J := by
  simp only [mapHash, hashRom, Tsig.Hash.ofBytes, TableWorld.hash, realTable, stateTLift_isMonadHom.map_map]
  rfl

/-- `F` reads only the PRF calls. -/
theorem F_congr {m : Type → Type} [Monad m] {hash₁ hash₂ : Hash C m} (h : hash₁.prf = hash₂.prf) :
    Tsig.F hash₁ = Tsig.F hash₂ := by
  obtain ⟨_, prf₁, _⟩ := hash₁
  obtain ⟨_, prf₂, _⟩ := hash₂
  cases h
  rfl

/-- `Eval'` reads only the PRF calls and the mask calls. -/
theorem evalShare_congr {m : Type → Type} [Monad m] {hash₁ hash₂ : Hash C m} (hprf : hash₁.prf = hash₂.prf)
    (hmask : hash₁.mask = hash₂.mask) : evalShare hash₁ = evalShare hash₂ := by
  obtain ⟨_, prf₁, mask₁⟩ := hash₁
  obtain ⟨_, prf₂, mask₂⟩ := hash₂
  cases hprf
  cases hmask
  rfl

theorem lift_run {σ α : Type} (mx : RomComp α) (s : σ) :
    (StateT.lift mx : StateT σ RomComp α).run s = (fun a => (a, s)) <$> mx := by
  simp [StateT.run_lift, map_eq_bind_pure_comp]

theorem realTable_evalShare_run (keys : OperatorKeys C) (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message)
    (master : MasterKey C) :
    (evalShare (realTable C).hash keys i J x ec).run master =
      (fun a => (a, master)) <$> evalShare (hashRom C) keys i J x ec := by
  rw [← evalShare_congr (funext fun seed => funext fun x => realTable_hash_prf seed x)
    (funext fun key => funext fun x => funext fun message => funext fun J => realTable_hash_mask key x message J),
    ← evalShare_map stateTLift_isMonadHom, lift_run]

theorem realTable_F_run (seeds : C.Term → Seed) (x : Point) (master : MasterKey C) :
    (Tsig.F (realTable C).hash seeds x).run master = (fun a => (a, master)) <$> Tsig.F (hashRom C) seeds x := by
  rw [← F_congr (funext fun seed => funext fun x => realTable_hash_prf seed x), ← F_map stateTLift_isMonadHom,
    lift_run]

/-- The real world is `realTable`. -/
theorem realWorld_eq : realWorld C = (realTable C).world := by
  show World.mk (MasterKey C × Log C) _ _ _ _ = World.mk (MasterKey C × Log C) _ _ _ _
  congr 1
  · simp [realTable, map_eq_bind_pure_comp]
  · funext st t
    obtain ⟨master, log⟩ := st
    rcases t with ((n | input) | (i | ⟨i, J, x, ec⟩ | x))
    · rfl
    · simp only [TableWorld.step, realTable, lift_run]
      split_ifs <;> simp
    · simp only [realStep, TableWorld.step]
      cases log.step true (.corrupt i) with
      | none => rfl
      | some next => simp
    · simp only [realStep, TableWorld.step]
      cases log.step true (.eval i J x ec) with
      | none => rfl
      | some next =>
        simp only [StateT.run_pure, pure_bind]
        rw [realTable_evalShare_run]
        simp
    · simp only [realStep, TableWorld.step, StateT.run_bind, StateT.run_get, pure_bind]
      rw [realTable_F_run]
      simp

/-! ## The split world through one cache -/

/-- The cache of the random oracle from the private table, for the tagged inputs, and the cache,
for the rest. The table holds each tagged input, also a malformed one. -/
def merge (table : HashInput → Option HashOutput) (cache : Cache) : Cache :=
  QueryCache.ofFn fun input => if Tagged input then table input else cache input

theorem merge_apply_tagged {table : HashInput → Option HashOutput} {cache : Cache} {input : HashInput}
    (h : Tagged input) : merge table cache input = table input := by
  simp [merge, h]

theorem merge_apply_untagged {table : HashInput → Option HashOutput} {cache : Cache} {input : HashInput}
    (h : ¬Tagged input) : merge table cache input = cache input := by
  simp [merge, h]

theorem merge_update_tagged {table : HashInput → Option HashOutput} {cache : Cache} {input : HashInput}
    (h : Tagged input) (v : HashOutput) :
    merge (Function.update table input (some v)) cache = (merge table cache).cacheQuery input v := by
  ext input'
  by_cases he : input' = input
  · subst he
    simp [merge, h]
  · simp [merge, he]

theorem merge_update_untagged {table : HashInput → Option HashOutput} {cache : Cache} {input : HashInput}
    (h : ¬Tagged input) (v : HashOutput) :
    merge table (cache.cacheQuery input v) = (merge table cache).cacheQuery input v := by
  ext input'
  by_cases he : input' = input
  · subst he
    simp [merge, h]
  · simp [merge, QueryCache.cacheQuery_of_ne _ _ he]

theorem flat_get_bind {σ α : Type} (f : σ → StateT σ RomComp α) (p : σ × Cache) :
    (flat (get >>= f)).run p = (flat (f p.1)).run p := by
  simp [flat_run, StateT.run_bind, StateT.run_get]

/-- The flat state of `realTable` from the flat state of the split world. -/
def splitMap (p : (MasterKey C × (HashInput → Option HashOutput)) × Cache) : MasterKey C × Cache :=
  (p.1.1, merge p.1.2 p.2)

/-- One query to the random oracle from a cache. -/
theorem romImpl_query_run (input : HashInput) (cache : Cache) :
    (simulateQ HashSpec.romImpl (liftM ((unifSpec + HashSpec).query (.inr input)) : RomComp HashOutput)).run cache =
      match cache input with
      | some v => pure (v, cache)
      | none => (fun v => (v, cache.cacheQuery input v)) <$> ($ᵗ HashOutput : ProbComp HashOutput) := by
  cases h : cache input with
  | some v => simpa using QueryImpl.withCaching_run_some uniformSampleImpl (t := input) h
  | none => simpa using QueryImpl.withCaching_run_none uniformSampleImpl (t := input) h

theorem split_read (input : HashInput) (htag : Tagged input) :
    StateMap splitMap (flat ((splitWorld C).read input)) (flat ((realTable C).read input)) := by
  rintro ⟨⟨master, table⟩, cache⟩
  simp only [flat_run, splitMap, splitWorld, StateT.run_lift, StateT.run_mk, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, romImpl_query_run, merge_apply_tagged htag, sampleAt]
  cases table input with
  | some v => simp; rfl
  | none =>
    simp [OracleSpec.simulateQ_romImpl_liftM_run]
    simp only [splitMap, merge_update_tagged htag]

theorem split_random (input : HashInput) (htag : ¬Tagged input) :
    StateMap splitMap
      (flat (StateT.lift (liftM ((unifSpec + HashSpec).query (.inr input))) :
        StateT (MasterKey C × (HashInput → Option HashOutput)) RomComp _))
      (flat (StateT.lift (liftM ((unifSpec + HashSpec).query (.inr input))) : StateT (MasterKey C) RomComp _)) := by
  rintro ⟨⟨master, table⟩, cache⟩
  rw [flat_run, flat_run, lift_run, lift_run, simulateQ_map, simulateQ_map, StateT.run_map, StateT.run_map,
    romImpl_query_run, romImpl_query_run]
  simp only [splitMap, merge_apply_untagged htag]
  cases cache input with
  | some v => simp [splitMap]
  | none => simp [splitMap, merge_update_untagged htag]

theorem split_value (x : Point) :
    StateMap splitMap (flat ((splitWorld C).value (splitWorld C).hash x))
      (flat ((realTable C).value (realTable C).hash x)) := by
  obtain ⟨hprf, -⟩ := TableWorld.hash_flatMap (splitWorld C) (realTable C) split_read
  intro p
  have h := StateMap.F hprf p.1.1.seeds x p
  rw [← F_map flat_isMonadHom, ← F_map flat_isMonadHom] at h
  have e₁ : (flat ((realTable C).value (realTable C).hash x)).run (splitMap p) =
      (flat (Tsig.F (realTable C).hash p.1.1.seeds x)).run (splitMap p) := flat_get_bind _ _
  have e₂ : (flat ((splitWorld C).value (splitWorld C).hash x)).run p =
      (flat (Tsig.F (splitWorld C).hash p.1.1.seeds x)).run p := flat_get_bind _ _
  rw [e₁]
  exact h.trans (congrArg _ e₂.symm)

/-- The real world and the split world give one stopped run. -/
theorem splitWorld_run_eq {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) :
    (splitWorld C).world.run distinguisher = (realWorld C).run distinguisher := by
  rw [realWorld_eq]
  refine TableWorld.run_eq_of_flatMap (splitWorld C) (realTable C) splitMap (fun _ => rfl) split_read split_random
    split_value (fun _ _ => by simpa [splitWorld, realTable, flat_pure] using StateMap.pure ()) ?_ distinguisher
  simp only [realTable, splitWorld, bind_pure_comp, simulateQ_map, StateT.run_map,
    OracleSpec.simulateQ_romImpl_liftM_run, Functor.map_map]
  congr 1
  funext master
  simp only [splitMap]
  congr
  ext input
  simp [merge]

/-- Hop 1 holds. -/
theorem splitHop (C : Committee) : SplitHop C := fun distinguisher p => by
  rw [splitWorld_run_eq]

end ThresholdLeanXmss.Tprf

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Split

/-!
# Lazy and eager values of the random oracle at a finite set of inputs

`prefill` says that a run in the random-oracle model keeps its law if the cache first gets uniform
values. These values are at a finite set of inputs that the cache does not hold.

The set is the image of an injective code `S → HashInput`, given by its decoder `decode`.

This is the lazy and eager sampling argument of VCVio `RandomOracle/EagerTable.lean`, for a finite
part of an infinite domain and with coins between the queries.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

/-- A draw whose value is not read has no effect on the law. -/
theorem evalDistEq_bind_const {α β : Type} (mx : ProbComp α) (my : ProbComp β) : (mx >>= fun _ => my) =ᵈ my := by
  let _ : MeasurableSpace β := ⊤
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_const mx my)

/-- Two draws commute if the first one has a countable type. -/
theorem evalDistEq_swap {α β γ : Type} [Countable α] (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ) :
    (mx >>= fun a => my >>= fun b => f a b) =ᵈ (my >>= fun b => mx >>= fun a => f a b) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_swap mx my f
    (measurable_from_prod_countable_right fun _ => Measurable.of_discrete))

variable {S : Type}

/-- A uniform table with one fresh uniform value at one place is a uniform table. -/
theorem evalDistEq_update [Fintype S] [DecidableEq S] {β : Type} (s : S) (f : (S → HashOutput) → ProbComp β) :
    ($ᵗ HashOutput >>= fun v => $ᵗ (S → HashOutput) >>= fun u => f (Function.update u s v)) =ᵈ
      ($ᵗ (S → HashOutput) >>= f) := by
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace HashOutput := ⊤
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update _ _ SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample s f)

variable (decode : HashInput → Option S)

/-- The cache with the value `u s` at each input with the code `s` that the cache does not hold. -/
def overlay (cache : Cache) (u : S → HashOutput) : Cache :=
  QueryCache.ofFn fun input => (cache input).or ((decode input).map u)

theorem overlay_apply (cache : Cache) (u : S → HashOutput) (input : HashInput) :
    overlay decode cache u input = (cache input).or ((decode input).map u) := rfl

theorem overlay_cacheQuery_of_none {cache : Cache} {input : HashInput} (h : decode input = none) (v : HashOutput)
    (u : S → HashOutput) : overlay decode (cache.cacheQuery input v) u = (overlay decode cache u).cacheQuery input v := by
  ext input'
  by_cases he : input' = input
  · subst he
    simp [overlay]
  · simp [overlay, QueryCache.cacheQuery_of_ne _ _ he]

theorem overlay_cacheQuery_of_some [DecidableEq S]
    (hdecode : ∀ input input' s, decode input = some s → decode input' = some s → input = input')
    {cache : Cache} {input : HashInput} {s : S} (h : decode input = some s) (hc : cache input = none)
    (v : HashOutput) (u : S → HashOutput) :
    overlay decode (cache.cacheQuery input v) u = overlay decode cache (Function.update u s v) := by
  ext input'
  by_cases he : input' = input
  · subst he
    simp [overlay, h, hc]
  · rw [overlay_apply, overlay_apply, QueryCache.cacheQuery_of_ne _ _ he]
    cases hd : decode input' with
    | none => rfl
    | some s' =>
      have hs : s' ≠ s := fun hs => he (hdecode _ _ s' hd (hs ▸ h))
      simp [Function.update_of_ne hs]

/-- Lazy and eager values at a finite set of inputs. -/
theorem prefill [Fintype S] [DecidableEq S]
    (hdecode : ∀ input input' s, decode input = some s → decode input' = some s → input = input')
    {α : Type} (oa : RomComp α) (cache : Cache) :
    (simulateQ HashSpec.romImpl oa).run' cache =ᵈ
      ($ᵗ (S → HashOutput) >>= fun u => (simulateQ HashSpec.romImpl oa).run' (overlay decode cache u)) := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a =>
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact (evalDistEq_bind_const _ _).symm
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run'_eq, StateT.run_bind, map_bind]
    rcases t with n | input
    · have hcoin : ∀ c' : Cache, (HashSpec.romImpl (.inl n)).run c' =
          (fun x => (x, c')) <$> (unifSpec.query n : ProbComp _) :=
        fun c' => roSim.run_apply_inl (ro := HashSpec.randomOracle) n c'
      simp only [hcoin, bind_map_left]
      refine (EvalDistEq.bind_right _ fun x => ih x cache).trans ?_
      exact evalDistEq_swap _ _ _
    · have hro : ∀ c' : Cache, (HashSpec.romImpl (.inr input)).run c' =
          match c' input with
          | some v => pure (v, c')
          | none => (fun v => (v, c'.cacheQuery input v)) <$> ($ᵗ HashOutput : ProbComp HashOutput) := fun c' => by
        cases h : c' input with
        | some v => simpa using QueryImpl.withCaching_run_some uniformSampleImpl (t := input) h
        | none => simpa using QueryImpl.withCaching_run_none uniformSampleImpl (t := input) h
      simp only [hro, overlay_apply]
      cases hc : cache input with
      | some v =>
        simp only [Option.some_or, pure_bind]
        exact ih v cache
      | none =>
        simp only [Option.none_or, bind_map_left]
        refine (EvalDistEq.bind_right _ fun v => ih v _).trans ?_
        cases hd : decode input with
        | none =>
          simp only [Option.map_none, overlay_cacheQuery_of_none decode hd]
          exact evalDistEq_swap _ _ _
        | some s =>
          simp only [Option.map_some, pure_bind, overlay_cacheQuery_of_some decode hdecode hd hc]
          have h := evalDistEq_update s fun u =>
            (fun x => x.1) <$> (simulateQ HashSpec.romImpl (k (u s))).run (overlay decode cache u)
          simp only [Function.update_self] at h
          exact h

end ThresholdLeanXmss.Tprf

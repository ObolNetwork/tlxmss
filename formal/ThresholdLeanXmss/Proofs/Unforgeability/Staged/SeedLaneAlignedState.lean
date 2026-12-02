module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCouplingSim
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCouplingSigner

/-!
# Proofs: the cache of the real run from the caches of the simulator

`merged` is the cache of the real run, read from the caches of the simulator and its planted
words. An honest call at a public input or at a base input with the true seed keeps `merged`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

abbrev Cache := XmssSecurity.HashSpec.QueryCache
abbrev Words := Fin UInt32.size → HashOutput

/-- The cache of the real run. A commitment input with the true seed at `p` reads the planted
word. A base input with the true seed reads the private table. Every other input reads the public
cache. -/
def merged (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash) : Cache :=
  ⟨fun x => match commitmentParts x with
    | some (p', e, d) =>
        if p' = p ∧ d = k.seed .bottom e then
          w.elim (h.cache x) (fun v => some (v e.toFin))
        else h.cache x
    | none => match baseParts x with
      | some (b, d) => if d = k.seed b.2.1 b.2.2.1 then h.derived b else h.cache x
      | none => h.cache x⟩

/-! ## The decoders -/

theorem commitmentParts_spec {x : HashInput} {r : PublicParam × UInt32 × Digest}
    (h : commitmentParts x = some r) : x = commitmentInput r.1 r.2.1 r.2.2 := by
  unfold commitmentParts at h
  split at h
  · cases h
    exact Classical.choose_spec ‹_›
  · cases h

theorem baseParts_spec {x : HashInput} {r : BaseKey × Digest} (h : baseParts x = some r) :
    x = r.1.input r.2 := by
  unfold baseParts at h
  split at h
  · cases h
    exact Classical.choose_spec ‹_›
  · cases h

/-- A commitment input fixes its public parameter, its key and its seed. -/
theorem commitmentInput_inj_all {p p' : PublicParam} {e e' : UInt32} {d d' : Digest}
    (h : commitmentInput p e d = commitmentInput p' e' d') : p = p' ∧ e = e' ∧ d = d' := by
  obtain ⟨he, hd⟩ := commitmentInput_inj h
  have h := Hash.Keccak.lanesBytes_injective h
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq] at h
  exact ⟨Hash.Keccak.Lanes2.ext h.1 h.2.1, he, hd⟩

theorem commitmentParts_commitmentInput (p : PublicParam) (e : UInt32) (d : Digest) :
    commitmentParts (commitmentInput p e d) = some (p, e, d) := by
  have hx : ∃ r : PublicParam × UInt32 × Digest,
      commitmentInput p e d = commitmentInput r.1 r.2.1 r.2.2 := ⟨(p, e, d), rfl⟩
  unfold commitmentParts
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  obtain ⟨h1, h2, h3⟩ := commitmentInput_inj_all (Classical.choose_spec hx)
  exact congrArg some (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))

theorem commitmentParts_eq_none {x : HashInput}
    (h : ¬ ∃ (p : PublicParam) (e : UInt32) (d : Digest), x = commitmentInput p e d) :
    commitmentParts x = none := by
  unfold commitmentParts
  exact dite_eq_right_of_eq_false (eq_false fun ⟨r, hr⟩ => h ⟨r.1, r.2.1, r.2.2, hr⟩)

theorem commitmentParts_input (k : BaseKey) (d : Digest) : commitmentParts (k.input d) = none :=
  commitmentParts_eq_none fun ⟨p, e, d', h⟩ =>
    commitmentInput_ne_thInput p k.1 e d' _ _ h.symm

theorem baseParts_input (k : BaseKey) (d : Digest) : baseParts (k.input d) = some (k, d) := by
  have hx : ∃ r : BaseKey × Digest, k.input d = r.1.input r.2 := ⟨(k, d), rfl⟩
  unfold baseParts
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  obtain ⟨h1, h2⟩ := BaseKey.input_inj (Classical.choose_spec hx)
  exact congrArg some (Prod.ext h1.symm h2.symm)

theorem baseParts_eq_none {x : HashInput} (h : ¬ ∃ (k : BaseKey) (d : Digest), x = k.input d) :
    baseParts x = none := by
  unfold baseParts
  exact dite_eq_right_of_eq_false (eq_false fun ⟨r, hr⟩ => h ⟨r.1, r.2, hr⟩)

/-- The kernel unfolds `merged` at a point with this rewrite, and never by `dsimp`. -/
theorem toFn_mk_apply (F : (x : HashInput) → Option HashOutput) (x : HashInput) :
    (QueryCache.mk F : Cache) x = F x := rfl

theorem merged_input (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    (b : BaseKey) : merged k p w h (b.input (k.seed b.2.1 b.2.2.1)) = h.derived b := by
  delta merged
  rw [toFn_mk_apply, commitmentParts_input, baseParts_input]
  simp only [↓reduceIte]

theorem merged_plain (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    {x : HashInput} (hc : commitmentParts x = none) (hb : baseParts x = none) :
    merged k p w h x = h.cache x := by
  delta merged
  rw [toFn_mk_apply, hc, hb]

theorem merged_cache_update (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    {x y : HashInput} (u : HashOutput) (hne : y ≠ x) :
    merged k p w { h with cache := h.cache.cacheQuery x u } y = merged k p w h y := by
  delta merged
  conv_lhs => rw [toFn_mk_apply]
  conv_rhs => rw [toFn_mk_apply]
  have hc : (h.cache.cacheQuery x u).toFn y = h.cache.toFn y := QueryCache.cacheQuery_of_ne _ _ hne
  generalize commitmentParts y = cp
  generalize baseParts y = bp
  rcases cp with _ | ⟨p', e, d⟩ <;> rcases bp with _ | ⟨b, d'⟩ <;> simp only [hc]

theorem merged_derived_update (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    {b : BaseKey} {y : HashInput} (u : HashOutput) (hne : y ≠ b.input (k.seed b.2.1 b.2.2.1)) :
    merged k p w { h with derived := Function.update h.derived b (some u) } y =
      merged k p w h y := by
  delta merged
  conv_lhs => rw [toFn_mk_apply]
  conv_rhs => rw [toFn_mk_apply]
  have hd : ∀ b' d, baseParts y = some (b', d) → d = k.seed b'.2.1 b'.2.2.1 →
      Function.update h.derived b (some u) b' = h.derived b' := fun b' d hb hd =>
    Function.update_of_ne (fun hbb => hne (by subst hbb hd; exact baseParts_spec hb)) _ _
  generalize commitmentParts y = cp
  generalize hbp : baseParts y = bp
  rcases cp with _ | ⟨p', e, d⟩ <;> rcases bp with _ | ⟨b', d'⟩
  · rfl
  · by_cases hdd : d' = k.seed b'.2.1 b'.2.2.1
    · simp only [hdd, ↓reduceIte]
      exact hd b' _ hbp hdd
    · simp only [hdd, ↓reduceIte]
  · rfl
  · rfl

theorem merged_commitment (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    {x : HashInput} {p' : PublicParam} {e : UInt32} {d : Digest}
    (hc : commitmentParts x = some (p', e, d)) :
    merged k p w h x = if p' = p ∧ d = k.seed .bottom e then
      w.elim (h.cache x) (fun v => some (v e.toFin)) else h.cache x := by
  delta merged
  rw [toFn_mk_apply, hc]

theorem merged_base (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    {x : HashInput} {b : BaseKey} {d : Digest} (hc : commitmentParts x = none)
    (hb : baseParts x = some (b, d)) :
    merged k p w h x = if d = k.seed b.2.1 b.2.2.1 then h.derived b else h.cache x := by
  delta merged
  rw [toFn_mk_apply, hc, hb]

/-! ## The honest step -/

theorem eagerTrace_map_fresh {γ : Type} (t : SeedTable) (f : HashOutput → γ) :
    (simulateQ (eagerTraceImpl t) (f <$> liftProbComp (Index := SI) ($ᵗ HashOutput))).run =
      (fun u => (f u, ([] : ActionTrace SI))) <$> ($ᵗ HashOutput) := by
  erw [simulateQ_map, WriterT.run_map', simulate_eagerTrace_liftProbComp]
  simp [Functor.map_map]

theorem derivedHash_run_none (h : SimHash) (b : BaseKey) (hder : h.derived b = none) :
    (derivedHash b).run h =
      (fun u => (u, { h with derived := Function.update h.derived b (some u) })) <$>
        liftProbComp (Index := SI) ($ᵗ HashOutput) := by
  simp [derivedHash, freshOutput, hder, StateT.run_map]

theorem publicHash_run_none (h : SimHash) (x : HashInput) (hcache : h.cache x = none) :
    (publicHash x).run h =
      (fun u => (u, { h with cache := h.cache.cacheQuery x u })) <$>
        liftProbComp (Index := SI) ($ᵗ HashOutput) := by
  simp [publicHash, freshOutput, hcache, StateT.run_map]

/-- An honest call at an input that `merged` reads from the public cache. -/
theorem publicHash_step (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    (t : SeedTable) (x : HashInput) (hx : ∀ h : SimHash, merged k p w h x = h.cache x) :
    ∃ W : ProbComp (HashOutput × SimHash),
      (simulateQ (eagerTraceImpl t) ((publicHash x).run h)).run =
        (fun z => (z, ([] : ActionTrace SI))) <$> W ∧
      (XmssSecurity.HashSpec.randomOracle x).run (merged k p w h) =
        (fun z => (z.1, merged k p w z.2)) <$> W := by
  rcases hcache : h.cache x with _ | u
  · refine ⟨(fun u => (u, { h with cache := h.cache.cacheQuery x u })) <$>
      ($ᵗ HashOutput), ?_, ?_⟩
    · rw [publicHash_run_none h x hcache, eagerTrace_map_fresh, Functor.map_map]
    · rw [QueryImpl.withCaching_run_none _ (by rw [hx, hcache])]
      simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun u => ?_)
      refine congrArg _ (QueryCache.ext fun y => ?_)
      by_cases hy : y = x
      · subst hy
        simp [hx]
      · rw [merged_cache_update _ _ _ _ _ hy, QueryCache.cacheQuery_of_ne _ _ hy]
  · refine ⟨pure (u, h), ?_, ?_⟩
    · simp [publicHash, hcache]
    · rw [QueryImpl.withCaching_run_some _ (by rw [hx, hcache])]
      simp

/-- An honest call at a base input with the true seed. -/
theorem derivedHash_step (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
    (t : SeedTable) (b : BaseKey) :
    ∃ W : ProbComp (HashOutput × SimHash),
      (simulateQ (eagerTraceImpl t) ((derivedHash b).run h)).run =
        (fun z => (z, ([] : ActionTrace SI))) <$> W ∧
      (XmssSecurity.HashSpec.randomOracle (b.input (k.seed b.2.1 b.2.2.1))).run (merged k p w h) =
        (fun z => (z.1, merged k p w z.2)) <$> W := by
  rcases hder : h.derived b with _ | u
  · refine ⟨(fun u => (u, { h with derived := Function.update h.derived b (some u) })) <$>
      ($ᵗ HashOutput), ?_, ?_⟩
    · rw [derivedHash_run_none h b hder, eagerTrace_map_fresh, Functor.map_map]
    · rw [QueryImpl.withCaching_run_none _ (by rw [merged_input, hder])]
      simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun u => ?_)
      refine congrArg _ (QueryCache.ext fun y => ?_)
      by_cases hy : y = b.input (k.seed b.2.1 b.2.2.1)
      · subst hy
        simp [merged_input]
      · rw [merged_derived_update _ _ _ _ _ hy, QueryCache.cacheQuery_of_ne _ _ hy]
  · refine ⟨pure (u, h), ?_, ?_⟩
    · simp [derivedHash, hder]
    · rw [QueryImpl.withCaching_run_some _ (by rw [merged_input, hder])]
      simp

end LeanXmssStaged

end

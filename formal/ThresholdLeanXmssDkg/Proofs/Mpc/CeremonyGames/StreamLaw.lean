module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.StreamKeys
public import ThresholdLeanXmssDkg.Proofs.Mpc.Law

/-!
# The PRF advantage of two games with one law

Two games whose forms with the hidden streams have one law in each context from each world that
`good` holds for have one PRF advantage of `prgReduction`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {C : Committee}

/-- **Stream cache.** At each stream input, the cache holds the AES answer under the given keys.
-/
private def keyStreams (aes : Aes) (keys : KeyName C × Seed → BitVec 128) :
    (StreamInput C →ₒ Bit).QueryCache :=
  QueryCache.ofFn fun x => some (aes.eval (keys x.1) x.2)

/-- With a fixed table of AES keys, `keyTableImpl` is the world whose stream cache is
`keyStreams`. -/
private theorem keyTableImpl_run_eq_world (aes : Aes) (keys : KeyName C × Seed → BitVec 128) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (cache : HashSpec.QueryCache) :
    (fun p => (p.1, (p.2, keyStreams aes keys))) <$> (simulateQ (keyTableImpl aes keys) oa).run cache =
      (simulateQ worldImpl oa).run (cache, keyStreams aes keys) := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp
  | query_bind t k ih =>
    have step : (fun p => (p.1, (p.2, keyStreams aes keys))) <$> (keyTableImpl aes keys t).run cache =
        (worldImpl t).run (cache, keyStreams aes keys) := by
      rcases t with n | x | x
      · simp [keyTableImpl, worldImpl]
      · rfl
      · simp [keyTableImpl, worldImpl, keyStreams, QueryCache.ofFn_apply]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, StateT.run_bind, map_bind]
    rw [← step, bind_map_left]
    exact bind_congr fun p => ih p.1 p.2

/-- With a fixed table of AES keys, the run of `keyTableImpl` is the law from the world with the
stream cache `keyStreams`. -/
private theorem keyTableImpl_run'_eq_law (aes : Aes) (keys : KeyName C × Seed → BitVec 128) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (cache : HashSpec.QueryCache) :
    (simulateQ (keyTableImpl aes keys) oa).run' cache = law oa (cache, keyStreams aes keys) := by
  rw [law, StateT.run'_eq, StateT.run'_eq, ← keyTableImpl_run_eq_world, Functor.map_map]

/-- Two games with one law in each context have one probability of acceptance from each world
that `good` holds for. -/
private theorem prEvent_law_eq_of_lawEq {good : World HashSpec C → Prop}
    {game₁ game₂ : OracleComp (unifSpec + StreamWorld HashSpec C) Bool}
    (h : LawEq good game₁ game₂) (w : World HashSpec C) (hw : good w) :
    Pr{let b ← law game₁ w}[b = true] = Pr{let b ← law game₂ w}[b = true] := by
  simpa only [bind_pure] using h Bool pure w (fun b => b = true) hw

/-- If the hidden-stream games have the same law in every context from the given hash cache, their
reductions have the same PRF advantage. -/
theorem streamAdvantage_eq_of_lawEq (aes : Aes) (real : Hash C (OracleComp (unifSpec + HashSpec)))
    (cache : HashSpec.QueryCache) (D : Coalition C) {good : World HashSpec C → Prop}
    (hgood : ∀ s, good (cache, s))
    (game₁ game₂ : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (h : LawEq good (game₁ (hiddenHash real D)) (game₂ (hiddenHash real D))) :
    streamAdvantage aes real cache D game₁ = streamAdvantage aes real cache D game₂ := by
  have ideal : ∀ game : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      Pr{let b ← (PRFScheme.prfIdealExperiment (prgReduction cache (game (hiddenHash real D))))}[b =
        true] = Pr{let b ← law (game (hiddenHash real D)) (cache, ∅)}[b = true] := fun game => by
    rw [prfIdealExperiment_prgReduction, law]
  have realExp : ∀ game : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      (hiddenStreams (C := C) aes).prfRealExperiment (prgReduction cache (game (hiddenHash real D))) =
        (hiddenStreams (C := C) aes).keygen >>= fun keys =>
          law (game (hiddenHash real D)) (cache, keyStreams aes keys) := fun game => by
    rw [prfRealExperiment_prgReduction]
    exact bind_congr fun keys => keyTableImpl_run'_eq_law aes keys _ cache
  have realEq : Pr{let b ← ((hiddenStreams (C := C) aes).prfRealExperiment
        (prgReduction cache (game₁ (hiddenHash real D))))}[b = true] =
      Pr{let b ← ((hiddenStreams (C := C) aes).prfRealExperiment
        (prgReduction cache (game₂ (hiddenHash real D))))}[b = true] := by
    rw [realExp, realExp]
    exact prEvent_bind_congr _ _ _ _ _ fun keys =>
      prEvent_law_eq_of_lawEq h _ (hgood _)
  have idealEq : Pr{let b ← (PRFScheme.prfIdealExperiment
        (prgReduction cache (game₁ (hiddenHash real D))))}[b = true] =
      Pr{let b ← (PRFScheme.prfIdealExperiment
        (prgReduction cache (game₂ (hiddenHash real D))))}[b = true] := by
    rw [ideal, ideal]
    exact prEvent_law_eq_of_lawEq h _ (hgood _)
  unfold streamAdvantage
  rw [PRFScheme.prfAdvantage, PRFScheme.prfAdvantage, MeasureTheory.Measure.boolDist,
    MeasureTheory.Measure.boolDist, ← prEvent_eq_evalDist_singleton,
    ← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton,
    ← prEvent_eq_evalDist_singleton, realEq, idealEq]

end ThresholdLeanXmss.Mpc

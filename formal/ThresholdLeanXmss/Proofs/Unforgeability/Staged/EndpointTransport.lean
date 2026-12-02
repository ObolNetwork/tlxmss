module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSteps
public import EthLib.Cryptography.Proofs.HashSig.ProgrammedTable

/-!
# Proofs: the prepared run has the law of the actual run

The private fetches of `WarmKeys` only fill the random oracle before the adversary runs.
So they do not change the law of the keys, of the output of the adversary, of its log or of the
check.
A collision of the final cache is fresh after a preparation that adds no collision.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheView.digestAt HashInput HashSpec OracleWorld
    Rom.AdaptiveFreshDigestCollisionWith topLifetime)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The game after key generation, with the keys in its result. -/
noncomputable def runAfterKeys {α β : Type}
    (main : PublicKeyA → OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × SLog → OracleComp OracleWorld β) (keys : PublicKeyA × StateE) :
    OracleComp OracleWorld ((PublicKeyA × StateE) × (α × SLog) × β) := do
  let y ← runWithSigner schemeEager (main keys.1) keys.2
  let b ← post keys.1 y
  pure (keys, y, b)

/-- The prepared run has the law of the actual run, for the result with initial keys.

This holds for each start law with the left marginal of `Starts`. -/
theorem publicTransport (j : StartLaw)
    (hj : (Prod.fst <$> j) =ᵈ ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) :
    PublicTransport j := by
  intro α β main post
  have hleft : (fun r => r.1) <$> stagedRun main post =
      (simulateQ HashSpec.romImpl (keyGenE >>= runAfterKeys main post)).run' ∅ := rfl
  have hright : (fun z => z.1.1) <$> preparedRun j main post =
      (Prod.fst <$> j) >>= fun x =>
        (simulateQ HashSpec.romImpl (runAfterKeys main post x.1)).run' x.2 := by
    simp only [preparedRun, runAfterKeys, map_bind, bind_map_left, StateT.run'_eq,
      bind_pure_comp, Functor.map_map]
  rw [hleft, hright]
  refine EvalDistEq.trans ?_ (hj.symm.bind_left _)
  simp only [WarmKeys, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc,
    simulateQ_pure, StateT.run_pure, pure_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun keys _ => ?_
  have h := HashSig.evalDist_presample_computation (runAfterKeys main post keys.1)
    (Xmss.ofFnInOrder topLifetime fun b => schemeEager.sign keys.1.2 (.tree b)) keys.2
  simpa only [StateT.run'_eq] using h

/-! ## A clean warm cache -/

/-- A collision against the cache of the view is fresh after a clean preparation.

Take `base ≤ warm ≤ final` and a fixed target map, and let `base` and `warm` have no collision.
Then a collision of `base` and `final` is a collision of `warm` and `final`. -/
theorem adaptiveFreshDigestCollisionWith_of_clean {base warm final : QueryCache HashSpec}
    {t : HashInput → HashInput} (hbase : base ≤ warm) (hwarm : warm ≤ final)
    (hclean : ¬ Rom.AdaptiveFreshDigestCollisionWith base warm t)
    (h : Rom.AdaptiveFreshDigestCollisionWith base final t) :
    Rom.AdaptiveFreshDigestCollisionWith warm final t := by
  obtain ⟨input, output, targetOutput, hfinal, hnone, htarget, hdigest⟩ := h
  refine ⟨input, output, targetOutput, hfinal, ?_, hbase htarget, hdigest⟩
  cases hw : warm input with
  | none => rfl
  | some old =>
      have hinput : Concrete.CacheView.digestAt warm input =
          Concrete.CacheView.digestAt final input := by
        simp only [Concrete.CacheView.digestAt, hw, hwarm hw]
      have htargetDigest : Concrete.CacheView.digestAt warm (t input) =
          Concrete.CacheView.digestAt final (t input) := by
        simp only [Concrete.CacheView.digestAt, hbase htarget, hwarm (hbase htarget)]
      exact absurd ⟨input, old, targetOutput, hw, hnone, htarget,
        hinput.trans (hdigest.trans htargetDigest.symm)⟩ hclean

end LeanXmssStaged.CappedChain

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplaySteps
public import ThresholdLeanXmss.Proofs.Bytes.TreeRefinement

/-!
# The canonical signature and the replay facts for the staged hop

- `canonicalInvariant : CanonicalInvariant C`. The kept signature is the fixed result of `cold`, and
  the signature of the staged signer after the game is the same fixed result.
- `honestSignature_eq_cold` takes a fixed hash that agrees with the random oracle. The honest result
  of the threshold dealer is then the result of `cold`, also when it fails.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReplayFacts

open OracleComp OracleSpec DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (IdealKey StateA signFrom signWithTrials_eq_signFrom)
open LeanXmssStaged.CappedChain (KeptResolve)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The canonical signature -/

/-- The kept signature is the fixed result of `cold`, and so is the signature of the staged signer
after the game. -/
theorem canonicalInvariant : CanonicalInvariant C := by
  intro A trace h σ hbound hsign
  obtain ⟨w, ⟨-, hw⟩, hstate, -, cache, hv, result, hres, hcanon⟩ := replayInv_reachable A trace h
  rw [hstate] at hbound hsign
  obtain ⟨m, hb, hsaved⟩ := hw.saved _ σ hsign
  rw [hbound, Option.some.injEq] at hb
  subst hb
  have hle₁ := (LeanXmssStaged.run_liftM_hash (LeanXmssStaged.verifyA Unforgeability.H trace.publicKey trace.output.message
    trace.output.signature) w.cache (trace.verified, cache) hv).1
  obtain ⟨hle₂, hrun, -⟩ := LeanXmssStaged.run_liftM_hash (Internal.signWithTrials Unforgeability.H
    (w.signer.key.prf Unforgeability.H) w.signer.secretKey trace.forgery.signature.leafIndex trace.forgery.message
    (hashTrials Unforgeability.H)) cache result hres
  have hcold := cold_of_resolves (keptResolve_mono hw.keyCache (hle₁.trans hle₂)) hrun
  rw [hcanon, hcold.unique (hsaved.mono (hle₁.trans hle₂))]
  rfl

/-! ## The honest result of the threshold dealer -/

/-- The honest result of the dealer is the result of `cold` under a total answer function. The
fixed hash agrees with that function on each lane input, the derivations of the dealer are the
ideal key, and the key is related to the dealer. -/
theorem honestSignature_eq_cold {oracle : QueryImpl HashSpec Id} {h : Tsig.Hash C Id} {dealer : Tsig.Dealer C}
    {k : IdealKey} {sk : SecretKey}
    (hlanes : ∀ x, h.lanes x = evalWithAnswerFn oracle (Unforgeability.H x))
    (hprf : Tsig.dealerPrf h dealer = k.prf h.lanes)
    (hrel : Tsig.RelatedKey h dealer { sk with schemeSeed := ⟨0, 0, 0, 0⟩, cache := [] })
    (e : LeafIndex) (m : Message) :
    (Tsig.honestSignature h dealer e m).run = (evalWithAnswerFn oracle (cold k sk.publicParam sk.top e m)).toOption := by
  rw [Tsig.honestSignature_eq_signWithTrials (hash := h) (dealer := dealer) hrel e m, hprf]
  unfold cold
  rw [evalWithAnswerFn_map, Xmss.signWithTrials_map_monad (m' := Id)
    (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn oracle x : Id β))
    (fun _ => rfl) (fun x f => evalWithAnswerFn_bind oracle x f)]
  have hH : (fun x => evalWithAnswerFn oracle (Unforgeability.H x)) = h.lanes := funext fun x => (hlanes x).symm
  have hP : (fun P a s => evalWithAnswerFn oracle (k.prf Unforgeability.H P a s)) = k.prf h.lanes := by
    funext P a s
    cases a <;> simp only [IdealKey.prf, evalWithAnswerFn_pure, hlanes] <;> rfl
  simp only [hH, hP]
  rfl

end ThresholdLeanXmss.Reduction.ReplayFacts

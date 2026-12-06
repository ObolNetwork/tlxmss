module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Quorum

/-!
# A forger with zero queries
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

attribute [local instance] Tsig.digestAdd Tsig.digestZero Tsig.digestAddCommMonoid

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

variable {E : Type}
attribute [local instance] Classical.propDecidable

/-- A forger with top sessions that sends nothing, starts no ceremony, makes no request and gives
`forgery`. -/
def searchDkgTopForger (forgery : Tsig.Forgery) : Signing.DkgForger hs C E :=
  ⟨honestNet, pure forgery⟩

/-- The forger that searches meets the three budgets of `DkgSecurityPreservation` at 0. -/
theorem searchDkgTopForger_budgets (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
    (forgery : Tsig.Forgery) :
    Signing.DkgForgerHashBounded circuits settings ceremonies
        (searchDkgTopForger (hs := hs) (C := C) (E := E) forgery) 0 ∧
      Signing.DkgForgerRequestBounded (searchDkgTopForger (hs := hs) (C := C) (E := E) forgery) 0 ∧
      Signing.DkgForgerTopBounded (searchDkgTopForger (hs := hs) (C := C) (E := E) forgery) 0 :=
  ⟨⟨0, 0, 0, by simp, trivial, fun _ _ => trivial, trivial⟩, trivial, trivial⟩

end ThresholdLeanXmss.Dkg.TreeGeneration

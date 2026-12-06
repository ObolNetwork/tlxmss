module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Statements

/-!
# A ceremony adversary with no queries
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

section Tests

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

/-- The adversary that starts no ceremony and guesses `guess`, with the oracle with no query. -/
def idleCeremonyAdversary (guess : Bool) : CeremonyAdversary hs C E noAux where
  net := honestNet
  main := pure guess

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The idle adversary has the hash budget 0. So the claims have an adversary with no oracle
call. -/
theorem idleCeremonyAdversary_budget (circuits : RowCircuits) (settings : Settings)
    (ceremonies : ℕ) (guess : Bool) :
    CeremonyHashBounded circuits settings ceremonies
      (idleCeremonyAdversary (hs := hs) (C := C) (E := E) guess) 0 :=
  ⟨0, 0, 0, 0, 0, by simp, trivial, fun _ _ => trivial, trivial, trivial, fun _ _ x => x.elim⟩

end Tests

end ThresholdLeanXmss.Dkg.TreeGeneration

module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Game
public import ThresholdLeanXmssDkg.Proofs.Signing.Budget

/-!
# Emulation of top signing sessions

The game uses the ideal process of Goldwasser and Lindell and the static-coalition simulator of
PRAWNS, Theorem 5.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {C : Committee}

/-- **The top session error** accounts for a query at a hidden key, a key collision and a failed
search for a top signature. -/
def topSessionError (C : Committee) (q : ℕ) : ℝ :=
  ((q * (termCount C + C.n ^ 2) + (termCount C + C.n ^ 2) ^ 2 : ℕ) : ℝ) / 2 ^ 256 +
    2 ^ LAYER_HEIGHT * searchFailure

/-- **Top session emulation** compares a static forger with hash budget `q` and unrestricted
requests to `topReduction` on the byte oracle from `baseCache Th`. The dealer-game bound adds
`topSessionError C q` and the probability of a second opening. The fixed hash gives no bound for
that event. -/
def topSessionEmulation (Th : HashInput → HashOutput) : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C) (q : ℕ),
    (∀ out, IsQueryBoundP (B.main out) (IsTopForgerHash HashSpec C) q) →
      accepts (baseCache Th) (topForgeryGame (Tsig.romHash C) D B) ≤
        (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (baseModel Th)
            (topReduction (Tsig.romHash C) D B)).toReal +
          topSessionError C q + accepts (baseCache Th) (topBindingGame (Tsig.romHash C) D B)

end ThresholdLeanXmss.Dkg.TreeGeneration

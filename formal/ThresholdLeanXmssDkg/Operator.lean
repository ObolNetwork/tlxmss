module

public import ThresholdLeanXmssDkg.Trees

/-!
# The DKG: what an operator holds

The kept outputs of one operator, the outputs of all operators, and the context of one operator in a
ceremony.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

/-- The outputs that one operator holds, each the first output of its own runs that a vote keeps. -/
structure OperatorState (C : Committee) where
  keys : Option (Tsig.Keys C)
  top : Option HeldTop
  bottom : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree

/-- The PRSS keys of one operator in one ceremony (CDI05). -/
structure PrssKeys (C : Committee) where
  term : C.Term → Seed
  pair : C.Party → Seed

/-- Operator `i` in one ceremony. -/
structure Context (C : Committee) where
  self : C.Party
  keys : Tsig.Keys C
  prss : PrssKeys C

end ThresholdLeanXmss.Dkg

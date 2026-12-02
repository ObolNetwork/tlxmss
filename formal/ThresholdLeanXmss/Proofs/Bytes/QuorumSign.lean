module

public import ThresholdLeanXmss.Sign

/-!
# The signature of an honest quorum for a fixed hash
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {C : Committee}

variable (hash : Hash C Id)

/-- The signature that the honest quorum `J` outputs at a leaf index, with a fixed hash. -/
def quorumSign (dealer : Dealer C) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) :
    Option Signature := Id.run do
  let some tree ← bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex)
    | return none
  -- Round 1 opens `ρ = F(A_rnd(e))`. The check of `c_e` and the search give the codeword.
  let round1 j := (eval hash (dealer.keys j) j J (.randomizer .bottom leafIndex) message).run
  let c := tree.commitments[keyOf leafIndex]
  let some (randomizer, x) ← signCodeword hash dealer.publicParam c leafIndex message (combine J round1)
    | return none
  let round2 j := ((signRound2 hash (dealer.keys j) j J c leafIndex message round1).run).getD
    (Vector.replicate V none)
  -- Round 2 opens the chain parts, and `Combine'` unmasks them with the row of `cpk`.
  let chainValues := combineChains J tree.cpk[keyOf leafIndex] x round2
  let path ← treePath hash dealer.publicParam .bottom tree.ends leafIndex.toNat
  return some ⟨leafIndex, ⟨randomizer, chainValues, path⟩, tree.topSignature⟩

end ThresholdLeanXmss.Tsig

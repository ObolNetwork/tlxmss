module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayFailed
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayKey

/-!
# The replay of each saved `find` at the end of each reachable run

`findsObligations` joins the replay invariant, the key family and `FindsAll` in one invariant with
the obligations of `keeps_handler`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReplayFailed

open OracleComp OracleSpec DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (StateA PublicKeyA schemeA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.ReplayFacts
open ThresholdLeanXmss.Reduction.ReplayKey

variable {C : Committee}

/-- The replay invariant, the key family and `FindsAll` meet the obligations. -/
theorem findsObligations (pk : PublicKeyA) (initial : StateA) :
    Obligations (C := C) pk fun w => KeyReplay pk initial w ∧ FindsAll w where
  frame w w' hw hframe := ⟨(keyObligations pk initial).frame w w' hw.1 hframe, hw.2.frame hframe⟩
  query t w hw z hz := ⟨(keyObligations pk initial).query t w hw.1 z hz, FindsAll.query t w ⟨hw.1.1.2, hw.2⟩ z hz⟩
  opening e w hw z hz :=
    ⟨(keyObligations pk initial).opening e w hw.1 z hz, findsAll_opening e w ⟨hw.1.1.2, hw.2⟩ z hz⟩
  find e w hw z hz := ⟨(keyObligations pk initial).find e w ⟨hw.1.1, hw.2⟩ z hz,
    findsAll_find e w ⟨hw.1.1.1.2, hw.1.2, hw.2⟩ z hz⟩
  sign e w hw z hz := ⟨(keyObligations pk initial).sign e w ⟨hw.1.1, hw.2⟩ z hz,
    findsAll_sign e w ⟨hw.1.1.1.2, hw.1.2⟩ z hz⟩
  tree b w hw z hz := ⟨⟨((keyObligations pk initial).tree b w hw.1 z hz).1,
    findsAll_tree pk b w ⟨hw.1.1.2, hw.2⟩ z hz⟩, ((keyObligations pk initial).tree b w hw.1 z hz).2⟩
  bind w e m hw hm := ⟨(keyObligations pk initial).bind w e m hw.1 hm, hw.2.bind e m hm⟩
  alternative w e combined seed hw hopen hne hcache :=
    ⟨(keyObligations pk initial).alternative w e combined seed hw.1 hopen hne hcache, hw.2.alternative _⟩

end ThresholdLeanXmss.Reduction.ReplayFailed

module

public import ThresholdLeanXmssDkg.Proofs.Dealer.HybridStep

/-!
# Forgery tests in the dealer hybrid

The test with held keys and the dealer test agree in law when the state, trees and released
operators satisfy the hybrid invariant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (aes : Aes) (D : Coalition C)

/-- **Dealer forgery test**. Verify under the held top tree. If the log releases a quorum,
compare the forgery with the dealer's honest signature for the requested leaf. -/
def dealerTest (top : GenTree) (stD : Tsig.SignerState C) (log : QueryLog (Tsig.OperatorSpec C))
    (forgery : Tsig.Forgery) : OracleComp (unifSpec + StreamWorld HashSpec C) Bool := do
  let verified ← verifyWith (hiddenHash (romHash C aes) D).toHash.lanes
    ⟨top.root, stD.dealer.publicParam⟩ forgery.message forgery.signature
  if (Tsig.signersAt log forgery.signature.leafIndex forgery.message).card < C.t then pure verified
  else (fun honest => verified && decide (honest ≠ some forgery.signature)) <$>
    (Tsig.bottomOnce (hiddenHash (romHash C aes) D).toHash stD (Tsig.treeOf forgery.signature.leafIndex)
      >>= fun r => honestRest (hiddenHash (romHash C aes) D).toHash stD.dealer
        forgery.signature.leafIndex forgery.message r.1)

variable {aes D}

private theorem HybridGood.mono {held : Held C} {stD : Tsig.SignerState C} {top : GenTree} {s : SignSide C}
    {w w' : World HashSpec C} (h : HybridGood aes D held stD top s w) (le : w ≤ w') :
    HybridGood aes D held stD top s w' :=
  ⟨h.1.mono le, fun b gen hb => (h.2.1 b gen hb).mono le, fun b t ρ hb => (h.2.2.1 b t ρ hb).mono le,
    h.2.2.2⟩

/-- On the held keys of the dealer, the test of `signAux` and `dealerTest` on the mapped state
have one law in each context, in each world with `HybridGood`. -/
theorem signTest_lawEq_dealerTest {held : Held C} {stD : Tsig.SignerState C} {top : GenTree}
    (h : HeldDealer D held stD top) (s : SignSide C) (forgery : Tsig.Forgery) :
    LawEq (HybridGood aes D held stD top s)
      (simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
        (signTest (hiddenHash (romHash C aes) D).toHash.lanes D held.public s.1 forgery))
      (dealerTest aes D top (dealerStateOf stD s.1) s.2 forgery) := by
  set H := (hiddenHash (romHash C aes) D).toHash
  refine LawEq.of_fact (fun w hw => hw.2.2.2.2.1 forgery.signature.leafIndex forgery.message)
    fun released => ?_
  rw [simulateQ_signTest_eq_honestRest H D held stD s.1 forgery top h.keys h.seeds h.param h.heldTop]
  unfold dealerTest
  rw [released]
  refine LawEq.bind (fun _ _ hw le => hw.mono le) (LawEq.refl _ _) fun verified => ?_
  split_ifs with hc
  · exact LawEq.refl _ _
  -- A released quorum includes an honest operator whose logged second-round answer requires the tree.
  have hD : D.1 ⊆ Tsig.signersAt s.2 forgery.signature.leafIndex forgery.message := by
    rw [← released]
    exact Finset.subset_union_left
  have hlt : D.1.card < (Tsig.signersAt s.2 forgery.signature.leafIndex forgery.message).card := by
    have := D.2
    have := C.one_le_t
    omega
  obtain ⟨i, hi, hiD⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine LawEq.of_fact (fun w hw => hw.2.2.2.2.2 forgery.signature.leafIndex forgery.message i hi hiD)
    fun hb => ?_
  obtain ⟨gen, hgen⟩ := Option.isSome_iff_exists.1 hb
  have build := signBottomAt_lawEq_bottomOnce aes D held stD s.1
    (Tsig.treeOf forgery.signature.leafIndex) top gen h.keys h.seeds h.param h.heldTop hgen h.toTop
  simp only [map_eq_bind_pure_comp, bind_assoc]
  exact LawEq.bind_left (lawEq_of_imp build (good := HybridGood aes D held stD top s)
    fun w hw => ⟨hw.1, hw.2.1 _ gen hgen⟩) _

/-- **`dealerTest` is `Tsig.checkForgery`** on the settled trees of the dealer, for the public key
of the held top tree and a secret state with the values of the dealer. -/
theorem dealerTest_lawEq_checkForgery (top : GenTree) (stD : Tsig.SignerState C)
    (log : QueryLog (Tsig.OperatorSpec C)) (forgery : Tsig.Forgery) (out : Tsig.PublicOutput)
    (sk : Tsig.SignerState C) (hsk : sk.dealer = stD.dealer)
    (hout : out.publicKey = ⟨top.root, stD.dealer.publicParam⟩) :
    LawEq (DealerTreesSettled (hiddenHash (romHash C aes) D).toHash stD)
      (dealerTest aes D top stD log forgery)
      (Tsig.checkForgery (Tsig.scheme C (hiddenHash (romHash C aes) D).toHash) out sk
        (forgery, log)) := by
  set H := (hiddenHash (romHash C aes) D).toHash
  have up : ∀ w w', DealerTreesSettled H stD w → w ≤ w' → DealerTreesSettled H stD w' :=
    fun _ _ hw le b t ht => (hw b t ht).mono le
  unfold dealerTest Tsig.checkForgery
  simp only [Tsig.scheme, hout, hsk]
  refine LawEq.bind up (LawEq.refl _ _) fun verified => ?_
  split_ifs
  · exact LawEq.of_eq (by simp)
  · have honest := bottomOnce_honestRest_lawEq H stD forgery.signature.leafIndex forgery.message
    have h2 := LawEq.bind_left honest fun h =>
      (pure (decide (h ≠ some forgery.signature)) >>= fun fresh =>
        (pure (verified && fresh) : OracleComp (unifSpec + StreamWorld HashSpec C) Bool))
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind] at h2 ⊢
    exact h2

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

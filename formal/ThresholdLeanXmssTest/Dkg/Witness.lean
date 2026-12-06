module

public import ThresholdLeanXmssTest.Dkg.Solo
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Inhabitants for the singleton budget test

The binary field of degree 128 supplies the check constants.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

abbrev TestField := GaloisField 2 elementBits

def term : single.Term := ⟨∅,rfl⟩
theorem held (T : single.Term) (i : single.Party) : i ∈ single.holders T := by
  have h : T.1.card = 0 := T.2
  simp [Committee.holders, Finset.card_eq_zero.mp h]

def basis : Module.Basis (Fin elementBits) Bit TestField :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 (by decide : elementBits ≠ 0))
def index (i : Fin (2 ^ wordBits)) : Fin elementBits := i.castLE (by decide)

/-- Public constants for the actual singleton over the degree-128 binary field. -/
def testConstants : Constants single TestField where
  point := ⟨fun _ => 1, fun i j _ => (only_eq i).trans (only_eq j).symm⟩
  point_ne_zero := fun _ => one_ne_zero
  pairs := fun _ => Finset.univ
  pairs_unique := fun _ => ⟨onlyOperator,Finset.mem_univ _,fun j _ => only_eq j⟩
  pairs_held := fun i ab _ => ⟨held ab.1 i,held ab.2 i⟩
  filled := ⟨fun _ => term, fun i j _ => (only_eq i).trans (only_eq j).symm⟩
  filled_held := fun _ => held _ _
  collector := fun _ => (term,onlyOperator)
  collector_held := fun _ => held _ _
  owner := fun _ => onlyOperator
  owner_held := fun _ => held _ _
  publicTerm := term
  weight := basis ∘ index
  weight_independent := basis.linearIndependent.comp index (fun _ _ h => Fin.ext (congrArg (fun j : Fin elementBits => j.val) h))
  encode := basis.equivFun.toEquiv

/-- A fixed completed public input for the count claim. -/
def testPublic : TopPublic single := ⟨⟨⟨0,0⟩,⟨0,0⟩⟩,genOpened 0 [], fun _ => none⟩

/-- A fixed forgery value needs no adversarial oracle queries. -/
def testForgery : Tsig.Forgery :=
  let layer : LayerSignature := ⟨⟨0,0⟩,Vector.replicate V ⟨0,0⟩,Vector.replicate LAYER_HEIGHT ⟨0,0⟩⟩
  ⟨⟨0,0,0,0⟩,⟨0,layer,layer⟩⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

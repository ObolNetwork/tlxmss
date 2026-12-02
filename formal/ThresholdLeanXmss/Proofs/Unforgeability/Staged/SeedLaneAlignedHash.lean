module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneAlignedState

/-!
# Proofs: one hash call of the adversary

A hash call of the adversary keeps `Aligned`, or the simulator makes a correct guess before its
reveal.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## The adversary -/

theorem relTriple_map_same {γ δ ε : Type} (W : ProbComp γ) (f : γ → δ) (g : γ → ε)
    (P : δ → ε → Prop) (h : ∀ z, P (f z) (g z)) : RelTriple (f <$> W) (g <$> W) P :=
  relTriple_map (relTriple_refl_of_mem_support W fun z _ => h z)

theorem seedBits_ofDigestLanes (v : BitVec 128) : seedBits (ofDigestLanes v) = v := by
  have hv : ∃ u : BitVec 128, ofDigestLanes u = ofDigestLanes v := ⟨v, rfl⟩
  unfold seedBits
  rw [dite_eq_left_of_eq_true (eq_true hv)]
  exact HashSig.ofDigestLanes_injective (Classical.choose_spec hv)

end LeanXmssStaged

end

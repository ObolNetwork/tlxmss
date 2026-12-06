module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ProgramGame

/-!
# Query counts for the unchecked opening

The copy hash makes one byte query per call. A list traversal sums the bounds on its calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec ENNReal

variable {C : Committee} {E : Type}

/-- The control uses an AES model with a zero key and zero stream bits. -/
def zeroAes : Aes := ⟨pure 0, fun _ _ => 0⟩

/-! ## The hash budget -/

/-- At most one counted call per element gives a traversal budget equal to the list length. -/
theorem isQueryBoundP_mapM_one {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] (f : α → OracleComp spec β) (hf : ∀ a, IsQueryBoundP (f a) p 1) :
    ∀ l : List α, IsQueryBoundP (l.mapM f) p l.length
  | [] => isQueryBoundP_pure _ _ _
  | a :: l => by
    rw [List.mapM_cons]
    exact (isQueryBoundP_bind (hf a) fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_mapM_one f hf l) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by simp only [List.length_cons]; omega)

/-- The copy hash reads the lanes of the answer to the encoded copy query. -/
theorem romHash_copy_eq (aes : Aes) (values : List Bit) :
    (romHash C aes).copy values = (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) <$>
      (query (spec := unifSpec + HashSpec) (.inr (listEquivByteArray.symm (copyInput values))) :
        OracleComp (unifSpec + HashSpec) _) := by
  simp only [romHash, Hash.ofBytes]
  rfl

/-- Mapping the result preserves the query bound. -/
theorem isQueryBoundP_map_of {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] {oa : OracleComp spec α} {n : ℕ} (f : α → β) (h : IsQueryBoundP oa p n) :
    IsQueryBoundP (f <$> oa) p n := by
  rw [map_eq_bind_pure_comp]
  exact (isQueryBoundP_bind h fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

end ThresholdLeanXmss.Mpc

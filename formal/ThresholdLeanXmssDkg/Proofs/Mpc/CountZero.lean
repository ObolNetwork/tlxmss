module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndRound

/-!
# Bits beyond the AND gate count

The left operand shares and product shares vanish beyond the gate count. The product bound holds
in both reshare modes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E P : Type} [Field E] [Algebra Bit E]
  (K : Constants C E)

/-- Missing operand entries contribute the default zero share. -/
private theorem operandShares_past (blocks : List (C.Term → List Bit)) (operands : List (ℕ × Affine))
    (T : C.Term) {g : ℕ} (hg : operands.length ≤ g) : operandShares K blocks operands T g = 0 := by
  simp [operandShares, List.getElem?_eq_none hg]

/-- Beyond the last gate there is no left operand, so its share vanishes. -/
theorem andX_past (s : ExecState C P) (T : C.Term) {g : ℕ} (hg : andCount s ≤ g) :
    andX K s T g = 0 :=
  operandShares_past K _ _ T (by simpa [andCount] using hg)

/-- Collector resharing assigns the zero share where there is no gate. -/
theorem andZ_past (s : ExecState C P) (rz : PrssOutput C Bit) (inbox inbox2 : Mail C E)
    (T : C.Term) {g : ℕ} (hg : andCount s ≤ g) : andZ K s rz inbox inbox2 T g = 0 := by
  simp [andZ, hg]

/-- Peer resharing assigns the zero share where there is no gate. -/
theorem peerZ_past (hash : Hash C (OracleComp (unifSpec + hs))) (s : ExecState C P)
    (rz : PrssOutput C Bit) (inbox : Mail C E) (T : C.Term) {g : ℕ} (hg : andCount s ≤ g) :
    peerZ hash K s rz inbox T g = 0 := by
  simp [peerZ, hg]

end ThresholdLeanXmss.Mpc

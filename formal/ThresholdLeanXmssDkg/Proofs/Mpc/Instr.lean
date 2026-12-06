module

public import ThresholdLeanXmssDkg.Mpc.Program
public import ThresholdLeanXmssDkg.Proofs.Bounds

/-!
# Emulation error of a program

The program sums the instruction errors. Only the check contributes, through the tuple test of
Goyal and Song and the comparison of views.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open OracleComp OracleSpec ENNReal

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-! ## The fixed error -/

section Error

variable (C) (E) [Field E] [Fintype E]

variable {C} in
/-- **Instruction emulation error**. The check charges for a wrong tuple that passes the Goyal
and Song check and for distinct views with equal weighted values. Other instructions have zero
error. -/
def Instr.emulationError (s : Sym) : Instr P → ℝ≥0∞
  | .check => ENNReal.ofReal
      (checkErrorOf (E := E) (coins s.tupleBits) (halvings s.tupleBits) 0 +
        (Nat.clog 2 s.viewBits : ℝ) / Fintype.card E)
  | _ => 0

variable {C} in
/-- The fixed error of the emulation claim of a program from the start, the sum over its
instructions. -/
def Program.emulationError (p : Program P) : ℝ≥0∞ :=
  p.sumFrom (fun s i => i.emulationError E s) Sym.start

/-- The batches of a program, one for each opening. -/
def Program.batches (p : Program P) : ℕ := p.countP fun | .open _ => true | _ => false

end Error

end ThresholdLeanXmss.Mpc

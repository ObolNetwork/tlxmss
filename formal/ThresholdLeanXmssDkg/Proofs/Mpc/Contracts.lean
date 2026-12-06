module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Relation

/-!
# Instruction contracts

Each contract gives the error for one allowed instruction in a proper run.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

section Contracts

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Fintype E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

/-- **Instruction claim**. At each allowed symbolic state, the real and emulated phases preserve
the relation up to the specified error. -/
def InstrClaim (i : Instr P) (ε : Sym → ℝ≥0∞) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ s s' pre, i.next s = some s' →
    (R.frame real (E := E)).Emulates (hiddenHash real R.D) K mode s pre [i] (ε s)

/-- **Input contract**. Cached PRF values from clear evaluation let both runs install the input
shares with zero emulation error. -/
def InputContract (P : Type) : Prop :=
  ∀ block select, InstrClaim (P := P) real K mode (.input block select) fun _ => 0

/-- **AND contract**. Hidden pair streams mask messages to the coalition. A corrupt collector
may split copies, but the split agrees across runs and the instruction has zero emulation error.
-/
def AndContract (P : Type) : Prop := InstrClaim (P := P) real K mode .and fun _ => 0

/-- **Output contract**. Computing the output shares preserves the relation with zero emulation
error. -/
def OutContract (P : Type) : Prop := InstrClaim (P := P) real K mode .out fun _ => 0

/-- **Rerandomization contract**. Peer resharing in either mode preserves the relation without
error. Only the first hidden term can carry the output offset. -/
def RerandContract (P : Type) : Prop := InstrClaim (P := P) real K mode .rerand fun _ => 0

/-- **Check contract**. The error covers a wrong tuple that passes and distinct views with equal
weighted values. -/
def CheckContract (P : Type) : Prop :=
  InstrClaim (P := P) real K mode .check fun s => ENNReal.ofReal
    (checkErrorOf (E := E) (coins s.tupleBits) (halvings s.tupleBits) 0 +
      (Nat.clog 2 s.viewBits : ℝ) / Fintype.card E)

/-- **Opening contract**. The emulated run opens the copies of the real run with zero emulation
error. -/
def OpenContract (P : Type) : Prop :=
  ∀ store, InstrClaim (P := P) real K mode (.open store) fun _ => 0

/-- **Public step contract**. A public step preserves the relation with zero emulation error. -/
def PublicContract (P : Type) : Prop :=
  ∀ step, InstrClaim (P := P) real K mode (.public step) fun _ => 0

/-- The instruction contracts give the frame contract of a proper run with error
`Instr.emulationError`. -/
theorem Run.contract_of_contracts (input : InputContract real K mode P)
    (and : AndContract real K mode P) (out : OutContract real K mode P)
    (rerand : RerandContract real K mode P) (check : CheckContract real K mode P)
    («open» : OpenContract real K mode P) («public» : PublicContract real K mode P)
    (R : Run C P) (proper : R.Proper) (i : Instr P) :
    (R.frame real (E := E)).Contract (hiddenHash real R.D) K mode
      (fun s i => i.emulationError E s) i := by
  intro s s' pre _ next
  cases i with
  | input block select => exact input block select R proper s s' pre next
  | and => exact and R proper s s' pre next
  | out => exact out R proper s s' pre next
  | rerand => exact rerand R proper s s' pre next
  | check => exact check R proper s s' pre next
  | «open» store => exact «open» store R proper s s' pre next
  | «public» step => exact «public» step R proper s s' pre next

end Contracts

end ThresholdLeanXmss.Mpc

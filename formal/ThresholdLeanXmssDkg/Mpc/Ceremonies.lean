module

public import ThresholdLeanXmssDkg.Mpc.Program

/-!
# MPC programs for the DKG

A ceremony runs the batches of blocks on each operator.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-! ## The programs of the DKG -/

section Dkg

variable (circuits : Circuits) (settings : Settings) (publicParam : PublicParam)

/-- One batch: the input sharing of each block, the AND layers up to the depth of its menus,
`Rerand`, the check and the opening. -/
def batchProgram (blocks : List (Block × (P → ℕ))) (store : List (List Bit) → P → P) :
    Program P :=
  (blocks.map fun b => .input b.1 b.2) ++
  List.replicate ((blocks.map fun b => Dkg.depth b.1.menu).foldl max 0) .and ++
  [.out, .rerand, .check, .open store]

/-- One ceremony: the batches of `size` blocks. -/
def ceremonyProgram (size : ℕ) (blocks : List (Block × (P → ℕ)))
    (store : List (List Bit) → P → P) : Program P :=
  (chunks size blocks).flatMap fun batch => batchProgram batch store

end Dkg

/-! ## The program of an operator -/

section Party

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings)

/-- The program of an operator in the session `session`, with the output `decode` of its last
registers. -/
def Program.party {α : Type} (mode : ReshareMode) (em : Option (Emulation C)) (p : Program P)
    (decode : P → Option α) (ctx : Context C) (pub : P) (session : ℕ) :
    PartyM hs C E RealSpec α := do
  let s ← (p.exec hash K mode em).runFrom (ExecState.start ctx pub session)
  match decode s.pub with
  | some a => pure a
  | none => failure

end Party

end ThresholdLeanXmss.Mpc

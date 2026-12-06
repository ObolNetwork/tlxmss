module

public import ThresholdLeanXmssDkg.Proofs.Mpc.RunKeys
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Facts

/-!
# The output of one ceremony

The output of `treeGen` from the public register, the vote of the public roles under a map of the
network, and the facts of the runs of the frame that the bridge to the family uses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The output of an operator -/

/-- The tree of the last registers of `treeGen`. -/
def genOut (s : ExecState C GenPub) : GenTree := s.pub.output.getD (genOpened 0 [])

/-- The last state of a list is the last state of its first part and then of the rest. -/
theorem exec_runFrom_append [Field E] [Algebra Bit E] {P : Type}
    (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (mode : ReshareMode)
    (em : Option (Emulation C)) (p q : Program P) (a : ExecState C P) :
    (Program.exec hash K mode em (p ++ q)).runFrom a =
      (Program.exec hash K mode em p).runFrom a >>= fun a' =>
        (Program.exec hash K mode em q).runFrom a' := by
  induction p generalizing a with
  | nil => simp [Program.exec, ExecM.runFrom]
  | cons i p ih =>
    rw [List.cons_append, runFrom_cons (p := p ++ q), runFrom_cons (p := p), bind_assoc]
    simp only [ih]

/-- A lift of a map is a map of the lift. -/
private theorem optionT_lift_map {κ : Type} {spec : OracleSpec κ} {γ δ : Type} (g : γ → δ)
    (m : OracleComp spec γ) :
    (OptionT.lift (g <$> m) : OptionT (OracleComp spec) δ) = g <$> OptionT.lift m := by
  apply OptionT.ext
  simp [OptionT.run_lift, OptionT.run_map]

/-- An operator of `treeGen` that ends its program keeps the tree of its last registers. -/
theorem treeGen_party [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + hs)))
    (K : Constants C E) (mode : ReshareMode) (em : Option (Emulation C)) (circuits : RowCircuits)
    (size : ℕ) (publicParam : PublicParam) (tree : Tree) (count : ℕ) (ctx : Context C)
    (session : ℕ) :
    Program.party hash K mode em (treeGen (C := C) circuits size publicParam tree count)
        (·.output) ctx ⟨[], none⟩ session =
      genOut <$> (Program.exec hash K mode em (treeGen (C := C) circuits size publicParam tree
        count)).runFrom (ExecState.start ctx ⟨[], none⟩ session) := by
  unfold Program.party treeGen
  rw [exec_runFrom_append]
  simp only [exec_public, bind_assoc, map_bind]
  refine bind_congr fun a => ?_
  unfold zeroRound
  simp [localStep]
  simp only [optionT_lift_map, bind_map_left]
  refine bind_congr fun r => ?_
  apply OptionT.ext
  simp [OptionT.run_bind, OptionT.run_map, withPub, genOut]

end ThresholdLeanXmss.Dkg.TreeGeneration

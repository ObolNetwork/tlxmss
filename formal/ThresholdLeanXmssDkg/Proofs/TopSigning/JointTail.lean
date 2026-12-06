module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointStart
public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointHandlers

/-!
# The common forgery test after the forger run

The games agree on the forgery, every log entry that releases an operator, and the binding flag.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (f : Table) (d : Tsig.Dealer C)

variable (D : Coalition C)

/-- The dealer's public key and top tree. -/
def publicOut : Tsig.PublicOutput := ⟨⟨d.top.root, d.publicParam⟩, d.top⟩

/-- The initial operator state with the static coalition marked as corrupt. -/
def start : Tsig.SignerState C := { Tsig.initialState d with corrupt := D.1 }

/-- All bottom tree indices in order. -/
abbrev allKeys := List.finRange (2 ^ LAYER_HEIGHT)

/-- The forgery test at the fixed table paired with the binding bit of the run. -/
def finalTest (a : Tsig.Forgery) (log : Log C) (bad : Bool) : ProbComp (Bool × Bool) :=
  (fun win => (win, bad)) <$> Fixed f (Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C))
    (publicOut d) (Tsig.initialState d) (a, log))

/-- The forger run and final test with public rows and one pad per cell. -/
def leftTail (B : TopForger HashSpec C) (top : GenTree) (pads : CellPadIndex C → Digest) :
    ProbComp (Bool × Bool) := do
  let z ← run f (simulateQ (leftImpl d D top pads)
    (B.main ⟨(publicOut d).publicKey, top, coalitionKeys D d⟩))
    (decide (KeyCollision d), false) (start d D)
  finalTest f d z.1.1.1 (Signing.corruptLog D d ++ z.2) z.1.1.2.2

/-- The forger run and final test with saved tree answers and one pad per opened position. -/
def rightTail (B : TopForger HashSpec C) (top : GenTree) (pads : PadIndex C → Digest) :
    ProbComp (Bool × Bool) := do
  let data : Dealt C := ⟨coalitionKeys D d, bottom f d, top, pads⟩
  let z ← run f (simulateQ (rightImpl D data d.publicParam)
    (B.main ⟨(publicOut d).publicKey, top, coalitionKeys D d⟩))
    false (afterTrees f d allKeys (start d D))
  finalTest f d z.1.1.1 (Signing.corruptLog D d ++ (treeLog f d allKeys ++ z.2)) z.1.1.2

/-- Moving the tree queries to the start preserves the joint win and binding
bits for the whole forger, when it reads the corresponding cells of the pads. -/
theorem tail_eq (B : TopForger HashSpec C) (top : GenTree) (pads : CellPadIndex C → Digest) :
    leftTail f d D B top pads = rightTail f d D B top (pads ∘ cell f d) := by
  have stored : Stored f d (start d D) := ⟨rfl, fun _ _ h => by cases h⟩
  have startAgree := afterTrees_agree f d allKeys _ stored
  apply steps_simulate f d _ _ (handlers f d D top pads)
    (B.main ⟨(publicOut d).publicKey, top, coalitionKeys D d⟩) _ _ startAgree
    (decide (KeyCollision d)) false
  intro z w h
  have hlog : releases (Signing.corruptLog D d ++ z.2) =
      releases (Signing.corruptLog D d ++ (treeLog f d allKeys ++ w.2)) := by
    have ht := releases_treeLog f d allKeys
    unfold releases at ht
    simpa only [releases, List.filter_append, ht, List.nil_append] using
      congrArg (releases (Signing.corruptLog D d) ++ ·) h.log
  simp only [finalTest, h.value, h.flag, check_log _ _ _ _ _ hlog]

end ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

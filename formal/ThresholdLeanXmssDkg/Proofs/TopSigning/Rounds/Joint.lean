module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointGame

/-!
# Forgery and binding as marginals of one game

The joint law gives the win probability and the binding probability by projection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-- **The joint identity of Game 4.** The win and the binding event of Game 4 have together the law
of the win and of the binding event of the forger `topReduction` in the signing game of the signing
library. The bottom trees and the corruptions move to the start of the forger, and the pads of the
one opened position of each chain have one law. -/
def TopJointIdentity (Th : HashInput → HashOutput) : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C),
    runIn (lazyFrom (baseCache Th)) ((fun outcome => (outcome.1, outcome.2.2)) <$>
        rowsFlagGame (Tsig.romHash C) D true B) =ᵈ
      runIn (lazyFrom (baseCache Th)) (Signing.topJointGame (Tsig.romHash C) D B)

/-- `runIn` of a map is the map of `runIn`. -/
theorem runIn_lazyFrom_map {α β : Type} (cache : HashSpec.QueryCache) (f : α → β)
    (game : OracleComp (unifSpec + HashSpec) α) :
    runIn (lazyFrom cache) (f <$> game) = f <$> runIn (lazyFrom cache) game := by
  simp only [runIn, simulateQ_map, StateT.run'_eq, StateT.run_map, map_bind, Functor.map_map]

/-- `accepts` of a projection of a game with two outputs. -/
private theorem accepts_map_pair {α : Type} (cache : HashSpec.QueryCache) (g : α → Bool × Bool)
    (project : Bool × Bool → Bool) (game : OracleComp (unifSpec + HashSpec) α) :
    accepts cache ((fun x => project (g x)) <$> game) =
      (Pr{let w ← runIn (lazyFrom cache) (g <$> game)}[project w = true]).toReal := by
  have h : (fun x => project (g x)) <$> game = project <$> (g <$> game) := by
    rw [Functor.map_map]
  rw [h, accepts_map_eq, runIn_lazyFrom_map, prEvent_map]

/-- Projecting the joint law onto the forgery bit gives the dealer-game win probability. -/
theorem topWinIdentity_of_joint (Th : HashInput → HashOutput) (joint : TopJointIdentity (C := C) Th) :
    TopWinIdentity (C := C) Th := by
  intro D B
  rw [Signing.advantage_topReduction_eq_topJointGame]
  have h := accepts_map_pair (baseCache Th) (fun outcome : Bool × Bool × Bool => (outcome.1, outcome.2.2))
    Prod.fst (rowsFlagGame (Tsig.romHash C) D true B)
  rw [h, (joint D B).prEvent_eq]
  rfl

/-- Projecting the joint law onto the binding bit gives the binding game probability. -/
theorem topBindIdentity_of_joint (Th : HashInput → HashOutput) (joint : TopJointIdentity (C := C) Th) :
    TopBindIdentity (C := C) Th := by
  intro D B
  have h := accepts_map_pair (baseCache Th) (fun outcome : Bool × Bool × Bool => (outcome.1, outcome.2.2))
    Prod.snd (rowsFlagGame (Tsig.romHash C) D true B)
  unfold accepts at h ⊢
  rw [h, (joint D B).prEvent_eq,
    ← Signing.prEvent_topBindingGame_eq_topJointGame (Tsig.romHash C) D (lazyFrom (baseCache Th)) B]

end ThresholdLeanXmss.Dkg.TreeGeneration

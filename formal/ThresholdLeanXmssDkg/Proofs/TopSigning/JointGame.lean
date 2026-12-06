module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Probability
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Quorum

/-!
# The joint game of forgery and top binding

The two events use the signing game on the same keys and the same run.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (randomPermutationModel runIn)
open EthLib.Cryptography.LazyPermutation (PermSpec forward)
open EthLib.Cryptography.Hash.Keccak (State keccak256With keccak256LanesWith)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

section Joint

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C)

/-- **The joint game** returns the forgery and binding bits from a single run of `topReduction`.
-/
def topJointGame (B : TopForger hs C) : OracleComp (unifSpec + hs) (Bool × Bool) := do
  let (out, st) ← (Tsig.scheme C hash).keyGen
  let x ← ((simulateQ (QueryImpl.ofLift (unifSpec + hs) (GameM hs C) +
      Tsig.operatorOracle (Tsig.scheme C hash)) (topReductionRun hash D B out)).run st).run
  let win ← Tsig.checkForgery (Tsig.scheme C hash) out st (x.1.1.1, x.2)
  pure (win, x.1.1.2)

/-- The win of `topReduction B` in each model is the first output of the joint game. -/
theorem advantage_topReduction_eq_topJointGame (model : SufCma.Model hs) (B : TopForger hs C) :
    Tsig.advantage (Tsig.scheme C hash) model (topReduction hash D B) =
      Pr{let w ← runIn model (topJointGame hash D B)}[w.1 = true] := by
  have hgame : Tsig.game (Tsig.scheme C hash) (topReduction hash D B) =
      Prod.fst <$> topJointGame hash D B := by
    simp only [Tsig.game, topJointGame, map_bind]
    refine bind_congr fun keys => ?_
    obtain ⟨out, st⟩ := keys
    simp only [topReduction, simulateQ_map, StateT.run_map, WriterT.run_map', bind_map_left,
      map_pure, bind_pure, Prod.map_fst, Prod.map_snd, id_eq]
  have hrun : runIn model (Prod.fst <$> topJointGame hash D B) =
      Prod.fst <$> runIn model (topJointGame hash D B) := by
    simp only [runIn, simulateQ_map, StateT.run'_eq, StateT.run_map, map_bind, Functor.map_map]
  rw [Tsig.advantage, hgame, hrun, prEvent_map]

/-- The binding event in each model is the second output of the joint game. -/
theorem prEvent_topBindingGame_eq_topJointGame (model : SufCma.Model hs) (B : TopForger hs C) :
    Pr{let b ← runIn model (topBindingGame hash D B)}[b = true] =
      Pr{let w ← runIn model (topJointGame hash D B)}[w.2 = true] := by
  simp only [topBindingGame, topJointGame, runIn, simulateQ_bind, simulateQ_pure, StateT.run'_eq,
    StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  refine prEvent_bind_congr_of_support (spec := unifSpec) _ _ _ fun state _ => ?_
  refine prEvent_bind_congr_of_support (spec := unifSpec) _ _ _ fun keys _ => ?_
  refine prEvent_bind_congr_of_support (spec := unifSpec) _ _ _ fun x _ => ?_
  exact (OracleComp.prEvent_bind_const _ _).symm

end Joint

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CopyManyMain

/-!
# The cells that the tree of the dealer and the vote call

The leaves of the top tree and the vote of a ceremony call no copy cell and no cell of the seed
generation (`genVote_copyFree`, `genVote_seedGenFree`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance 10] Classical.propDecidable

section Free

variable {C : Committee} {P : Type} (aes : Aes) (D : Coalition C)

private theorem topLeaves_copyFree (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    IsQueryBoundP (topLeaves (hiddenHash (romHash C aes) D).toHash publicParam chainEnds)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0 := by
  unfold topLeaves
  rw [HashSig.ofFnInOrder_eq_map_sequenceFin]
  refine (isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_hashSigSequenceFin_zero _ fun b => ?_)
  unfold otsLeafHash th
  exact isQueryBoundP_bind_zero _ _ (lanes_copyFree aes D _) fun _ => isQueryBoundP_pure _ _ _

private theorem not_copyCell_voteTop (leaves : Vector Digest (2 ^ LAYER_HEIGHT)) (root : Digest) :
    ¬ CopyCell (voteTopBytes leaves root) := by
  unfold voteTopBytes
  simp only [List.append_assoc]
  exact not_copyCell_of_tag (by decide) (by decide +kernel) _

private theorem not_copyCell_voteBottom (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) :
    ¬ CopyCell (voteBottomBytes b tree) := by
  unfold voteBottomBytes
  simp only [List.append_assoc]
  exact not_copyCell_of_tag (by decide) (by decide +kernel) _

/-- The vote of an operator after a ceremony calls no copy cell. -/
theorem genVote_copyFree (publicParam : PublicParam) (tree : Tree) (t : GenTree) :
    IsQueryBoundP (genVote (hiddenHash (romHash C aes) D) publicParam tree t)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0 := by
  cases tree with
  | top =>
    exact isQueryBoundP_bind_zero _ _ (topLeaves_copyFree aes D _ _) fun leaves =>
      liftStreams_bound ((isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2
        fun h => absurd h (not_copyCell_voteTop leaves _)))
  | bottom b =>
    exact liftStreams_bound ((isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2
      fun h => absurd h (not_copyCell_voteBottom b _)))

end Free

section

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

section Clear

variable {C : Committee} {P : Type} (aes : Aes) (D : Coalition C)

private theorem topLeaves_seedGenFree (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    IsQueryBoundP (topLeaves (hiddenHash (romHash C aes) D).toHash publicParam chainEnds)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  unfold topLeaves
  rw [HashSig.ofFnInOrder_eq_map_sequenceFin]
  refine (isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_hashSigSequenceFin_zero _ fun b => ?_)
  unfold otsLeafHash th
  exact isQueryBoundP_bind_zero _ _ (lanes_seedGenFree aes D _) fun _ => isQueryBoundP_pure _ _ _

/-- The vote of an operator after a ceremony calls no cell of the seed generation. -/
theorem genVote_seedGenFree (publicParam : PublicParam) (tree : Tree) (t : GenTree) :
    IsQueryBoundP (genVote (hiddenHash (romHash C aes) D) publicParam tree t)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  cases tree with
  | top =>
    exact isQueryBoundP_bind_zero _ _ (topLeaves_seedGenFree aes D _ _) fun leaves =>
      liftStreams_bound ((isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2
        fun h => absurd h (not_seedGenCell_setupBytes (q := .voteTop leaves _) fun h => h)))
  | bottom b =>
    exact liftStreams_bound ((isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2
      fun h => absurd h (not_seedGenCell_setupBytes (q := .voteBottom b _) fun h => h)))

end Clear

end

end ThresholdLeanXmss.Dkg.TreeGeneration

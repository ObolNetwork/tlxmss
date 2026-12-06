module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.Claims
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Claims

/-!
# Separation of keyed cells in tree generation

Clear tree generation and the ceremony vote avoid the cells for stream keys, PRF evaluations and
masks.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- The lane inputs of the public step of `treeGen` are off the keyed cells. -/
private theorem treeGen_admissible_unkeyed (circuits : RowCircuits) (size : ℕ) (publicParam : PublicParam)
    (tree : Tree) (count : ℕ) :
    ∀ i ∈ treeGen (C := C) circuits size publicParam tree count,
      i.Admissible (LanesUnkeyed (C := C)) :=
  fun i hi => (treeGen_admissible_untagged circuits size publicParam tree count i hi).mono
    fun input hin ⟨k, o, e⟩ => by
      rcases o with _ | x | ⟨x, message, J⟩
      · exact hin.2.2.1 (.streamKey k) e
      · exact hin.1 k x e
      · exact hin.2.1 k x message J e

end ThresholdLeanXmss.Dkg.TreeGeneration

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- The vote after a ceremony calls the byte oracle off the keyed cells. -/
private theorem genVote_offKeyedCells (aes : Aes) (publicParam : PublicParam) (tree : Tree)
    (t : TreeGeneration.GenTree) :
    AllQueriesSatisfy (TreeGeneration.genVote (romHash C aes) publicParam tree t)
      (OffKeyedCells (C := C)) := by
  have setup : ∀ (q : SetupQuery C) (oa : OracleComp (unifSpec + HashSpec) Seed),
      setupCall (romHash C aes) q = some oa → AllQueriesSatisfy oa (OffKeyedCells (C := C)) := by
    intro q oa h
    have hq : ∀ k, q ≠ .streamKey k := fun k e => by subst e; simp [setupCall] at h
    rw [romHash_setup_eq aes q oa h]
    exact allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 (setupBytes_not_keyedCell q hq))
  cases tree with
  | top =>
    refine allQueriesSatisfy_bind ?_ fun leaves => ?_
    · unfold topLeaves
      rw [HashSig.ofFnInOrder_eq_map_sequenceFin]
      refine allQueries_map _ (allQueriesSatisfy_hashSigSequenceFin _ fun b => ?_)
      unfold otsLeafHash th
      refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
      rw [romHash_lanes_eq]
      exact allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2
        (not_keyedCellInput_lanesBytes_thInput _ _ _))
    · exact setup (.voteTop _ _) _ rfl
  | bottom b => exact setup (.voteBottom _ _) _ rfl

/-- The family of the tree generation calls no keyed cell in the clear. -/
theorem treeGenProgram_keyedCellsFree (circuits : TreeGeneration.RowCircuits) (size : ℕ)
    (bounded : TreeGeneration.RowCircuitsBounded circuits) :
    (treeGenProgram C circuits size bounded).KeyedCellsFree where
  vote_unkeyed aes publicParam tree t := by
    rw [treeGenProgram_runVote]
    exact genVote_offKeyedCells aes publicParam tree t
  program_unkeyed publicParam tree :=
    TreeGeneration.treeGen_admissible_unkeyed circuits size publicParam tree _

end ThresholdLeanXmss.Dkg

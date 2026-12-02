module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneBound
public import EthLib.Cryptography.Proofs.QueryAvoidance
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial
public import VCVio.OracleComp.QueryTracking.SubSpec
public import EthLib.Cryptography.Proofs.ChargeBound

/-!
# Proofs: the matches of a commitment cost `q / 2^128`

A match is a cached commitment input of key `e` with another seed and the first half of the
commitment of `e`. Each such entry fires a match at most once. So `n` calls give at most
`n / 2^128`. The honest calls avoid these inputs, so only the own calls of the adversary count.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)

variable (publicParam : PublicParam) (seed : UInt32 → Digest)

/-- A commitment input of key `e` with another seed than `seed e`. -/
def IsOtherCommitment (input : HashInput) : Prop :=
  ∃ e s, s ≠ seed e ∧ input = commitmentInput publicParam e s

open Classical in
instance : DecidablePred (IsOtherCommitment publicParam seed) := fun _ => inferInstance

variable {publicParam seed}

/-! ## The honest calls avoid the commitment inputs with another seed -/

section Honest

-- Unfolding the tree height would build the whole tree when a bound is checked.
attribute [local irreducible] LAYER_HEIGHT

open EthLib.Cryptography.Hash.Keccak (lanesBytes)

variable (p : HashInput → Prop) [DecidablePred p]
  (hp : ∀ publicParam address payload, ¬ p (lanesBytes (thInput publicParam address payload)))
include hp

theorem isQueryBoundP_H_thInput (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) :
    IsQueryBoundP (Unforgeability.H (thInput publicParam address payload) :
      OracleComp XmssSecurity.HashSpec Lanes4) p 0 := by
  simp [Unforgeability.H, Unforgeability.queryH, HashSig.queryLanes, HashSig.oracleHash, hp]

theorem isQueryBoundP_th (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    IsQueryBoundP (th Unforgeability.H publicParam address payload :
      OracleComp XmssSecurity.HashSpec Digest) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_H_thInput p hp _ _ _) fun _ =>
    isQueryBoundP_pure _ _ _

theorem isQueryBoundP_prf (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (suffix : Array UInt64) :
    IsQueryBoundP (key.prf Unforgeability.H publicParam address suffix :
      OracleComp XmssSecurity.HashSpec Lanes4) p 0 := by
  cases address <;> simp only [IdealKey.prf, isQueryBoundP_pure]
  exact isQueryBoundP_H_thInput p hp _ _ _

theorem isQueryBoundP_chainStarts (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    IsQueryBoundP (chainStarts publicParam (key.prf Unforgeability.H) layer e :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    isQueryBoundP_prf p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem isQueryBoundP_chain (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (start steps : ℕ) (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    IsQueryBoundP (chain Unforgeability.H publicParam layer e i start steps h value :
      OracleComp XmssSecurity.HashSpec Digest) p 0 :=
  chain_isQueryBoundP_zero _ (fun _ _ => isQueryBoundP_th p hp _ _ _) _ _ _ _

theorem isQueryBoundP_otsPublicLeaf (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    IsQueryBoundP (otsPublicLeaf Unforgeability.H publicParam (key.prf Unforgeability.H) layer e :
      OracleComp XmssSecurity.HashSpec Digest) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_chainStarts p hp key publicParam layer e) fun _ =>
    isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      isQueryBoundP_chain p hp _ _ _ _ _ _ _ _) fun _ => isQueryBoundP_th p hp _ _ _

theorem isQueryBoundP_build (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (level j : ℕ) :
    IsQueryBoundP (build Unforgeability.H publicParam (key.prf Unforgeability.H) layer level j :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  merkleBuild_isQueryBoundP_zero _ _ (fun _ => isQueryBoundP_otsPublicLeaf p hp key _ _ _)
    (fun _ _ _ => isQueryBoundP_th p hp _ _ _) ⟨level, j⟩

theorem isQueryBoundP_chainEnds (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    IsQueryBoundP (chainEnds Unforgeability.H publicParam (key.prf Unforgeability.H) layer e :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_chainStarts p hp key publicParam layer e) fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => isQueryBoundP_chain p hp _ _ _ _ _ _ _ _

theorem isQueryBoundP_findCodeword (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    IsQueryBoundP (Internal.findCodeword Unforgeability.H publicParam layer e msg base c fuel :
      OracleComp XmssSecurity.HashSpec _) p 0 := by
  unfold Internal.findCodeword
  refine findFirst_isQueryBoundP_zero _ _ (fun rho => ?_) _ _
  have happend : thInput publicParam (.msg layer e) msg ++ rho.toArray =
      thInput publicParam (.msg layer e) (msg ++ rho.toArray) := by
    simp [thInput, Array.append_assoc]
  simp only [hashTrials, isQueryBoundP_map_iff, happend]
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_H_thInput p hp _ _ _) fun _ =>
    isQueryBoundP_pure _ _ _

theorem isQueryBoundP_randomizerBase (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (randomizerBase publicParam (key.prf Unforgeability.H) layer e msg :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_prf p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem isQueryBoundP_otsSignTrials (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (Internal.otsSignTrials Unforgeability.H publicParam (key.prf Unforgeability.H)
      layer e msg (hashTrials Unforgeability.H) : OracleComp XmssSecurity.HashSpec _) p 0 := by
  unfold Internal.otsSignTrials
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_randomizerBase p hp key _ _ _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_findCodeword p hp _ _ _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨rho, x⟩
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_chainStarts p hp key _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        isQueryBoundP_chain p hp _ _ _ _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem isQueryBoundP_fetchTreeWith (key : IdealKey) (sk : SecretKey) (b : ℕ) :
    IsQueryBoundP (Internal.fetchTreeWith Unforgeability.H (key.prf Unforgeability.H) sk b
      (hashTrials Unforgeability.H) : OracleComp XmssSecurity.HashSpec _) p 0 := by
  unfold Internal.fetchTreeWith
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
    unfold Internal.cacheTreeWith Internal.signRootWith
    refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_build p hp key _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
        (isQueryBoundP_otsSignTrials p hp key _ _ _ _) fun r => ?_) fun _ =>
          isQueryBoundP_pure _ _ _
    rcases r with _ | ⟨rho, y⟩ <;> exact isQueryBoundP_pure _ _ _

theorem isQueryBoundP_search (st : StateA) (leafIndex : LeafIndex) (message : Message) :
    IsQueryBoundP (search Unforgeability.H st leafIndex message :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_randomizerBase p hp _ _ _ _ _) fun _ =>
    isQueryBoundP_findCodeword p hp _ _ _ _ _ _ _

theorem isQueryBoundP_signFrom (st : StateA) (leafIndex : LeafIndex) (found : Option Found) :
    IsQueryBoundP (signFrom Unforgeability.H st leafIndex found :
      OracleComp XmssSecurity.HashSpec _) p 0 := by
  rcases found with _ | ⟨randomizer, x⟩
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_chainStarts p hp _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        isQueryBoundP_chain p hp _ _ _ _ _ _ _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (isQueryBoundP_fetchTreeWith p hp _ _ _) fun t => ?_
    rcases t with ⟨t, secretKey⟩
    dsimp only
    split <;> exact isQueryBoundP_pure _ _ _

/-- The eager signer makes no call at a point of `p`. -/
theorem isQueryBoundP_answerEager (st : StateE) (request : RequestA) :
    IsQueryBoundP (answerEager Unforgeability.H st request :
      OracleComp XmssSecurity.HashSpec _) p 0 := by
  cases request with
  | tree b =>
      refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
      refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_fetchTreeWith p hp _ _ _) fun t => ?_
      rcases t with ⟨t, secretKey⟩
      dsimp only
      split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
          isQueryBoundP_chainEnds p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _
  | opening leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
        simp only [StateE.bindWith]
        split
        · exact isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_search p hp _ _ _) fun _ =>
            isQueryBoundP_pure _ _ _
  | find leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split <;> exact isQueryBoundP_pure _ _ _
  | sign leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind_zero _ _ ?_ fun _ =>
          isQueryBoundP_bind_zero _ _ (isQueryBoundP_signFrom p hp _ _ _) fun _ =>
            isQueryBoundP_pure _ _ _
        simp only [StateE.bindWith]
        split
        · exact isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_search p hp _ _ _) fun _ =>
            isQueryBoundP_pure _ _ _

end Honest

end LeanXmssStaged

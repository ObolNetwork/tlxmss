module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Distinguisher
public import EthLib.Cryptography.Proofs.QueryAvoidance

/-!
# The threshold algorithms query no marked input

Take a set `p` of queries and a hash `H` on lanes. `H` makes no query of `p` at an input whose
lane 3 is zero. Then each algorithm of leanXMSS and of the threshold signing makes no query of `p`,
if the PRF and the shares make none.

The walk follows `isQueryBoundP_answerEager` of
`Proofs/Unforgeability/Staged/SeedLaneMatch.lean`, with the loops of EthLib `QueryAvoidance.lean`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.DistinguisherBudget

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open Tsig (Point Hash Keys Dealer SignerState OperatorSpec BottomTree TopTree)

-- Unfolding the tree height would build the whole tree when a bound is checked.
attribute [local irreducible] LAYER_HEIGHT

variable {C : Committee}

/-- Lane 3 of an input of `Th` is zero, because it is the high lane of the address. -/
theorem lane3_thInput (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    (thInput publicParam address payload)[3]? = some 0 := by
  rw [thInput, Array.getElem?_append_left (by simp)]
  rfl

/-- A Merkle climb queries `p` nowhere when no node hash does. -/
theorem climb_zero {ι : Type} {spec : OracleSpec ι} {p : spec.Domain → Prop} [DecidablePred p] {α : Type}
    (hash : Merkle.Position → α → α → OracleComp spec α) (hhash : ∀ q left right, IsQueryBoundP (hash q left right) p 0) :
    ∀ (q : Merkle.Position) (current : α) (siblings : List α), IsQueryBoundP (Merkle.climb hash q current siblings) p 0
  | _, _, [] => isQueryBoundP_pure _ _ _
  | _, _, _ :: rest => isQueryBoundP_bind_zero _ _ (hhash _ _ _) fun _ => climb_zero hash hhash _ _ rest

/-- A monadic map of a list queries `p` nowhere when no call of its function does. -/
theorem mapM_zero {ι : Type} {spec : OracleSpec ι} {p : spec.Domain → Prop} [DecidablePred p] {α β : Type}
    (f : α → OracleComp spec β) (hf : ∀ a, IsQueryBoundP (f a) p 0) (l : List α) :
    IsQueryBoundP (l.mapM f) p 0 := by
  unfold List.mapM
  suffices h : ∀ acc, IsQueryBoundP (List.mapM.loop f l acc) p 0 from h []
  induction l with
  | nil => exact fun _ => isQueryBoundP_pure _ _ _
  | cons a l ih => exact fun acc => isQueryBoundP_bind_zero _ _ (hf a) fun b => ih (b :: acc)

section Lanes

variable {ι : Type} {spec : OracleSpec ι} (p : spec.Domain → Prop) [DecidablePred p]
  {H : Array UInt64 → OracleComp spec Lanes4}
  (hH : ∀ input : Array UInt64, input[3]? = some 0 → IsQueryBoundP (H input) p 0)

include hH

/-! ## The algorithms of leanXMSS -/

theorem th_zero (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    IsQueryBoundP (th H publicParam address payload) p 0 :=
  isQueryBoundP_bind_zero _ _ (hH _ (lane3_thInput _ _ _)) fun _ => isQueryBoundP_pure _ _ _

theorem chain_zero (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (start steps : ℕ) (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    IsQueryBoundP (chain H publicParam layer e i start steps h value) p 0 :=
  chain_isQueryBoundP_zero _ (fun _ _ => th_zero p hH _ _ _) _ _ _ _

omit hH in
theorem chainStarts_zero {prf : SeedPrf (OracleComp spec)}
    (hprf : ∀ publicParam a suffix, IsQueryBoundP (prf publicParam a suffix) p 0)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) :
    IsQueryBoundP (chainStarts publicParam prf layer e) p 0 :=
  isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ => hprf _ _ _) fun _ =>
    isQueryBoundP_pure _ _ _

theorem merkleNode_zero (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (q : Merkle.Position) :
    IsQueryBoundP (Merkle.node (nodeHash H publicParam layer)
      (fun e => otsLeafHash H publicParam layer (UInt32.ofNat e) (ends e)) q) p 0 :=
  merkleNode_isQueryBoundP_zero _ _ (fun _ => th_zero p hH _ _ _) (fun _ _ _ => th_zero p hH _ _ _) q

theorem merklePath_zero (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (h e : ℕ) :
    IsQueryBoundP (Merkle.path (nodeHash H publicParam layer)
      (fun e => otsLeafHash H publicParam layer (UInt32.ofNat e) (ends e)) h e) p 0 :=
  merkleSiblings_isQueryBoundP_zero _ _ (fun _ => th_zero p hH _ _ _) (fun _ _ _ => th_zero p hH _ _ _) _ _

theorem findCodeword_zero (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64)
    (base : Randomizer) (c fuel : ℕ) :
    IsQueryBoundP (Internal.findCodeword H publicParam layer e msg base c fuel) p 0 := by
  unfold Internal.findCodeword
  refine findFirst_isQueryBoundP_zero _ _ (fun rho => ?_) _ _
  have happend : thInput publicParam (.msg layer e) msg ++ rho.toArray =
      thInput publicParam (.msg layer e) (msg ++ rho.toArray) := by
    simp [thInput, Array.append_assoc]
  simp only [hashTrials, isQueryBoundP_map_iff, happend]
  exact isQueryBoundP_bind_zero _ _ (hH _ (lane3_thInput _ _ _)) fun _ => isQueryBoundP_pure _ _ _

theorem otsSign_zero {prf : SeedPrf (OracleComp spec)}
    (hprf : ∀ publicParam a suffix, IsQueryBoundP (prf publicParam a suffix) p 0)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (otsSign H publicParam prf layer e msg) p 0 := by
  unfold otsSign Internal.otsSignTrials
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _ (hprf _ _ _) fun _ =>
    isQueryBoundP_pure _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (findCodeword_zero p hH _ _ _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨rho, x⟩
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (chainStarts_zero p hprf _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        chain_zero p hH _ _ _ _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem layerRoot_zero (publicParam : PublicParam) (layer : Layer) (e : ℕ) (msg : Array UInt64)
    (sig : LayerSignature) :
    IsQueryBoundP (layerRoot H publicParam layer e msg sig) p 0 := by
  unfold layerRoot otsLeaf
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _ (th_zero p hH _ _ _) fun d => ?_) fun r => ?_
  · split
    · exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        chain_zero p hH _ _ _ _ _ _ _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (th_zero p hH _ _ _) fun _ => isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  · rcases r with _ | leaf
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind_zero _ _ (climb_zero _ (fun _ _ _ => th_zero p hH _ _ _) _ _ _) fun _ =>
        isQueryBoundP_pure _ _ _

theorem verifyWith_zero (pk : PublicKey) (msg : Message) (sig : Signature) :
    IsQueryBoundP (verifyWith H pk msg sig) p 0 := by
  unfold verifyWith
  refine isQueryBoundP_bind_zero _ _ (layerRoot_zero p hH _ _ _ _ _) fun r => ?_
  rcases r with _ | bottomRoot
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (layerRoot_zero p hH _ _ _ _ _) fun r => ?_
    rcases r with _ | root <;> exact isQueryBoundP_pure _ _ _

end Lanes

/-! ## The threshold algorithms -/

section Threshold

variable {ι : Type} {spec : OracleSpec ι} (p : spec.Domain → Prop) [DecidablePred p]
  {hash : Hash C (OracleComp spec)}
  (hlanes : ∀ input : Array UInt64, input[3]? = some 0 → IsQueryBoundP (hash.lanes input) p 0)
  (hprf : ∀ seed x, IsQueryBoundP (hash.prf seed x) p 0)

include hlanes hprf

omit hlanes in
theorem F_zero (seeds : C.Term → Seed) (x : Point) : IsQueryBoundP (Tsig.F hash seeds x) p 0 :=
  isQueryBoundP_bind_zero _ _ (mapM_zero _ (fun _ => hprf _ _) _) fun _ => isQueryBoundP_pure _ _ _

theorem thresholdPrf_zero (seeds : C.Term → Seed) (publicParam : PublicParam) (a : Address)
    (suffix : Array UInt64) : IsQueryBoundP (Tsig.thresholdPrf hash seeds publicParam a suffix) p 0 := by
  cases a with
  | prf layer e j =>
      exact isQueryBoundP_bind_zero _ _ (F_zero p hprf _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (F_zero p hprf _ _) fun _ => isQueryBoundP_pure _ _ _
  | rnd layer e =>
      exact isQueryBoundP_bind_zero _ _ (F_zero p hprf _ _) fun _ => hlanes _ (lane3_thInput _ _ _)
  | _ => exact isQueryBoundP_pure _ _ _

theorem chainEnds_zero (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer) (e : UInt32) :
    IsQueryBoundP (Tsig.chainEnds hash publicParam seeds layer e) p 0 :=
  isQueryBoundP_bind_zero _ _ (chainStarts_zero p (thresholdPrf_zero p hlanes hprf seeds) _ _ _) fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => chain_zero p hlanes _ _ _ _ _ _ _ _

omit hprf in
theorem treeRoot_zero (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (j : ℕ) :
    IsQueryBoundP (Tsig.treeRoot hash publicParam layer ends j) p 0 :=
  merkleNode_zero p hlanes _ _ _ _

omit hprf in
theorem treePath_zero (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (e : ℕ) :
    IsQueryBoundP (Tsig.treePath hash publicParam layer ends e) p 0 :=
  merklePath_zero p hlanes _ _ _ _ _

theorem topTree_zero (publicParam : PublicParam) (seeds : C.Term → Seed) :
    IsQueryBoundP (Tsig.topTree hash publicParam seeds) p 0 :=
  isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    chainEnds_zero p hlanes hprf _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (treeRoot_zero p hlanes _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem chainRow_zero (publicParam : PublicParam) (seeds : C.Term → Seed) (e : UInt32) (i : Fin V) :
    IsQueryBoundP (Tsig.chainRow hash publicParam seeds e i) p 0 :=
  isQueryBoundP_bind_zero _ _ (F_zero p hprf _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (F_zero p hprf _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (F_zero p hprf _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (th_zero p hlanes _ _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (th_zero p hlanes _ _ _) fun _ =>
            isQueryBoundP_bind_zero _ _ (th_zero p hlanes _ _ _) fun _ => isQueryBoundP_pure _ _ _

omit hprf in
/-- The commitment input has the high lane of its address, which is zero, as lane 3. -/
theorem commitment_zero (publicParam : PublicParam) (e : UInt32) (ρ : Digest) :
    IsQueryBoundP (Tsig.commitment hash publicParam e ρ) p 0 :=
  isQueryBoundP_bind_zero _ _ (hlanes _ rfl) fun _ => isQueryBoundP_pure _ _ _

theorem bottomTree_zero (publicParam : PublicParam) (seeds : C.Term → Seed) (top : TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) : IsQueryBoundP (Tsig.bottomTree hash publicParam seeds top b) p 0 := by
  unfold Tsig.bottomTree
  refine isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => chainRow_zero p hlanes hprf _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        isQueryBoundP_bind_zero _ _ (F_zero p hprf _ _) fun _ =>
          commitment_zero p hlanes _ _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (treeRoot_zero p hlanes _ _ _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (otsSign_zero p hlanes (thresholdPrf_zero p hlanes hprf _) _ _ _ _)
            fun r => ?_
  rcases r with _ | ⟨randomizer, chainValues⟩
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (treePath_zero p hlanes _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (layerRoot_zero p hlanes _ _ _ _ _) fun _ => ?_
    split <;> exact isQueryBoundP_pure _ _ _

theorem bottomOnce_zero (st : SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    IsQueryBoundP (Tsig.bottomOnce hash st b) p 0 := by
  unfold Tsig.bottomOnce
  split
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (bottomTree_zero p hlanes hprf _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

omit hprf in
theorem signCodeword_zero (publicParam : PublicParam) (c : Digest) (e : UInt32) (message : Message) (ρ : Digest) :
    IsQueryBoundP (Tsig.signCodeword hash publicParam c e message ρ) p 0 := by
  unfold Tsig.signCodeword
  refine isQueryBoundP_bind_zero _ _ (commitment_zero p hlanes _ _ _) fun _ => ?_
  split
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (hlanes _ (lane3_thInput _ _ _)) fun _ => findCodeword_zero p hlanes _ _ _ _ _ _ _

omit hprf in
theorem signRound2With_zero {share : Point → OracleComp spec Digest} (hshare : ∀ x, IsQueryBoundP (share x) p 0)
    (publicParam : PublicParam) (J : C.Quorum) (c : Digest) (e : UInt32) (message : Message)
    (parts : C.Party → Digest) :
    IsQueryBoundP (signRound2With hash share publicParam J c e message parts) p 0 := by
  unfold signRound2With
  refine isQueryBoundP_bind_zero _ _ (signCodeword_zero p hlanes _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨_, x⟩
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun l => ?_) fun _ =>
      isQueryBoundP_pure _ _ _
    split
    · exact (isQueryBoundP_map_iff _ _ _).2 (hshare _)
    · exact isQueryBoundP_pure _ _ _

/-- The operators of `answerWith` make no query of `p`, when no share and no key handover does. -/
theorem answerWith_zero {share : C.Party → C.Quorum → Point → Message → OracleComp spec Digest}
    {keys : C.Party → OracleComp spec (Keys C)} (hshare : ∀ i J x ec, IsQueryBoundP (share i J x ec) p 0)
    (hkeys : ∀ i, IsQueryBoundP (keys i) p 0) (st : SignerState C) (request : Tsig.Request C) :
    IsQueryBoundP (answerWith hash share keys st request) p 0 := by
  cases request with
  | corrupt i =>
      simp only [answerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero _ _ (hkeys i) fun _ => isQueryBoundP_pure _ _ _
  | tree b =>
      refine isQueryBoundP_bind_zero _ _ (bottomOnce_zero p hlanes hprf _ _) fun x => ?_
      rcases x with ⟨_ | tree, st⟩
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero _ _ (F_zero p hprf _ _) fun _ => isQueryBoundP_pure _ _ _
  | round1 i J leafIndex message =>
      simp only [answerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero _ _ (hshare _ _ _ _) fun _ => isQueryBoundP_pure _ _ _
  | round2 i J leafIndex message parts =>
      simp only [answerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind_zero _ _ (bottomOnce_zero p hlanes hprf _ _) fun x => ?_
        rcases x with ⟨_ | tree, st⟩
        · exact isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_bind_zero _ _ (hshare _ _ _ _) fun _ =>
            isQueryBoundP_bind_zero _ _ (signRound2With_zero p hlanes (fun _ => hshare _ _ _ _) _ _ _ _ _ _)
              fun _ => isQueryBoundP_pure _ _ _

theorem honestSignature_zero (dealer : Dealer C) (leafIndex : LeafIndex) (message : Message) :
    IsQueryBoundP (Tsig.honestSignature hash dealer leafIndex message) p 0 := by
  unfold Tsig.honestSignature
  refine isQueryBoundP_bind_zero _ _ (bottomTree_zero p hlanes hprf _ _ _ _) fun r => ?_
  rcases r with _ | tree
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (otsSign_zero p hlanes (thresholdPrf_zero p hlanes hprf _) _ _ _ _)
      fun r => ?_
    rcases r with _ | ⟨randomizer, chainValues⟩
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind_zero _ _ (treePath_zero p hlanes _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

end Threshold

end ThresholdLeanXmss.Reduction.DistinguisherBudget

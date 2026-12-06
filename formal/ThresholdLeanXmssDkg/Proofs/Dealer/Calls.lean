module

public import ThresholdLeanXmssDkg.Proofs.Dealer.Lift

/-!
# Signing queries after seed generation

The byte layouts for lane, PRF and mask queries separate signing from setup. The dealer's
answers and the forgery check therefore make no setup call.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {κ : Type} {spec : OracleSpec κ} {Q : κ → Prop}

section Lanes

variable (H : Array UInt64 → OracleComp spec Lanes4)
  (lanes : ∀ x, (lanesBytes x)[24]? = some 0 → AllQueriesSatisfy (H x) Q)

private theorem allQueries_findFirst {α β : Type} (trial : ℕ → α) (test : α → OracleComp spec (Option β))
    (htest : ∀ a, AllQueriesSatisfy (test a) Q) :
    ∀ (c fuel : ℕ), AllQueriesSatisfy (Wots.findFirst trial test c fuel) Q
  | _, 0 => by rw [Wots.findFirst]; exact allQueriesSatisfy_pure _ _
  | c, fuel + 1 => by
    rw [Wots.findFirst]
    refine allQueriesSatisfy_bind (htest _) fun r => ?_
    cases r with
    | none => exact allQueries_findFirst trial test htest (c + 1) fuel
    | some x => exact allQueriesSatisfy_pure _ _

private theorem allQueries_climb {α : Type} (step : Merkle.Position → α → α → OracleComp spec α)
    (hstep : ∀ p a b, AllQueriesSatisfy (step p a b) Q) :
    ∀ (p : Merkle.Position) (current : α) (siblings : List α),
      AllQueriesSatisfy (Merkle.climb step p current siblings) Q
  | _, _, [] => by rw [Merkle.climb]; exact allQueriesSatisfy_pure _ _
  | p, current, sibling :: rest => by
    rw [Merkle.climb]
    exact allQueriesSatisfy_bind (hstep _ _ _) fun _ => allQueries_climb step hstep _ _ rest

private theorem allQueries_siblings {α : Type} (step : Merkle.Position → α → α → OracleComp spec α)
    (hstep : ∀ p a b, AllQueriesSatisfy (step p a b) Q) (leaves : ℕ → OracleComp spec α)
    (hleaves : ∀ j, AllQueriesSatisfy (leaves j) Q) :
    ∀ (p : Merkle.Position) (n : ℕ), AllQueriesSatisfy (Merkle.siblings step leaves p n) Q
  | _, 0 => by rw [Merkle.siblings]; exact allQueriesSatisfy_pure _ _
  | p, n + 1 => by
    rw [Merkle.siblings]
    exact allQueriesSatisfy_bind (allQueries_merkleNode step hstep leaves hleaves _) fun _ =>
      allQueriesSatisfy_bind (allQueries_siblings step hstep leaves hleaves _ n) fun _ =>
        allQueriesSatisfy_pure _ _

private theorem lanesBytes_thInput_append_byte (publicParam : PublicParam) (address : Address)
    (payload rest : Array UInt64) :
    (lanesBytes (thInput publicParam address payload ++ rest))[24]? = some 0 := by
  rw [show thInput publicParam address payload ++ rest = thInput publicParam address (payload ++ rest)
    by simp [thInput, Array.append_assoc]]
  exact lanesBytes_thInput_byte publicParam address (payload ++ rest)

include lanes in
private theorem allQueries_thH (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    AllQueriesSatisfy (th H publicParam address payload) Q :=
  allQueriesSatisfy_bind (lanes _ (lanesBytes_thInput_byte publicParam address payload))
    fun _ => allQueriesSatisfy_pure _ _

include lanes in
private theorem allQueries_chainStep (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    AllQueriesSatisfy (chainStep H publicParam layer e i mu value) Q := by
  unfold chainStep
  exact allQueries_thH H lanes _ _ _

include lanes in
private theorem allQueries_chain (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (start steps : ℕ) (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    AllQueriesSatisfy (chain H publicParam layer e i start steps h value) Q := by
  unfold chain
  exact allQueries_wotsChain _ (fun _ _ => allQueries_chainStep H lanes _ _ _ _ _ _) _ _ _ _

include lanes in
private theorem allQueries_nodeHash (publicParam : PublicParam) (layer : Layer) (p : Merkle.Position)
    (left right : Digest) : AllQueriesSatisfy (nodeHash H publicParam layer p left right) Q := by
  unfold nodeHash
  exact allQueries_thH H lanes _ _ _

include lanes in
private theorem allQueries_otsLeafHash (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (ends : Vector Digest V) : AllQueriesSatisfy (otsLeafHash H publicParam layer e ends) Q := by
  unfold otsLeafHash
  exact allQueries_thH H lanes _ _ _

include lanes in
/-- The search for a codeword preserves the query predicate of its lane hash. -/
theorem allQueries_findCodeword (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    AllQueriesSatisfy (Internal.findCodeword H publicParam layer e msg base c fuel) Q := by
  unfold Internal.findCodeword
  refine allQueries_findFirst _ _ (fun rho => ?_) _ _
  unfold hashTrials
  exact allQueries_map _ (allQueriesSatisfy_bind
    (lanes _ (lanesBytes_thInput_append_byte publicParam _ msg rho.toArray))
    fun _ => allQueriesSatisfy_pure _ _)

private theorem allQueries_chainStarts (publicParam : PublicParam) (prf : SeedPrf (OracleComp spec))
    (hprf : ∀ p a s, AllQueriesSatisfy (prf p a s) Q) (layer : Layer) (e : UInt32) :
    AllQueriesSatisfy (chainStarts publicParam prf layer e) Q := by
  unfold chainStarts
  exact allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ => hprf _ _ _)
    fun _ => allQueriesSatisfy_pure _ _

include lanes in
/-- One-time signing preserves the query predicate shared by the hash and the PRF. -/
theorem allQueries_otsSign (publicParam : PublicParam) (prf : SeedPrf (OracleComp spec))
    (hprf : ∀ p a s, AllQueriesSatisfy (prf p a s) Q) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) : AllQueriesSatisfy (otsSign H publicParam prf layer e msg) Q := by
  unfold otsSign Internal.otsSignTrials randomizerBase
  refine allQueriesSatisfy_bind (allQueriesSatisfy_bind (hprf _ _ _)
    fun _ => allQueriesSatisfy_pure _ _) fun _ => ?_
  refine allQueriesSatisfy_bind (allQueries_findCodeword H lanes _ _ _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨rho, x⟩
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueries_chainStarts publicParam prf hprf _ _) fun _ =>
      allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ => allQueries_chain H lanes _ _ _ _ _ _ _
        _) fun _ => allQueriesSatisfy_pure _ _

include lanes in
private theorem allQueries_otsLeaf (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (rho : Randomizer) (y : Vector Digest V) :
    AllQueriesSatisfy (otsLeaf H publicParam layer e msg rho y) Q := by
  unfold otsLeaf messageDigest
  refine allQueriesSatisfy_bind (allQueries_thH H lanes _ _ _) fun d => ?_
  rcases codeword? d with _ | x
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ => allQueries_chain H lanes _ _ _ _ _
      _ _ _) fun _ => allQueriesSatisfy_bind (allQueries_otsLeafHash H lanes _ _ _ _)
        fun _ => allQueriesSatisfy_pure _ _

include lanes in
private theorem allQueries_layerRoot (publicParam : PublicParam) (layer : Layer) (e : ℕ)
    (msg : Array UInt64) (sig : LayerSignature) :
    AllQueriesSatisfy (layerRoot H publicParam layer e msg sig) Q := by
  unfold layerRoot
  refine allQueriesSatisfy_bind (allQueries_otsLeaf H lanes _ _ _ _ _ _) fun r => ?_
  rcases r with _ | leaf
  · exact allQueriesSatisfy_pure _ _
  · unfold fold
    exact allQueriesSatisfy_bind (allQueries_climb _ (allQueries_nodeHash H lanes _ _) _ _ _)
      fun _ => allQueriesSatisfy_pure _ _

include lanes in
/-- Verification preserves the query predicate of the hash. -/
theorem allQueries_verifyWith (pk : PublicKey) (msg : Message) (sig : Signature) :
    AllQueriesSatisfy (verifyWith H pk msg sig) Q := by
  unfold verifyWith
  refine allQueriesSatisfy_bind (allQueries_layerRoot H lanes _ _ _ _ _) fun r => ?_
  rcases r with _ | bottomRoot
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (allQueries_layerRoot H lanes _ _ _ _ _) fun r => ?_
    rcases r with _ | root <;> exact allQueriesSatisfy_pure _ _

end Lanes

section Hash

variable {C : Committee} (hash : Tsig.Hash C (OracleComp spec))
  (lanes : ∀ x, (lanesBytes x)[24]? = some 0 → AllQueriesSatisfy (hash.lanes x) Q)
  (prf : ∀ seed x, AllQueriesSatisfy (hash.prf seed x) Q)
  (mask : ∀ key x message J, AllQueriesSatisfy (hash.mask key x message J) Q)

include prf mask in
private theorem allQueries_eval (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (x : Tsig.Point)
    (message : Message) : AllQueriesSatisfy (Tsig.eval hash keys i J x message) Q := by
  unfold Tsig.eval
  exact allQueriesSatisfy_bind (allQueries_mapM _ (fun _ => prf _ _) _) fun _ =>
    allQueriesSatisfy_bind (allQueries_mapM _ (fun _ => mask _ _ _ _) _) fun _ =>
      allQueriesSatisfy_pure _ _

include lanes prf in
private theorem allQueries_thresholdPrf (seeds : C.Term → Seed) (publicParam : PublicParam)
    (address : Address) (suffix : Array UInt64) :
    AllQueriesSatisfy (Tsig.thresholdPrf hash seeds publicParam address suffix) Q := by
  have hF := allQueries_F hash prf seeds
  unfold Tsig.thresholdPrf
  split
  · exact allQueriesSatisfy_bind (hF _) fun _ => allQueriesSatisfy_bind (hF _) fun _ =>
      allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (hF _) fun _ => lanes _ (lanesBytes_thInput_byte _ _ _)
  · exact allQueriesSatisfy_pure _ _

include lanes in
private theorem allQueries_commitment (publicParam : PublicParam) (e : UInt32) (ρ : Digest) :
    AllQueriesSatisfy (Tsig.commitment hash publicParam e ρ) Q := by
  unfold Tsig.commitment
  exact allQueriesSatisfy_bind (lanes _ (lanesBytes_commitment_byte publicParam .bottom e ρ))
    fun _ => allQueriesSatisfy_pure _ _

include lanes in
private theorem allQueries_treeRoot (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (j : ℕ) : AllQueriesSatisfy (Tsig.treeRoot hash publicParam layer ends j) Q := by
  unfold Tsig.treeRoot
  exact allQueries_merkleNode _ (allQueries_nodeHash _ lanes _ _) _
    (fun _ => allQueries_otsLeafHash _ lanes _ _ _ _) _

include lanes in
/-- Building a tree path preserves the query predicate of its hash calls. -/
theorem allQueries_treePath (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (e : ℕ) : AllQueriesSatisfy (Tsig.treePath hash publicParam layer ends e) Q := by
  unfold Tsig.treePath Merkle.path
  exact allQueries_siblings _ (allQueries_nodeHash _ lanes _ _) _
    (fun _ => allQueries_otsLeafHash _ lanes _ _ _ _) _ _

include lanes prf in
/-- Building and signing a bottom tree preserves the query predicate of the hashing and PRF
computations. -/
theorem allQueries_bottomTree (publicParam : PublicParam) (seeds : C.Term → Seed)
    (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    AllQueriesSatisfy (Tsig.bottomTree hash publicParam seeds top b) Q := by
  have hF := allQueries_F hash prf seeds
  have hrow : ∀ e i, AllQueriesSatisfy (Tsig.chainRow hash publicParam seeds e i) Q := by
    intro e i
    unfold Tsig.chainRow
    exact allQueriesSatisfy_bind (hF _) fun _ => allQueriesSatisfy_bind (hF _) fun _ =>
      allQueriesSatisfy_bind (hF _) fun _ =>
        allQueriesSatisfy_bind (allQueries_chainStep _ lanes _ _ _ _ _ _) fun _ =>
          allQueriesSatisfy_bind (allQueries_chainStep _ lanes _ _ _ _ _ _) fun _ =>
            allQueriesSatisfy_bind (allQueries_chainStep _ lanes _ _ _ _ _ _) fun _ =>
              allQueriesSatisfy_pure _ _
  unfold Tsig.bottomTree
  refine allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ =>
    allQueries_ofFnInOrder _ _ fun _ => hrow _ _) fun _ => ?_
  refine allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ =>
    allQueriesSatisfy_bind (hF _) fun _ => allQueries_commitment hash lanes _ _ _) fun _ => ?_
  refine allQueriesSatisfy_bind (allQueries_treeRoot hash lanes _ _ _ _) fun _ => ?_
  refine allQueriesSatisfy_bind (allQueries_otsSign _ lanes _ _
    (allQueries_thresholdPrf hash lanes prf seeds) _ _ _) fun r => ?_
  rcases r with _ | ⟨randomizer, chainValues⟩
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (allQueries_treePath hash lanes _ _ _ _) fun _ => ?_
    refine allQueriesSatisfy_bind (allQueries_layerRoot _ lanes _ _ _ _ _) fun _ => ?_
    split <;> exact allQueriesSatisfy_pure _ _

include lanes prf in
private theorem allQueries_bottomOnce (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    AllQueriesSatisfy (Tsig.bottomOnce hash st b) Q := by
  unfold Tsig.bottomOnce
  split
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueries_bottomTree hash lanes prf _ _ _ _)
      fun _ => allQueriesSatisfy_pure _ _

include lanes in
/-- The signing codeword search preserves the query predicate of the lane hash. -/
theorem allQueries_signCodeword (publicParam : PublicParam) (c : Digest) (e : UInt32)
    (message : Message) (ρ : Digest) :
    AllQueriesSatisfy (Tsig.signCodeword hash publicParam c e message ρ) Q := by
  unfold Tsig.signCodeword
  refine allQueriesSatisfy_bind (allQueries_commitment hash lanes _ _ _) fun _ => ?_
  split
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (lanes _ (lanesBytes_thInput_byte _ _ _)) fun _ =>
      allQueries_findCodeword _ lanes _ _ _ _ _ _ _

include lanes prf mask in
private theorem allQueries_signRound2 (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (c : Digest)
    (e : UInt32) (message : Message) (parts : C.Party → Digest) :
    AllQueriesSatisfy (Tsig.signRound2 hash keys i J c e message parts) Q := by
  unfold Tsig.signRound2
  refine allQueriesSatisfy_bind (allQueries_signCodeword hash lanes _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨_, x⟩
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun l => ?_) fun _ =>
      allQueriesSatisfy_pure _ _
    split
    · exact allQueries_map _ (allQueries_eval hash prf mask _ _ _ _ _)
    · exact allQueriesSatisfy_pure _ _

include lanes prf mask in
/-- An operator answer preserves the query predicate of the signing hash operations. -/
theorem allQueries_answer (st : Tsig.SignerState C) (request : Tsig.Request C) :
    AllQueriesSatisfy (Tsig.answer hash st request) Q := by
  cases request with
  | corrupt i =>
    simp only [Tsig.answer]
    split <;> exact allQueriesSatisfy_pure _ _
  | tree b =>
    simp only [Tsig.answer]
    refine allQueriesSatisfy_bind (allQueries_bottomOnce hash lanes prf _ _) fun r => ?_
    rcases r with ⟨_ | tree, st'⟩
    · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_bind (allQueries_F hash prf _ _) fun _ => allQueriesSatisfy_pure _ _
  | round1 i J leafIndex message =>
    simp only [Tsig.answer]
    split
    · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_bind (allQueries_eval hash prf mask _ _ _ _ _)
        fun _ => allQueriesSatisfy_pure _ _
  | round2 i J leafIndex message parts =>
    simp only [Tsig.answer]
    split
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind (allQueries_bottomOnce hash lanes prf _ _) fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_bind (allQueries_eval hash prf mask _ _ _ _ _) fun _ =>
          allQueriesSatisfy_bind (allQueries_signRound2 hash lanes prf mask _ _ _ _ _ _ _)
            fun _ => allQueriesSatisfy_pure _ _

include lanes prf in
/-- An honest signature preserves the query predicate of the dealer's signing operations. -/
theorem allQueries_honestSignature (dealer : Tsig.Dealer C) (leafIndex : LeafIndex)
    (message : Message) : AllQueriesSatisfy (Tsig.honestSignature hash dealer leafIndex message) Q := by
  unfold Tsig.honestSignature
  refine allQueriesSatisfy_bind (allQueries_bottomTree hash lanes prf _ _ _ _) fun r => ?_
  rcases r with _ | tree
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (allQueries_otsSign _ lanes _ _
      (allQueries_thresholdPrf hash lanes prf _) _ _ _) fun r => ?_
    rcases r with _ | ⟨randomizer, chainValues⟩
    · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_bind (allQueries_treePath hash lanes _ _ _ _)
        fun _ => allQueriesSatisfy_pure _ _

include lanes in
/-- The top-layer codeword search preserves the query predicate of its hash calls. -/
theorem allQueries_topCodeword (publicParam : PublicParam) (e : UInt32) (root ρ : Digest) :
    AllQueriesSatisfy (topCodeword hash publicParam e root ρ) Q := by
  unfold topCodeword
  exact allQueriesSatisfy_bind (lanes _ (lanesBytes_thInput_byte _ _ _)) fun _ =>
    allQueries_findCodeword _ lanes _ _ _ _ _ _ _

include lanes in
/-- The second top signing round preserves the common query predicate of its hash, partial
evaluation and search. -/
theorem allQueries_topSignRound2 (evalPart : Tsig.Point → OracleComp spec Digest)
    (hpart : ∀ x, AllQueriesSatisfy (evalPart x) Q)
    (search : Digest → OracleComp spec (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (hsearch : ∀ ρ, AllQueriesSatisfy (search ρ) Q) (publicParam : PublicParam) (J : C.Quorum)
    (i : C.Party) (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) :
    AllQueriesSatisfy (topSignRound2 hash evalPart search publicParam J i top b parts) Q := by
  unfold topSignRound2
  refine allQueriesSatisfy_bind (hpart _) fun _ => ?_
  refine allQueriesSatisfy_bind (allQueriesSatisfy_bind
    (lanes _ (lanesBytes_commitment_byte publicParam .top _ _)) fun _ => allQueriesSatisfy_pure _ _)
    fun _ => ?_
  split
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (hsearch _) fun r => ?_
    rcases r with _ | ⟨_, x⟩
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun l => ?_) fun _ =>
        allQueriesSatisfy_pure _ _
      split
      · exact allQueries_map _ (hpart _)
      · exact allQueriesSatisfy_pure _ _

end Hash

section Top

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {Q : (unifSpec + hs).Domain → Prop}
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (lanes : ∀ x, (lanesBytes x)[24]? = some 0 → AllQueriesSatisfy (hash.lanes x) Q)
  (prf : ∀ seed x, AllQueriesSatisfy (hash.prf seed x) Q)
  (mask : ∀ key x message J, AllQueriesSatisfy (hash.mask key x message J) Q)

include lanes prf mask in
/-- A top-session answer preserves the query predicate of its signing operations. -/
theorem allQueries_topAnswer (D : Coalition C) (top : GenTree) (st : Tsig.SignerState C)
    (request : TopRequest C) : AllQueriesSatisfy (topAnswer hash D top st request) Q := by
  unfold topAnswer
  cases request with
  | round1 i J b =>
    simp only [topAnswerWith]
    split
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind (allQueries_bottomOnce hash lanes prf _ _) fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_bind (allQueries_eval hash prf mask _ _ _ _ _)
          fun _ => allQueriesSatisfy_pure _ _
  | round2 i J b parts =>
    simp only [topAnswerWith]
    split
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind (allQueries_bottomOnce hash lanes prf _ _) fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_bind (allQueries_topSignRound2 hash lanes _
          (fun _ => allQueries_eval hash prf mask _ _ _ _ _) _
          (fun _ => allQueries_topCodeword hash lanes _ _ _ _) _ _ _ _ _ _)
          fun _ => allQueriesSatisfy_pure _ _

end Top

/-- A mask call of the hash of the signing is no setup call. -/
theorem romHash_mask_noSetupCall {C : Committee} (key : Seed) (x : Tsig.Point) (message : Message)
    (J : C.Quorum) : AllQueriesSatisfy ((Tsig.romHash C).mask key x message J) (NoSetupCall C) := by
  change AllQueriesSatisfy ((romHash C zeroAes).mask key x message J) _
  rw [romHash_mask_eq]
  exact allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2
    fun ⟨q, hq⟩ => maskInput_ne_setupBytes key x message J q hq.symm)

section Game

variable {C : Committee} {Q : (unifSpec + HashSpec).Domain → Prop}

/-- Sequencing game computations preserves a query predicate satisfied by both stages in every
state. -/
theorem allQueries_gameM_bind {α β : Type} (x : GameM HashSpec C α) (f : α → GameM HashSpec C β)
    (hx : ∀ st, AllQueriesSatisfy ((x.run st).run) Q)
    (hf : ∀ a st, AllQueriesSatisfy (((f a).run st).run) Q) (st : Tsig.SignerState C) :
    AllQueriesSatisfy (((x >>= f).run st).run) Q := by
  rw [StateT.run_bind]
  refine allQueriesSatisfy_bind (hx st) fun z => ?_
  rcases z with ⟨⟨a, st'⟩, w⟩
  exact allQueries_map _ (hf a st')

/-- A choice between two game computations preserves their common query predicate. -/
theorem allQueries_gameM_ite {α : Type} (c : Prop) [Decidable c] (x y : GameM HashSpec C α)
    (hx : ∀ st, AllQueriesSatisfy ((x.run st).run) Q) (hy : ∀ st, AllQueriesSatisfy ((y.run st).run) Q)
    (st : Tsig.SignerState C) : AllQueriesSatisfy (((if c then x else y).run st).run) Q := by
  split
  · exact hx st
  · exact hy st

/-- Traversing a list preserves the query predicate of each game computation. -/
theorem allQueries_gameM_mapM {α β : Type} (f : α → GameM HashSpec C β)
    (hf : ∀ a st, AllQueriesSatisfy (((f a).run st).run) Q) :
    ∀ (l : List α) (st : Tsig.SignerState C), AllQueriesSatisfy (((l.mapM f).run st).run) Q
  | [], _ => allQueriesSatisfy_pure _ _
  | a :: l, st => by
    rw [List.mapM_cons]
    exact allQueries_gameM_bind _ _ (hf a) (fun _ => allQueries_gameM_bind _ _
      (allQueries_gameM_mapM f hf l) fun _ _ => allQueriesSatisfy_pure _ _) st

end Game

/-- Coins lifted to the byte oracle make no setup call. -/
theorem liftComp_noSetupCall {C : Committee} {α : Type} (oa : ProbComp α) :
    AllQueriesSatisfy (liftComp oa (unifSpec + HashSpec)) (NoSetupCall C) := by
  rw [liftComp_eq_liftM]
  exact liftM_noSetupCall oa

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Count
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.FixedDrawComparison

/-!
# Uncharged hash calls of honest operators

Domain tags separate public lane calls from hidden inputs. Open keys and placeholders let the
honest handlers evaluate parts without a charged byte query.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes Lanes2)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed) (w : SeedPriv C)

/-- Lifting a byte query into the world with hidden names preserves its byte input. -/
theorem named_byte_eq (b : HashInput) :
    simulateQ deriveBackImpl (simulateQ (liftDerive (X := TopX C D))
      (liftM (liftM (HashSpec.query b) : OracleComp HashSpec _) : OracleComp (unifSpec + HashSpec) _)) =
      query (spec := DeriveOverSpec (TopX C D)) (.inr (.inl b)) := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query liftDerive
    (fun t => query (spec := DeriveSpec (TopX C D)) (.inl (.inr t))) (fun _ => rfl)]
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rfl

/-- A byte call by hidden name off `topDset` is no charged call. -/
private theorem isQueryBoundP_named_byte (b : HashInput) (hb : b ∉ topDset D w) :
    IsQueryBoundP (simulateQ deriveBackImpl (simulateQ (liftDerive (X := TopX C D))
      (liftM (liftM (HashSpec.query b) : OracleComp HashSpec _) : OracleComp (unifSpec + HashSpec) _)))
      (ChargedOver D w) 0 := by
  rw [named_byte_eq]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => (hb h).elim

/-- A zero domain byte distinguishes a public lane input from the charged key inputs. -/
private theorem namedOver_lanes_of_byte (x : Array UInt64) (hx : (lanesBytes x)[24]? = some 0) :
    IsQueryBoundP ((namedOver D u).lanes x) (ChargedOver D w) 0 := by
  simp only [namedOver, namedTsig, Mpc.mapHash, Reduction.MapMonad.mapHash, Tsig.romHash,
    Tsig.Hash.ofBytes, EthLib.Cryptography.HashSig.queryLanes, EthLib.Cryptography.HashSig.oracleHash,
    simulateQ_map]
  refine isQueryBoundP_named_byte D w _ fun ⟨k, q, _, e⟩ => ?_
  rcases q with y | ⟨y, message, J⟩
  · exact ne_of_byte24 hx (prfInput_byte k y) (by decide) e
  · exact ne_of_byte24 hx (maskInput_byte k y message J) (by decide) e

/-- The domain tag of a tweakable hash input excludes charged lane calls. -/
theorem namedOver_lanes_thInput (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) :
    IsQueryBoundP ((namedOver D u).lanes (thInput publicParam address payload)) (ChargedOver D w) 0 :=
  namedOver_lanes_of_byte D u w _ (lanesBytes_thInput_byte publicParam address payload)

/-- A randomizer commitment uses no charged byte query. -/
theorem namedOver_commitmentAt (publicParam : PublicParam) (layer : Layer) (e : UInt32) (ρ : Digest) :
    IsQueryBoundP (commitmentAt (namedOver D u) publicParam layer e ρ) (ChargedOver D w) 0 :=
  isQueryBoundP_bind_zero _ _ (namedOver_lanes_of_byte D u w _
    (lanesBytes_commitment_byte publicParam layer e ρ)) fun _ => isQueryBoundP_pure _ _ _

/-- A cell under an open key is outside the charged set within the quorum encoding limit. -/
theorem keyCell_not_mem_topDset (hn : C.n ≤ 32) {seed : Seed} (ho : seed ∈ openValues D w)
    (q : KeyCell C) : keyCell seed q ∉ topDset D w := fun ⟨_, _, hk, e⟩ =>
  hk (((cellTags_keyCell hn).inj _ _ _ _ e).1 ▸ ho)

private theorem not_exists_of_topPlaceName_none {seed : Seed} (h : topPlaceName D u seed = none) :
    ¬ ∃ n, u n = seed := fun hex => by
  unfold topPlaceName at h
  simp [hex] at h

/-- A PRF call by hidden name under an open key or a placeholder is no charged call. -/
private theorem namedOver_prf (hn : C.n ≤ 32) (seed : Seed) (hseed : seed ∈ openValues D w ∨ ∃ n, u n = seed)
    (x : Tsig.Point) : IsQueryBoundP ((namedOver D u).prf seed x) (ChargedOver D w) 0 := by
  change IsQueryBoundP (simulateQ deriveBackImpl ((namedTsig D u).prf seed x)) _ 0
  cases h : topPlaceName D u seed with
  | none =>
    have ho := hseed.resolve_right (not_exists_of_topPlaceName_none D u h)
    have e : (namedTsig D u).prf seed x =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).prf seed x) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact isQueryBoundP_named_byte D w _ (keyCell_not_mem_topDset D w hn ho (.inl x))
  | some n =>
    have e : (namedTsig D u).prf seed x =
        (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$> hiddenBytes D n (.inl x) := by
      simp only [namedTsig, h]
    rw [e]
    simp only [hiddenBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

/-- A mask call by hidden name under an open key or a placeholder is no charged call. -/
private theorem namedOver_mask (hn : C.n ≤ 32) (key : Seed) (hkey : key ∈ openValues D w ∨ ∃ n, u n = key)
    (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    IsQueryBoundP ((namedOver D u).mask key x message J) (ChargedOver D w) 0 := by
  change IsQueryBoundP (simulateQ deriveBackImpl ((namedTsig D u).mask key x message J)) _ 0
  cases h : topPlaceName D u key with
  | none =>
    have ho := hkey.resolve_right (not_exists_of_topPlaceName_none D u h)
    have e : (namedTsig D u).mask key x message J =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).mask key x message J) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact isQueryBoundP_named_byte D w _ (keyCell_not_mem_topDset D w hn ho (.inr (x, message, J)))
  | some n =>
    have e : (namedTsig D u).mask key x message J =
        (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$> hiddenBytes D n (.inr (x, message, J)) := by
      simp only [namedTsig, h]
    rw [e]
    simp only [hiddenBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

/-- Seeds that are open keys or placeholders. -/
def SeedsPlaced (seeds : C.Term → Seed) : Prop :=
  ∀ T, seeds T ∈ openValues D w ∨ ∃ n, u n = seeds T

/-- Merging open values with placeholders places every term seed at an allowed value. -/
theorem seedsPlaced_mergePriv : SeedsPlaced D u w (mergePriv D w (placePriv D u)).term := fun T => by
  by_cases h : Hidden D (.term T)
  · exact Or.inr ⟨⟨.term T, h⟩, by simp [mergePriv, placePriv, h]⟩
  · exact Or.inl ⟨.term T, by simp, h, by simp [mergePriv, privVal, h]⟩

variable {D u w}

/-- Evaluating a threshold value on placed term seeds makes no charged query within the quorum
encoding limit. -/
theorem namedOver_F (hn : C.n ≤ 32) {seeds : C.Term → Seed} (hseeds : SeedsPlaced D u w seeds)
    (x : Tsig.Point) : IsQueryBoundP (Tsig.F (namedOver D u) seeds x) (ChargedOver D w) 0 := by
  unfold Tsig.F
  exact isQueryBoundP_bind_zero _ _
    (isQueryBoundP_mapM_zero _ (fun T => namedOver_prf D u w hn _ (hseeds T) x) _)
    fun _ => isQueryBoundP_pure _ _ _

/-- A tweakable hash evaluation makes no charged byte query. -/
theorem namedOver_th (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    IsQueryBoundP (th (namedOver D u).lanes publicParam address payload) (ChargedOver D w) 0 :=
  isQueryBoundP_bind_zero _ _ (namedOver_lanes_thInput D u w _ _ _) fun _ => isQueryBoundP_pure _ _ _

private theorem namedOver_thresholdPrf (hn : C.n ≤ 32) {seeds : C.Term → Seed} (hseeds : SeedsPlaced D u w seeds)
    (publicParam : PublicParam) (a : _) (suffix : Array UInt64) :
    IsQueryBoundP (Tsig.thresholdPrf (namedOver D u) seeds publicParam a suffix) (ChargedOver D w) 0 := by
  unfold Tsig.thresholdPrf
  split
  · exact isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
      namedOver_lanes_thInput D u w _ _ _
  · exact isQueryBoundP_pure _ _ _

private theorem namedOver_chain (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (start steps : ℕ) (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    IsQueryBoundP (chain (namedOver D u).lanes publicParam layer e i start steps h value)
      (ChargedOver D w) 0 :=
  chain_isQueryBoundP_zero _ (fun _ _ => namedOver_th _ _ _) _ _ _ _

/-- Computing the Merkle root with named hashes makes no charged byte query. -/
theorem namedOver_treeRoot (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (j : ℕ) : IsQueryBoundP (Tsig.treeRoot (namedOver D u) publicParam layer ends j) (ChargedOver D w) 0 :=
  merkleNode_isQueryBoundP_zero _ _ (fun _ => namedOver_th _ _ _) (fun _ _ _ => namedOver_th _ _ _) _

private theorem namedOver_chainStarts (hn : C.n ≤ 32) {seeds : C.Term → Seed} (hseeds : SeedsPlaced D u w seeds)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) :
    IsQueryBoundP (chainStarts publicParam (Tsig.thresholdPrf (namedOver D u) seeds) layer e)
      (ChargedOver D w) 0 := by
  unfold chainStarts
  exact isQueryBoundP_bind_zero _ _
    (ofFnInOrder_isQueryBoundP_zero _ _ fun _ => namedOver_thresholdPrf hn hseeds _ _ _)
    fun _ => isQueryBoundP_pure _ _ _

private theorem namedOver_chainEnds (hn : C.n ≤ 32) {seeds : C.Term → Seed} (hseeds : SeedsPlaced D u w seeds)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) :
    IsQueryBoundP (Tsig.chainEnds (namedOver D u) publicParam seeds layer e) (ChargedOver D w) 0 := by
  unfold Tsig.chainEnds
  exact isQueryBoundP_bind_zero _ _ (namedOver_chainStarts hn hseeds _ _ _) fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => namedOver_chain _ _ _ _ _ _ _ _

/-- The top tree by hidden name on the merged keys makes no charged call. -/
theorem namedOver_topTree (hn : C.n ≤ 32) (publicParam : BitVec 128) :
    IsQueryBoundP (Tsig.topTree (namedOver D u) (Tsig.lanes2 publicParam)
      (mergePriv D w (placePriv D u)).term) (ChargedOver D w) 0 := by
  unfold Tsig.topTree
  exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    namedOver_chainEnds hn (seedsPlaced_mergePriv D u w) _ _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (namedOver_treeRoot _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

private theorem thInput_append (publicParam : PublicParam) (address : Address) (payload suffix : Array UInt64) :
    thInput publicParam address payload ++ suffix = thInput publicParam address (payload ++ suffix) := by
  simp [thInput, Array.append_assoc]

/-- Searching for a codeword with named hashes makes no charged byte query. -/
theorem namedOver_findCodeword (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    IsQueryBoundP (Internal.findCodeword (namedOver D u).lanes publicParam layer e msg base c fuel)
      (ChargedOver D w) 0 := by
  unfold Internal.findCodeword hashTrials
  refine findFirst_isQueryBoundP_zero _ _ (fun rho => isQueryBoundP_map_of _ ?_) _ _
  refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
  rw [thInput_append]
  exact namedOver_lanes_thInput D u w _ _ _

private theorem namedOver_otsSign (hn : C.n ≤ 32) {seeds : C.Term → Seed} (hseeds : SeedsPlaced D u w seeds)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (otsSign (namedOver D u).lanes publicParam (Tsig.thresholdPrf (namedOver D u) seeds)
      layer e msg) (ChargedOver D w) 0 := by
  unfold otsSign Internal.otsSignTrials randomizerBase
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
    (namedOver_thresholdPrf hn hseeds _ _ _) fun _ => isQueryBoundP_pure _ _ _) fun base => ?_
  refine isQueryBoundP_bind_zero _ _ (namedOver_findCodeword _ _ _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨rho, x⟩
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (namedOver_chainStarts hn hseeds _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        namedOver_chain _ _ _ _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

private theorem namedOver_treePath (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (e : ℕ) : IsQueryBoundP (Tsig.treePath (namedOver D u) publicParam layer ends e) (ChargedOver D w) 0 :=
  merkleSiblings_isQueryBoundP_zero _ _ (fun _ => namedOver_th _ _ _) (fun _ _ _ => namedOver_th _ _ _) _ _

private theorem namedOver_otsLeaf (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64)
    (rho : Randomizer) (y : Vector Digest V) :
    IsQueryBoundP (otsLeaf (namedOver D u).lanes publicParam layer e msg rho y) (ChargedOver D w) 0 := by
  unfold otsLeaf messageDigest
  refine isQueryBoundP_bind_zero _ _ (namedOver_th _ _ _) fun d => ?_
  split
  · exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      namedOver_chain _ _ _ _ _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_th _ _ _) fun _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

private theorem namedOver_layerRoot (publicParam : PublicParam) (layer : Layer) (e : ℕ) (msg : Array UInt64)
    (sig : LayerSignature) :
    IsQueryBoundP (layerRoot (namedOver D u).lanes publicParam layer e msg sig) (ChargedOver D w) 0 := by
  unfold layerRoot fold
  refine isQueryBoundP_bind_zero _ _ (namedOver_otsLeaf _ _ _ _ _ _) fun r => ?_
  rcases r with _ | leaf
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (Merkle.isQueryBoundP_climb_zero (fun _ _ _ => namedOver_th _ _ _) _ _ _)
      fun _ => isQueryBoundP_pure _ _ _

/-- A bottom tree by hidden name on placed seeds makes no charged call. -/
theorem namedOver_bottomTree (hn : C.n ≤ 32) {seeds : C.Term → Seed} (hseeds : SeedsPlaced D u w seeds)
    (publicParam : PublicParam) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    IsQueryBoundP (Tsig.bottomTree (namedOver D u) publicParam seeds top b) (ChargedOver D w) 0 := by
  unfold Tsig.bottomTree
  refine isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => ?_) fun cpk => ?_
  · unfold Tsig.chainRow
    exact isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_th _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_th _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_th _ _ _) fun _ => isQueryBoundP_pure _ _ _
  refine isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ => ?_) fun commitments => ?_
  · unfold Tsig.commitment
    exact isQueryBoundP_bind_zero _ _ (namedOver_lanes_of_byte D u w _
      (lanesBytes_commitment_byte _ .bottom _ _)) fun _ => isQueryBoundP_pure _ _ _
  refine isQueryBoundP_bind_zero _ _ (namedOver_treeRoot _ _ _ _) fun root => ?_
  refine isQueryBoundP_bind_zero _ _ (namedOver_otsSign hn hseeds _ _ _ _) fun r => ?_
  rcases r with _ | ⟨randomizer, chainValues⟩
  · exact isQueryBoundP_pure _ _ _
  refine isQueryBoundP_bind_zero _ _ (namedOver_treePath _ _ _ _) fun path => ?_
  refine isQueryBoundP_bind_zero _ _ (namedOver_layerRoot _ _ _ _ _) fun topRoot => ?_
  split
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- A computation that uses only coins makes no charged byte query. -/
theorem isQueryBoundP_liftM_probComp {α : Type} (x : ProbComp α) :
    IsQueryBoundP (liftM x : OracleComp (DeriveOverSpec (TopX C D)) α) (ChargedOver D w) 0 := by
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff (spec := DeriveOverSpec (TopX C D)) _
      (.inl t) _).2 fun h => (h : False).elim) fun r => ih r

/-- The top tree of the forger and the pads by hidden name on the merged keys make no charged
call. -/
private theorem namedOver_makeTop (hn : C.n ≤ 32) (st : Tsig.SignerState C) (hst : KeysPlaced D u w st) :
    IsQueryBoundP (do
        let top ← dealerForgerTop (namedOver D u) true st.dealer
        let pads ← samplePads (C := C)
        pure (top, pads)) (ChargedOver D w) 0 := by
  have hseeds : SeedsPlaced D u w st.dealer.seeds := hst.1 ▸ seedsPlaced_mergePriv D u w
  refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_bind_zero _ _
    (isQueryBoundP_map_of _ (isQueryBoundP_liftM_probComp _)) fun _ => isQueryBoundP_pure _ _ _
  unfold dealerForgerTop forgerTop
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_probComp _) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_probComp _) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_probComp _) fun _ => ?_
  refine isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ => ?_) fun _ => ?_
  · exact isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_bottomTree hn hseeds _ _ _) fun _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      namedOver_commitmentAt D u w _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

variable (D u w) in
/-- Pair keys that are open keys or placeholders. -/
def PairsPlaced (pairKeys : C.Pair → Seed) : Prop :=
  ∀ q, pairKeys q ∈ openValues D w ∨ ∃ n, u n = pairKeys q

variable (D u w) in
/-- Merging open values with placeholders places every pair key at an allowed value. -/
theorem pairsPlaced_mergePriv : PairsPlaced D u w (mergePriv D w (placePriv D u)).pair := fun q => by
  by_cases h : Hidden D (.pair q)
  · exact Or.inr ⟨⟨.pair q, h⟩, by simp [mergePriv, placePriv, h]⟩
  · exact Or.inl ⟨.pair q, by simp, h, by simp [mergePriv, privVal, h]⟩

/-- A list traversal avoids the counted queries if every entry does. -/
theorem isQueryBoundP_mapM_zero_of_mem {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] (f : α → OracleComp spec β) :
    ∀ l : List α, (∀ a ∈ l, IsQueryBoundP (f a) p 0) → IsQueryBoundP (l.mapM f) p 0
  | [], _ => isQueryBoundP_pure _ _ _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact isQueryBoundP_bind_zero _ _ (h a List.mem_cons_self) fun _ =>
      isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero_of_mem f l fun b hb =>
        h b (List.mem_cons_of_mem _ hb)) fun _ => isQueryBoundP_pure _ _ _

private theorem namedOver_eval (hn : C.n ≤ 32) {dealer : Tsig.Dealer C} (hs : SeedsPlaced D u w dealer.seeds)
    (hp : PairsPlaced D u w dealer.pairKeys) (i : C.Party) (J : C.Quorum) (x : Tsig.Point)
    (message : Message) :
    IsQueryBoundP (Tsig.eval (namedOver D u) (dealer.keys i) i J x message) (ChargedOver D w) 0 := by
  unfold Tsig.eval
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero_of_mem _ _ fun T hT => ?_) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero_of_mem _ _ fun j hj => ?_) fun _ =>
      isQueryBoundP_pure _ _ _
  · have hL : T ∈ Tsig.L J i := (List.mem_filter.1 hT).2 |> of_decide_eq_true
    simp only [Tsig.L, Finset.mem_filter, Finset.mem_univ, true_and] at hL
    have hi : i ∈ C.holders T := Finset.mem_compl.2 (Finset.mem_sdiff.mp (Finset.mem_of_min hL)).2
    have e : (dealer.keys i).seed T = dealer.seeds T := by simp [Tsig.Dealer.keys, hi]
    rw [e]
    exact namedOver_prf D u w hn _ (hs T) x
  · have hji : j ≠ i := by
      have := (List.mem_filter.1 hj).2
      simp only [decide_eq_true_eq] at this
      exact this.2
    have e : (dealer.keys i).pairKey j = dealer.pairKeys (C.pairOf i j (Ne.symm hji)) := by
      simp [Tsig.Dealer.keys, hji]
    rw [e]
    exact namedOver_mask D u w hn _ (hp _) x message J

private theorem namedOver_signRound2 (hn : C.n ≤ 32) {dealer : Tsig.Dealer C} (hs : SeedsPlaced D u w dealer.seeds)
    (hp : PairsPlaced D u w dealer.pairKeys) (i : C.Party) (J : C.Quorum) (c : Digest) (e : UInt32)
    (message : Message) (parts : C.Party → Digest) :
    IsQueryBoundP (Tsig.signRound2 (namedOver D u) (dealer.keys i) i J c e message parts)
      (ChargedOver D w) 0 := by
  unfold Tsig.signRound2 Tsig.signCodeword
  refine isQueryBoundP_bind_zero _ _ ?_ fun r => ?_
  · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => ?_
    · unfold Tsig.commitment
      exact isQueryBoundP_bind_zero _ _ (namedOver_lanes_of_byte D u w _
        (lanesBytes_commitment_byte _ .bottom _ _)) fun _ => isQueryBoundP_pure _ _ _
    split
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind_zero _ _ (namedOver_lanes_thInput D u w _ _ _) fun _ =>
        namedOver_findCodeword _ _ _ _ _ _ _
  rcases r with _ | ⟨_, x⟩
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun l => ?_) fun _ =>
      isQueryBoundP_pure _ _ _
    split
    · exact isQueryBoundP_map_of _ (namedOver_eval hn hs hp _ _ _ _)
    · exact isQueryBoundP_pure _ _ _

/-- A computation with no charged call whose states keep the dealer of `st`. -/
def Keeps {α : Type} (st : Tsig.SignerState C)
    (oa : OracleComp (DeriveOverSpec (TopX C D)) (α × Tsig.SignerState C)) : Prop :=
  IsQueryBoundP oa (ChargedOver D w) 0 ∧ ∀ z ∈ support oa, z.2.dealer = st.dealer

/-- Returning a result without an oracle call preserves the invariant if the dealer stays the
same. -/
theorem keeps_pure {α : Type} {st s : Tsig.SignerState C} (a : α) (h : s.dealer = st.dealer) :
    Keeps (D := D) (w := w) st (pure (a, s)) :=
  ⟨isQueryBoundP_pure _ _ _, fun z hz => by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h⟩

/-- An uncharged prefix preserves the invariant when each reachable continuation does. -/
theorem keeps_bind {α β : Type} {st : Tsig.SignerState C} {oa : OracleComp (DeriveOverSpec (TopX C D)) β}
    {f : β → OracleComp (DeriveOverSpec (TopX C D)) (α × Tsig.SignerState C)}
    (h1 : IsQueryBoundP oa (ChargedOver D w) 0) (h2 : ∀ y ∈ support oa, Keeps (D := D) (w := w) st (f y)) :
    Keeps (D := D) (w := w) st (oa >>= f) :=
  ⟨(isQueryBoundP_bind h1 fun y hy => (h2 y hy).1 : IsQueryBoundP _ _ (0 + 0)).mono le_rfl, fun z hz => by
    rw [support_bind, Set.mem_iUnion₂] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact (h2 y hy).2 z hz⟩

/-- With placed term seeds, reading or building a bottom tree preserves the dealer and uses no
charged query within the quorum encoding limit. -/
theorem namedOver_bottomOnce (hn : C.n ≤ 32) {st : Tsig.SignerState C}
    (hs : SeedsPlaced D u w st.dealer.seeds) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Keeps (D := D) (w := w) st (Tsig.bottomOnce (namedOver D u) st b) := by
  unfold Tsig.bottomOnce
  split
  · exact keeps_pure _ rfl
  · exact keeps_bind (namedOver_bottomTree hn hs _ _ _) fun _ _ => keeps_pure _ rfl

/-- An answer of the operators by hidden name on placed keys makes no charged call and keeps the
dealer. -/
private theorem namedOver_answer (hn : C.n ≤ 32) {st : Tsig.SignerState C} (hs : SeedsPlaced D u w st.dealer.seeds)
    (hp : PairsPlaced D u w st.dealer.pairKeys) (request : Tsig.Request C) :
    Keeps (D := D) (w := w) st (Tsig.answer (namedOver D u) st request) := by
  cases request with
  | corrupt i =>
    dsimp only [Tsig.answer]
    split
    · exact keeps_pure _ rfl
    · exact keeps_pure _ rfl
  | tree b =>
    dsimp only [Tsig.answer]
    refine keeps_bind (namedOver_bottomOnce hn hs b).1 fun y hy => ?_
    have hd := (namedOver_bottomOnce hn hs b).2 y hy
    obtain ⟨tree, s⟩ := y
    dsimp only at hd ⊢
    split
    · exact keeps_pure _ hd
    · exact keeps_bind (namedOver_F hn (hd ▸ hs) _) fun _ _ => keeps_pure _ hd
  | round1 i J leafIndex message =>
    dsimp only [Tsig.answer]
    split
    · exact keeps_pure _ rfl
    · exact keeps_bind (namedOver_eval hn hs hp _ _ _ _) fun _ _ => keeps_pure _ rfl
  | round2 i J leafIndex message parts =>
    dsimp only [Tsig.answer]
    split
    · exact keeps_pure _ rfl
    · refine keeps_bind (namedOver_bottomOnce hn hs _).1 fun y hy => ?_
      have hd := (namedOver_bottomOnce hn hs _).2 y hy
      obtain ⟨tree, s⟩ := y
      dsimp only at hd ⊢
      split
      · exact keeps_pure _ hd
      · exact keeps_bind (namedOver_eval hn (hd ▸ hs) (hd ▸ hp) _ _ _ _) fun _ _ =>
          keeps_bind (namedOver_signRound2 hn (hd ▸ hs) (hd ▸ hp) _ _ _ _ _ _) fun _ _ =>
            keeps_pure _ hd

/-- Key placement depends only on the dealer in the operator state. -/
theorem keysPlaced_iff_dealer {st s : Tsig.SignerState C} (h : s.dealer = st.dealer) :
    KeysPlaced D u w s ↔ KeysPlaced D u w st := by
  rw [KeysPlaced, KeysPlaced, h]

/-- The operators by hidden name on the merged keys make no charged call and keep them. -/
theorem namedOver_staticOperators (hn : C.n ≤ 32) (request : Tsig.Request C) (st : Tsig.SignerState C)
    (hst : KeysPlaced D u w st) :
    IsQueryBoundP ((staticOperators (namedOver D u) request).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((staticOperators (namedOver D u) request).run st).run, KeysPlaced D u w z.1.2 := by
  have hs : SeedsPlaced D u w st.dealer.seeds := hst.1 ▸ seedsPlaced_mergePriv D u w
  have hp : PairsPlaced D u w st.dealer.pairKeys := hst.2 ▸ pairsPlaced_mergePriv D u w
  have hop : ∀ r, ((Tsig.operatorOracle (Tsig.scheme C (namedOver D u)) r).run st).run =
      (fun result => (result, [⟨r, result.1⟩])) <$> Tsig.answer (namedOver D u) st r := fun _ => rfl
  have hkeep : ∀ r, IsQueryBoundP ((Tsig.operatorOracle (Tsig.scheme C (namedOver D u)) r).run st).run
      (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((Tsig.operatorOracle (Tsig.scheme C (namedOver D u)) r).run st).run,
        KeysPlaced D u w z.1.2 := fun r => by
    rw [hop]
    refine ⟨isQueryBoundP_map_of _ (namedOver_answer hn hs hp r).1, fun z hz => ?_⟩
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact (keysPlaced_iff_dealer ((namedOver_answer hn hs hp r).2 y hy)).2 hst
  cases request with
  | corrupt i =>
    refine ⟨isQueryBoundP_pure _ _ _, fun z hz => ?_⟩
    simp only [staticOperators] at hz
    subst hz
    exact hst
  | tree b => exact hkeep _
  | round1 i J leafIndex message => exact hkeep _
  | round2 i J leafIndex message parts => exact hkeep _

private theorem namedOver_verifyWith (pk : PublicKey) (message : Message) (sig : Signature) :
    IsQueryBoundP (verifyWith (namedOver D u).lanes pk message sig) (ChargedOver D w) 0 := by
  unfold verifyWith
  refine isQueryBoundP_bind_zero _ _ (namedOver_layerRoot _ _ _ _ _) fun r => ?_
  rcases r with _ | bottomRoot
  · exact isQueryBoundP_pure _ _ _
  refine isQueryBoundP_bind_zero _ _ (namedOver_layerRoot _ _ _ _ _) fun r => ?_
  rcases r with _ | root
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

private theorem namedOver_honestSignature (hn : C.n ≤ 32) {dealer : Tsig.Dealer C}
    (hs : SeedsPlaced D u w dealer.seeds) (leafIndex : LeafIndex) (message : Message) :
    IsQueryBoundP (Tsig.honestSignature (namedOver D u) dealer leafIndex message) (ChargedOver D w) 0 := by
  unfold Tsig.honestSignature
  refine isQueryBoundP_bind_zero _ _ (namedOver_bottomTree hn hs _ _ _) fun r => ?_
  rcases r with _ | tree
  · exact isQueryBoundP_pure _ _ _
  refine isQueryBoundP_bind_zero _ _ (namedOver_otsSign hn hs _ _ _ _) fun r => ?_
  rcases r with _ | ⟨randomizer, chainValues⟩
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (namedOver_treePath _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

/-- The test of a forgery by hidden name on the merged keys makes no charged call. -/
theorem namedOver_checkForgery (hn : C.n ≤ 32) (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (hst : KeysPlaced D u w st) (x : Tsig.Forgery × QueryLog (Tsig.OperatorSpec C)) :
    IsQueryBoundP (Tsig.checkForgery (Tsig.scheme C (namedOver D u)) out st x) (ChargedOver D w) 0 := by
  have hs : SeedsPlaced D u w st.dealer.seeds := hst.1 ▸ seedsPlaced_mergePriv D u w
  unfold Tsig.checkForgery
  refine isQueryBoundP_bind_zero _ _ (namedOver_verifyWith _ _ _) fun _ => ?_
  dsimp only
  split
  · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_pure _ _ _) fun _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (namedOver_honestSignature hn hs _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (isQueryBoundP_pure _ _ _) fun _ => isQueryBoundP_pure _ _ _

/-- The signature target on placed seeds uses no charged query within the quorum encoding limit.
-/
theorem namedOver_signatureTarget (hn : C.n ≤ 32) {st : Tsig.SignerState C}
    (hs : SeedsPlaced D u w st.dealer.seeds) (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (x : Tsig.Point) :
    IsQueryBoundP (signatureTarget (namedOver D u) top st b tree x) (ChargedOver D w) 0 := by
  cases x with
  | randomizer layer e => exact namedOver_F hn hs _
  | chain layer e l mu => exact isQueryBoundP_pure _ _ _

private theorem namedOver_coalitionParts (hn : C.n ≤ 32) {dealer : Tsig.Dealer C}
    (hs : SeedsPlaced D u w dealer.seeds) (hp : PairsPlaced D u w dealer.pairKeys) (J : C.Quorum)
    (root : Digest) (x : Tsig.Point) :
    IsQueryBoundP (coalitionParts (namedOver D u) D (coalitionKeys D dealer) J root x) (ChargedOver D w) 0 := by
  unfold coalitionParts
  refine isQueryBoundP_mapM_zero_of_mem _ _ fun j hj => ?_
  have hjD : j ∈ D.1 := by
    have := (List.mem_filter.1 hj).2
    simp only [decide_eq_true_eq] at this
    exact this.2
  simp only [coalitionKeys, hjD, ↓reduceIte]
  exact namedOver_eval hn hs hp _ _ _ _

/-- The simulated part on placed keys uses no charged query within the quorum encoding limit. -/
theorem namedOver_topSimulatedPart (hn : C.n ≤ 32) {dealer : Tsig.Dealer C}
    (hs : SeedsPlaced D u w dealer.seeds) (hp : PairsPlaced D u w dealer.pairKeys) (J : C.Quorum)
    (root : Digest) (pad : C.Party → Digest) (target : Digest) (i : C.Party) (x : Tsig.Point) :
    IsQueryBoundP (topSimulatedPart (namedOver D u) D (coalitionKeys D dealer) J root pad target i x)
      (ChargedOver D w) 0 := by
  unfold topSimulatedPart
  split
  · exact isQueryBoundP_pure _ _ _
  · split
    · exact isQueryBoundP_bind_zero _ _ (namedOver_coalitionParts hn hs hp _ _ _) fun _ =>
        isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

private theorem namedOver_idealTopPart (hn : C.n ≤ 32) (pads : CellPadIndex C → Digest) (top : GenTree)
    {st : Tsig.SignerState C} (hs : SeedsPlaced D u w st.dealer.seeds)
    (hp : PairsPlaced D u w st.dealer.pairKeys) (i : C.Party) (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (x : Tsig.Point) :
    IsQueryBoundP (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top) st i J b tree x)
      (ChargedOver D w) 0 := by
  unfold idealTopPart
  exact isQueryBoundP_bind_zero _ _ (namedOver_signatureTarget hn hs _ _ _ _) fun _ =>
    namedOver_topSimulatedPart hn hs hp _ _ _ _ _ _

/-- The dealer's search on placed seeds uses no charged query within the quorum encoding limit.
-/
theorem namedOver_dealerSearch (hn : C.n ≤ 32) {st : Tsig.SignerState C}
    (hs : SeedsPlaced D u w st.dealer.seeds) (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree)
    (ρ' : Digest) : IsQueryBoundP (dealerSearch (namedOver D u) st b tree ρ') (ChargedOver D w) 0 := by
  unfold dealerSearch
  refine isQueryBoundP_bind_zero _ _ (namedOver_F hn hs _) fun _ => ?_
  split
  · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
    unfold messageDigest
    exact namedOver_th _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- The binding test uses no charged query if the operator's part uses none. -/
theorem namedOver_bindingEventOver {evalPart : Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest}
    (he : ∀ x, IsQueryBoundP (evalPart x) (ChargedOver D w) 0) (publicParam : PublicParam) (J : C.Quorum)
    (i : C.Party) (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) (ρ : Digest) :
    IsQueryBoundP (bindingEventOver (namedOver D u) evalPart publicParam J i top b parts ρ)
      (ChargedOver D w) 0 := by
  unfold bindingEventOver
  exact isQueryBoundP_bind_zero _ _ (he _) fun _ =>
    isQueryBoundP_bind_zero _ _ (namedOver_commitmentAt D u w _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

/-- The second round uses no charged query if computing parts and searching use none. -/
theorem namedOver_topSignRound2 {evalPart : Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest}
    {search : Digest → OracleComp (DeriveOverSpec (TopX C D)) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V))}
    (he : ∀ x, IsQueryBoundP (evalPart x) (ChargedOver D w) 0)
    (hsearch : ∀ ρ, IsQueryBoundP (search ρ) (ChargedOver D w) 0) (publicParam : PublicParam) (J : C.Quorum)
    (i : C.Party) (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) :
    IsQueryBoundP (topSignRound2 (namedOver D u) evalPart search publicParam J i top b parts)
      (ChargedOver D w) 0 := by
  unfold topSignRound2
  refine isQueryBoundP_bind_zero _ _ (he _) fun _ => ?_
  dsimp only
  refine isQueryBoundP_bind_zero _ _ (namedOver_commitmentAt D u w _ _ _ _) fun _ => ?_
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (hsearch _) fun r => ?_
    rcases r with _ | ⟨_, x⟩
    · exact isQueryBoundP_pure _ _ _
    · refine isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun l => ?_) fun _ =>
        isQueryBoundP_pure _ _ _
      split
      · exact isQueryBoundP_map_of _ (he _)
      · exact isQueryBoundP_pure _ _ _

/-- An answer of a top session by hidden name on placed keys makes no charged call and keeps the
dealer. -/
private theorem namedOver_topFlagAnswerOver (hn : C.n ≤ 32) (pads : CellPadIndex C → Digest) (top : GenTree)
    {st : Tsig.SignerState C} (hs : SeedsPlaced D u w st.dealer.seeds)
    (hp : PairsPlaced D u w st.dealer.pairKeys) (request : TopRequest C) :
    Keeps (D := D) (w := w) st (topFlagAnswerOver (namedOver D u) D
      (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
      (dealerSearch (namedOver D u)) top st request) := by
  cases request with
  | round1 i J b =>
    have hk : Keeps (D := D) (w := w) st (topAnswerWith (namedOver D u) D
        (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
        (dealerSearch (namedOver D u)) top st (.round1 i J b)) := by
      dsimp only [topAnswerWith]
      split
      · exact keeps_pure _ rfl
      · refine keeps_bind (namedOver_bottomOnce hn hs b).1 fun y hy => ?_
        have hd := (namedOver_bottomOnce hn hs b).2 y hy
        obtain ⟨tree, s⟩ := y
        dsimp only at hd ⊢
        split
        · exact keeps_pure _ hd
        · exact keeps_bind (namedOver_idealTopPart hn pads top (hd ▸ hs) (hd ▸ hp) _ _ _ _ _) fun _ _ =>
            keeps_pure _ hd
    dsimp only [topFlagAnswerOver]
    refine ⟨isQueryBoundP_map_of _ hk.1, fun z hz => ?_⟩
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hk.2 y hy
  | round2 i J b parts =>
    dsimp only [topFlagAnswerOver]
    split
    · exact keeps_pure _ rfl
    · refine keeps_bind (namedOver_bottomOnce hn hs b).1 fun y hy => ?_
      have hd := (namedOver_bottomOnce hn hs b).2 y hy
      obtain ⟨tree, s⟩ := y
      dsimp only at hd ⊢
      split
      · exact keeps_pure _ hd
      · have he : ∀ tree x, IsQueryBoundP (idealTopPart (namedOver D u) D pads
            (signatureTarget (namedOver D u) top) s i J b tree x) (ChargedOver D w) 0 :=
          fun _ _ => namedOver_idealTopPart hn pads top (hd ▸ hs) (hd ▸ hp) _ _ _ _ _
        exact keeps_bind (namedOver_F hn (hd ▸ hs) _) fun _ _ =>
          keeps_bind (namedOver_bindingEventOver (he _) _ _ _ _ _ _ _) fun _ _ =>
          keeps_bind (namedOver_topSignRound2 (he _) (fun _ => namedOver_dealerSearch hn (hd ▸ hs) _ _ _)
            _ _ _ _ _ _) fun _ _ => keeps_pure _ hd

section Quiet

variable {ι : Type} {hs : OracleSpec ι} {p : (unifSpec + hs).Domain → Prop}

/-- A computation of the game monad with no counted call that keeps the dealer. -/
def Quiet {α : Type} (p : (unifSpec + hs).Domain → Prop) (x : GameM hs C α) : Prop :=
  ∀ st, IsQueryBoundP (x.run st).run p 0 ∧ ∀ z ∈ support (x.run st).run, z.1.2.dealer = st.dealer

private theorem quiet_pure {α : Type} (a : α) : Quiet (C := C) (hs := hs) p (pure a) := fun st => by
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [StateT.run_pure, WriterT.run_pure]
    exact isQueryBoundP_pure _ _ _
  · simp only [StateT.run_pure, WriterT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl

private theorem quiet_bind {α β : Type} {x : GameM hs C α} {f : α → GameM hs C β} (hx : Quiet p x)
    (hf : ∀ a, Quiet p (f a)) : Quiet p (x >>= f) := fun st => by
  rw [StateT.run_bind, WriterT.run_bind']
  refine ⟨(isQueryBoundP_bind (hx st).1 fun y _ =>
    (isQueryBoundP_map_iff _ _ _).2 (hf y.1.1 y.1.2).1 : IsQueryBoundP _ _ (0 + 0)).mono le_rfl,
    fun z hz => ?_⟩
  rw [support_bind, Set.mem_iUnion₂] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact ((hf y.1.1 y.1.2).2 r hr).trans ((hx st).2 y hy)

private theorem quiet_mapM {α β : Type} {f : α → GameM hs C β} (hf : ∀ a, Quiet p (f a)) :
    ∀ l : List α, Quiet p (l.mapM f)
  | [] => quiet_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact quiet_bind (hf a) fun _ => quiet_bind (quiet_mapM hf l) fun _ => quiet_pure _

/-- Reading coalition keys makes no counted hash call. -/
theorem quiet_corruptCoalition (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) :
    Quiet p (corruptCoalition hash D) := by
  unfold corruptCoalition
  refine quiet_bind (quiet_mapM (fun i => ?_) _) fun _ => quiet_pure _
  show Quiet p (if i ∈ D.1 then (Tsig.operatorOracle (Tsig.scheme C hash) (.corrupt i) :
    GameM hs C (Option (Tsig.Keys C))) else pure none)
  split
  · intro st
    have e : ((Tsig.operatorOracle (Tsig.scheme C hash) (.corrupt i)).run st).run =
        (fun result => (result, [⟨.corrupt i, result.1⟩])) <$> Tsig.answer hash st (.corrupt i) := rfl
    rw [e]
    simp only [Tsig.answer]
    split_ifs
    · exact ⟨isQueryBoundP_map_of _ (isQueryBoundP_pure _ _ _), fun z hz => by
        simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        rfl⟩
    · exact ⟨isQueryBoundP_map_of _ (isQueryBoundP_pure _ _ _), fun z hz => by
        simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        rfl⟩
  · exact quiet_pure _

end Quiet

/-- The corruption by hidden name makes no charged call and keeps the merged keys. -/
theorem namedOver_corruptCoalition (st : Tsig.SignerState C) (hst : KeysPlaced D u w st) :
    IsQueryBoundP ((corruptCoalition (namedOver D u) D).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((corruptCoalition (namedOver D u) D).run st).run, KeysPlaced D u w z.1.2 :=
  ⟨(quiet_corruptCoalition _ D st).1, fun z hz => by
    rw [KeysPlaced, (quiet_corruptCoalition (p := ChargedOver D w) _ D st).2 z hz]
    exact hst⟩

/-- The top sessions by hidden name on the merged keys make no charged call and keep them. -/
theorem namedOver_topSessions (hn : C.n ≤ 32) (pads : CellPadIndex C → Digest) (top : GenTree)
    (st : Tsig.SignerState C) (hst : KeysPlaced D u w st) (request : TopRequest C) :
    IsQueryBoundP (topFlagAnswerOver (namedOver D u) D
        (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
        (dealerSearch (namedOver D u)) top st request) (ChargedOver D w) 0 ∧
      ∀ z ∈ support (topFlagAnswerOver (namedOver D u) D
        (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
        (dealerSearch (namedOver D u)) top st request), KeysPlaced D u w z.2 := by
  have hs : SeedsPlaced D u w st.dealer.seeds := hst.1 ▸ seedsPlaced_mergePriv D u w
  have hp : PairsPlaced D u w st.dealer.pairKeys := hst.2 ▸ pairsPlaced_mergePriv D u w
  have hk := namedOver_topFlagAnswerOver hn pads top hs hp request
  exact ⟨hk.1, fun z hz => (keysPlaced_iff_dealer (hk.2 z hz)).2 hst⟩

variable (D)

/-- **Honest calls** make no charged byte query when they use hidden names on the merged keys.
-/
private theorem topHonestCalls : TopHonestCalls D := fun hn _ publicParam _ _ =>
  ⟨namedOver_topTree hn publicParam, namedOver_makeTop hn,
    fun st hst => namedOver_corruptCoalition st hst,
    fun request st hst => namedOver_staticOperators hn request st hst,
    fun pads top st hst request => namedOver_topSessions hn pads top st hst request,
    fun out st x hst => namedOver_checkForgery hn out st hst x⟩

/-- The forger's hash budget bounds hidden queries when the committee fits the quorum encoding.
-/
private theorem topHiddenCallBound (Th : HashInput → HashOutput) (hn : C.n ≤ 32) :
    TopHiddenCallBound (C := C) Th :=
  topHiddenCallBound_of_honestCalls Th hn fun D => topHonestCalls D

/-- Within the quorum encoding limit, the parts and row comparisons on dealer draws and the
joint event law imply top session emulation. -/
theorem topSessionEmulation_of_namedSteps (Th : HashInput → HashOutput) (hn : C.n ≤ 32)
    (parts : ∀ D : Coalition C, TopPartsNamedStep D Th) (rows : ∀ D : Coalition C, TopRowsNamedStep D Th)
    (joint : TopJointIdentity (C := C) Th) : topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_open_small Th (topPartsHopSmall_of_namedStep Th parts)
    (topRowsHop_of_namedStep Th hn rows) joint (topHiddenCallBound Th hn) hn

end ThresholdLeanXmss.Dkg.TreeGeneration

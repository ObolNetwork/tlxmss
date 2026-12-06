module

public import ThresholdLeanXmssDkg.Proofs.Dealer.Input

/-!
# Moving setup-free queries to the forger's byte tables

Computations that avoid setup inputs have the same law under the corresponding interpretation of
the byte oracle.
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

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-- **A call at no setup input**. A coin, or a call of the byte oracle at an input that is no
setup input. -/
def NoSetupCall (C : Committee) : (unifSpec + HashSpec).Domain → Prop
  | .inl _ => True
  | .inr x => ¬ ∃ q : SetupQuery C, setupBytes q = x

/-- Changing the starting cache only at setup inputs preserves the results of a computation
without setup calls. Its final caches also agree outside those inputs. -/
private theorem run_hashImpl_tableWorld {α : Type} (oa : OracleComp (unifSpec + HashSpec) α)
    (h : AllQueriesSatisfy oa (NoSetupCall C)) (cache : HashSpec.QueryCache) (s : TableState C) :
    (fun p => (p.1, (tableWorld p.2 s).1)) <$> (simulateQ hashImpl oa).run cache =
      (simulateQ hashImpl oa).run (tableWorld cache s).1 := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure b => simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rcases t with n | x
    · simp [hashImpl, ih _ (h.2 _)]
    · have hx : ¬ ∃ q : SetupQuery C, setupBytes q = x := h.1
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind, hashImpl]
      rw [randomOracle.run_eq, randomOracle.run_eq, tableWorld_other hx]
      cases hc : cache x with
      | some u => simp [ih _ (h.2 u)]
      | none => simp [tableWorld_cacheOther hx, ih _ (h.2 _)]

/-- Under the lazy byte oracle from `cache`, with the state mapped to the world of the forger
tables of `s`, it is its lift in the stream world from the world of the forger tables of
`cache` and `s`. -/
theorem run_tableWorld_liftStreams {α : Type} (oa : OracleComp (unifSpec + HashSpec) α)
    (h : AllQueriesSatisfy oa (NoSetupCall C)) (cache : HashSpec.QueryCache) (s : TableState C) :
    (fun z => (z.1, tableWorld z.2 s)) <$> (simulateQ HashSpec.romImpl oa).run cache =
      (simulateQ worldImpl (liftStreams (C := C) oa)).run (tableWorld cache s) := by
  have e : (hashImpl : QueryImpl (unifSpec + HashSpec) (StateT HashSpec.QueryCache ProbComp)) =
      HashSpec.romImpl := by
    funext t
    rcases t with n | x <;> rfl
  rw [show tableWorld cache s = ((tableWorld cache s).1, s.streams) from rfl, run_liftStreams,
    ← e, ← run_hashImpl_tableWorld oa h cache s, Functor.map_map]
  rfl

/-- The results of a computation with no setup call under the lazy byte oracle from `cache` are the
results of its lift in the stream world from the world of the forger tables of `cache` and `s`. -/
theorem run'_tableWorld_liftStreams {α : Type} (oa : OracleComp (unifSpec + HashSpec) α)
    (h : AllQueriesSatisfy oa (NoSetupCall C)) (cache : HashSpec.QueryCache) (s : TableState C) :
    (simulateQ HashSpec.romImpl oa).run' cache =
      (simulateQ worldImpl (liftStreams (C := C) oa)).run' (tableWorld cache s) := by
  rw [StateT.run'_eq, StateT.run'_eq, ← run_tableWorld_liftStreams oa h cache s, Functor.map_map]

/-- The tree of the dealer on the hash of the honest operators in the world with the streams is the
lift of the tree of the dealer on the hash of the signing. -/
theorem dealerTree_hiddenHash (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (tree : Tree) :
    dealerTree (hiddenHash (romHash C aes) D).toHash publicParam seeds tree =
      liftStreams (C := C) (dealerTree (Tsig.romHash C) publicParam seeds tree) :=
  (map_dealerTree liftStreams_isMonadHom (Tsig.romHash C) publicParam seeds tree).symm

section Calls

variable {κ : Type} {spec : OracleSpec κ} {Q : κ → Prop} (hash : Tsig.Hash C (OracleComp spec))
  (lanes : ∀ x, (lanesBytes x)[24]? = some 0 → AllQueriesSatisfy (hash.lanes x) Q)
  (prf : ∀ seed x, AllQueriesSatisfy (hash.prf seed x) Q)

/-- Collecting a finite family in index order preserves the query predicate of every entry. -/
theorem allQueries_ofFnInOrder {α : Type} (n : ℕ) (f : Fin n → OracleComp spec α)
    (hf : ∀ k, AllQueriesSatisfy (f k) Q) : AllQueriesSatisfy (HashSig.ofFnInOrder n f) Q := by
  have go : ∀ (k : ℕ) (acc : Array α) (h : acc.size + k = n),
      AllQueriesSatisfy (HashSig.ofFnInOrder.go n f k acc h) Q := by
    intro k
    induction k with
    | zero => intro acc h; rw [HashSig.ofFnInOrder.go]; exact allQueriesSatisfy_pure _ _
    | succ k ih =>
      intro acc h
      rw [HashSig.ofFnInOrder.go]
      exact allQueriesSatisfy_bind (hf _) fun _ => ih _ _
  exact go _ _ _

/-- Computing a Merkle node preserves the common query predicate of the leaves and compression
steps. -/
theorem allQueries_merkleNode {α : Type} (step : Merkle.Position → α → α → OracleComp spec α)
    (hstep : ∀ p a b, AllQueriesSatisfy (step p a b) Q) (leaves : ℕ → OracleComp spec α)
    (hleaves : ∀ j, AllQueriesSatisfy (leaves j) Q) (p : Merkle.Position) :
    AllQueriesSatisfy (Merkle.node step leaves p) Q := by
  have go : ∀ level j, AllQueriesSatisfy (Merkle.node.go step leaves level j) Q := by
    intro level
    induction level with
    | zero => intro j; rw [Merkle.node.go]; exact hleaves j
    | succ level ih =>
      intro j
      rw [Merkle.node.go]
      exact allQueriesSatisfy_bind (ih _) fun _ => allQueriesSatisfy_bind (ih _) fun _ => hstep _ _ _
  exact go _ _

include lanes in
private theorem allQueries_th (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    AllQueriesSatisfy (th hash.lanes publicParam address payload) Q :=
  allQueriesSatisfy_bind (lanes _ (lanesBytes_thInput_byte publicParam address payload))
    fun _ => allQueriesSatisfy_pure _ _

include prf in
/-- Threshold PRF evaluation preserves the query predicate of its component calls. -/
theorem allQueries_F (seeds : C.Term → Seed) (x : Tsig.Point) :
    AllQueriesSatisfy (Tsig.F hash seeds x) Q :=
  allQueriesSatisfy_bind (allQueries_mapM _ (fun T => prf (seeds T) x) _)
    fun _ => allQueriesSatisfy_pure _ _

include lanes prf in
/-- Dealer tree generation queries its PRF and uses only lane inputs with the zero byte that
distinguishes them from setup inputs. -/
private theorem dealerTree_allQueries_byte24 (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tree) : AllQueriesSatisfy (dealerTree hash publicParam seeds tree) Q := by
  have hth := allQueries_th hash lanes
  have hF := allQueries_F hash prf seeds
  have hstep : ∀ layer e i mu v,
      AllQueriesSatisfy (chainStep hash.lanes publicParam layer e i mu v) Q := by
    intro layer e i mu v
    unfold chainStep
    exact hth _ _ _
  have hrow : ∀ layer e i, AllQueriesSatisfy (chainRowAt hash publicParam seeds layer e i) Q := by
    intro layer e i
    unfold chainRowAt
    exact allQueriesSatisfy_bind (hF _) fun _ => allQueriesSatisfy_bind (hF _) fun _ =>
      allQueriesSatisfy_bind (hF _) fun _ => allQueriesSatisfy_bind (hstep _ _ _ _ _) fun _ =>
        allQueriesSatisfy_bind (hstep _ _ _ _ _) fun _ =>
          allQueriesSatisfy_bind (hstep _ _ _ _ _) fun _ => allQueriesSatisfy_pure _ _
  have hcommit : ∀ layer e ρ, AllQueriesSatisfy (commitmentAt hash publicParam layer e ρ) Q := by
    intro layer e ρ
    unfold commitmentAt
    exact allQueriesSatisfy_bind (lanes _ (lanesBytes_commitment_byte publicParam layer e ρ))
      fun _ => allQueriesSatisfy_pure _ _
  have hroot : ∀ layer ends j, AllQueriesSatisfy (Tsig.treeRoot hash publicParam layer ends j) Q := by
    intro layer ends j
    unfold Tsig.treeRoot
    refine allQueries_merkleNode _ (fun p a b => ?_) _ (fun e => ?_) _
    · unfold nodeHash
      exact hth _ _ _
    · unfold otsLeafHash
      exact hth _ _ _
  unfold dealerTree
  exact allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ =>
      allQueries_ofFnInOrder _ _ fun _ => hrow _ _ _) fun _ =>
    allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ =>
      allQueriesSatisfy_bind (hF _) fun _ => hcommit _ _ _) fun _ =>
    allQueriesSatisfy_bind (hroot _ _ _) fun _ => allQueriesSatisfy_pure _ _

/-- Following a WOTS chain preserves the query predicate of each chain step. -/
theorem allQueries_wotsChain {α : Type} {n : ℕ} (step : Fin n → α → OracleComp spec α)
    (hstep : ∀ k a, AllQueriesSatisfy (step k a) Q) (start : ℕ) :
    ∀ (steps : ℕ) (h : start + steps ≤ n) (value : α),
      AllQueriesSatisfy (Wots.chain step start steps h value) Q
  | 0, _, _ => by rw [Wots.chain]; exact allQueriesSatisfy_pure _ _
  | steps + 1, h, value => by
    rw [Wots.chain]
    exact allQueriesSatisfy_bind (allQueries_wotsChain step hstep start steps (by omega) value)
      fun _ => hstep _ _

include lanes prf in
/-- The signing top tree uses only PRF queries and lane inputs with the zero byte that
distinguishes them from setup inputs. -/
theorem topTree_allQueries_byte24 (publicParam : PublicParam) (seeds : C.Term → Seed) :
    AllQueriesSatisfy (Tsig.topTree hash publicParam seeds) Q := by
  have hth := allQueries_th hash lanes
  have hF := allQueries_F hash prf seeds
  have hstep : ∀ layer e i mu v,
      AllQueriesSatisfy (chainStep hash.lanes publicParam layer e i mu v) Q := by
    intro layer e i mu v
    unfold chainStep
    exact hth _ _ _
  have hstarts : ∀ layer e,
      AllQueriesSatisfy (chainStarts publicParam (Tsig.thresholdPrf hash seeds) layer e) Q := by
    intro layer e
    unfold chainStarts
    refine allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun j => ?_)
      fun _ => allQueriesSatisfy_pure _ _
    simp only [Tsig.thresholdPrf]
    exact allQueriesSatisfy_bind (hF _) fun _ => allQueriesSatisfy_bind (hF _) fun _ =>
      allQueriesSatisfy_pure _ _
  have hends : ∀ layer e,
      AllQueriesSatisfy (Tsig.chainEnds hash publicParam seeds layer e) Q := by
    intro layer e
    unfold Tsig.chainEnds
    exact allQueriesSatisfy_bind (hstarts _ _) fun _ => allQueries_ofFnInOrder _ _ fun _ => by
      unfold chain
      exact allQueries_wotsChain _ (fun _ _ => hstep _ _ _ _ _) _ _ _ _
  have hroot : ∀ layer ends j, AllQueriesSatisfy (Tsig.treeRoot hash publicParam layer ends j) Q := by
    intro layer ends j
    unfold Tsig.treeRoot
    refine allQueries_merkleNode _ (fun p a b => ?_) _ (fun e => ?_) _
    · unfold nodeHash
      exact hth _ _ _
    · unfold otsLeafHash
      exact hth _ _ _
  unfold Tsig.topTree
  exact allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ => hends _ _) fun _ =>
    allQueriesSatisfy_bind (hroot _ _ _) fun _ => allQueriesSatisfy_pure _ _

end Calls

/-- A zero byte at the position tested by `setupBytes_byte` distinguishes a signing lane input
from every setup input. -/
theorem romHash_lanes_noSetupCall (x : Array UInt64) (hx : (lanesBytes x)[24]? = some 0) :
    AllQueriesSatisfy ((Tsig.romHash C).lanes x) (NoSetupCall C) := by
  change AllQueriesSatisfy ((romHash C zeroAes).lanes x) _
  rw [romHash_lanes_eq, map_eq_bind_pure_comp]
  exact (allQueriesSatisfy_query_bind_iff _ _ _).2
    ⟨fun ⟨q, hq⟩ => ne_of_byte24 hx (setupBytes_byte q) (by decide) hq.symm,
      fun _ => allQueriesSatisfy_pure _ _⟩

/-- A PRF call of the hash of the signing is no setup call. -/
theorem romHash_prf_noSetupCall (seed : Seed) (x : Tsig.Point) :
    AllQueriesSatisfy ((Tsig.romHash C).prf seed x) (NoSetupCall C) := by
  change AllQueriesSatisfy ((romHash C zeroAes).prf seed x) _
  rw [romHash_prf_eq]
  exact allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2
    fun ⟨q, hq⟩ => prfInput_ne_setupBytes seed x q hq.symm)

/-- The tree of the dealer on the hash of the signing calls the byte oracle at no setup input. -/
theorem dealerTree_noSetupCall (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : Tree) :
    AllQueriesSatisfy (dealerTree (Tsig.romHash C) publicParam seeds tree) (NoSetupCall C) :=
  dealerTree_allQueries_byte24 _ romHash_lanes_noSetupCall romHash_prf_noSetupCall publicParam seeds
    tree

/-- The top tree of the signing on the hash of the signing calls the byte oracle at no setup
input. -/
theorem topTree_noSetupCall (publicParam : PublicParam) (seeds : C.Term → Seed) :
    AllQueriesSatisfy (Tsig.topTree (Tsig.romHash C) publicParam seeds) (NoSetupCall C) :=
  topTree_allQueries_byte24 _ romHash_lanes_noSetupCall romHash_prf_noSetupCall publicParam seeds

/-- Coins make no setup call. -/
theorem liftM_noSetupCall {α : Type} (oa : ProbComp α) :
    AllQueriesSatisfy (liftM oa : OracleComp (unifSpec + HashSpec) α) (NoSetupCall C) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) ih

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

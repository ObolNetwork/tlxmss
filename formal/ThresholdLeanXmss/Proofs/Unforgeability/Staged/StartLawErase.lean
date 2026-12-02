module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawCovered
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneBound
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Bridge.TopBase

/-!
# Proofs: the ideal key and the top bases of the start law

The law of the ideal key and the replay without the top bases.
-/

@[expose] public section

set_option autoImplicit false

open OracleSpec
open OracleComp

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.BottomPos Bridge.TopOtsPos Bridge.bottomSampleable
    Bridge.evalDist_samplePublicParameter Bridge.evalDist_sampleSecret_bind
    Bridge.evalDist_sampleTopSecret_bind Bridge.nat_sequenceFin Bridge.pairEquiv
    Bridge.sampleBottom Bridge.sampleTopOts Bridge.topOtsSampleable ChainIndex
    Concrete.honestKeygen Concrete.honestKeygen_queryBound_zero Concrete.replayHash
    Concrete.samplePublicParameter Concrete.sampleSecret Concrete.sampleTopBase
    Concrete.sampleTopSecret Concrete.sequenceFin Digest Encoding HashDomain HashInput HashOutput
    HashSpec LeafIndex PublicParameter Randomness TopIndex atHashAddress_tweakableHashInput_iff
    chainPair hashHalf lifetime topLifetime treeHeight tweakableHashInput)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## The law of the ideal key -/

/-- The ideal key of a draw of `sampleIdealKey`. -/
def keyOf (p : BitVec 128) (starts : StartTable) (seeds : SeedTable) : IdealKey :=
  ⟨HashSig.ofDigestLanes p,
    fun layer e j => HashSig.ofOutputLanes (starts (Layer.isTop layer, e.toFin, j)),
    fun layer e => HashSig.ofDigestLanes (seeds (Layer.isTop layer, e.toFin))⟩

theorem sampleIdealKey_eq : sampleIdealKey = (do
    let p ← $ᵗ BitVec 128
    let starts ← $ᵗ StartTable
    let seeds ← $ᵗ SeedTable
    return keyOf p starts seeds) := rfl

/-- The bottom pair derivations of a table of chain starts. -/
def bottomOf (starts : StartTable) : Bridge.BottomPos → HashOutput :=
  fun pos => starts (false, (ofLeafIndex pos.1).toFin, ⟨pos.2.val, pos.2.isLt⟩)

/-- The top pair derivations of a table of chain starts. -/
def topOf (starts : StartTable) : Bridge.TopOtsPos → HashOutput :=
  fun pos => starts (true, (ofTopIndex pos.1).toFin, ⟨pos.2.val, pos.2.isLt⟩)

theorem idealParameter_keyOf (p : BitVec 128) (starts : StartTable) (seeds : SeedTable) :
    idealParameter (keyOf p starts seeds) = p :=
  toDigest_ofDigest p

theorem idealStarts_keyOf (p : BitVec 128) (starts : StartTable) (seeds : SeedTable)
    (layer : Xmss.Layer) (e : UInt32) (i : ChainIndex) :
    idealStarts (keyOf p starts seeds) layer e i =
      hashHalf i.val (starts (Layer.isTop layer, e.toFin, ⟨(chainPair i).val,
          (chainPair i).isLt⟩)) := by
  simp only [idealStarts, idealStartVector, Xmss.getElem_cast_flatMap_halves, Vector.getElem_ofFn,
    keyOf]
  exact (congrArg toDigest (halfOf_mod_two_ofOutput _ i.val)).trans (toDigest_ofDigest _)

theorem idealSecret_keyOf (p : BitVec 128) (starts : StartTable) (seeds : SeedTable) :
    idealSecret (keyOf p starts seeds) = Bridge.pairEquiv LeafIndex (bottomOf starts) := by
  funext e i
  rw [idealSecret, idealStarts_keyOf]
  rfl

theorem idealTopSecret_keyOf (p : BitVec 128) (starts : StartTable) (seeds : SeedTable) :
    idealTopSecret (keyOf p starts seeds) = Bridge.pairEquiv TopIndex (topOf starts) := by
  funext b i
  rw [idealTopSecret, idealStarts_keyOf]
  rfl

/-- The positions of a table of chain starts that no key reads: top indices from `2^16`. -/
abbrev RestPos := {k : Fin UInt32.size // topLifetime ≤ k.val} × Fin (Xmss.Constants.V / 2)

theorem toFin_ofLeafIndex (e : LeafIndex) : (ofLeafIndex e).toFin = ⟨e.val, by
    have := e.isLt
    simp only [lifetime, treeHeight] at this
    exact lt_of_lt_of_eq this (by decide)⟩ := by
  apply Fin.ext
  simp [ofLeafIndex]

theorem toFin_ofTopIndex (b : TopIndex) : (ofTopIndex b).toFin = ⟨b.val, by
    have := b.isLt
    simp only [topLifetime, treeHeight] at this
    exact lt_of_lt_of_eq (lt_trans this (by decide)) rfl⟩ := by
  apply Fin.ext
  simp [ofTopIndex]

/-- The positions of a table of chain starts: bottom keys, top keys and unread positions. -/
def startIndexEquiv : (Bool × Fin UInt32.size × Fin (Xmss.Constants.V / 2)) ≃
    (Bridge.BottomPos ⊕ (Bridge.TopOtsPos ⊕ RestPos)) where
  toFun i :=
    match i with
    | (false, k, j) => .inl (⟨k.val, lt_of_lt_of_eq k.isLt (by decide)⟩, ⟨j.val, j.isLt⟩)
    | (true, k, j) =>
        if h : k.val < topLifetime then .inr (.inl (⟨k.val, h⟩, ⟨j.val, j.isLt⟩))
        else .inr (.inr (⟨k, Nat.le_of_not_lt h⟩, j))
  invFun
    | .inl (e, t) => (false, (ofLeafIndex e).toFin, ⟨t.val, t.isLt⟩)
    | .inr (.inl (b, t)) => (true, (ofTopIndex b).toFin, ⟨t.val, t.isLt⟩)
    | .inr (.inr (k, j)) => (true, k.1, j)
  left_inv := by
    rintro ⟨_ | _, k, j⟩
    · simp only [toFin_ofLeafIndex]
    · by_cases h : k.val < topLifetime
      · simp only [h, ↓reduceDIte, toFin_ofTopIndex]
      · simp only [h, ↓reduceDIte]
  right_inv := by
    rintro (⟨e, t⟩ | ⟨b, t⟩ | ⟨⟨k, hk⟩, j⟩)
    · simp only [toFin_ofLeafIndex]
    · simp only [toFin_ofTopIndex, b.isLt, ↓reduceDIte]
    · have h : ¬ k.val < topLifetime := Nat.not_lt.mpr hk
      simp only [h, ↓reduceDIte]

/-- A uniform table of chain starts gives uniform and independent bottom and top derivations. -/
theorem evalDist_starts_split {γ : Type}
    (F : (Bridge.BottomPos → HashOutput) → (Bridge.TopOtsPos → HashOutput) → ProbComp γ) :
    (($ᵗ StartTable : ProbComp StartTable) >>= fun starts => F (bottomOf starts) (topOf starts)) =ᵈ
      (Bridge.sampleBottom >>= fun b => Bridge.sampleTopOts >>= fun t => F b t) := by
  let := Bridge.bottomSampleable
  let := Bridge.topOtsSampleable
  let : SampleableType (RestPos → HashOutput) := SampleableType.ofFintype _
  let Φ : StartTable ≃ (Bridge.BottomPos → HashOutput) ×
      ((Bridge.TopOtsPos → HashOutput) × (RestPos → HashOutput)) :=
    (Equiv.arrowCongr startIndexEquiv (Equiv.refl _)).trans ((Equiv.sumArrowEquivProdArrow _ _
        _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _)))
  calc (($ᵗ StartTable : ProbComp StartTable) >>= fun starts => F (bottomOf starts) (topOf starts))
      = ((Φ <$> ($ᵗ StartTable : ProbComp StartTable)) >>= fun x => F x.1 x.2.1) := by
        rw [bind_map_left]
        rfl
    _ =ᵈ (($ᵗ ((Bridge.BottomPos → HashOutput) ×
          ((Bridge.TopOtsPos → HashOutput) × (RestPos → HashOutput)))) >>= fun x => F x.1 x.2.1) :=
        (SampleableType.map_uniformSample_evalDistEq_of_bijective Φ.bijective).bind_left _
    _ = (Bridge.sampleBottom >>= fun b => Bridge.sampleTopOts >>= fun t =>
          ($ᵗ (RestPos → HashOutput)) >>= fun _ => F b t) := by
        rw [SampleableType.uniformSample_prod_eq_bind, SampleableType.uniformSample_prod_eq_bind]
        simp only [bind_assoc, pure_bind]
        rfl
    _ =ᵈ (Bridge.sampleBottom >>= fun b => Bridge.sampleTopOts >>= fun t => F b t) :=
        OracleComp.EvalDistEq.bind_congr_of_support _ fun b _ =>
          OracleComp.EvalDistEq.bind_congr_of_support _ fun t _ =>
            OracleComp.EvalDistEq.bind_const _ _

/-- The parameter and the chain starts of both layers of the ideal key have the law of the model
key generation. Its seeds do not change this law. -/
theorem evalDist_idealKey {γ : Type}
    (F : PublicParameter → (LeafIndex → ChainIndex → Digest) → (TopIndex → ChainIndex → Digest) →
      ProbComp γ) :
    (sampleIdealKey >>= fun key => F (idealParameter key) (idealSecret key) (idealTopSecret key)) =ᵈ
      (Concrete.samplePublicParameter >>= fun P => Concrete.sampleSecret >>= fun s =>
        Concrete.sampleTopSecret >>= fun ts => F P s ts) := by
  rw [sampleIdealKey_eq]
  simp only [bind_assoc, pure_bind, idealParameter_keyOf, idealSecret_keyOf, idealTopSecret_keyOf]
  refine EvalDistEq.trans ?_ (Bridge.evalDist_samplePublicParameter.bind_left _).symm
  refine ((SampleableType.uniformSample_evalDistEq_of_inst (A := Digest) _ _).bind_left _).trans
    (OracleComp.EvalDistEq.bind_congr_of_support _ fun P _ => ?_)
  refine EvalDistEq.trans ?_ (Bridge.evalDist_sampleSecret_bind _).symm
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_congr_of_support _ fun b _ =>
    (Bridge.evalDist_sampleTopSecret_bind _).symm)
  refine EvalDistEq.trans ?_ (evalDist_starts_split fun b t =>
    F P (Bridge.pairEquiv LeafIndex b) (Bridge.pairEquiv TopIndex t))
  exact OracleComp.EvalDistEq.bind_congr_of_support _ fun starts _ =>
    OracleComp.EvalDistEq.bind_const _ _

/-! ## The top bases as hash calls -/

/-- The model key generation of an ideal key, with each top base a hash call. -/
noncomputable def queriedKeygen (key : IdealKey) :
    OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
  Concrete.honestKeygen (idealParameter key) (idealSecret key) (idealTopSecret key) (baseQuery key)

/-- A top base input of an ideal key, at some root. -/
def TopBaseInput (key : IdealKey) (y : HashInput) : Prop :=
  ∃ (b : TopIndex) (root : Digest), y = baseInput key.publicParam .top (ofTopIndex b)
    (key.seed .top (ofTopIndex b)) (ofDigest root).toArray

noncomputable instance (key : IdealKey) : DecidablePred (TopBaseInput key) := Classical.decPred _

/-- A cache without the top base inputs of an ideal key. -/
noncomputable def eraseTopBases (key : IdealKey) (c : QueryCache HashSpec) : QueryCache HashSpec :=
  QueryCache.ofFn fun y => if TopBaseInput key y then none else c y

-- A named map, not a lambda: the kernel then compares its arguments before it reduces a replay.
/-- A result of the model key generation without the top base inputs in its cache. -/
noncomputable def eraseResult (key : IdealKey)
    (r : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec) :
    (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec :=
  (r.1, eraseTopBases key r.2)

theorem eraseTopBases_empty (key : IdealKey) : eraseTopBases key ∅ = ∅ := by
  ext y : 1
  simp only [eraseTopBases, QueryCache.ofFn_apply, QueryCache.empty_apply, ite_self]

theorem eraseTopBases_cacheQuery_of_mem {key : IdealKey} {x : HashInput} (hx : TopBaseInput key x)
    (c : QueryCache HashSpec) (a : HashOutput) :
    eraseTopBases key (c.cacheQuery x a) = eraseTopBases key c := by
  ext y : 1
  simp only [eraseTopBases, QueryCache.ofFn_apply]
  split_ifs with hy
  · rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ fun h => hy (by rw [h]; exact hx)]

theorem eraseTopBases_cacheQuery_of_not_mem {key : IdealKey} {x : HashInput}
    (hx : ¬ TopBaseInput key x) (c : QueryCache HashSpec) (a : HashOutput) :
    eraseTopBases key (c.cacheQuery x a) = (eraseTopBases key c).cacheQuery x a := by
  ext y : 1
  by_cases hyx : y = x
  · subst hyx
    simp only [eraseTopBases, QueryCache.ofFn_apply, hx, ↓reduceIte, QueryCache.cacheQuery_self]
  · simp only [eraseTopBases, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ hyx]

/-- A top base input is at no address of the model key generation. -/
theorem not_keygenAddressed_topBase (key : IdealKey) {y : HashInput} (hy : TopBaseInput key y) :
    ¬ KeygenAddressedHashInput (idealParameter key) y := by
  obtain ⟨b, root, rfl⟩ := hy
  unfold baseInput
  rw [← ofParam_idealParameter key, lanesBytes_thInput, toList_encode_rnd]
  exact not_keygenAddressed_rnd _ _ _ _

/-- An input of a tweakable hash of the model is no top base input. -/
theorem not_topBaseInput_tweakable (key : IdealKey) (domain : HashDomain) (payload : HashInput) :
    ¬ TopBaseInput key (tweakableHashInput (idealParameter key) domain payload) := fun h =>
  not_keygenAddressed_topBase key h
    ⟨domain, (atHashAddress_tweakableHashInput_iff (idealParameter key) _ _ _).2 rfl⟩

/-- The model key generation with read top bases queries no top base input. -/
theorem replayKeygen_queryBound (key : IdealKey) (c : QueryCache HashSpec) :
    (replayKeygen key c).IsQueryBoundP (TopBaseInput key) 0 :=
  Concrete.honestKeygen_queryBound_zero (idealParameter key) _ _ _ _
    (fun domain payload _ => not_topBaseInput_tweakable key domain payload)
    (fun domain payload _ _ => not_topBaseInput_tweakable key domain payload) fun _ _ => by simp

/-! ## The replay without the top bases -/

/-- The replay that reads the top base inputs and does not keep them. -/
noncomputable def replayEraseImpl (key : IdealKey) (c : QueryCache HashSpec) :
    QueryImpl HashSpec (StateM (QueryCache HashSpec)) :=
  fun x => if TopBaseInput key x then pure ((c x).getD 0) else replayImpl c x

theorem replayErase_query_run {β : Type} (key : IdealKey) (c : QueryCache HashSpec) (x : HashInput)
    (next : HashOutput → OracleComp HashSpec β) (s : QueryCache HashSpec) :
    (simulateQ (replayEraseImpl key c) (liftM (HashSpec.query x) >>= next)).run s =
      (simulateQ (replayEraseImpl key c) (next ((c x).getD 0))).run
        (if TopBaseInput key x then s else s.cacheQuery x ((c x).getD 0)) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
    id_map, StateT.run_bind, replayEraseImpl]
  by_cases hx : TopBaseInput key x <;> simp only [hx, ↓reduceIte] <;> rfl

/-- The replay without the top bases is the replay with its cache erased. -/
theorem replayErase_run (key : IdealKey) (c : QueryCache HashSpec) {α : Type}
    (comp : OracleComp HashSpec α) (s : QueryCache HashSpec) :
    (simulateQ (replayEraseImpl key c) comp).run (eraseTopBases key s) =
      (fun r => (r.1, eraseTopBases key r.2)) ((simulateQ (replayImpl c) comp).run s) := by
  induction comp using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind x next ih =>
      rw [replayErase_query_run, replay_query_run, ← ih]
      split_ifs with hx
      · rw [eraseTopBases_cacheQuery_of_mem hx]
      · rw [eraseTopBases_cacheQuery_of_not_mem hx]

/-- The value of a replay is the evaluation in the cache. -/
theorem replayErase_fst (key : IdealKey) (c : QueryCache HashSpec) {α : Type}
    (comp : OracleComp HashSpec α) (s : QueryCache HashSpec) :
    ((simulateQ (replayEraseImpl key c) comp).run s).1 =
      evalWithAnswerFn (Concrete.replayHash c) comp := by
  induction comp using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind x next ih =>
      rw [replayErase_query_run, ih, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query]
      rfl

/-- A replay continues only at the evaluated value. -/
theorem replayErase_bind_congr (key : IdealKey) (c : QueryCache HashSpec) {α β : Type}
    (m : OracleComp HashSpec α) {k₁ k₂ : α → OracleComp HashSpec β}
    (h : simulateQ (replayEraseImpl key c) (k₁ (evalWithAnswerFn (Concrete.replayHash c) m)) =
      simulateQ (replayEraseImpl key c) (k₂ (evalWithAnswerFn (Concrete.replayHash c) m))) :
    simulateQ (replayEraseImpl key c) (m >>= k₁) = simulateQ (replayEraseImpl key c)
        (m >>= k₂) := by
  rw [simulateQ_bind, simulateQ_bind]
  refine StateT.ext fun s => ?_
  rw [StateT.run_bind, StateT.run_bind, show (simulateQ (replayEraseImpl key c) m).run s =
    (evalWithAnswerFn (Concrete.replayHash c) m, ((simulateQ (replayEraseImpl key c)
        m).run s).2) from
      Prod.ext (replayErase_fst key c m s) rfl]
  exact congrArg (fun t => StateT.run t _) h

/-- The hashed top base at the replayed root is the read top base. -/
theorem replayErase_baseQuery (key : IdealKey) (c : QueryCache HashSpec) (b : TopIndex) :
    simulateQ (replayEraseImpl key c) (baseQuery key b (replayRoot key c b)) =
      pure (replayTopBase key c b) := by
  have hmem : TopBaseInput key (baseInput key.publicParam .top (ofTopIndex b)
      (key.seed .top (ofTopIndex b)) (ofDigest (replayRoot key c b)).toArray) := ⟨b, _, rfl⟩
  unfold baseQuery replayTopBase
  rw [show (Xmss.randomizerBase key.publicParam (key.prf queryH) .top (ofTopIndex b)
      (ofDigest (replayRoot key c b)).toArray : OracleComp HashSpec Xmss.Randomizer) = _ from
    randomizerBase_eq key .top (ofTopIndex b) _]
  simp only [simulateQ_map, HashSig.oracleHash, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.cont_query, OracleQuery.input_query, replayEraseImpl, hmem, ↓reduceIte,
    map_pure, evalWithAnswerFn_map, evalWithAnswerFn_liftM_query]
  rfl

/-- The replay without the top bases does not see how the top bases are made. -/
theorem replayErase_queriedKeygen (key : IdealKey) (c : QueryCache HashSpec) :
    simulateQ (replayEraseImpl key c) (queriedKeygen key) =
      simulateQ (replayEraseImpl key c) (replayKeygen key c) := by
  unfold queriedKeygen replayKeygen Concrete.honestKeygen
  rw [simulateQ_bind, simulateQ_bind, Bridge.nat_sequenceFin, Bridge.nat_sequenceFin]
  refine congrArg (· >>= _) (congrArg (fun f => Concrete.sequenceFin f) (funext fun b => ?_))
  refine replayErase_bind_congr key c _ ?_
  rw [simulateQ_bind, simulateQ_bind]
  exact congrArg (· >>= _) (replayErase_baseQuery key c b)

/-- A replay of a computation that queries no top base input keeps no top base input. -/
theorem replay_eraseTopBases_of_bound (key : IdealKey) (c : QueryCache HashSpec) {α : Type}
    (comp : OracleComp HashSpec α) (h : comp.IsQueryBoundP (TopBaseInput key) 0)
    (s : QueryCache HashSpec) (hs : eraseTopBases key s = s) :
    eraseTopBases key ((simulateQ (replayImpl c) comp).run s).2 =
      ((simulateQ (replayImpl c) comp).run s).2 := by
  induction comp using OracleComp.inductionOn generalizing s with
  | pure a => exact hs
  | query_bind x next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      have hx : ¬ TopBaseInput key x := h.1.resolve_right (lt_irrefl 0)
      rw [replay_query_run]
      refine ih _ ((h.2 _).mono (by simp)) _ ?_
      rw [eraseTopBases_cacheQuery_of_not_mem hx, hs]

/-- Two computations with the same replay without the top bases, the second with no top base
input, have the same replay up to the erasure. -/
theorem replayRun_eq_of_replayErase (key : IdealKey) (c : QueryCache HashSpec)
    (M K : OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))))
    (hMK : simulateQ (replayEraseImpl key c) M = simulateQ (replayEraseImpl key c) K)
    (hK : K.IsQueryBoundP (TopBaseInput key) 0) :
    replayRun c K = eraseResult key (replayRun c M) := by
  have hrun (comp : OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding)))) :
      (simulateQ (replayEraseImpl key c) comp).run ∅ =
      (fun r => (r.1, eraseTopBases key r.2)) (replayRun c comp) := by
    simpa only [eraseTopBases_empty, replayRun] using replayErase_run key c comp ∅
  rw [show eraseResult key (replayRun c M) = (simulateQ (replayEraseImpl key c) M).run ∅ from
    (hrun M).symm, hMK, hrun]
  exact Prod.ext rfl (replay_eraseTopBases_of_bound key c K hK ∅ (eraseTopBases_empty key)).symm

/-- The replay of the model key generation is the replay with hashed top bases, without them. -/
theorem replayRun_replayKeygen_eq (key : IdealKey) (c : QueryCache HashSpec) :
    replayRun c (replayKeygen key c) =
      eraseResult key (replayRun c (queriedKeygen key)) :=
  replayRun_eq_of_replayErase key c _ _ (replayErase_queriedKeygen key c)
      (replayKeygen_queryBound key c)

/-- The top bases are fresh and uniform.

A top base input has its own address, and distinct keys give distinct inputs. -/
def TopBaseSeparation : Prop :=
  ∀ key : IdealKey,
    (eraseResult key <$> (simulateQ randomOracle (queriedKeygen key)).run ∅) =ᵈ
      (Concrete.sampleTopBase >>= fun tb => (simulateQ randomOracle (Concrete.honestKeygen
        (idealParameter key) (idealSecret key) (idealTopSecret key) fun b _ => pure (tb b))).run ∅)

end LeanXmssStaged.CappedChain

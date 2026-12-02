module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawSource

/-!
# Proofs: the entries of the warm cache

The warm cache adds to the view only commitment inputs and top base inputs.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.Prepared.bottomRootNode_eq Bridge.Res ChainIndex Concrete.bottomRootNode
    Concrete.chainWalk Concrete.honestKeygen Concrete.rootNode Concrete.sequenceFin
    Concrete.topChainWalk Concrete.topTreeNode Concrete.treeNode Digest Encoding HashInput
    HashOutput HashSpec LeafIndex OracleWorld Randomness TopIndex chainEndpointDigit chainLength
    topLifetime treeHeight)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## The entries of the warm cache

The warm cache has the entries of the view, the commitment inputs and the top base inputs.
-/

theorem replay_query_run {β : Type} (c : QueryCache HashSpec) (x : HashInput)
    (next : HashOutput → OracleComp HashSpec β) (s : QueryCache HashSpec) :
    (simulateQ (replayImpl c) (liftM (HashSpec.query x) >>= next)).run s =
      (simulateQ (replayImpl c) (next ((c x).getD 0))).run (s.cacheQuery x ((c x).getD 0)) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
    id_map, StateT.run_bind, replayImpl]
  rfl

/-- The value of a replay does not read the cache of reads. -/
theorem replay_fst_of_resolves {α : Type} {c : QueryCache HashSpec} {comp : OracleComp HashSpec α}
    {r : α} (h : Resolves c comp r) (s : QueryCache HashSpec) :
    ((simulateQ (replayImpl c) comp).run s).1 = r := by
  induction h generalizing s with
  | pure value => rfl
  | query input answer hanswer next value _ ih =>
      rw [replay_query_run, hanswer, Option.getD_some]
      exact ih _

/-- A replay in a smaller cache that resolves the computation is the replay in the larger one. -/
theorem replay_run_mono {α : Type} {small c : QueryCache HashSpec} {comp : OracleComp HashSpec α}
    {r : α} (h : Resolves small comp r) (hle : small ≤ c) (s : QueryCache HashSpec) :
    (simulateQ (replayImpl small) comp).run s = (simulateQ (replayImpl c) comp).run s := by
  induction h generalizing s with
  | pure value => rfl
  | query input answer hanswer next value _ ih =>
      rw [replay_query_run, replay_query_run, hanswer, hle hanswer, Option.getD_some]
      exact ih _

/-- A run of the random oracle is the replay in its final cache. -/
theorem run_eq_replay {α : Type} (comp : OracleComp HashSpec α) (s : QueryCache HashSpec)
    (res : α × QueryCache HashSpec)
    (h : res ∈ support ((simulateQ randomOracle comp).run s)) :
    (simulateQ (replayImpl res.2) comp).run s = res := by
  induction comp using OracleComp.inductionOn generalizing s with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at h
      subst h
      rfl
  | query_bind x next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨step, hstep, htail⟩ := h
      have hcached := QueryImpl.withCaching_run_caches _ _ _ _ hstep
      have hle := DeterministicSigning.cache_le_of_run (next step.1) step.2 res htail
      have hx : res.2 x = some step.1 := hle hcached
      have hs : s.cacheQuery x step.1 = step.2 := by
        cases hsx : s x with
        | none =>
            rw [QueryImpl.withCaching_run_none _ hsx] at hstep
            simp only [support_map, Set.mem_image] at hstep
            obtain ⟨u, -, rfl⟩ := hstep
            rfl
        | some u =>
            rw [QueryImpl.withCaching_run_some _ hsx, mem_support_pure_iff] at hstep
            subst hstep
            apply QueryCache.ext
            intro t
            by_cases ht : t = x
            · subst ht
              simp only [QueryCache.cacheQuery_self]
              exact hsx.symm
            · simp only [QueryCache.cacheQuery_of_ne _ _ ht]
      rw [show (liftM (HashSpec.query x) >>= next : OracleComp HashSpec α) =
          liftM (HashSpec.query x) >>= next from rfl, replay_query_run, hx, Option.getD_some, hs]
      exact ih step.1 step.2 htail

/-- Every new entry of a replay in `c` satisfies `D`. -/
def ReplayWithin {α : Type} (c : QueryCache HashSpec) (comp : OracleComp HashSpec α)
    (D : HashInput → Prop) : Prop :=
  ∀ s y, ((simulateQ (replayImpl c) comp).run s).2 y ≠ none → s y ≠ none ∨ D y

theorem ReplayWithin.pure {α : Type} {c : QueryCache HashSpec} {D : HashInput → Prop} (a : α) :
    ReplayWithin c (Pure.pure a : OracleComp HashSpec α) D :=
  fun _ _ hy => Or.inl hy

theorem ReplayWithin.bind_all {α β : Type} {c : QueryCache HashSpec} {D : HashInput → Prop}
    {m : OracleComp HashSpec α} {k : α → OracleComp HashSpec β} (hm : ReplayWithin c m D)
    (hk : ∀ r, ReplayWithin c (k r) D) : ReplayWithin c (m >>= k) D := by
  intro s y hy
  rw [simulateQ_bind, StateT.run_bind] at hy
  rcases hk _ _ y hy with h | h
  · exact hm s y h
  · exact Or.inr h

theorem ReplayWithin.bind {α β : Type} {c : QueryCache HashSpec} {D : HashInput → Prop}
    {m : OracleComp HashSpec α} {k : α → OracleComp HashSpec β} {r : α} (hr : Resolves c m r)
    (hm : ReplayWithin c m D) (hk : ReplayWithin c (k r) D) : ReplayWithin c (m >>= k) D := by
  intro s y hy
  rw [simulateQ_bind, StateT.run_bind] at hy
  change ((simulateQ (replayImpl c) (k ((simulateQ (replayImpl c) m).run s).1)).run
    ((simulateQ (replayImpl c) m).run s).2).2 y ≠ none at hy
  rw [replay_fst_of_resolves hr] at hy
  rcases hk _ y hy with h | h
  · exact hm s y h
  · exact Or.inr h

theorem ReplayWithin.of_map {α β : Type} {c : QueryCache HashSpec} {D : HashInput → Prop}
    {m : OracleComp HashSpec α} {f : α → β} (h : ReplayWithin c (f <$> m) D) :
    ReplayWithin c m D := by
  intro s y hy
  apply h s y
  rw [simulateQ_map, StateT.run_map]
  exact hy

theorem ReplayWithin.map {α β : Type} {c : QueryCache HashSpec} {D : HashInput → Prop}
    {m : OracleComp HashSpec α} (f : α → β) (h : ReplayWithin c m D) :
    ReplayWithin c (f <$> m) D := by
  intro s y hy
  rw [simulateQ_map, StateT.run_map] at hy
  exact h s y hy

theorem ReplayWithin.mono {α : Type} {c : QueryCache HashSpec} {D D' : HashInput → Prop}
    {m : OracleComp HashSpec α} (h : ReplayWithin c m D) (hD : ∀ y, D y → D' y) :
    ReplayWithin c m D' :=
  fun s y hy => (h s y hy).imp_right (hD y)

/-- A computation that a smaller cache resolves reads only entries of that cache. -/
theorem ReplayWithin.of_resolves {α : Type} {small c : QueryCache HashSpec}
    {m : OracleComp HashSpec α} {r : α} (h : Resolves small m r) (hle : small ≤ c) :
    ReplayWithin c m (fun y => small y ≠ none) := by
  induction h with
  | pure value => exact ReplayWithin.pure value
  | query input answer hanswer next value _ ih =>
      intro s y hy
      rw [replay_query_run, hle hanswer, Option.getD_some] at hy
      rcases ih _ y hy with h | h
      · by_cases hyx : y = input
        · subst hyx
          exact Or.inr (by show small y ≠ none; rw [hanswer]; exact Option.some_ne_none _)
        · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at h
          exact Or.inl h
      · exact Or.inr h

/-- A computation in order reads the union of what its entries read. -/
theorem ReplayWithin.sequenceFin {α : Type} {c : QueryCache HashSpec} {D : HashInput → Prop}
    {n : Nat} {comps : Fin n → OracleComp HashSpec α} (h : ∀ i, ReplayWithin c (comps i) D) :
    ReplayWithin c (Concrete.sequenceFin comps) D := by
  induction n with
  | zero => exact ReplayWithin.pure _
  | succ n ih =>
      simp only [Concrete.sequenceFin]
      exact (h 0).bind_all fun _ => (ih fun i => h i.succ).bind_all fun _ => ReplayWithin.pure _

/-- A vector in order reads the union of what its entries read. -/
theorem ReplayWithin.ofFnInOrder {α : Type} {c : QueryCache HashSpec} {D : HashInput → Prop}
    {n : Nat} {comps : Fin n → OracleComp HashSpec α} (h : ∀ i, ReplayWithin c (comps i) D) :
    ReplayWithin c (Xmss.ofFnInOrder n comps) D := by
  rw [HashSig.ofFnInOrder_eq_map_sequenceFin]
  exact (ReplayWithin.sequenceFin h).map _

/-- A hash call reads its input. -/
theorem ReplayWithin.oracleHash (c : QueryCache HashSpec) (x : HashInput) :
    ReplayWithin c (HashSig.oracleHash x : OracleComp HashSpec HashOutput) (· = x) := by
  intro s y hy
  change ((simulateQ (replayImpl c) (liftM (HashSpec.query x) >>= Pure.pure)).run s).2 y ≠ none
    at hy
  rw [replay_query_run] at hy
  by_cases hyx : y = x
  · exact Or.inr hyx
  · rw [simulateQ_pure, StateT.run_pure] at hy
    change (s.cacheQuery x ((c x).getD 0)) y ≠ none at hy
    exact Or.inl (by rwa [QueryCache.cacheQuery_of_ne _ _ hyx] at hy)

/-- A replay that a smaller cache resolves reads in the smaller cache what it reads in the
larger. -/
theorem ReplayWithin.of_le {α : Type} {small c : QueryCache HashSpec} {D : HashInput → Prop}
    {m : OracleComp HashSpec α} {r : α} (hr : Resolves small m r) (hle : small ≤ c)
    (h : ReplayWithin c m D) : ReplayWithin small m D := by
  intro s y hy
  rw [replay_run_mono hr hle] at hy
  exact h s y hy

/-- A run of the random oracle adds only entries that its replay reads. -/
theorem run_entries {α : Type} (comp : OracleComp HashSpec α) (s : QueryCache HashSpec)
    (res : α × QueryCache HashSpec) (h : res ∈ support ((simulateQ randomOracle comp).run s))
    {D : HashInput → Prop} (hD : ReplayWithin res.2 comp D) :
    ∀ y, res.2 y ≠ none → s y ≠ none ∨ D y := by
  intro y hy
  have h2 : ((simulateQ (replayImpl res.2) comp).run s).2 = res.2 := by
    rw [run_eq_replay comp s res h]
  rw [← h2] at hy
  exact hD s y hy

/-- A run of hash computations in order adds only entries that their replays read. -/
theorem run_sequenceFin_entries {δ : Type} {n : Nat} (comps : Fin n → OracleComp HashSpec δ)
    (cache : QueryCache HashSpec) (result : (Fin n → δ) × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ HashSpec.romImpl (Concrete.sequenceFin fun i =>
      (liftM (comps i) : OracleComp OracleWorld δ))).run cache))
    {D : HashInput → Prop} (hD : ∀ i, ReplayWithin result.2 (comps i) D) :
    ∀ y, result.2 y ≠ none → cache y ≠ none ∨ D y := by
  induction n generalizing cache with
  | zero =>
      simp only [Concrete.sequenceFin, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at h
      subst h
      exact fun y hy => Or.inl hy
  | succ n ih =>
      simp only [Concrete.sequenceFin, simulateQ_bind, StateT.run_bind, simulateQ_pure,
        StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at h
      obtain ⟨head, hhead, tail, htail, rfl⟩ := h
      have hhead' := hhead
      rw [QueryImpl.simulateQ_add_liftM_right] at hhead'
      obtain ⟨hle, hres⟩ := run_hash_resolves _ cache head hhead
      obtain ⟨hle', -⟩ := run_sequenceFin_hash (fun i => comps i.succ) head.2 tail htail
      have hrest := ih (fun i => comps i.succ) head.2 tail htail (fun i => hD i.succ)
      have hfirst := run_entries (comps 0) cache head hhead' ((hD 0).of_le hres hle')
      intro y hy
      rcases hrest y hy with h | h
      · exact hfirst y h
      · exact Or.inr h

/-- The inputs of the warm cache outside the model key generation. -/
def WarmExtra (key : IdealKey) (c : QueryCache HashSpec) (y : HashInput) : Prop :=
  (∃ e : UInt32, y = commitmentInput key.publicParam e (key.seed .bottom e)) ∨
  ∃ b : TopIndex, y = baseInput key.publicParam .top (ofTopIndex b) (key.seed .top (ofTopIndex b))
    (ofDigest (replayRoot key c b)).toArray

section Within

variable {key : IdealKey} {small c : QueryCache HashSpec}

theorem within_build_bottom (hle : small ≤ c) (b : TopIndex)
    (hres : Bridge.Res small (Concrete.treeNode (idealParameter key) (idealSecret key) treeHeight
      (Concrete.bottomRootNode b) : OracleComp HashSpec Digest)) :
    ReplayWithin c (Xmss.build Xmss.Unforgeability.H key.publicParam
      (key.prf Xmss.Unforgeability.H) .bottom Xmss.Constants.LAYER_HEIGHT b.val)
      (fun y => small y ≠ none) := by
  apply ReplayWithin.of_map (f := EthLib.Cryptography.Merkle.Built.value)
  rw [Xmss.build, EthLib.Cryptography.Merkle.value_build, ← Xmss.node,
    show Xmss.node Xmss.Unforgeability.H key.publicParam (key.prf Xmss.Unforgeability.H) .bottom
      Xmss.Constants.LAYER_HEIGHT b.val = _ from node_bottom key 16 le_rfl b.val
        (lt_of_lt_of_eq b.isLt (by norm_num [topLifetime, treeHeight])),
    ← Bridge.Prepared.bottomRootNode_eq]
  obtain ⟨w, hw⟩ := hres
  exact (ReplayWithin.of_resolves hw hle).map _

theorem within_build_top (hle : small ≤ c)
    (hres : Bridge.Res small (Concrete.topTreeNode (idealParameter key) (idealTopSecret key)
      treeHeight Concrete.rootNode : OracleComp HashSpec Digest)) :
    ReplayWithin c (Xmss.build Xmss.Unforgeability.H key.publicParam
      (key.prf Xmss.Unforgeability.H) .top Xmss.Constants.LAYER_HEIGHT 0)
      (fun y => small y ≠ none) := by
  apply ReplayWithin.of_map (f := EthLib.Cryptography.Merkle.Built.value)
  rw [Xmss.build, EthLib.Cryptography.Merkle.value_build, ← Xmss.node,
    show Xmss.node Xmss.Unforgeability.H key.publicParam (key.prf Xmss.Unforgeability.H) .top
      Xmss.Constants.LAYER_HEIGHT 0 = _ from node_top key 16 le_rfl 0 (by decide)]
  obtain ⟨w, hw⟩ := hres
  exact (ReplayWithin.of_resolves hw hle).map _

theorem within_chainEnds_top (hle : small ≤ c) (b : TopIndex)
    (hres : ∀ i : ChainIndex, Bridge.Res small (Concrete.topChainWalk (idealParameter key) b i 0
      (chainLength - 1) (idealTopSecret key b i) : OracleComp HashSpec Digest)) :
    ReplayWithin c (chainEnds Xmss.Unforgeability.H key.publicParam
      (key.prf Xmss.Unforgeability.H) .top (ofTopIndex b)) (fun y => small y ≠ none) := by
  unfold chainEnds
  rw [chainStarts_ideal, pure_bind]
  apply ReplayWithin.ofFnInOrder
  intro i
  rw [← ofChains_idealStarts, ← ofParam_idealParameter key]
  change ReplayWithin c (Xmss.chain queryH (ofParam (idealParameter key)) .top (ofTopIndex b) i 0
    (Xmss.Constants.CHAIN_LENGTH - 1) (by decide) (ofChains (idealTopSecret key b))[i]) _
  rw [show (ofChains (idealTopSecret key b))[i] = ofDigest (idealTopSecret key b (chainOf i)) from
    Vector.getElem_ofFn _, Xmss.Unforgeability.chain_top]
  obtain ⟨w, hw⟩ := hres (chainOf i)
  exact (ReplayWithin.of_resolves hw hle).map _

theorem within_chainEnds_bottom (hle : small ≤ c) (e : LeafIndex)
    (hres : ∀ i : ChainIndex, Bridge.Res small (Concrete.chainWalk (idealParameter key) e i 0
      (chainLength - 1) (idealSecret key e i) : OracleComp HashSpec Digest)) :
    ReplayWithin c (chainEnds Xmss.Unforgeability.H key.publicParam
      (key.prf Xmss.Unforgeability.H) .bottom (ofLeafIndex e)) (fun y => small y ≠ none) := by
  unfold chainEnds
  rw [chainStarts_ideal, pure_bind]
  apply ReplayWithin.ofFnInOrder
  intro i
  rw [← ofChains_idealStarts, ← ofParam_idealParameter key]
  change ReplayWithin c (Xmss.chain queryH (ofParam (idealParameter key)) .bottom (ofLeafIndex e) i
    0 (Xmss.Constants.CHAIN_LENGTH - 1) (by decide) (ofChains (idealSecret key e))[i]) _
  rw [show (ofChains (idealSecret key e))[i] = ofDigest (idealSecret key e (chainOf i)) from
    Vector.getElem_ofFn _, Xmss.Unforgeability.chain_bottom]
  obtain ⟨w, hw⟩ := hres (chainOf i)
  exact (ReplayWithin.of_resolves hw hle).map _

theorem within_commitment (P : Xmss.PublicParam) (e : UInt32) (seed : Xmss.Digest) :
    ReplayWithin c (commitment Xmss.Unforgeability.H P e seed : OracleComp HashSpec Xmss.Digest)
      (· = commitmentInput P e seed) := by
  rw [commitment_eq]
  exact (ReplayWithin.oracleHash c _).map _

end Within

section Within

variable {key : IdealKey} {small c : QueryCache HashSpec}

theorem within_keyGenFromIdeal (hle : small ≤ c) {gen : PublicKeyA × StateA}
    (hgen : Resolves c (keyGenFromIdeal Xmss.Unforgeability.H key) gen)
    (htop : Bridge.Res small (Concrete.topTreeNode (idealParameter key) (idealTopSecret key)
      treeHeight Concrete.rootNode : OracleComp HashSpec Digest))
    (hwalks : ∀ (b : TopIndex) (i : ChainIndex), Bridge.Res small (Concrete.topChainWalk
      (idealParameter key) b i 0 (chainLength - 1) (idealTopSecret key b i) :
        OracleComp HashSpec Digest)) :
    ReplayWithin c (keyGenFromIdeal Xmss.Unforgeability.H key)
      (fun y => small y ≠ none ∨ ∃ e : UInt32, y = commitmentInput key.publicParam e
        (key.seed .bottom e)) := by
  unfold keyGenFromIdeal at hgen ⊢
  obtain ⟨keys0, hk0, -⟩ := hgen.of_bind
  have hP : keys0.1.publicParam = key.publicParam := by
    simp only [Xmss.Internal.keyGenFrom, publicParamOf_ideal, pure_bind] at hk0
    obtain ⟨top, -, hk0⟩ := hk0.of_bind
    rw [← hk0.pure_inv]
  refine ReplayWithin.bind hk0 ?_ ?_
  · simp only [Xmss.Internal.keyGenFrom, publicParamOf_ideal, pure_bind]
    exact ((within_build_top hle htop).bind_all fun _ => ReplayWithin.pure _).mono
      fun y h => Or.inl h
  · obtain ⟨pk, sk⟩ := keys0
    simp only at hP ⊢
    refine ReplayWithin.bind_all (ReplayWithin.ofFnInOrder fun b => ?_) fun _ =>
      ReplayWithin.bind_all (ReplayWithin.ofFnInOrder fun e => ?_) fun _ => ReplayWithin.pure _
    · rw [hP, show UInt32.ofNat b.val = ofTopIndex b from ofNat_val_topIndex b]
      exact (within_chainEnds_top hle b (hwalks b)).mono fun y h => Or.inl h
    · refine (within_commitment _ _ _).mono fun y h => Or.inr ⟨UInt32.ofNat e.val, ?_⟩
      rw [h, hP]

theorem within_cacheTree (sk : Xmss.SecretKey) (hparam : sk.publicParam = key.publicParam)
    (hle : small ≤ c) (b : TopIndex) (tree : Xmss.CachedTree)
    (h : Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
      (key.prf Xmss.Unforgeability.H) sk b.val) tree)
    {rM : Digest × (TopIndex → Option (Randomness × Encoding))}
    (hM : Resolves small (replayKeygen key c) rM) :
    ReplayWithin c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
      (key.prf Xmss.Unforgeability.H) sk b.val)
      (fun y => small y ≠ none ∨ y = baseInput key.publicParam .top (ofTopIndex b)
        (key.seed .top (ofTopIndex b)) (ofDigest (replayRoot key c b)).toArray) := by
  obtain ⟨root, res, hroot, -, hres, -, -, -⟩ := cacheTree_model key sk hparam c b tree h
  have hstep := (keygen_steps hM).1.of_sequenceFin b
  obtain ⟨root', hroot', hstep⟩ := hstep.of_bind
  have hrr : root' = root := (hroot'.mono hle).unique hroot
  subst hrr
  obtain ⟨base', hbase', hsign⟩ := hstep.of_bind
  have hb' := hbase'.pure_inv
  subst hb'
  simp only [Xmss.Internal.cacheTreeWith] at h ⊢
  obtain ⟨t, ht, h⟩ := h.of_bind
  obtain ⟨top, htop, -⟩ := h.of_bind
  rw [hparam] at ht
  obtain ⟨root2, hroot2, hval2⟩ := build_bottom_model key c b t ht
  have hr2 : root2 = root' := hroot2.unique hroot
  subst hr2
  refine ReplayWithin.bind (hparam ▸ ht) ?_ (ReplayWithin.bind_all ?_ fun _ => ReplayWithin.pure _)
  · rw [hparam]
    exact (within_build_bottom hle b ⟨_, hroot'⟩).mono fun y h => Or.inl h
  · unfold Xmss.Internal.signRootWith at htop ⊢
    refine ReplayWithin.bind_all ?_ fun o => by split <;> exact ReplayWithin.pure _
    obtain ⟨o, ho, -⟩ := htop.of_bind
    unfold Xmss.Internal.otsSignTrials at ho ⊢
    obtain ⟨base0, hbase, ho⟩ := ho.of_bind
    obtain ⟨f, hf, -⟩ := ho.of_bind
    rw [hparam, hval2, ofNat_val_topIndex] at hbase hf
    have htb : ofRandomizer (replayTopBase key c b) = base0 := by
      unfold replayTopBase
      rw [replayRoot_eq hroot, ofRandomizer_toRandomness]
      exact resolves_eval_replay hbase
    rw [hparam, hval2, ofNat_val_topIndex]
    refine ReplayWithin.bind hbase ?_ (ReplayWithin.bind hf ?_ ?_)
    · rw [randomizerBase_eq]
      refine ((ReplayWithin.oracleHash c _).map _).mono fun y hy => Or.inr ?_
      rw [hy, replayRoot_eq hroot]
    · refine ReplayWithin.mono (D := fun y => small y ≠ none) ?_ fun y h => Or.inl h
      rw [← htb, ← ofParam_idealParameter key, findCodeword_top]
      exact (ReplayWithin.of_resolves hsign hle).map _
    · rw [← htb, ← ofParam_idealParameter key, findCodeword_top] at hf
      obtain ⟨res', hres', rfl⟩ := resolves_of_map hf
      cases res' with
      | none => exact ReplayWithin.pure _
      | some p =>
        obtain ⟨rho, enc⟩ := p
        simp only [Option.map_some]
        refine ReplayWithin.mono (D := fun y => small y ≠ none) ?_ fun y h => Or.inl h
        rw [chainStarts_ideal, pure_bind]
        refine ReplayWithin.bind_all (ReplayWithin.ofFnInOrder fun i => ?_) fun _ =>
          ReplayWithin.pure _
        rw [← ofChains_idealStarts, ← ofParam_idealParameter key]
        change ReplayWithin c (Xmss.chain queryH (ofParam (idealParameter key)) .top (ofTopIndex b)
          i 0 (ofEncoding enc)[i] (by simp) (ofChains (idealTopSecret key b))[i]) _
        rw [show (ofChains (idealTopSecret key b))[i] = ofDigest (idealTopSecret key b (chainOf i))
          from Vector.getElem_ofFn _, Xmss.Unforgeability.chain_top]
        rw [show ((ofEncoding enc)[i] : Nat) = (enc (chainOf i)).val from
          congrArg Fin.val (Vector.getElem_ofFn _)]
        obtain ⟨w, hw⟩ := keygen_topChain hM b (chainOf i) (enc (chainOf i))
        exact (ReplayWithin.of_resolves hw hle).map _

end Within

/-- A `tree` from a state with no kept tree reads the view and the top base of its tree. -/
theorem within_answerA_tree {small c : QueryCache HashSpec} (st : StateA)
    (hcache : st.secretKey.cache = []) (hparam : st.secretKey.publicParam = st.key.publicParam)
    (hle : small ≤ c) (b : TopIndex) (a : Option AnswerA) (t : StateA)
    (h : Resolves c (answerA Xmss.Unforgeability.H st (.tree b)) (a, t))
    {rM : Digest × (TopIndex → Option (Randomness × Encoding))}
    (hM : Resolves small (replayKeygen st.key c) rM) :
    ReplayWithin c (answerA Xmss.Unforgeability.H st (.tree b))
      (fun y => small y ≠ none ∨ y = baseInput st.key.publicParam .top (ofTopIndex b)
        (st.key.seed .top (ofTopIndex b)) (ofDigest (replayRoot st.key c b)).toArray) := by
  have hkept : KeptResolve c st.key st.secretKey := fun t ht => by
    rw [hcache] at ht
    cases ht
  obtain ⟨tree, hbuild, -⟩ := tree_resolves_build hkept b a t h
  rw [show answerA Xmss.Unforgeability.H st (.tree b) = _ from answerA_tree_eq st b]
  have hfetch : Xmss.Internal.fetchTreeWith Xmss.Unforgeability.H (st.key.prf Xmss.Unforgeability.H)
      st.secretKey b.val = (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
        (st.key.prf Xmss.Unforgeability.H) st.secretKey b.val >>= fun t =>
          pure (t, { st.secretKey with
            cache := (t :: st.secretKey.cache).take Xmss.MAX_CACHED_BOTTOM_TREES })) := by
    unfold Xmss.Internal.fetchTreeWith
    rw [hcache]
    rfl
  rw [hfetch, bind_assoc]
  refine ReplayWithin.bind hbuild (within_cacheTree st.secretKey hparam hle b tree hbuild hM) ?_
  simp only [pure_bind]
  refine ReplayWithin.bind_all ?_ fun _ => ReplayWithin.pure _
  unfold treeReply
  split
  · exact ReplayWithin.pure _
  · refine ReplayWithin.bind_all (ReplayWithin.ofFnInOrder fun k => ?_) fun _ => ReplayWithin.pure _
    rw [show bottomKey b k = _ from bottomKey_eq b k]
    exact (within_chainEnds_bottom hle _ fun i => keygen_chain hM _ i chainEndpointDigit).mono
      fun y h => Or.inl h

-- The hash computation stays a variable here, as in `run_sample_hash_resolves`.
/-- A run of a draw, then of a hash computation from it, is a run of the hash computation. -/
theorem run_sample_hash_mem {κ γ β : Type} (sample : ProbComp κ)
    (generate : κ → OracleComp HashSpec γ) (f : γ → β) (cache : QueryCache HashSpec)
    (result : β × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ HashSpec.romImpl
      (f <$> ((liftM sample : OracleComp OracleWorld κ) >>= fun k =>
        (liftM (generate k) : OracleComp OracleWorld γ)))).run cache)) :
    ∃ k g, result.1 = f g ∧ (g, result.2) ∈ support ((simulateQ randomOracle
        (generate k)).run cache) := by
  simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
    mem_support_bind_iff, support_map, Set.mem_image] at h
  obtain ⟨⟨g, c1⟩, ⟨⟨k, c0⟩, hk, hg⟩, rfl⟩ := h
  rw [QueryImpl.simulateQ_add_liftM_left, unifFwdImpl.simulateQ_run, support_map] at hk
  obtain ⟨k0, -, hkEq⟩ := hk
  simp only [Prod.mk.injEq] at hkEq
  obtain ⟨rfl, rfl⟩ := hkEq
  rw [QueryImpl.simulateQ_add_liftM_right] at hg
  exact ⟨k0, g, rfl, hg⟩

-- The hash computation stays a variable here, as in `run_sample_hash_resolves`.
/-- A run of a draw, then of a hash computation, adds only entries that its replay reads. -/
theorem run_sample_hash_entries {κ γ β : Type} (sample : ProbComp κ)
    (generate : κ → OracleComp HashSpec γ) (f : γ → β) (keys : β × QueryCache HashSpec)
    (h : keys ∈ support ((simulateQ HashSpec.romImpl
      (f <$> ((liftM sample : OracleComp OracleWorld κ) >>= fun k =>
        (liftM (generate k) : OracleComp OracleWorld γ)))).run ∅))
    {big : QueryCache HashSpec} (hbig : keys.2 ≤ big) (D : HashInput → Prop)
    (hD : ∀ k g, keys.1 = f g → Resolves keys.2 (generate k) g → ReplayWithin big (generate k) D) :
    ∀ y, keys.2 y ≠ none → D y := by
  obtain ⟨k, g, hkeq, hrun⟩ := run_sample_hash_mem sample generate f ∅ keys h
  have hres := DeterministicSigning.resolves_of_run _ _ _ hrun
  intro y hy
  rcases run_entries (generate k) ∅ (g, keys.2) hrun ((hD k g hkeq hres).of_le hres hbig) y hy with
    h | h
  · exact absurd rfl h
  · exact h

/-- The warm cache replays the model key generation of its view, with each top base made from the
top base input. -/
theorem warmKeygen_resolves (x : Input)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅))
    (topBase : TopIndex → Digest → OracleComp HashSpec Randomness)
    (hbase : ∀ b root, Resolves x.2 (baseQuery x.1.2.key b root) (replayTopBase x.1.2.key x.2 b) →
      Resolves x.2 (topBase b root) (replayTopBase x.1.2.key x.2 b)) :
    ∃ rM, Resolves x.2 (Concrete.honestKeygen (idealParameter x.1.2.key) (idealSecret x.1.2.key)
      (idealTopSecret x.1.2.key) topBase) rM := by
  obtain ⟨-, -, hgen, -, -, htree⟩ := warmKeys_replays x hx
  obtain ⟨-, hparamKey, -, hcache⟩ := keyGenFromIdeal_resolves _ _ _ hgen
  have hkept : KeptResolve x.2 x.1.2.key x.1.2.secretKey := fun t ht => by
    rw [hcache] at ht
    cases ht
  have hb : ∀ b : TopIndex, ∃ tree, Resolves x.2 (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
      (x.1.2.key.prf Xmss.Unforgeability.H) x.1.2.secretKey b.val) tree := by
    intro b
    obtain ⟨⟨a, t⟩, h⟩ := htree b
    obtain ⟨tree, hbuild, -⟩ := tree_resolves_build hkept b a t h
    exact ⟨tree, hbuild⟩
  choose tree hbuild using hb
  have hm := fun b => cacheTree_model x.1.2.key x.1.2.secretKey hparamKey x.2 b (tree b) (hbuild b)
  choose root res hroot _hval hres hbaseQ _hnone _hsome using hm
  obtain ⟨rootM, -, htoproot, -, -⟩ := keyGenFromIdeal_model x.1.2.key x.2 x.1.1 x.1.2.toStateA hgen
  refine ⟨(rootM, res), ?_⟩
  unfold Concrete.honestKeygen
  exact (Resolves.sequenceFin fun b => (hroot b).bind ((hbase b _ (hbaseQ b)).bind (hres b))).bind
    (htoproot.bind (.pure _))

/-- The warm cache replays the model key generation of its view. -/
theorem replayKeygen_resolves (x : Input)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) :
    ∃ rM, Resolves x.2 (replayKeygen x.1.2.key x.2) rM :=
  warmKeygen_resolves x hx _ fun _ _ _ => .pure _

-- `(viewOf x).cache` is `(replayRun x.2 (replayKeygen x.1.2.key x.2)).2` by definition.
-- The statement names the replay, since Lean is slow to check that the two forms agree.
/-- Each entry of the warm cache is an entry of the view, a commitment input or a top base
input. -/
theorem warmCache_entries (x : Input)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) (y : HashInput)
    (hy : x.2 y ≠ none) :
    (replayRun x.2 (replayKeygen x.1.2.key x.2)).2 y ≠ none ∨ WarmExtra x.1.2.key x.2 y := by
  obtain ⟨-, hparam, hgen, -, -, htree⟩ := warmKeys_replays x hx
  obtain ⟨-, hparamKey, -, hcache⟩ := keyGenFromIdeal_resolves _ _ _ hgen
  obtain ⟨rM, hM⟩ := replayKeygen_resolves x hx
  obtain ⟨-, hRle, hRres⟩ := replayRun_resolves hM
  generalize replayRun x.2 (replayKeygen x.1.2.key x.2) = r at hRle hRres ⊢
  have hD : ∀ b : TopIndex, ReplayWithin x.2
      (answerEager Xmss.Unforgeability.H x.1.2 (.tree b))
      (fun y => r.2 y ≠ none ∨ WarmExtra x.1.2.key x.2 y) := by
    intro b
    obtain ⟨⟨a, t⟩, h⟩ := htree b
    unfold answerEager answerEagerWith
    refine ReplayWithin.bind_all ?_ fun _ => ReplayWithin.pure _
    exact (within_answerA_tree x.1.2.toStateA hcache hparamKey hRle b a t h hRres).mono
      fun y h => h.imp_right fun h => Or.inr ⟨b, h⟩
  have hK : ReplayWithin x.2 (keyGenFromIdeal Xmss.Unforgeability.H x.1.2.key)
      (fun y => r.2 y ≠ none ∨ WarmExtra x.1.2.key x.2 y) :=
    (within_keyGenFromIdeal hRle hgen ⟨_, (keygen_steps hRres).2⟩
      fun b i => keygen_topChain hRres b i chainEndpointDigit).mono
      fun y h => h.imp_right fun h => Or.inl h
  have hx0 := hx
  simp only [WarmKeys, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at hx0
  obtain ⟨keys, hkeys, trees, htrees, hxeq⟩ := hx0
  rw [HashSig.ofFnInOrder_eq_map_sequenceFin] at htrees
  simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at htrees
  obtain ⟨raw, hraw, rfl⟩ := htrees
  subst hxeq
  obtain ⟨hle1, -⟩ := run_sequenceFin_hash
    (fun b : Fin topLifetime => answerEager Xmss.Unforgeability.H keys.1.2 (.tree b))
        keys.2 raw hraw
  have h2 := run_sequenceFin_entries
    (fun b : Fin topLifetime => answerEager Xmss.Unforgeability.H keys.1.2 (.tree b))
        keys.2 raw hraw
    (D := fun y => r.2 y ≠ none ∨ WarmExtra keys.1.2.key raw.2 y) hD
  have h1 := run_sample_hash_entries sampleIdealKey (keyGenFromIdeal Xmss.Unforgeability.H)
    (fun keys => (keys.1, ({ toStateA := keys.2, found := fun _ => none } : StateE))) keys hkeys
    hle1 (fun y => r.2 y ≠ none ∨ WarmExtra keys.1.2.key raw.2 y) fun k g hkeq hres => by
      obtain ⟨hkey, -, -, -⟩ := keyGenFromIdeal_resolves _ _ _ hres
      have hkeyEq : keys.1.2.key = k := by rw [hkeq]; exact hkey
      rw [← hkeyEq]
      exact hK
  rcases h2 y hy with h | h
  · exact h1 y h
  · exact h

end LeanXmssStaged.CappedChain

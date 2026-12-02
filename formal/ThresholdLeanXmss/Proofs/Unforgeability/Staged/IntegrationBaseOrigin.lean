module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationSeed
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Reordering

/-!
# Proofs: the origin of the cached bases of the unbound leaf indices

The signer calls the bottom base of leaf index `e` only at the new binding of `e`.
Key generation and the warm start call no bottom base. So each cached bottom base of an unbound
leaf index is an own hash call of the adversary, at each prefix of the run.
-/

@[expose] public section

open OracleComp OracleSpec

set_option autoImplicit false

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4 lanesBytes)
open EthLib.Cryptography.HashSig (HashInput)

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## The signer calls no bottom base of another leaf index -/

/-- A hash input at the address of the bottom base of leaf index `e`. -/
def BottomBaseAt (e : UInt32) (x : HashInput) : Prop :=
  ∃ publicParam payload, x = lanesBytes (thInput publicParam (.rnd .bottom e) payload)

open Classical

section NoBase

variable (e : UInt32)

theorem noBase_H (publicParam : PublicParam) (address : Address) (payload : Array UInt64)
    (h : address ≠ .rnd .bottom e) :
    IsQueryBoundP (Unforgeability.H (thInput publicParam address payload) : OracleComp
        XmssSecurity.HashSpec Lanes4)
      (BottomBaseAt e) 0 := by
  have hnot : ¬ BottomBaseAt e (lanesBytes (thInput publicParam address payload)) :=
    fun ⟨_, _, hx⟩ => h (thInput_inj (Hash.Keccak.lanesBytes_injective hx)).2.1
  simp [Unforgeability.H, Unforgeability.queryH, HashSig.queryLanes, HashSig.oracleHash, hnot]

theorem noBase_th (publicParam : PublicParam) (address : Address) (payload : Array UInt64)
    (h : address ≠ .rnd .bottom e) :
    IsQueryBoundP (th Unforgeability.H publicParam address payload : OracleComp
        XmssSecurity.HashSpec Digest)
      (BottomBaseAt e) 0 :=
  isQueryBoundP_bind_zero _ _ (noBase_H e _ _ _ h) fun _ => isQueryBoundP_pure _ _ _

theorem noBase_prf (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (suffix : Array UInt64) (h : address ≠ .rnd .bottom e) :
    IsQueryBoundP (key.prf Unforgeability.H publicParam address suffix : OracleComp
        XmssSecurity.HashSpec Lanes4)
      (BottomBaseAt e) 0 := by
  cases address <;> simp only [IdealKey.prf, isQueryBoundP_pure]
  exact noBase_H e _ _ _ h

theorem noBase_chainStarts (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e' : UInt32) :
    IsQueryBoundP (chainStarts publicParam (key.prf Unforgeability.H) layer e' : OracleComp
        XmssSecurity.HashSpec _)
      (BottomBaseAt e) 0 :=
  isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    noBase_prf e _ _ _ _ (by intro h; cases h)) fun _ => isQueryBoundP_pure _ _ _

theorem noBase_chain (publicParam : PublicParam) (layer : Layer) (e' : UInt32)
    (i : Fin V) (start steps : ℕ) (h : start + steps < CHAIN_LENGTH)
    (value : Digest) :
    IsQueryBoundP (chain Unforgeability.H publicParam layer e' i start steps h value :
      OracleComp XmssSecurity.HashSpec Digest) (BottomBaseAt e) 0 :=
  chain_isQueryBoundP_zero _ (fun _ _ => noBase_th e _ _ _ (by intro h; cases h)) _ _ _ _

theorem noBase_otsPublicLeaf (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e' : UInt32) :
    IsQueryBoundP (otsPublicLeaf Unforgeability.H publicParam (key.prf Unforgeability.H) layer e' :
        OracleComp XmssSecurity.HashSpec _)
      (BottomBaseAt e) 0 :=
  isQueryBoundP_bind_zero _ _ (noBase_chainStarts e key publicParam layer e') fun _ =>
    isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      noBase_chain e _ _ _ _ _ _ _ _) fun _ => noBase_th e _ _ _ nofun

theorem noBase_build (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (level j : ℕ) :
    IsQueryBoundP (build Unforgeability.H publicParam (key.prf Unforgeability.H) layer level j :
        OracleComp XmssSecurity.HashSpec _)
      (BottomBaseAt e) 0 :=
  merkleBuild_isQueryBoundP_zero _ _ (fun _ => noBase_otsPublicLeaf e key _ _ _)
    (fun _ _ _ => noBase_th e _ _ _ (by intro h; cases h)) ⟨level, j⟩

theorem noBase_chainEnds (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e' : UInt32) :
    IsQueryBoundP (chainEnds Unforgeability.H publicParam (key.prf Unforgeability.H) layer e' :
        OracleComp XmssSecurity.HashSpec _)
      (BottomBaseAt e) 0 :=
  isQueryBoundP_bind_zero _ _ (noBase_chainStarts e key publicParam layer e') fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => noBase_chain e _ _ _ _ _ _ _ _

theorem noBase_findCodeword (publicParam : PublicParam) (layer : Layer) (e' : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    IsQueryBoundP (Internal.findCodeword Unforgeability.H publicParam layer e' msg base c fuel :
      OracleComp XmssSecurity.HashSpec _) (BottomBaseAt e) 0 := by
  unfold Internal.findCodeword
  refine findFirst_isQueryBoundP_zero _ _ (fun rho => ?_) _ _
  have happend : thInput publicParam (.msg layer e') msg ++ rho.toArray =
      thInput publicParam (.msg layer e') (msg ++ rho.toArray) := by
    simp [thInput, Array.append_assoc]
  simp only [hashTrials, isQueryBoundP_map_iff, happend]
  exact isQueryBoundP_bind_zero _ _ (noBase_H e _ _ _ (by intro h; cases h)) fun _ =>
      isQueryBoundP_pure _ _ _

theorem noBase_otsSignTrials (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e' : UInt32) (msg : Array UInt64) (h : Address.rnd layer e' ≠ .rnd .bottom e) :
    IsQueryBoundP (Internal.otsSignTrials Unforgeability.H publicParam
        (key.prf Unforgeability.H) layer e' msg
      (hashTrials Unforgeability.H) : OracleComp XmssSecurity.HashSpec _) (BottomBaseAt e) 0 := by
  unfold Internal.otsSignTrials
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _ (noBase_prf e _ _ _ _ h)
    fun _ => isQueryBoundP_pure _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (noBase_findCodeword e _ _ _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨rho, x⟩
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (noBase_chainStarts e key _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        noBase_chain e _ _ _ _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem noBase_fetchTreeWith (key : IdealKey) (sk : SecretKey) (b : ℕ) :
    IsQueryBoundP (Internal.fetchTreeWith Unforgeability.H (key.prf Unforgeability.H) sk b
        (hashTrials Unforgeability.H) :
      OracleComp XmssSecurity.HashSpec _) (BottomBaseAt e) 0 := by
  unfold Internal.fetchTreeWith
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
    unfold Internal.cacheTreeWith Internal.signRootWith
    refine isQueryBoundP_bind_zero _ _ (noBase_build e key _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
        (noBase_otsSignTrials e key _ _ _ _ (by simp)) fun r => ?_) fun _ =>
          isQueryBoundP_pure _ _ _
    rcases r with _ | ⟨rho, y⟩ <;> exact isQueryBoundP_pure _ _ _

theorem noBase_search (st : StateA) (e' : LeafIndex) (message : Message)
    (h : e' ≠ e) :
    IsQueryBoundP (search Unforgeability.H st e' message : OracleComp XmssSecurity.HashSpec _)
        (BottomBaseAt e) 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
    (noBase_prf e _ _ _ _ (by simpa using h)) fun _ => isQueryBoundP_pure _ _ _) fun _ =>
      noBase_findCodeword e _ _ _ _ _ _ _

theorem noBase_signFrom (st : StateA) (e' : LeafIndex) (found : Option Found) :
    IsQueryBoundP (signFrom Unforgeability.H st e' found : OracleComp XmssSecurity.HashSpec _)
        (BottomBaseAt e) 0 := by
  rcases found with _ | ⟨randomizer, x⟩
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (noBase_chainStarts e _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        noBase_chain e _ _ _ _ _ _ _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (noBase_fetchTreeWith e _ _ _) fun t => ?_
    rcases t with ⟨t, secretKey⟩
    dsimp only
    split <;> exact isQueryBoundP_pure _ _ _

/-- A request that binds no message at `e` calls no bottom base of `e`. -/
theorem noBase_answerEager (st : StateE) (q : RequestA)
    (hq : ∀ m, q ≠ .opening e m ∧ q ≠ .sign e m) :
    IsQueryBoundP (answerEager Unforgeability.H st q : OracleComp XmssSecurity.HashSpec _)
        (BottomBaseAt e) 0 := by
  cases q with
  | tree b =>
      refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
      refine isQueryBoundP_bind_zero _ _ (noBase_fetchTreeWith e _ _ _) fun t => ?_
      rcases t with ⟨t, secretKey⟩
      dsimp only
      split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
          noBase_chainEnds e _ _ _ _) fun _ => isQueryBoundP_pure _ _ _
  | opening e' message =>
      have he : e' ≠ e := fun h => (hq message).1 (by rw [h])
      simp only [answerEager, answerEagerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
        simp only [StateE.bindWith]
        split
        · exact isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_bind_zero _ _ (noBase_search e _ _ _ he) fun _ =>
            isQueryBoundP_pure _ _ _
  | find e' message =>
      simp only [answerEager, answerEagerWith]
      split <;> exact isQueryBoundP_pure _ _ _
  | sign e' message =>
      have he : e' ≠ e := fun h => (hq message).2 (by rw [h])
      simp only [answerEager, answerEagerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · simp only [StateE.bindWith]
        split
        · simp only [pure_bind]
          exact isQueryBoundP_bind_zero _ _ (noBase_signFrom e _ _ _) fun _ =>
            isQueryBoundP_pure _ _ _
        · simp only [bind_assoc, pure_bind]
          exact isQueryBoundP_bind_zero _ _ (noBase_search e _ _ _ he) fun _ =>
            isQueryBoundP_bind_zero _ _ (noBase_signFrom e _ _ _) fun _ =>
              isQueryBoundP_pure _ _ _

theorem noBase_keyGenFromIdeal (key : IdealKey) :
    IsQueryBoundP (keyGenFromIdeal Unforgeability.H key : OracleComp XmssSecurity.HashSpec _)
      (BottomBaseAt e) 0 := by
  have hcommitment : ∀ (publicParam : PublicParam) (e' : UInt32) (seed : Digest),
      IsQueryBoundP (commitment Unforgeability.H publicParam e' seed :
        OracleComp XmssSecurity.HashSpec Digest) (BottomBaseAt e) 0 := by
    intro publicParam e' seed
    have hnot : ¬ BottomBaseAt e (commitmentInput publicParam e' seed) :=
      fun ⟨_, _, hx⟩ => commitmentInput_ne_thInput _ _ _ _ _ _ hx
    rw [commitment_eq]
    simp [HashSig.oracleHash, hnot]
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
    (noBase_prf e _ _ _ _ (by intro h; cases h)) fun _ => isQueryBoundP_pure _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (noBase_build e key _ _ _ _) fun _ => isQueryBoundP_pure _ _ _)
        fun _ => ?_
  exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    noBase_chainEnds e _ _ _ _) fun _ => isQueryBoundP_bind_zero _ _
      (ofFnInOrder_isQueryBoundP_zero _ _ fun _ => hcommitment _ _ _) fun _ =>
        isQueryBoundP_pure _ _ _

end NoBase

end LeanXmssStaged

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec OracleWorld)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open Classical

attribute [local irreducible] Xmss.Constants.LAYER_HEIGHT

/-! ## The state after one request -/

/-- A binding keeps the key and binds the message. -/
theorem bindWith_state (st : StateE) (e : Xmss.LeafIndex) (m : Xmss.Message) (next : StateE)
    (h : next ∈ support (st.bindWith (search H) e m : OracleComp HashSpec StateE)) :
    next.key = st.key ∧ next.bound e = some m ∧ ∀ e', e' ≠ e → next.bound e' = st.bound e' := by
  unfold StateE.bindWith at h
  split at h
  · rename_i hm
    simp only [support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨rfl, hm, fun _ _ => rfl⟩
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨_, -, rfl⟩ := h
    exact ⟨rfl, by simp [StateA.bind], fun e' he' => by simp [StateA.bind, he']⟩

/-- A request keeps the key. A leaf index that is unbound after it was unbound before, and the
request binds no message at it. -/
theorem answerEager_unbound (st : StateE) (q : RequestA) (y : Option AnswerA × StateE)
    (hy : y ∈ support (answerEager H st q : OracleComp HashSpec _)) :
    y.2.key = st.key ∧ ∀ e, y.2.bound e = none →
      st.bound e = none ∧ ∀ m, q ≠ .opening e m ∧ q ≠ .sign e m := by
  refine ⟨(answerEager_support st q y hy).1, ?_⟩
  have hshared : ∀ e' m, ((y.2 = st ∧ st.refuses e' m = true) ∨
      ∃ next ∈ support (st.bindWith (search H) e' m : OracleComp HashSpec StateE),
        y.2.bound = next.bound) →
      ∀ e, y.2.bound e = none → st.bound e = none ∧ e ≠ e' := by
    rintro e' m (⟨hst, hrefuse⟩ | ⟨next, hnext, hbound⟩) e he
    · rw [hst] at he
      refine ⟨he, fun h => ?_⟩
      subst h
      simp [StateA.refuses, show st.bound e = none from he] at hrefuse
    · rw [hbound] at he
      obtain ⟨-, hbind, hother⟩ := bindWith_state st e' m next hnext
      have hne : e ≠ e' := fun h => by rw [h, hbind] at he; cases he
      exact ⟨(hother e hne).symm.trans he, hne⟩
  cases q with
  | tree b =>
      simp only [answerEager, answerEagerWith, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      exact fun e he => ⟨(answerA_tree_of_mem _ b r hr).2.1 ▸ he, fun _ => ⟨nofun, nofun⟩⟩
  | opening e' m =>
      have h := hshared e' m (by
        simp only [answerEager, answerEagerWith] at hy
        split at hy
        · simp only [support_pure, Set.mem_singleton_iff] at hy
          exact .inl ⟨hy ▸ rfl, by assumption⟩
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
          obtain ⟨next, hnext, rfl⟩ := hy
          exact .inr ⟨next, hnext, rfl⟩)
      exact fun e he => ⟨(h e he).1, fun _ => ⟨fun hq => (h e he).2 (by cases hq; rfl), nofun⟩⟩
  | find e' m =>
      rw [answerEager_find, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact fun e he => ⟨he, fun _ => ⟨nofun, nofun⟩⟩
  | sign e' m =>
      have h := hshared e' m (by
        simp only [answerEager, answerEagerWith] at hy
        split at hy
        · simp only [support_pure, Set.mem_singleton_iff] at hy
          exact .inl ⟨hy ▸ rfl, by assumption⟩
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
          obtain ⟨next, hnext, r, -, rfl⟩ := hy
          exact .inr ⟨next, hnext, rfl⟩)
      exact fun e he => ⟨(h e he).1, fun _ => ⟨nofun, fun hq => (h e he).2 (by cases hq; rfl)⟩⟩

/-! ## The prefix invariants -/

/-- A result of a request in the random oracle model is a result of the eager handler. -/
theorem answerEager_of_mem_romImpl {st : StateE} {q : RequestA} {c : QueryCache HashSpec}
    {x : (Option AnswerA × StateE) × QueryCache HashSpec}
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st q)).run c)) :
    x.1 ∈ support (answerEager H st q : OracleComp HashSpec _) :=
  (run_liftM_hash _ c x hx).2.2

/-- More trace keeps the origin. -/
theorem BaseOrigin.append {key : IdealKey} {bound : Xmss.LeafIndex → Option Xmss.Message}
    {c : QueryCache HashSpec} {trace : List Event} (h : BaseOrigin key bound c trace)
    (more : List Event) : BaseOrigin key bound c (trace ++ more) := fun e suffix hnone hc => by
  obtain ⟨output, hmem⟩ := h e suffix hnone hc
  exact ⟨output, List.mem_append_left _ hmem⟩

/-- One request of the eager signer keeps the origin. It needs no premise on `P`. -/
theorem baseOrigin_request (st : StateE) (c : QueryCache HashSpec) (trace : List Event)
    (q : RequestA) (horigin : BaseOrigin st.key st.bound c trace)
    (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st q)).run c)) :
    BaseOrigin x.1.2.key x.1.2.bound x.2 (trace ++ [Event.request q x.1.1]) := by
  intro e suffix hnone hcached
  obtain ⟨hkey, hbound⟩ := answerEager_unbound st q x.1 (answerEager_of_mem_romImpl hx)
  obtain ⟨hst, hq⟩ := hbound e hnone
  rw [hkey] at hcached ⊢
  refine (BaseOrigin.append horigin _) e suffix hst fun hc => hcached ?_
  have hb : IsQueryBoundP (schemeEager.sign st q)
      (fun t => t = .inr (baseInput st.key.publicParam .bottom e (st.key.seed .bottom e) suffix))
      0 := by
    change IsQueryBoundP (liftM (answerEager H st q) : OracleComp OracleWorld _) _ 0
    rw [← liftComp_eq_liftM]
    refine IsQueryBoundP.liftComp_subSpec (p := fun u =>
      u = baseInput st.key.publicParam .bottom e (st.key.seed .bottom e) suffix)
      (fun t => ?_) ((noBase_answerEager e st q hq).of_imp ?_)
    · exact ⟨fun h => by rw [h]; rfl, fun h => Sum.inr.inj h⟩
    · rintro t rfl
      exact ⟨_, _, rfl⟩
  exact cache_eq_none_of_mem_support_run_romImpl hb (fun u hu => by cases hu; exact hc) hx _ rfl

/-- One request keeps `OpenedBound`. An answered opening binds its leaf index. -/
theorem openedBound_request (st : StateE) (q : RequestA) (y : Option AnswerA × StateE)
    (hy : y ∈ support (answerEager H st q : OracleComp HashSpec _)) (trace : List Event)
    (h : OpenedBound st.bound trace) : OpenedBound y.2.bound (trace ++ [Event.request q y.1]) := by
  rintro e ⟨m, answer, hmem⟩ hnone
  obtain ⟨hst, hq⟩ := (answerEager_unbound st q y hy).2 e (by simpa using hnone)
  rcases List.mem_append.1 hmem with hmem | hmem
  · exact h e ⟨m, answer, hmem⟩ (by simpa using hst)
  · simp only [List.mem_singleton, Event.request.injEq] at hmem
    exact (hq m).1 hmem.1.symm

/-- An own call of the adversary keeps the origin. A coin keeps the cache. A hash call adds its
input with its answer to the trace. -/
theorem baseOrigin_ownCall {key : IdealKey} {bound : Xmss.LeafIndex → Option Xmss.Message}
    {c : QueryCache HashSpec} {trace : List Event} (horigin : BaseOrigin key bound c trace)
    (t : OracleWorld.Domain) (y : OracleWorld.Range t × QueryCache HashSpec)
    (hy : y ∈ support ((HashSpec.romImpl t).run c)) :
    BaseOrigin key bound y.2 (trace ++ eventOf (.inl t) y.1) := by
  rcases t with n | input
  · rw [roSim.run_apply_inl] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact horigin.append _
  · rw [romImpl_apply_inr] at hy
    intro e suffix hnone hcached
    by_cases hin : baseInput key.publicParam .bottom e (key.seed .bottom e) suffix = input
    · exact ⟨y.1, by simp [eventOf, hin]⟩
    · rw [QueryImpl.withCaching_run_eq_cacheQuery _ hy, QueryCache.cacheQuery_of_ne _ _
        hin] at hcached
      exact (horigin.append _) e suffix hnone hcached

/-- An own call of the adversary opens nothing. -/
theorem OpenedBound.ownCall {bound : Xmss.LeafIndex → Option Xmss.Message} {trace : List Event}
    (h : OpenedBound bound trace) (t : OracleWorld.Domain) (u : OracleWorld.Range t) :
    OpenedBound bound (trace ++ eventOf (.inl t) u) := by
  rintro e ⟨m, answer, hmem⟩
  rcases List.mem_append.1 hmem with hmem | hmem
  · exact h e ⟨m, answer, hmem⟩
  · rcases t with n | input <;> simp [eventOf] at hmem

/-! ## The start -/

/-- Key generation and the warm start call no bottom base. -/
theorem warmKeys_noBase (e : UInt32) :
    IsQueryBoundP WarmKeys (fun t : OracleWorld.Domain => ∃ x, t = .inr x ∧
        BottomBaseAt e x) 0 := by
  have hhash : ∀ {β : Type} (oa : OracleComp HashSpec β), IsQueryBoundP oa (BottomBaseAt e) 0 →
      IsQueryBoundP (liftM oa : OracleComp OracleWorld β)
        (fun t : OracleWorld.Domain => ∃ x, t = .inr x ∧ BottomBaseAt e x) 0 := by
    intro β oa h
    rw [← liftComp_eq_liftM]
    exact IsQueryBoundP.liftComp_subSpec (fun t => ⟨fun h => ⟨t, rfl, h⟩,
      fun ⟨x, hx, h⟩ => by cases hx; exact h⟩) h
  have hcoins : IsQueryBoundP (liftM sampleIdealKey : OracleComp OracleWorld IdealKey)
      (fun t : OracleWorld.Domain => ∃ x, t = .inr x ∧ BottomBaseAt e x) 0 := by
    rw [← liftComp_eq_liftM]
    exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False)
      (fun t => ⟨False.elim, fun ⟨x, hx, _⟩ => by cases hx⟩) (isQueryBoundP_false _ _)
  unfold WarmKeys keyGenE
  refine isQueryBoundP_bind_zero _ _ ((isQueryBoundP_map_iff _ _ _).2
    (isQueryBoundP_bind_zero _ _ hcoins fun key => hhash _ (noBase_keyGenFromIdeal e key)))
    fun ks => isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun b =>
      hhash _ (noBase_answerEager e _ _ fun _ => ⟨nofun, nofun⟩)) fun _ => isQueryBoundP_pure _ _ _

/-- The warm start has the origin with each trace, since its cache has no bottom base. -/
theorem baseOrigin_warmKeys (z : (PublicKeyA × StateE) × QueryCache HashSpec)
    (hz : z ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) (trace : List Event) :
    BaseOrigin z.1.2.key z.1.2.bound z.2 trace := fun e _ _ hcached =>
  absurd (cache_eq_none_of_mem_support_run_romImpl (warmKeys_noBase e) (fun _ _ => rfl) hz _
    ⟨_, rfl, _, _, rfl⟩) hcached

/-- The start of each start law with the left marginal of `Starts` has both invariants. -/
theorem prefixInvariants_start (j : StartLaw)
    (hj : (Prod.fst <$> j) =ᵈ ((simulateQ HashSpec.romImpl WarmKeys).run ∅))
    (z : Input × View) (hz : z ∈ support j) :
    BaseOrigin z.1.1.2.key z.1.1.2.bound z.1.2 [] ∧ OpenedBound z.1.1.2.bound [] := by
  have hmem : z.1 ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅) := by
    rw [← support_eq_of_evalDistEq hj, support_map]
    exact ⟨z, hz, rfl⟩
  exact ⟨baseOrigin_warmKeys z.1 hmem [], fun _ ⟨_, _, h⟩ => absurd h List.not_mem_nil⟩

end LeanXmssStaged.CappedChain

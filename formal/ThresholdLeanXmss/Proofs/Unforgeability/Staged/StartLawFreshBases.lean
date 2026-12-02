module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawErase

/-!
# Proofs: the fresh top bases of the start law

Key generation asks for each top base once, at its root. This gives `topBaseSeparation`.
-/

@[expose] public section

set_option autoImplicit false

open OracleSpec hiding romImpl
open OracleComp

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.TableReq Bridge.TopRndPos Bridge.evalDist_topBase
    Bridge.freshRequests_keygenTable Bridge.hashQueryState Bridge.keygenState_eq_table
    Bridge.keygenTable Bridge.liftHash Bridge.nat_honestKeygen Bridge.signTable
    Bridge.tableRun_keygenTable Bridge.topRndSampleable Bridge.topSignFrom_lift
    Bridge.topTreeNode_lift Bridge.treeNode_lift ChainIndex Concrete.honestKeygen
    Concrete.rootNode Concrete.sampleTopBase Concrete.sequenceFin
    Concrete.topSignFrom_queryBound_zero_of_rejectsTop Concrete.topTreeNode
    Concrete.topTreeNode_queryBound_zero_of_rejectsTop
    Concrete.treeNode_queryBound_zero_of_rejectsBottomTree Digest Encoding HashInput HashOutput
    HashSpec LeafIndex OracleWorld PublicParameter Randomness RejectsBottomTree RejectsTop
    TopIndex romImpl treeHeight truncateHash)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## The top bases are fresh

Key generation asks for the top base of each key once, at its root.
A top base input is at no address of the model, and distinct requests give distinct inputs.
-/

/-- The top base input of a request of `Bridge.keygenTable`. -/
def topBaseInput (key : IdealKey) (pos : Bridge.TopRndPos) : HashInput :=
  baseInput key.publicParam .top (ofTopIndex pos.1) (key.seed .top (ofTopIndex pos.1))
    (ofDigest pos.2).toArray

theorem topBaseInput_injective (key : IdealKey) : Function.Injective (topBaseInput key) := by
  rintro ⟨b, r⟩ ⟨b', r'⟩ h
  obtain ⟨-, he, -⟩ := baseInput_inj h
  have hb : b = b' :=
    Fin.ext (by simpa only [toFin_ofTopIndex, Fin.mk.injEq] using congrArg UInt32.toFin he)
  subst hb
  obtain ⟨-, -, hpayload⟩ := Xmss.thInput_inj (Hash.Keccak.lanesBytes_injective h)
  obtain ⟨-, hsuffix⟩ := Array.append_inj hpayload rfl
  have hr : ofDigest r = ofDigest r' := by
    generalize ofDigest r = x at hsuffix
    generalize ofDigest r' = y at hsuffix
    cases x
    cases y
    simp_all [Hash.Keccak.Lanes2.toArray]
  rw [← toDigest_ofDigest r, hr, toDigest_ofDigest]

/-- The answers of the top base requests, hashed at the top base inputs. -/
noncomputable def baseImpl (key : IdealKey) :
    QueryImpl Bridge.TableReq (StateT (QueryCache HashSpec) ProbComp) :=
  fun pos => simulateQ randomOracle (baseQuery key pos.1 pos.2)

/-- The answers of the top base requests, drawn fresh. -/
noncomputable def freshBaseImpl : QueryImpl Bridge.TableReq (StateT
    (QueryCache HashSpec) ProbComp) :=
  fun pos => do
    let tape ← liftM ($ᵗ HashOutput : ProbComp HashOutput)
    Bridge.signTable pos tape

/-- A uniform draw and a hash query at a top base input. -/
def BaseOrUnif (key : IdealKey) : (OracleWorld + Bridge.TableReq).Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr x) => TopBaseInput key x
  | .inr _ => False

noncomputable instance (key : IdealKey) : DecidablePred (BaseOrUnif key) := Classical.decPred _

/-- Hashed top bases at fresh requests have the law of fresh tapes, without the top base
inputs. -/
theorem evalDist_erase_baseImpl (key : IdealKey) {α : Type}
    (comp : OracleComp (OracleWorld + Bridge.TableReq) α) (used : Set Bridge.TopRndPos)
    (hfresh : DeterministicSigning.FreshRequests used comp)
    (havoid : comp.IsQueryBoundP (BaseOrUnif key) 0)
    (c : QueryCache HashSpec) (hc : ∀ pos ∉ used, c (topBaseInput key pos) = none) :
    ((fun r => (r.1, eraseTopBases key r.2)) <$> (simulateQ (romImpl + baseImpl key) comp).run c) =ᵈ
      ((simulateQ (romImpl + freshBaseImpl) comp).run (eraseTopBases key c)) := by
  induction hfresh generalizing c with
  | pure value => exact .of_eq (by simp)
  | base input next _ ih =>
      rw [isQueryBoundP_query_bind_iff] at havoid
      obtain ⟨h1, h2⟩ := havoid
      cases input with
      | inl n => exact absurd h1 (by simp [BaseOrUnif])
      | inr x =>
        have hx : ¬ TopBaseInput key x := by simpa [BaseOrUnif] using h1
        have htail : ∀ u, (next u).IsQueryBoundP (BaseOrUnif key) 0 := fun u => by
          simpa [BaseOrUnif, hx] using h2 u
        have herase : eraseTopBases key c x = c x := by simp [eraseTopBases, hx]
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
        change (((randomOracle x : StateT _ ProbComp _).run c) >>= _) =ᵈ
          (((randomOracle x : StateT _ ProbComp _).run (eraseTopBases key c)) >>= _)
        cases hcx : c x with
        | some a =>
          rw [QueryImpl.withCaching_run_some _ hcx, QueryImpl.withCaching_run_some _
              (herase.trans hcx),
            pure_bind, pure_bind]
          exact ih a (htail a) c hc
        | none =>
          rw [QueryImpl.withCaching_run_none _ hcx, QueryImpl.withCaching_run_none _
              (herase.trans hcx)]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
          refine OracleComp.EvalDistEq.bind_congr_of_support _ fun a _ => ?_
          rw [← map_eq_bind_pure_comp, ← eraseTopBases_cacheQuery_of_not_mem hx]
          refine ih a (htail a) _ fun pos hpos => ?_
          rw [QueryCache.cacheQuery_of_ne _ _ fun h : topBaseInput key pos = x => hx
              ⟨pos.1, pos.2, h.symm⟩]
          exact hc pos hpos
  | request pos hnew next _ ih =>
      rw [isQueryBoundP_query_bind_iff] at havoid
      have htail : ∀ u, (next u).IsQueryBoundP (BaseOrUnif key) 0 := fun u => by
        simpa [BaseOrUnif] using havoid.2 u
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      change (((baseImpl key pos).run c) >>= _) =ᵈ (((freshBaseImpl pos).run
          (eraseTopBases key c)) >>= _)
      have hnone : c (topBaseInput key pos) = none := hc pos hnew
      have hrun : (baseImpl key pos).run c = (fun o => (toRandomness (Xmss.halfOf 0
          (HashSig.ofOutputLanes o)), c.cacheQuery (topBaseInput key pos) o)) <$>
          (uniformSampleImpl (spec := HashSpec) (topBaseInput key pos) : ProbComp HashOutput) := by
        unfold baseImpl
        rw [show baseQuery key pos.1 pos.2 = (fun o => toRandomness (Xmss.halfOf 0
            (HashSig.ofOutputLanes o))) <$>
            (liftM (HashSpec.query (topBaseInput key pos)) : OracleComp HashSpec
                HashOutput) from rfl,
          simulateQ_map, simulateQ_spec_query, StateT.run_map,
              QueryImpl.withCaching_run_none _ hnone,
          Functor.map_map]
      rw [hrun]
      simp only [freshBaseImpl, Bridge.signTable, StateT.run_bind, StateT.run_liftM,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun o _ => ?_
      rw [← map_eq_bind_pure_comp, show toRandomness (Xmss.halfOf 0 (HashSig.ofOutputLanes o)) =
          truncateHash o from
        (congrArg toRandomness (halfOf_mod_two_ofOutput o 0)).trans (toRandomness_ofRandomizer _),
        ← eraseTopBases_cacheQuery_of_mem ⟨pos.1, pos.2, rfl⟩ c o]
      refine ih _ (htail _) _ fun pos' hpos' => ?_
      rw [Set.mem_insert_iff, not_or] at hpos'
      rw [QueryCache.cacheQuery_of_ne _ _ fun h => hpos'.1 (topBaseInput_injective key h)]
      exact hc pos' hpos'.2

/-- A hash computation with no top base input makes no uniform draw and no top base query in the
world with requests. -/
theorem liftHash_queryBound (key : IdealKey) {β : Type} (comp : OracleComp HashSpec β)
    (h : comp.IsQueryBoundP (TopBaseInput key) 0) :
    (simulateQ (Bridge.liftHash Bridge.TableReq) comp).IsQueryBoundP (BaseOrUnif key) 0 := by
  induction comp using OracleComp.inductionOn with
  | pure a => simp
  | query_bind x next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      have hx : ¬ TopBaseInput key x := h.1.resolve_right (lt_irrefl 0)
      simp only [simulateQ_bind, simulateQ_spec_query]
      change OracleComp.IsQueryBoundP (liftM ((OracleWorld + Bridge.TableReq).query
          (.inl (.inr x))) >>=
        fun a => simulateQ (Bridge.liftHash Bridge.TableReq) (next a)) (BaseOrUnif key) 0
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simpa [BaseOrUnif] using hx), fun u => ?_⟩
      simpa [BaseOrUnif, hx] using ih u (by simpa [hx] using h.2 u)

theorem sequenceFin_queryBound_zero {ι : Type} {spec : OracleSpec ι}
    (p : ι → Prop) [DecidablePred p]
    {α : Type} : ∀ (n : Nat) (comp : Fin n → OracleComp spec α),
      (∀ i, (comp i).IsQueryBoundP p 0) → (Concrete.sequenceFin comp).IsQueryBoundP p 0
  | 0, _, _ => by simp [Concrete.sequenceFin]
  | n + 1, comp, h => by
      simp only [Concrete.sequenceFin]
      exact isQueryBoundP_bind_zero _ _ (h 0) fun _ => isQueryBoundP_bind_zero _ _
        (sequenceFin_queryBound_zero p n _ fun i => h i.succ) fun _ => by simp

theorem rejectsTop_topBaseInput (key : IdealKey) : RejectsTop (idealParameter key)
    (TopBaseInput key) :=
  fun domain payload _ => not_topBaseInput_tweakable key domain payload

theorem rejectsBottomTree_topBaseInput (key : IdealKey) :
    RejectsBottomTree (idealParameter key) (TopBaseInput key) :=
  fun domain payload _ _ => not_topBaseInput_tweakable key domain payload

-- The top tree is fully concrete at the tree height, so keep elaboration from unfolding it.
attribute [local irreducible] Concrete.topTreeNode in
theorem topTree_queryBound (key : IdealKey) (topSecret : TopIndex → ChainIndex → Digest) {γ : Type}
    (x : γ) : (simulateQ (Bridge.liftHash Bridge.TableReq)
      (Concrete.topTreeNode (idealParameter key) topSecret treeHeight Concrete.rootNode :
        OracleComp HashSpec Digest) >>= fun root =>
      (pure (root, x) : OracleComp (OracleWorld + Bridge.TableReq) _)).IsQueryBoundP
          (BaseOrUnif key) 0 :=
  isQueryBoundP_bind_zero _ _
      (liftHash_queryBound key _ (Concrete.topTreeNode_queryBound_zero_of_rejectsTop
    _ _ (rejectsTop_topBaseInput key) _ _ _)) fun _ => isQueryBoundP_pure _ _ _

attribute [local irreducible] Concrete.topTreeNode in
/-- Key generation with requests makes no uniform draw and no hash query at a top base input. -/
theorem keygenTable_queryBound (key : IdealKey) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) :
    (Bridge.keygenTable (idealParameter key) secret topSecret).IsQueryBoundP
        (BaseOrUnif key) 0 := by
  unfold Bridge.keygenTable Concrete.honestKeygen
  simp only [Bridge.treeNode_lift, Bridge.topTreeNode_lift, Bridge.topSignFrom_lift]
  refine isQueryBoundP_bind_zero _ _ (sequenceFin_queryBound_zero _ _ _ fun b => ?_) fun ts =>
    topTree_queryBound key topSecret ts
  refine isQueryBoundP_bind_zero _ _ (liftHash_queryBound key _
    (Concrete.treeNode_queryBound_zero_of_rejectsBottomTree _ _
        (rejectsBottomTree_topBaseInput key) _ _ _))
    fun root => ?_
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (by simp [BaseOrUnif]), fun base => ?_⟩
  simpa [BaseOrUnif] using liftHash_queryBound key _
    (Concrete.topSignFrom_queryBound_zero_of_rejectsTop _ _ (rejectsTop_topBaseInput key) _ _ _ _ _)

/-- The model key generation with hashed top bases is key generation with requests. -/
theorem queriedKeygen_run_eq (key : IdealKey) :
    (simulateQ randomOracle (queriedKeygen key)).run ∅ =
      (simulateQ (romImpl + baseImpl key) (Bridge.keygenTable (idealParameter key) (idealSecret key)
        (idealTopSecret key))).run ∅ := by
  refine Eq.trans ?_ (congrArg (fun t => StateT.run t ∅) (Bridge.keygenState_eq_table _ _ _
    fun b r => simulateQ randomOracle (baseQuery key b r)))
  exact congrArg (fun t => StateT.run t ∅) (Bridge.nat_honestKeygen
    (inst₁ := (inferInstance : HasQuery HashSpec (OracleComp HashSpec)))
        (inst₂ := Bridge.hashQueryState)
    randomOracle (fun x => by
      change simulateQ randomOracle (liftM (HashSpec.query x) : OracleComp HashSpec _) =
          randomOracle x
      rw [simulateQ_spec_query]) _ _ _ _)

/-- Key generation with fresh top bases is the model key generation. -/
theorem evalDist_freshBase (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) :
    ((simulateQ (romImpl + freshBaseImpl) (Bridge.keygenTable P secret topSecret)).run ∅) =ᵈ
      (Concrete.sampleTopBase >>= fun tb => (simulateQ randomOracle (Concrete.honestKeygen P secret
        topSecret fun b _ => pure (tb b))).run ∅) := by
  let _ := Bridge.topRndSampleable
  have h1 := (Bridge.freshRequests_keygenTable P secret topSecret).evalDist_tableRun romImpl
    Bridge.signTable ∅
  have h2 := Bridge.evalDist_topBase P secret topSecret
    (pure : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec
        → ProbComp _)
  simp only [bind_pure] at h2
  refine h1.symm.trans (EvalDistEq.trans (.of_eq ?_) h2)
  simp only [Bridge.tableRun_keygenTable]
  rfl

/-- The top bases are fresh and uniform. -/
theorem topBaseSeparation : TopBaseSeparation := fun key => by
  have h := evalDist_erase_baseImpl key (Bridge.keygenTable (idealParameter key) (idealSecret key)
    (idealTopSecret key)) ∅ (Bridge.freshRequests_keygenTable _ _ _)
        (keygenTable_queryBound key _ _) ∅
    fun _ _ => rfl
  rw [eraseTopBases_empty, ← queriedKeygen_run_eq] at h
  exact h.trans (evalDist_freshBase _ _ _)

end LeanXmssStaged.CappedChain

module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawFreshBases

/-!
# Proofs: the law of the view of the start law

The assembly of `ViewLaw` and of `Starts` for the canonical start law.
-/

@[expose] public section

set_option autoImplicit false

open OracleSpec hiding romImpl
open OracleComp

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.nat_sequenceFin ChainIndex Concrete.honestKeygen Concrete.keygen
    Concrete.samplePublicParameter Concrete.sampleSecret Concrete.sampleTopBase
    Concrete.sampleTopSecret Digest Encoding HashSpec LeafIndex OracleWorld PublicParameter
    Randomness SecretKey.withoutPrecomputation TopIndex romImpl topLifetime)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## The assembly of `ViewLaw` -/

/-- The tree requests of `WarmKeys` after key generation. -/
noncomputable def warmTrees (gen : PublicKeyA × StateA) :
    OracleComp HashSpec (Vector (Option AnswerA × StateE) topLifetime) :=
  Xmss.ofFnInOrder topLifetime fun b =>
    answerEager Xmss.Unforgeability.H ({ toStateA := gen.2, found := fun _ => none } :
        StateE) (.tree b)

/-- The hash part of `WarmKeys` for one ideal key. -/
noncomputable def warmHash (key : IdealKey) : OracleComp HashSpec (PublicKeyA × StateA) := do
  let gen ← keyGenFromIdeal Xmss.Unforgeability.H key
  let _ ← warmTrees gen
  pure gen

/-- The keys of `keyGenE` from the keys of `keyGenFromIdeal`. -/
def wrapKeys (gen : PublicKeyA × StateA) : PublicKeyA × StateE :=
  (gen.1, { toStateA := gen.2, found := fun _ => none })

/-- A vector of hash computations in order runs as one hash computation. -/
theorem run_ofFnInOrder_liftM {δ : Type} {n : Nat} (comps : Fin n → OracleComp HashSpec δ)
    (c : QueryCache HashSpec) :
    (simulateQ HashSpec.romImpl (Xmss.ofFnInOrder n fun i =>
      (liftM (comps i) : OracleComp OracleWorld δ))).run c =
      (simulateQ randomOracle (Xmss.ofFnInOrder n comps)).run c := by
  rw [HashSig.ofFnInOrder_eq_map_sequenceFin, HashSig.ofFnInOrder_eq_map_sequenceFin, simulateQ_map,
    simulateQ_map, Bridge.nat_sequenceFin, Bridge.nat_sequenceFin]
  simp only [QueryImpl.simulateQ_add_liftM_right]

/-- A run of `WarmKeys` is a draw of an ideal key, then a run of its hash part. -/
theorem warmKeys_run_eq : (simulateQ HashSpec.romImpl WarmKeys).run ∅ =
    sampleIdealKey >>= fun key =>
      (fun w => (wrapKeys w.1, w.2)) <$> (simulateQ randomOracle (warmHash key)).run ∅ := by
  have hsign : ∀ (st : StateE) (b : Fin topLifetime), schemeEager.sign st (.tree b) =
      (liftM (answerEager Xmss.Unforgeability.H st (.tree b)) : OracleComp OracleWorld _) :=
    fun _ _ => rfl
  unfold WarmKeys keyGenE warmHash warmTrees
  rw [show schemeA.keyGen = (liftM sampleIdealKey >>= fun key =>
      liftM (keyGenFromIdeal Xmss.Unforgeability.H key) : OracleComp OracleWorld _) from rfl]
  simp only [hsign, map_bind, bind_assoc, simulateQ_bind, StateT.run_bind, simulateQ_pure,
    StateT.run_pure, bind_map_left]
  rw [QueryImpl.simulateQ_add_liftM_left, unifFwdImpl.simulateQ_run, bind_map_left]
  refine bind_congr fun key => ?_
  rw [QueryImpl.simulateQ_add_liftM_right]
  simp only [map_pure]
  refine bind_congr fun g => ?_
  rw [run_ofFnInOrder_liftM]
  rfl

/-- The replay law states that the model key generation replays in the warm cache.
The replay has the law of a run with hashed top bases, without the top base inputs. -/
def ReplayLaw : Prop :=
  ∀ key ∈ support sampleIdealKey,
    ((fun w => replayRun w.2 (replayKeygen key w.2)) <$>
        (simulateQ randomOracle (warmHash key)).run ∅) =ᵈ
      (eraseResult key <$> (simulateQ randomOracle (queriedKeygen key)).run ∅)

-- The hash computation stays a variable here, as in `run_sample_hash_resolves`.
/-- The result of a run of a computation, then a discarded one, has each property of a resolved
value. -/
theorem run_bind_discard_of_resolves {γ δ : Type} (g : OracleComp HashSpec γ)
    (k : γ → OracleComp HashSpec δ) (p : γ → Prop) (hp : ∀ c v, Resolves c g v → p v) :
    ∀ w ∈ support ((simulateQ randomOracle (g >>= fun x => k x >>= fun _ => pure x)).run
        ∅), p w.1 := by
  intro w h
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨x, hx, y, -, rfl⟩ := h
  exact hp _ _ (DeterministicSigning.resolves_of_run g ∅ x hx)

/-- The view of a model run, from the parameter and the chain starts. -/
noncomputable def modelView (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest)
    (r : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec) : View :=
  { publicKey := ⟨r.1.1, P⟩
    secretKey := SecretKey.withoutPrecomputation P secret topSecret r.1.2
    cache := r.2
    table := globalKeygenChainValueTable r.2 (SecretKey.withoutPrecomputation P secret
        topSecret r.1.2) }

theorem viewOf_eq :
    viewOf = fun x => viewOfRun x.1.2.key (replayRun x.2 (replayKeygen x.1.2.key x.2)) := rfl

theorem viewOf_wrapKeys (w : (PublicKeyA × StateA) × QueryCache HashSpec) :
    viewOf (wrapKeys w.1, w.2) = viewOfRun w.1.2.key (replayRun w.2 (replayKeygen w.1.2.key w.2)) :=
  rfl

/-- The view of a run that keeps the ideal key reads that key. -/
theorem evalDist_viewOf_of_key (key : IdealKey)
    (comp : ProbComp ((PublicKeyA × StateA) × QueryCache HashSpec))
    (hkey : ∀ w ∈ support comp, w.1.2.key = key) :
    (viewOf <$> ((fun w => (wrapKeys w.1, w.2)) <$> comp)) =ᵈ
      (viewOfRun key <$> ((fun w => replayRun w.2 (replayKeygen key w.2)) <$> comp)) := by
  rw [Functor.map_map, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun w hw => .of_eq (congrArg pure ?_)
  refine (viewOf_wrapKeys w).trans ?_
  rw [hkey w hw]

/-- A run of the hash part of `WarmKeys` keeps the ideal key of the draw. -/
theorem warmHash_key (key : IdealKey) :
    ∀ w ∈ support ((simulateQ randomOracle (warmHash key)).run ∅), w.1.2.key = key := by
  unfold warmHash
  exact run_bind_discard_of_resolves _ warmTrees (fun gen => gen.2.key = key)
    fun _ _ h => (keyGenFromIdeal_resolves _ _ _ h).1

/-- The view of a run of the hash part of `WarmKeys` reads the ideal key of the draw. -/
theorem evalDist_viewOf_warmHash (key : IdealKey) :
    (viewOf <$> ((fun w => (wrapKeys w.1, w.2)) <$> (simulateQ randomOracle
        (warmHash key)).run ∅)) =ᵈ
      (viewOfRun key <$> ((fun w => replayRun w.2 (replayKeygen key w.2)) <$>
        (simulateQ randomOracle (warmHash key)).run ∅)) :=
  evalDist_viewOf_of_key key _ (warmHash_key key)

theorem viewOfRun_eq_modelView (key : IdealKey) :
    viewOfRun key = modelView (idealParameter key) (idealSecret key) (idealTopSecret key) :=
  rfl

/-- The model view with drawn top bases, from the parameter and the chain starts. -/
noncomputable def modelViewLaw (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) : ProbComp View :=
  Concrete.sampleTopBase >>= fun tb =>
    (simulateQ randomOracle (Concrete.honestKeygen P secret topSecret fun b _ => pure
        (tb b))).run ∅ >>=
      fun r => pure (modelView P secret topSecret r)

/-- The model key generation is the model view of drawn parameter and chain starts. -/
theorem evalDist_actualGlobalChainKeygen_eq_modelViewLaw :
    actualGlobalChainKeygen =ᵈ (Concrete.samplePublicParameter >>= fun P =>
      Concrete.sampleSecret >>= fun s => Concrete.sampleTopSecret >>= fun ts => modelViewLaw
          P s ts) := by
  have hlift : ∀ {α : Type} (computation : ProbComp α),
      (simulateQ romImpl (liftM computation)).run ∅ = (fun value => (value, ∅)) <$> computation :=
    fun computation => by
      simpa only [romImpl] using
        (roSim.run_liftM (randomOracle : QueryImpl HashSpec
          (StateT (QueryCache HashSpec) ProbComp)) computation ∅)
  unfold actualGlobalChainKeygen modelViewLaw Concrete.keygen
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc,
    pure_bind, hlift, map_eq_bind_pure_comp, Function.comp_apply]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun P _ => ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun s _ => ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ts _ => ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun tb _ => ?_
  rw [show simulateQ romImpl (liftM (Concrete.honestKeygen P s ts
      (fun key _ => pure (tb key)) : OracleComp HashSpec _)) =
      simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
        (Concrete.honestKeygen P s ts (fun key _ => pure (tb key)) : OracleComp HashSpec _) from
    QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec) _ _]
  rfl

/-- A result of a run of a computation drawn in a bind is a result of the bind. -/
theorem mem_support_bind_map {κ γ δ : Type} (sample : ProbComp κ) (F : κ → ProbComp γ) (g : γ → δ)
    (C : ProbComp δ) (hC : C = sample >>= fun k => g <$> F k) (k : κ) (hk : k ∈ support sample) :
    ∀ w ∈ support (F k), g w ∈ support C := fun w hw => by
  rw [hC]
  exact (mem_support_bind_iff _ _ _).2 ⟨k, hk, by rw [support_map]; exact ⟨w, hw, rfl⟩⟩

/-- Each supported warm cache resolves the model key generation with hashed top bases. -/
theorem covered_of_warmKeys (key : IdealKey) (comp : ProbComp
    ((PublicKeyA × StateA) × QueryCache HashSpec))
    (hkey : ∀ w ∈ support comp, w.1.2.key = key)
    (hwarm : ∀ w ∈ support comp,
      ((wrapKeys w.1, w.2) : Input) ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) :
    ∀ w ∈ support comp, ∃ r, Resolves w.2 (queriedKeygen key) r := fun w hw => by
  obtain ⟨r, hr⟩ := warmKeygen_resolves _ (hwarm w hw) (baseQuery w.1.2.key) fun _ _ h => h
  exact ⟨r, hkey w hw ▸ hr⟩

/-- A map that factors through a map with a known law has the law of the second map. -/
theorem evalDist_map_of_factor {α β γ : Type} (x : ProbComp α) (f : α → β) (g : β → γ) (h : α → γ)
    (target : ProbComp β) (hfg : ∀ a, h a = g (f a)) (hf : (f <$> x) =ᵈ target) :
    (h <$> x) =ᵈ (g <$> target) := by
  rw [show h = fun a => g (f a) from funext hfg, ← Functor.map_map]
  exact hf.map g

/-- A run of the hash part of `WarmKeys` gives a start of `WarmKeys`. -/
theorem warmHash_mem_warmKeys (key : IdealKey) (_ : key ∈ support sampleIdealKey) :
    ∀ w ∈ support ((simulateQ randomOracle (warmHash key)).run ∅),
      ((wrapKeys w.1, w.2) : Input) ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅) :=
  mem_support_bind_map sampleIdealKey
      (fun key => (simulateQ randomOracle (warmHash key)).run ∅) (fun w => (wrapKeys w.1, w.2)) _
      warmKeys_run_eq key ‹_›

/-- Each supported warm cache resolves the model key generation with hashed top bases. -/
theorem warmHash_covered (key : IdealKey) (_ : key ∈ support sampleIdealKey) :
    ∀ w ∈ support ((simulateQ randomOracle (warmHash key)).run ∅), ∃ r, Resolves w.2
        (queriedKeygen key) r :=
  covered_of_warmKeys key _ (warmHash_key key) (warmHash_mem_warmKeys key ‹_›)

/-- The replay of the hashed model key generation in the warm cache has the law of its run. -/
theorem evalDist_replayRun_warmHash (key : IdealKey) (_ : key ∈ support sampleIdealKey) :
    ((fun w => replayRun w.2 (queriedKeygen key)) <$> (simulateQ randomOracle
        (warmHash key)).run ∅) =ᵈ
      ((simulateQ randomOracle (queriedKeygen key)).run ∅) :=
  evalDist_replayRun_of_covered (warmHash key) (queriedKeygen key) (warmHash_covered key ‹_›)

/-- The replay law holds. -/
theorem replayLaw : ReplayLaw := fun key _ =>
  evalDist_map_of_factor ((simulateQ randomOracle (warmHash key)).run ∅)
    (fun w => replayRun w.2 (queriedKeygen key)) (eraseResult key)
    (fun w => replayRun w.2 (replayKeygen key w.2)) _ (fun w => replayRun_replayKeygen_eq key w.2)
    (evalDist_replayRun_warmHash key ‹_›)

/-- `ViewLaw` holds with the replay law and the separation of the top bases. -/
theorem viewLaw_of (hreplay : ReplayLaw) (hsep : TopBaseSeparation) : ViewLaw := by
  unfold ViewLaw
  rw [warmKeys_run_eq, map_bind]
  refine EvalDistEq.trans ?_ evalDist_actualGlobalChainKeygen_eq_modelViewLaw.symm
  refine EvalDistEq.trans ?_ (evalDist_idealKey modelViewLaw)
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun key _ => ?_
  refine ((evalDist_viewOf_warmHash key).trans ((hreplay key ‹_›).map (viewOfRun key))).trans ?_
  refine ((hsep key).map (viewOfRun key)).trans (.of_eq ?_)
  simp only [map_eq_bind_pure_comp, modelViewLaw, bind_assoc, viewOfRun_eq_modelView]
  rfl

/-- The view of a run of `WarmKeys` has the law of the model key generation. -/
theorem viewLaw : ViewLaw :=
  viewLaw_of replayLaw topBaseSeparation

/-- The canonical start law gives `Starts`. -/
theorem starts : Starts startLaw :=
  starts_startLaw viewLaw

end LeanXmssStaged.CappedChain

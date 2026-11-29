import ThresholdLeanXmssSecurity.Proof.SigningCore

/-!
# The cost of a call on a hidden key

The flagged run of the signing world on the slots and the resampling of one key of
`Proof/Tprf.lean`. `Proof/SeedHitOwn.lean` uses it for the bound with the own budget.

* For distinct keys, the world runs on split caches (`runSigningWorld_eq_split`). The honest
  computations read the keys only through their slots (`split_tsigOracles`, `split_referenceTree`),
  so the run with another value of a hidden key is the same until a call hits it or a corruption
  reveals it (`fusedImpl_upd_eq`).
-/

set_option pp.deepTerms false
set_option pp.maxSteps 2000

open OracleComp OracleSpec HashSig LeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

open ThresholdLeanXmss TprfSecurityProof SigningSecurityProof SigningCoreProof

namespace SeedHitProof

variable {C : Committee} (prims : Primitives)
attribute [local irreducible] MonadAttach.support

/-! ## The arithmetic -/

/-! ## The two stages -/

/-! ## The signing world with the count in the state -/

/-- The oracles of `signingWorld` without the count. -/
def signImpl : QueryImpl (WorldSpec C) (StateT (HashCache C) ProbComp) :=
  signingLocalAnswer (C := C) prims + programAnswer (C := C) + signingLocalAnswer (C := C) prims

/-- The cost of a query in `signingWorld`. -/
def signCost : (WorldSpec C).Domain → ℕ
  | .inl (.inl (.inl _)) => 0
  | .inr (.inl _) => 0
  | _ => 1

theorem signingWorld_eq : signingWorld (C := C) prims = (signImpl prims).withAddCost signCost := by
  funext t
  rcases t with ((n | u) | x) | (n | u) <;> rfl

/-- An implementation with the count of `signCost` in its state. -/
def withCount {σ : Type} (I : QueryImpl (WorldSpec C) (StateT σ ProbComp)) :
    QueryImpl (WorldSpec C) (StateT (σ × ℕ) ProbComp) := fun t =>
  StateT.mk fun p => (fun z => (z.1, (z.2, p.2 + signCost t))) <$> (I t).run p.1

theorem withCount_run {α : Type} (oa : OracleComp (WorldSpec C) α) (c : HashCache C) (n : ℕ) :
    (simulateQ (withCount (signImpl prims)) oa).run (c, n) =
      (fun z => (z.1.1, (z.2, n + Multiplicative.toAdd z.1.2))) <$>
        (simulateQ (signingWorld prims) oa).run.run c := by
  induction oa using OracleComp.inductionOn generalizing c n with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, WriterT.run_bind, signingWorld_eq, QueryImpl.withAddCost_apply, withCount,
      StateT.run_mk, bind_map_left, map_bind, ih, AddWriterT.run_addTell, liftM, WriterT.run_monadLift,
      StateT.run_map, pure_bind, Functor.map_map]
    refine bind_congr fun a => ?_
    simp only [mul_one, toAdd_mul, toAdd_ofAdd, add_assoc]

/-! ## The world on split caches -/

section Routed

variable (seeds : C.Term → HashOutput) (pairKeys : C.Pair → HashOutput)

open Classical in
/-- The local oracles of the signing world with the slots in their own cache. -/
def routedLocal : QueryImpl (LocalSpec C) (StateT (HashCache C × SlotCache C) ProbComp)
  | .inr (.inl u) => if h : ∃ s, slotInput seeds pairKeys s = u then onTable (slotOracle h.choose)
      else onCache ((Query C →ₒ HashOutput).randomOracle u)
  | t => onCache (signingLocalAnswer prims t)

open Classical in
/-- The cache of `H` from the cache off the slots and the cache of the slots. -/
def mergeCache (p : HashCache C × SlotCache C) : HashCache C := QueryCache.ofFn fun u =>
  if h : ∃ s, slotInput seeds pairKeys s = u then p.2.toFn h.choose else p.1.toFn u

theorem mergeCache_splitCache (g : HashCache C) : mergeCache seeds pairKeys (splitCache seeds pairKeys g) = g := by
  refine QueryCache.ext fun u => ?_
  unfold mergeCache
  rw [QueryCache.ofFn_apply]
  split_ifs with h
  · show g (slotInput seeds pairKeys h.choose) = g u
    rw [h.choose_spec]
  · simp only [splitCache, QueryCache.toFn_ofFn, ite_eq_right h]

/-- Programming on the merged cache. The game never programs. -/
def routedProgram : QueryImpl (ProgramSpec C) (StateT (HashCache C × SlotCache C) ProbComp) := fun x =>
  StateT.mk fun p => Prod.map id (splitCache seeds pairKeys) <$> (programAnswer x).run (mergeCache seeds pairKeys p)

/-- The oracles of the signing world on split caches. -/
def routedImpl : QueryImpl (WorldSpec C) (StateT (HashCache C × SlotCache C) ProbComp) :=
  routedLocal prims seeds pairKeys + routedProgram seeds pairKeys + routedLocal prims seeds pairKeys

theorem stateMap_ro_of_not_slot {u : Query C} (hu : ∀ s, slotInput seeds pairKeys s ≠ u) :
    StateMap (splitCache seeds pairKeys) ((Query C →ₒ HashOutput).randomOracle u)
      (onCache ((Query C →ₒ HashOutput).randomOracle u)) := by
  intro g
  rw [show splitCache seeds pairKeys g = ((splitCache seeds pairKeys g).1, (splitCache seeds pairKeys g).2) from rfl,
    onCache_run]
  have hc := splitCache_fst_of_not_slot seeds pairKeys hu g
  cases hg : g u with
  | some v =>
    simp only [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hg,
      QueryImpl.withCaching_run_some _ (hc.trans hg), map_pure, Prod.map_apply, id, Prod.mk.eta]
  | none =>
    simp only [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hg,
      QueryImpl.withCaching_run_none _ (hc.trans hg), Functor.map_map, Prod.map_apply, id,
      splitCache_cacheQuery_of_not_slot seeds pairKeys hu]

theorem stateMap_routedLocal (hinj : Function.Injective (slotInput seeds pairKeys)) (t : (LocalSpec C).Domain) :
    StateMap (splitCache seeds pairKeys) (signingLocalAnswer prims t) (routedLocal prims seeds pairKeys t) := by
  rcases t with n | u | x
  · exact stateMap_routedAnswer prims seeds pairKeys hinj (.inl n)
  · by_cases h : ∃ s, slotInput seeds pairKeys s = u
    · obtain ⟨s₀, rfl⟩ := h
      have hc : (⟨s₀, rfl⟩ : ∃ s, slotInput seeds pairKeys s = slotInput seeds pairKeys s₀).choose = s₀ :=
        hinj (Exists.choose_spec (⟨s₀, rfl⟩ : ∃ s, slotInput seeds pairKeys s = slotInput seeds pairKeys s₀))
      have e : routedLocal prims seeds pairKeys (.inr (.inl (slotInput seeds pairKeys s₀))) =
          onTable (slotOracle s₀) := by
        simp only [routedLocal, dite_eq_left (⟨s₀, rfl⟩ : ∃ s, slotInput seeds pairKeys s = slotInput seeds pairKeys s₀), hc]
      rw [e]
      have h2 := stateMap_hash_slot prims seeds pairKeys hinj s₀
      rwa [hashAnswer_eq_randomOracle prims fun input h => absurd h (slotInput_ne_hash seeds pairKeys s₀ input)] at h2
    · have e : routedLocal prims seeds pairKeys (.inr (.inl u)) =
          onCache ((Query C →ₒ HashOutput).randomOracle u) := by
        simp only [routedLocal, dite_eq_right h]
      rw [e]
      exact stateMap_ro_of_not_slot seeds pairKeys fun s hs => h ⟨s, hs⟩
  · exact stateMap_routedAnswer prims seeds pairKeys hinj (.inr (.inr x))

theorem stateMap_routedImpl (hinj : Function.Injective (slotInput seeds pairKeys)) (t : (WorldSpec C).Domain) :
    StateMap (splitCache seeds pairKeys) (signImpl prims t) (routedImpl prims seeds pairKeys t) := by
  rcases t with (t | x) | t
  · exact stateMap_routedLocal prims seeds pairKeys hinj t
  · intro g
    change (Prod.map id (splitCache seeds pairKeys) <$> (programAnswer x).run
      (mergeCache seeds pairKeys (splitCache seeds pairKeys g))) = _
    rw [mergeCache_splitCache]
    rfl
  · exact stateMap_routedLocal prims seeds pairKeys hinj t

theorem stateMap_withCount {σ₁ σ₂ : Type} (φ : σ₁ → σ₂) (I₁ : QueryImpl (WorldSpec C) (StateT σ₁ ProbComp))
    (I₂ : QueryImpl (WorldSpec C) (StateT σ₂ ProbComp)) (h : ∀ t, StateMap φ (I₁ t) (I₂ t)) (t : (WorldSpec C).Domain) :
    StateMap (Prod.map φ id) (withCount I₁ t) (withCount I₂ t) := by
  rintro ⟨s, n⟩
  simp only [withCount, StateT.run_mk, Prod.map_fst, Prod.map_snd, id, h t s, Functor.map_map]
  rfl

/-- The world on split caches with its count. -/
abbrev splitWorld : QueryImpl (WorldSpec C) (StateT ((HashCache C × SlotCache C) × ℕ) ProbComp) :=
  withCount (routedImpl prims seeds pairKeys)

theorem runSigningWorld_eq_split (hinj : Function.Injective (slotInput seeds pairKeys)) {α : Type}
    (oa : OracleComp (WorldSpec C) α) :
    runSigningWorld prims oa =
      (fun z => (z.1, z.2.2)) <$> (simulateQ (splitWorld prims seeds pairKeys) oa).run ((∅, ∅), 0) := by
  have h := StateMap.simulateQ (stateMap_withCount _ _ _ (stateMap_routedImpl prims seeds pairKeys hinj)) oa
    ((∅ : HashCache C), 0)
  simp only [Prod.map, id, splitCache_empty] at h
  rw [h, withCount_run, runSigningWorld, StateT.run'_eq]
  simp only [Functor.map_map, zero_add]
  rfl

end Routed

/-! ## The keys of the first hit -/

/-- The oracles of `flaggedOracles` that also record the keys that the first flagged call hits. -/
def ffOracles (x : Keys3 C) (dealt : Dealt C (OracleComp (WorldSpec C))) :
    QueryImpl (LocalSpec C + TsigSpec C)
      (StateT ((TsigState C × Bool) × Finset (KeySlot C)) (OracleComp (WorldSpec C)))
  | .inl t => StateT.mk fun p => (fun a => (a, ((p.1.1, p.1.2 || hiddenHit x p.1.1.corrupt t),
      if p.1.2 then p.2 else p.2 ∪ firedBy x.2.1 x.2.2 p.1.1.corrupt (.inl t)))) <$>
      worldRoles.adversary (OracleComp.lift (OracleSpec.query t))
  | .inr q => StateT.mk fun p => (fun z => (z.1, ((z.2, p.1.2), p.2))) <$>
      (tsigOracles (fun oa => honestLift oa) dealt q).run p.1.1

theorem ffOracles_forget (x : Keys3 C) (dealt : Dealt C (OracleComp (WorldSpec C)))
    (t : (LocalSpec C + TsigSpec C).Domain) (s : TsigState C × Bool) (F : Finset (KeySlot C)) :
    (fun z => (z.1, z.2.1)) <$> (ffOracles x dealt t).run (s, F) = (flaggedOracles x dealt t).run s := by
  rcases t with t | q
  · simp [ffOracles, flaggedOracles, Functor.map_map]
  · simp [ffOracles, flaggedOracles, Functor.map_map]

/-- `flaggedAfter` with the keys of the first hit. -/
def ffAfter (A : TsigAdversary C) (x : Keys3 C) : OracleComp (WorldSpec C) ((Bool × Bool) × Finset (KeySlot C)) := do
  let value := fun p => liftFree (prfValue x.2.1 p)
  let some (.top top) ← referenceTree (fun oa => liftFree (tweakable oa)) value x.1 emptyTop .top
    | pure ((false, false), ∅)
  let dealt := dealtWith (fun oa => liftFree oa) x.1 (dealtKeys x.1 x.2.1 x.2.2) top value
  let r ← (simulateQ (ffOracles x dealt) (A ⟨dealt.top.root, dealt.parameter⟩ dealt.top)).run
    ((tsigInit, false), ∅)
  (fun w => ((w.1, r.2.1.2), r.2.2)) <$> tsigFinish dealt (r.1, r.2.1.1)

theorem ffAfter_forget (A : TsigAdversary C) (x : Keys3 C) :
    Prod.fst <$> ffAfter A x = flaggedAfter A x := by
  unfold ffAfter flaggedAfter
  rw [map_bind]
  refine bind_congr fun r => ?_
  rcases r with _ | (top | tree)
  · simp
  · simp only [map_bind, Functor.map_map]
    rw [← simulateQ_run_forget _ _ (ffOracles_forget x _) _ _ ∅, bind_map_left]
  · simp

/-- An invariant of each step holds after a simulation. -/
theorem support_simulateQ_inv {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (h : ∀ t s, Inv s → ∀ z ∈ support ((impl t).run s), Inv z.2) (oa : OracleComp spec α) (s : σ) (hs : Inv s) :
    ∀ z ∈ support ((simulateQ impl oa).run s), Inv z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    exact ih w.1 w.2 (h t s hs w hw) z hz

theorem hiddenHit_fired (x : Keys3 C) (D : Finset C.Party) (t : (LocalSpec C).Domain)
    (h : hiddenHit x D t = true) : (firedBy x.2.1 x.2.2 D (.inl t)).Nonempty := by
  rcases t with n | ((_ | ⟨s, y⟩ | ⟨k, y, m, J⟩ | _ | _ | _ | _ | _ | _ | _ | _) | z) <;>
    simp only [hiddenHit, decide_eq_true_eq, Bool.false_eq_true] at h
  · obtain ⟨T, rfl, hT⟩ := h
    exact ⟨.inl T, by simp only [firedBy, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hT, .inl (T, y), rfl, rfl⟩⟩
  · obtain ⟨p, rfl, hp⟩ := h
    exact ⟨.inr p, by simp only [firedBy, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hp, .inr (p, y, m, J), rfl, rfl⟩⟩

theorem ffOracles_inv (x : Keys3 C) (dealt : Dealt C (OracleComp (WorldSpec C)))
    (t : (LocalSpec C + TsigSpec C).Domain) (p : (TsigState C × Bool) × Finset (KeySlot C))
    (hp : p.1.2 = true → p.2.Nonempty) :
    ∀ z ∈ support ((ffOracles x dealt t).run p), z.2.1.2 = true → z.2.2.Nonempty := by
  intro z hz
  rcases t with t | q
  · simp only [ffOracles, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨a, -, rfl⟩ := hz
    intro hf
    by_cases h1 : p.1.2 = true
    · simp only [h1, ite_true]
      exact hp h1
    · simp only [h1, Bool.false_eq_true, ite_false, Bool.false_or] at hf ⊢
      exact (hiddenHit_fired x _ t hf).mono Finset.subset_union_right
  · simp only [ffOracles, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hp

set_option linter.constructorNameAsVariable false in
theorem ffAfter_support (A : TsigAdversary C) (x : Keys3 C) :
    ∀ r ∈ support (ffAfter A x), r.1.2 = true → r.2.Nonempty := by
  intro r hr
  unfold ffAfter at hr
  simp only [mem_support_bind_iff] at hr
  obtain ⟨o, -, hr⟩ := hr
  rcases o with _ | (top | tree)
  · simp at hr; subst hr; simp
  · simp only [mem_support_bind_iff, support_map, Set.mem_image] at hr
    obtain ⟨w, hw, w', -, rfl⟩ := hr
    exact support_simulateQ_inv _ (fun p => p.1.2 = true → p.2.Nonempty) (ffOracles_inv x _) _ _
      (by simp) w hw
  · simp at hr; subst hr; simp

theorem runSigningWorld_eq_withCount {α : Type} (oa : OracleComp (WorldSpec C) α) :
    runSigningWorld prims oa =
      (fun z => (z.1, z.2.2)) <$> (simulateQ (withCount (signImpl prims)) oa).run ((∅ : HashCache C), 0) := by
  rw [withCount_run, runSigningWorld, StateT.run'_eq, Functor.map_map]
  simp only [zero_add]
  rfl

theorem support_runSigningWorld {α : Type} (oa : OracleComp (WorldSpec C) α) :
    ∀ r ∈ support (runSigningWorld prims oa), r.1 ∈ support oa := by
  intro r hr
  rw [runSigningWorld_eq_withCount, support_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  refine support_simulateQ_run'_subset (n := ProbComp) (withCount (signImpl prims)) oa ((∅ : HashCache C), 0) ?_
  rw [StateT.run'_eq, support_map]
  exact ⟨z, hz, rfl⟩

/-- `flaggedRun` with the keys of the first hit. -/
def ffRun (A : TsigAdversary C) : ProbComp (Keys3 C × (((Bool × Bool) × Finset (KeySlot C)) × ℕ)) :=
  keyGen3 >>= fun x => (fun r => (x, r)) <$> runSigningWorld prims (ffAfter A x)

theorem flaggedRun_eq_ffRun (A : TsigAdversary C) :
    flaggedRun prims A = (fun z => (z.1, (z.2.1.1, z.2.2))) <$> ffRun prims A := by
  unfold flaggedRun ffRun
  rw [map_bind]
  refine bind_congr fun x => ?_
  rw [← ffAfter_forget, runSigningWorld_map, Functor.map_map, Functor.map_map]
  rfl

/-! ## The honest computations on the slots -/

/-- The state of the split world, the two caches and the count. -/
abbrev WState (C : Committee) := (HashCache C × SlotCache C) × ℕ

/-- A step on the two caches that costs one call. -/
def countStep {α : Type} (m : StateT (HashCache C × SlotCache C) ProbComp α) : StateT (WState C) ProbComp α :=
  StateT.mk fun p => (fun z => (z.1, (z.2, p.2 + 1))) <$> m.run p.1

/-- A call of the honest operators on a slot. -/
def slotC (s : Slot C) : StateT (WState C) ProbComp HashOutput := countStep (onTable (slotOracle s))

/-- A call of the honest operators on `Th`. -/
def hashC : QueryImpl HashSpec (StateT (WState C) ProbComp) := fun input =>
  countStep (onCache ((Query C →ₒ HashOutput).randomOracle (.hash input)))

/-- `F(x)` on the slots. -/
def prfC (x : Point) : StateT (WState C) ProbComp Digest := do
  let terms ← C.terms.mapM fun T => truncateHash <$> slotC (.inl (T, x))
  pure (terms.foldl (· ^^^ ·) 0)

/-- `Eval` on the slots. -/
def evalC (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) : StateT (WState C) ProbComp Digest := do
  let terms ← (C.terms.filter (· ∈ L J i)).mapM fun T => truncateHash <$> slotC (.inl (T, x))
  let masks ← (C.parties.filter fun j => j ∈ J.1 ∧ j ≠ i).mapM fun j =>
    if h : j = i then pure 0 else truncateHash <$> slotC (.inr (C.pairOf i j (Ne.symm h), x, ec, J))
  pure ((terms ++ masks).foldl (· ^^^ ·) 0)

section Slots

variable (seeds : C.Term → HashOutput) (pairKeys : C.Pair → HashOutput)

/-- The free calls of `H` and `PRG` in the split world. -/
def freeRo : QueryImpl (RoSpec C) (StateT (WState C) ProbComp) := fun t =>
  splitWorld prims seeds pairKeys (.inr (.inr t))

theorem simulateQ_split_liftFree {α : Type} (oa : OracleComp (RoSpec C) α) :
    simulateQ (splitWorld prims seeds pairKeys) (liftFree oa) = simulateQ (freeRo prims seeds pairKeys) oa := by
  refine Eq.trans ?_ ((simulateQ_free (fun t => splitWorld prims seeds pairKeys (.inl t))
    (fun t => splitWorld prims seeds pairKeys (.inr t)) (liftComp oa (LocalSpec C))).trans (simulateQ_liftComp_ro _ oa))
  congr 1
  funext t
  rcases t with t | t <;> rfl

theorem freeRo_eq (t : (RoSpec C).Domain) :
    freeRo prims seeds pairKeys t = countStep (routedLocal prims seeds pairKeys (.inr t)) := rfl

theorem freeRo_hash (input : HashInput) :
    freeRo prims seeds pairKeys (.inl (.hash input)) = hashC input := by
  have h : ¬∃ s, slotInput seeds pairKeys s = .hash input := fun ⟨s, hs⟩ => slotInput_ne_hash seeds pairKeys s input hs
  have e : routedLocal prims seeds pairKeys (.inr (.inl (.hash input))) =
      onCache ((Query C →ₒ HashOutput).randomOracle (.hash input)) := by
    simp only [routedLocal, dite_eq_right h]
  rw [freeRo_eq, e]
  rfl

theorem freeRo_slot (hinj : Function.Injective (slotInput seeds pairKeys)) (s₀ : Slot C) :
    freeRo prims seeds pairKeys (.inl (slotInput seeds pairKeys s₀)) = slotC s₀ := by
  have hex : ∃ s, slotInput seeds pairKeys s = slotInput seeds pairKeys s₀ := ⟨s₀, rfl⟩
  have hc : hex.choose = s₀ := hinj hex.choose_spec
  have e : routedLocal prims seeds pairKeys (.inr (.inl (slotInput seeds pairKeys s₀))) =
      onTable (slotOracle s₀) := by
    simp only [routedLocal, dite_eq_left hex, hc]
  rw [freeRo_eq, e]
  rfl

theorem freeRo_hashQuery (u : Query C) :
    simulateQ (freeRo prims seeds pairKeys) (hashQuery u) = freeRo prims seeds pairKeys (.inl u) :=
  (simulateQ_query _ _).trans (id_map _)

theorem freeRo_tweakable {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ (freeRo prims seeds pairKeys) (tweakable oa) = simulateQ hashC oa := by
  have h : (freeRo prims seeds pairKeys ∘ₛ fun input => hashQuery (C := C) (.hash input)) = hashC := by
    funext input
    exact (freeRo_hashQuery prims seeds pairKeys _).trans (freeRo_hash prims seeds pairKeys input)
  rw [tweakable, ← QueryImpl.simulateQ_compose, h]

theorem freeRo_prfValue (hinj : Function.Injective (slotInput seeds pairKeys)) (x : Point) :
    simulateQ (freeRo prims seeds pairKeys) (prfValue seeds x) = prfC x := by
  have hterms : ∀ T ∈ C.terms, simulateQ (freeRo prims seeds pairKeys) (prf (seeds T) x) =
      truncateHash <$> slotC (.inl (T, x)) := fun T _ => by
    simp only [prf, simulateQ_map]
    exact congrArg _ ((freeRo_hashQuery prims seeds pairKeys _).trans
      (freeRo_slot prims seeds pairKeys hinj (.inl (T, x))))
  simp only [prfValue, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, prfC]
  rw [mapM_congr_mem hterms]

theorem freeRo_eval (hinj : Function.Injective (slotInput seeds pairKeys)) (parameter : PublicParameter)
    (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    simulateQ (freeRo prims seeds pairKeys) (eval (dealtKeys parameter seeds pairKeys i) i J x ec) =
      evalC i J x ec := by
  have hterms : ∀ T ∈ C.terms.filter (· ∈ L J i),
      simulateQ (freeRo prims seeds pairKeys) (prf ((dealtKeys parameter seeds pairKeys i).seed T) x) =
      truncateHash <$> slotC (.inl (T, x)) := fun T hT => by
    rw [List.mem_filter] at hT
    simp only [prf, simulateQ_map, dealtKeys, ite_eq_left (mem_holders_of_mem_L (of_decide_eq_true hT.2))]
    exact congrArg _ ((freeRo_hashQuery prims seeds pairKeys _).trans
      (freeRo_slot prims seeds pairKeys hinj (.inl (T, x))))
  have hmasks : ∀ j ∈ C.parties.filter (fun j => j ∈ J.1 ∧ j ≠ i),
      simulateQ (freeRo prims seeds pairKeys)
        (truncateHash <$> hashQuery (.mask ((dealtKeys parameter seeds pairKeys i).pairKey j) x ec J)) =
      (if h : j = i then pure 0 else truncateHash <$> slotC (.inr (C.pairOf i j (Ne.symm h), x, ec, J))) :=
    fun j hj => by
    rw [List.mem_filter] at hj
    have hji : j ≠ i := (of_decide_eq_true hj.2).2
    rw [dite_eq_right hji, simulateQ_map]
    simp only [dealtKeys, dite_eq_right hji]
    exact congrArg _ ((freeRo_hashQuery prims seeds pairKeys _).trans
      (freeRo_slot prims seeds pairKeys hinj (.inr (C.pairOf i j (Ne.symm hji), x, ec, J))))
  simp only [eval, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, evalC]
  rw [mapM_congr_mem hterms, mapM_congr_mem hmasks]

end Slots

/-! ## The honest computations under a monad map -/

section Hom

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (h : m →ᵐ n)

/-- A dealt key under a monad map. -/
def Dealt.hmap (dealt : Dealt C m) : Dealt C n :=
  ⟨dealt.keys, dealt.parameter, dealt.top, fun x => h (dealt.value x), fun i J x ec => h (dealt.part i J x ec),
    fun b => h (dealt.bottom b)⟩

theorem hom_bottomOnce (dealt : Dealt C m) (b : Fin (2 ^ layerHeight)) (s : TsigState C) :
    h ((bottomOnce dealt b).run s) = (bottomOnce (Dealt.hmap h dealt) b).run s := by
  simp only [bottomOnce, StateT.run_bind, StateT.run_get, pure_bind]
  cases s.trees b <;> simp [Dealt.hmap]

set_option backward.isDefEq.respectTransparency false in
theorem hom_tsigOracles (lift : ∀ {α : Type}, OracleComp (RoSpec C) α → m α) (dealt : Dealt C m)
    (q : (TsigSpec C).Domain) (s : TsigState C) :
    h ((tsigOracles lift dealt q).run s) = (tsigOracles (fun oa => h (lift oa)) (Dealt.hmap h dealt) q).run s := by
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · simp only [tsigOracles, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> simp [Dealt.hmap]
  · simp only [tsigOracles, StateT.run_bind, MonadHom.mmap_bind, hom_bottomOnce]
    congr 1; funext ⟨o, st⟩
    rcases o with _ | tree
    · simp
    · simp [Dealt.hmap]
  · simp only [tsigOracles, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> simp [Dealt.hmap]
  · simp only [tsigOracles, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp
    · simp only [StateT.run_bind, MonadHom.mmap_bind, hom_bottomOnce]
      congr 1; funext ⟨o, st⟩
      rcases o with _ | tree
      · simp
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, MonadHom.mmap_bind,
          bind_assoc, pure_bind]
        congr 1; funext own
        have key := hom_signRound2With h lift (fun x => dealt.part i J x message) dealt.parameter J
          (tree.commitment e) e message (Function.update parts i own)
        refine congrArg₂ (fun a b => a >>= b) key (funext fun r => ?_)
        rcases r with _ | values
        · simp
        · simp

end Hom

/-! ## The dealt keys on the slots -/

/-- The calls of `H` and `PRG` without slots. -/
def roC : QueryImpl (RoSpec C) (StateT (WState C) ProbComp) := fun t =>
  countStep (onCache (signingLocalAnswer prims (.inr t)))

/-- The honest computations without slots. They only run computations of `Th`. -/
abbrev liftC {α : Type} (oa : OracleComp (RoSpec C) α) : StateT (WState C) ProbComp α := simulateQ (roC prims) oa

theorem roC_tweakable {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ (roC prims) (tweakable oa) = simulateQ (hashC (C := C)) oa := by
  have h : (roC prims ∘ₛ fun input => hashQuery (C := C) (.hash input)) = hashC := by
    funext input
    exact (simulateQ_query _ _).trans (id_map _)
  rw [tweakable, ← QueryImpl.simulateQ_compose, h]

/-- `KeyGen` on the slots. Only the keys of the corrupt operators depend on the values of the keys. -/
def dealtC (keys : C.Party → Keys C) (P : PublicParameter) (top : TopTree) : Dealt C (StateT (WState C) ProbComp) :=
  ⟨keys, P, top, prfC, fun i J x ec => evalC i J x ec, fun b => (fun | some (.bottom tree) => some tree | _ => none) <$>
    referenceTree (fun oa => simulateQ hashC oa) prfC P top (.bottom b)⟩

theorem referenceTree_congr {m : Type → Type} [Monad m] (lift₁ lift₂ : ∀ {α : Type}, OracleComp HashSpec α → m α)
    (F₁ F₂ : Point → m Digest) (hl : ∀ {α : Type} (oa : OracleComp HashSpec α), lift₁ oa = lift₂ oa)
    (hF : ∀ x, F₁ x = F₂ x) (P : PublicParameter) (top : TopTree) (tree : Tree) :
    referenceTree lift₁ F₁ P top tree = referenceTree lift₂ F₂ P top tree := by
  have e1 : @lift₁ = @lift₂ := by funext α oa; exact hl oa
  have e2 : F₁ = F₂ := funext hF
  rw [e1, e2]

section Dealt

variable (seeds : C.Term → HashOutput) (pairKeys : C.Pair → HashOutput)

theorem split_referenceTree (hinj : Function.Injective (slotInput seeds pairKeys)) (P : PublicParameter)
    (top : TopTree) (tree : Tree) :
    simulateQ (splitWorld prims seeds pairKeys)
        (referenceTree (fun oa => liftFree (tweakable oa)) (fun p => liftFree (prfValue seeds p)) P top tree) =
      referenceTree (m := StateT (WState C) ProbComp) (fun oa => simulateQ (hashC (C := C)) oa) prfC P top tree := by
  have h := hom_referenceTree (simulateQ' (splitWorld prims seeds pairKeys)) (fun oa => liftFree (tweakable oa))
    (fun p => liftFree (prfValue seeds p)) P top tree
  refine h.trans (referenceTree_congr _ _ _ _ (fun oa => ?_) (fun x => ?_) P top tree)
  · exact (simulateQ_split_liftFree prims seeds pairKeys _).trans (freeRo_tweakable prims seeds pairKeys oa)
  · exact (simulateQ_split_liftFree prims seeds pairKeys _).trans (freeRo_prfValue prims seeds pairKeys hinj x)

set_option maxRecDepth 100000 in
theorem hmap_dealtWith (hinj : Function.Injective (slotInput seeds pairKeys)) (P : PublicParameter) (top : TopTree) :
    Dealt.hmap (simulateQ' (splitWorld prims seeds pairKeys))
        (dealtWith (fun oa => liftFree oa) P (dealtKeys P seeds pairKeys) top (fun p => liftFree (prfValue seeds p))) =
      dealtC (dealtKeys P seeds pairKeys) P top := by
  have hv : ∀ x, simulateQ (splitWorld prims seeds pairKeys) (liftFree (prfValue seeds x)) = prfC x := fun x =>
    (simulateQ_split_liftFree prims seeds pairKeys _).trans (freeRo_prfValue prims seeds pairKeys hinj x)
  have hp : ∀ i J x ec, simulateQ (splitWorld prims seeds pairKeys)
      (liftFree (eval (dealtKeys P seeds pairKeys i) i J x ec)) = evalC i J x ec := fun i J x ec =>
    (simulateQ_split_liftFree prims seeds pairKeys _).trans (freeRo_eval prims seeds pairKeys hinj P i J x ec)
  have hb : ∀ b, simulateQ (splitWorld prims seeds pairKeys)
      ((fun | some (.bottom tree) => some tree | _ => none) <$>
        referenceTree (fun oa => liftFree (tweakable oa)) (fun p => liftFree (prfValue seeds p)) P top (.bottom b)) =
      (fun | some (.bottom tree) => some tree | _ => none) <$>
        referenceTree (m := StateT (WState C) ProbComp) (fun oa => simulateQ (hashC (C := C)) oa) prfC P top
          (.bottom b) := fun b =>
    (hom_map (simulateQ' (splitWorld prims seeds pairKeys)) _ _).trans
      (congrArg _ (split_referenceTree prims seeds pairKeys hinj P top _))
  simp only [Dealt.hmap, dealtC, dealtWith, Dealt.mk.injEq, true_and]
  exact ⟨funext hv, funext fun i => funext fun J => funext fun x => funext fun ec => hp i J x ec, funext hb⟩

theorem tsigOracles_lift_congr {m : Type → Type} [Monad m] (lift₁ lift₂ : ∀ {α : Type}, OracleComp (RoSpec C) α → m α)
    (dealt : Dealt C m)
    (h : ∀ P c e msg ρ, lift₁ (signCodeword (C := C) P c e msg ρ) = lift₂ (signCodeword (C := C) P c e msg ρ))
    (q : (TsigSpec C).Domain) : tsigOracles lift₁ dealt q = tsigOracles lift₂ dealt q := by
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · rfl
  · rfl
  · rfl
  · simp only [tsigOracles, signRound2With, h]

theorem split_tsigOracles (hinj : Function.Injective (slotInput seeds pairKeys)) (P : PublicParameter)
    (top : TopTree) (q : (TsigSpec C).Domain) (s : TsigState C) :
    simulateQ (splitWorld prims seeds pairKeys) ((tsigOracles (fun oa => honestLift oa)
        (dealtWith (fun oa => liftFree oa) P (dealtKeys P seeds pairKeys) top (fun p => liftFree (prfValue seeds p)))
          q).run s) =
      (tsigOracles (fun oa => liftC prims oa) (dealtC (dealtKeys P seeds pairKeys) P top) q).run s := by
  have h := hom_tsigOracles (simulateQ' (splitWorld prims seeds pairKeys)) (fun oa => honestLift oa)
    (dealtWith (fun oa => liftFree oa) P (dealtKeys P seeds pairKeys) top (fun p => liftFree (prfValue seeds p))) q s
  refine h.trans ?_
  rw [hmap_dealtWith prims seeds pairKeys hinj P top]
  refine congrArg (fun I => StateT.run I s) (tsigOracles_lift_congr _ _ _ (fun P c e msg ρ => ?_) q)
  exact ((simulateQ_split_liftFree prims seeds pairKeys _).trans (freeRo_tweakable prims seeds pairKeys _)).trans
    (roC_tweakable prims _).symm

theorem simulateQ_liftComp_sim {σ α : Type} (I : QueryImpl (SimulatorSpec C) (StateT σ ProbComp))
    (oa : OracleComp (LocalSpec C) α) :
    simulateQ I (liftComp oa (SimulatorSpec C)) =
      simulateQ ((fun t => I (.inl t)) : QueryImpl (LocalSpec C) (StateT σ ProbComp)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => rw [liftComp_pure, simulateQ_pure, simulateQ_pure]
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, simulateQ_bind]
    simp only [ih]
    congr 1
    rw [liftComp_query]
    rcases t with t | t | t <;>
    exact ((simulateQ_query _ _).trans (id_map _)).trans ((simulateQ_query _ _).trans (id_map _)).symm

theorem simulateQ_adversary_split {σ α : Type} (W : QueryImpl (WorldSpec C) (StateT σ ProbComp))
    (oa : OracleComp (LocalSpec C) α) :
    simulateQ W (worldRoles.adversary oa) =
      simulateQ ((fun t => W (.inl (.inl t))) : QueryImpl (LocalSpec C) (StateT σ ProbComp)) oa := by
  refine Eq.trans ?_ ((simulateQ_counted (fun t => W (.inl t)) (fun t => W (.inr t))
    (liftComp oa (SimulatorSpec C))).trans (simulateQ_liftComp_sim _ oa))
  congr 1; funext t; rcases t with t | t <;> rfl

theorem simulateQ_adversary_query {σ : Type} (W : QueryImpl (WorldSpec C) (StateT σ ProbComp))
    (t : (LocalSpec C).Domain) :
    simulateQ W (worldRoles.adversary (OracleComp.lift (OracleSpec.query t))) = W (.inl (.inl t)) := by
  rw [simulateQ_adversary_split]
  exact (simulateQ_query _ _).trans (id_map _)

end Dealt

/-! ## The fused game -/

/-- The state of the fused game: the game state, the flag, the first hit keys, and the world. -/
abbrev GState (C : Committee) := ((TsigState C × Bool) × Finset (KeySlot C)) × WState C

/-- `KeyGen` of the game for the keys `x` and the top tree `top`. -/
abbrev dealtOf (x : Keys3 C) (top : TopTree) : Dealt C (OracleComp (WorldSpec C)) :=
  dealtWith (fun oa => liftFree oa) x.1 (dealtKeys x.1 x.2.1 x.2.2) top (fun p => liftFree (prfValue x.2.1 p))

/-- The oracles of the forger with the world on split caches. -/
def fusedImpl (x : Keys3 C) (top : TopTree) :
    QueryImpl (LocalSpec C + TsigSpec C) (StateT (GState C) ProbComp)
  | .inl t => StateT.mk fun p => (fun z => (z.1, (((p.1.1.1, p.1.1.2 || hiddenHit x p.1.1.1.corrupt t),
      if p.1.1.2 then p.1.2 else p.1.2 ∪ firedBy x.2.1 x.2.2 p.1.1.1.corrupt (.inl t)), z.2))) <$>
      (splitWorld prims x.2.1 x.2.2 (.inl (.inl t))).run p.2
  | .inr q => StateT.mk fun p => (fun z => (z.1.1, (((z.1.2, p.1.1.2), p.1.2), z.2))) <$>
      ((tsigOracles (fun oa => liftC prims oa) (dealtC (dealtKeys x.1 x.2.1 x.2.2) x.1 top) q).run p.1.1.1).run p.2

theorem fused_step (x : Keys3 C) (hinj : Function.Injective (slotInput x.2.1 x.2.2)) (top : TopTree)
    (t : (LocalSpec C + TsigSpec C).Domain) (s : (TsigState C × Bool) × Finset (KeySlot C)) (c : WState C) :
    (simulateQ (splitWorld prims x.2.1 x.2.2) ((ffOracles x (dealtOf x top) t).run s)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (fusedImpl prims x top t).run (s, c) := by
  rcases t with t | q
  · simp only [ffOracles, fusedImpl, StateT.run_mk, simulateQ_map, StateT.run_map, Functor.map_map]
    erw [simulateQ_adversary_query]
    rfl
  · simp only [ffOracles, fusedImpl, StateT.run_mk, simulateQ_map, StateT.run_map, Functor.map_map]
    rw [split_tsigOracles prims x.2.1 x.2.2 hinj x.1 top q s.1.1]

theorem fused_run (x : Keys3 C) (hinj : Function.Injective (slotInput x.2.1 x.2.2)) (top : TopTree) {α : Type}
    (oa : OracleComp (LocalSpec C + TsigSpec C) α) (s : (TsigState C × Bool) × Finset (KeySlot C)) (c : WState C) :
    (simulateQ (splitWorld prims x.2.1 x.2.2) ((simulateQ (ffOracles x (dealtOf x top)) oa).run s)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (fusedImpl prims x top) oa).run (s, c) :=
  simulateQ_fused _ _ _ (fused_step prims x hinj top) oa s c

/-! ## The fused game for another value of one key -/

/-- The keys `x` with the key `σ` set to `k`. -/
def xk (x : Keys3 C) (σ : KeySlot C) (k : HashOutput) : Keys3 C := (x.1, updSeeds σ k x.2.1, updPairs σ k x.2.2)

/-- The forger hits the key `σ` with the value `k`. -/
def HitT (σ : KeySlot C) (t : (LocalSpec C + TsigSpec C).Domain) (k : HashOutput) : Prop :=
  ∃ u, t = .inl (.inr (.inl u)) ∧ HitQuery σ u k

/-- `corrupt i` is accepted and reveals the key `σ`. -/
def RevealsT (σ : KeySlot C) (st : TsigState C) (t : (LocalSpec C + TsigSpec C).Domain) : Prop :=
  ∃ i, t = .inr (.corrupt i) ∧ ¬(C.t - 1 < (insert i st.corrupt).card) ∧ Revealed (insert i st.corrupt) σ

theorem hiddenHit_eq (x : Keys3 C) (D : Finset C.Party) (t : (LocalSpec C).Domain) :
    hiddenHit x D t = decide (firedBy x.2.1 x.2.2 D (.inl t)).Nonempty := by
  refine Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (hiddenHit_fired x D t h), fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := of_decide_eq_true h
  rcases t with n | u | y
  · simp [firedBy] at hσ
  swap
  · simp [firedBy] at hσ
  simp only [firedBy, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  obtain ⟨hr, s, rfl, hs⟩ := hσ
  subst hs
  rcases s with ⟨T, y⟩ | ⟨p, y, m, J⟩
  · simp only [hiddenHit, slotInput, decide_eq_true_eq]
    exact ⟨T, rfl, hr⟩
  · simp only [hiddenHit, slotInput, decide_eq_true_eq]
    exact ⟨p, rfl, hr⟩

theorem slot_iff_upd (seeds : C.Term → HashOutput) (pairKeys : C.Pair → HashOutput) (σ : KeySlot C)
    (u : Query C) {k k' : HashOutput} (hk : ¬HitQuery σ u k) (s : Slot C)
    (hs : slotInput (updSeeds σ k seeds) (updPairs σ k pairKeys) s = u) :
    slotKey s ≠ σ ∧ slotInput (updSeeds σ k' seeds) (updPairs σ k' pairKeys) s = u := by
  have hne : slotKey s ≠ σ := fun h => hk ((exists_slot_iff_hitQuery seeds pairKeys σ u k).mp ⟨s, h, hs⟩)
  refine ⟨hne, ?_⟩
  rw [slotInput_upd_of_ne seeds pairKeys hne] at hs ⊢
  exact hs

set_option backward.isDefEq.respectTransparency false in
theorem routedLocal_upd (x : Keys3 C) (σ : KeySlot C) {k k' : HashOutput}
    (hinj : Function.Injective (slotInput (xk x σ k).2.1 (xk x σ k).2.2))
    (hinj' : Function.Injective (slotInput (xk x σ k').2.1 (xk x σ k').2.2))
    (t : (LocalSpec C).Domain) (hk : ¬HitT σ (.inl t) k) (hk' : ¬HitT σ (.inl t) k') :
    routedLocal prims (xk x σ k).2.1 (xk x σ k).2.2 t = routedLocal prims (xk x σ k').2.1 (xk x σ k').2.2 t := by
  rcases t with n | u | y
  · rfl
  · have hu : ¬HitQuery σ u k := fun h => hk ⟨u, rfl, h⟩
    have hu' : ¬HitQuery σ u k' := fun h => hk' ⟨u, rfl, h⟩
    simp only [routedLocal, xk]
    by_cases h₁ : ∃ s, slotInput (updSeeds σ k x.2.1) (updPairs σ k x.2.2) s = u
    · obtain ⟨s, hs⟩ := h₁
      obtain ⟨-, hs'⟩ := slot_iff_upd x.2.1 x.2.2 σ u hu (k' := k') s hs
      have e₁ : ∃ s, slotInput (updSeeds σ k x.2.1) (updPairs σ k x.2.2) s = u := ⟨s, hs⟩
      have e₂ : ∃ s, slotInput (updSeeds σ k' x.2.1) (updPairs σ k' x.2.2) s = u := ⟨s, hs'⟩
      rw [dite_eq_left e₁, dite_eq_left e₂, hinj (e₁.choose_spec.trans hs.symm), hinj' (e₂.choose_spec.trans hs'.symm)]
    · have h₂ : ¬∃ s, slotInput (updSeeds σ k' x.2.1) (updPairs σ k' x.2.2) s = u := fun ⟨s, hs⟩ =>
        h₁ ⟨s, (slot_iff_upd x.2.1 x.2.2 σ u hu' (k' := k) s hs).2⟩
      rw [dite_eq_right h₁, dite_eq_right h₂]
  · rfl

theorem not_hit_of_not_hitT {σ : KeySlot C} {t : (LocalSpec C).Domain} {k : HashOutput} (h : ¬HitT σ (.inl t) k) :
    ¬Hit σ (.inl t) k := fun ⟨u, hu, hq⟩ => h ⟨u, by cases hu; rfl, hq⟩

theorem fusedImpl_upd_eq (x : Keys3 C) (σ : KeySlot C) (top : TopTree) {k k' : HashOutput}
    (hinj : Function.Injective (slotInput (xk x σ k).2.1 (xk x σ k).2.2))
    (hinj' : Function.Injective (slotInput (xk x σ k').2.1 (xk x σ k').2.2))
    (t : (LocalSpec C + TsigSpec C).Domain) (p : GState C) (hrev : ¬RevealsT σ p.1.1.1 t)
    (hk : ¬HitT σ t k) (hk' : ¬HitT σ t k') :
    (fusedImpl prims (xk x σ k) top t).run p = (fusedImpl prims (xk x σ k') top t).run p := by
  rcases t with t | q
  · have hw : splitWorld prims (xk x σ k).2.1 (xk x σ k).2.2 (.inl (.inl t)) =
        splitWorld prims (xk x σ k').2.1 (xk x σ k').2.2 (.inl (.inl t)) := by
      change withCount (routedImpl prims _ _) (.inl (.inl t)) = withCount (routedImpl prims _ _) (.inl (.inl t))
      unfold withCount
      rw [show routedImpl prims (xk x σ k).2.1 (xk x σ k).2.2 (.inl (.inl t)) =
          routedLocal prims (xk x σ k).2.1 (xk x σ k).2.2 t from rfl,
        show routedImpl prims (xk x σ k').2.1 (xk x σ k').2.2 (.inl (.inl t)) =
          routedLocal prims (xk x σ k').2.1 (xk x σ k').2.2 t from rfl,
        routedLocal_upd prims x σ hinj hinj' t hk hk']
    have hf := firedBy_upd x.2.1 x.2.2 σ p.1.1.1.corrupt (.inl t) (not_hit_of_not_hitT hk)
      (not_hit_of_not_hitT hk')
    simp only [fusedImpl, StateT.run_mk, hiddenHit_eq, hw]
    simp only [xk] at hf ⊢
    simp only [hf]
    rfl
  · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
    · simp only [fusedImpl, StateT.run_mk, tsigOracles, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs with h
      · rfl
      · have hi : ¬Revealed {i} σ := fun hi => hrev ⟨i, rfl, h, revealed_mono (by simp) hi⟩
        simp only [xk, dealtC]
        rw [dealtKeys_upd x.2.1 x.2.2 σ x.1 i hi, dealtKeys_upd x.2.1 x.2.2 σ x.1 i hi]
    · rfl
    · rfl
    · rfl

/-! ## Monotone parts of the state -/

theorem bottomOnce_corrupt (dealt : Dealt C (StateT (WState C) ProbComp))
    (b : Fin (2 ^ layerHeight)) (st : TsigState C) (c : WState C)
    (z : (Option BottomTree × TsigState C) × WState C)
    (hz : z ∈ support (((bottomOnce dealt b).run st).run c)) :
    z.1.2.corrupt = st.corrupt := by
  simp only [bottomOnce, StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases ht : st.trees b <;>
    simp [ht, StateT.run_bind, StateT.run_monadLift, monadLift_self] at hz
  · obtain ⟨value, cache, slots, count, _, rfl⟩ := hz
    rfl
  · subst z
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem tsigOracles_corrupt_cases (lift : ∀ {α : Type}, OracleComp (RoSpec C) α → StateT (WState C) ProbComp α)
    (dealt : Dealt C (StateT (WState C) ProbComp)) (q : (TsigSpec C).Domain) (st : TsigState C) (c : WState C) :
    ∀ z ∈ support (((tsigOracles lift dealt q).run st).run c), z.1.2.corrupt = st.corrupt ∨ ∃ i, q = .corrupt i ∧ ¬(C.t - 1 < (insert i st.corrupt).card) ∧
        z.1.2.corrupt = insert i st.corrupt := by
  intro z hz
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · simp only [tsigOracles, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp at hz; subst hz; exact Or.inl rfl
    · simp at hz; subst hz; exact Or.inr ⟨i, rfl, ‹_›, rfl⟩
  · simp only [tsigOracles, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hc := bottomOnce_corrupt dealt b st c w hw
    rcases w with ⟨_ | tree, c'⟩
    · simp at hz; subst hz; exact Or.inl hc
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
        mem_support_bind_iff, StateT.run_pure] at hz
      obtain ⟨w, -, hz⟩ := hz
      simp at hz; subst hz; exact Or.inl hc
  · simp only [tsigOracles, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp at hz; subst hz; exact Or.inl rfl
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self, pure_bind,
        mem_support_bind_iff, StateT.run_map, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨a, -, hw⟩ := hw
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact Or.inl rfl
  · simp only [tsigOracles, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp at hz; subst hz; exact Or.inl rfl
    · simp only [StateT.run_bind,
        mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      have hc := bottomOnce_corrupt dealt (treeOf e) st c w hw
      rcases w with ⟨_ | tree, c'⟩
      · simp at hz; subst hz; exact Or.inl hc
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
          mem_support_bind_iff] at hz
        obtain ⟨w, -, w', -, hz⟩ := hz
        rcases w' with ⟨_ | values, c''⟩
        · simp at hz; subst hz; exact Or.inl hc
        · simp at hz; subst hz; exact Or.inl hc

/-! ## The steps of the fused game -/

/-- The cost of a call of the forger that can hit a key. -/
def roCost : (LocalSpec C + TsigSpec C).Domain → ℕ
  | .inl (.inr (.inl _)) => 1
  | _ => 0

section Steps

variable (x : Keys3 C) (top : TopTree)

/-- A step either keeps the corrupt operators or accepts one more. It adds to the first hit keys
only keys that its call hits while they are not revealed and the flag is down. -/
theorem fused_cases (t : (LocalSpec C + TsigSpec C).Domain) (p : GState C) :
    ∀ z ∈ support ((fusedImpl prims x top t).run p),
      (z.2.1.1.1.corrupt = p.1.1.1.corrupt ∨ ∃ i, t = .inr (.corrupt i) ∧
        ¬(C.t - 1 < (insert i p.1.1.1.corrupt).card) ∧ z.2.1.1.1.corrupt = insert i p.1.1.1.corrupt) ∧
      (∀ σ, σ ∈ z.2.1.2 → σ ∈ p.1.2 ∨ (¬Revealed p.1.1.1.corrupt σ ∧
        ∃ u, t = .inl (.inr (.inl u)) ∧ ∃ s, slotKey s = σ ∧ slotInput x.2.1 x.2.2 s = u)) := by
  intro z hz
  rcases t with t | q
  · simp only [fusedImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    refine ⟨Or.inl rfl, fun σ hσ => ?_⟩
    split_ifs at hσ
    · exact Or.inl hσ
    · rcases Finset.mem_union.mp hσ with h | h
      · exact Or.inl h
      · right
        rcases t with n | u | y
        · simp [firedBy] at h
        · simp only [firedBy, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact ⟨h.1, u, rfl, h.2⟩
        · simp [firedBy] at h
  · simp only [fusedImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨?_, fun σ hσ => Or.inl hσ⟩
    rcases tsigOracles_corrupt_cases _ _ q _ _ w hw with h | ⟨i, rfl, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, rfl, h1, h2⟩

/-- After the flag, the first hit keys stay. -/
theorem fused_frozen (t : (LocalSpec C + TsigSpec C).Domain) (p : GState C) (hp : p.1.1.2 = true) :
    ∀ z ∈ support ((fusedImpl prims x top t).run p), z.2.1.1.2 = true ∧ z.2.1.2 = p.1.2 := by
  intro z hz
  rcases t with t | q
  · simp only [fusedImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    simp [hp]
  · simp only [fusedImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact ⟨hp, rfl⟩

/-- A key that is revealed and not a first hit stays so. -/
theorem fused_revealed_stays (σ : KeySlot C) (t : (LocalSpec C + TsigSpec C).Domain) (p : GState C)
    (hr : Revealed p.1.1.1.corrupt σ) (hσ : σ ∉ p.1.2) :
    ∀ z ∈ support ((fusedImpl prims x top t).run p), Revealed z.2.1.1.1.corrupt σ ∧ σ ∉ z.2.1.2 := by
  intro z hz
  obtain ⟨h1, h2⟩ := fused_cases prims x top t p z hz
  refine ⟨?_, fun h => ?_⟩
  · rcases h1 with h | ⟨i, -, -, h⟩
    · rw [h]; exact hr
    · rw [h]; exact revealed_mono (Finset.subset_insert _ _) hr
  · rcases h2 σ h with h | ⟨h, -⟩
    · exact hσ h
    · exact h hr

/-- A step that reveals `σ` leaves it out of the first hit keys for good. -/
theorem fused_reveals (σ : KeySlot C) (t : (LocalSpec C + TsigSpec C).Domain) (p : GState C)
    (hrev : RevealsT σ p.1.1.1 t) (hσ : σ ∉ p.1.2) :
    ∀ z ∈ support ((fusedImpl prims x top t).run p), Revealed z.2.1.1.1.corrupt σ ∧ σ ∉ z.2.1.2 := by
  intro z hz
  obtain ⟨i, rfl, hacc, hi⟩ := hrev
  obtain ⟨h1, h2⟩ := fused_cases prims x top _ p z hz
  have hc : z.2.1.1.1.corrupt = insert i p.1.1.1.corrupt := by
    simp only [fusedImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    simp only [tsigOracles, StateT.run_bind, StateT.run_get, pure_bind, ite_eq_right hacc] at hw
    simp at hw
    subst hw
    rfl
  refine ⟨hc ▸ hi, fun h => ?_⟩
  rcases h2 σ h with h | ⟨-, u, hu, -⟩
  · exact hσ h
  · cases hu

/-- A step that does not hit `σ` and does not reveal it keeps it hidden and out of the first hit keys. -/
theorem fused_miss (σ : KeySlot C) (t : (LocalSpec C + TsigSpec C).Domain) (p : GState C)
    (hD : ¬Revealed p.1.1.1.corrupt σ) (hσ : σ ∉ p.1.2) (hrev : ¬RevealsT σ p.1.1.1 t)
    (hk : ∀ u, t = .inl (.inr (.inl u)) → ¬∃ s, slotKey s = σ ∧ slotInput x.2.1 x.2.2 s = u) :
    ∀ z ∈ support ((fusedImpl prims x top t).run p), ¬Revealed z.2.1.1.1.corrupt σ ∧ σ ∉ z.2.1.2 := by
  intro z hz
  obtain ⟨h1, h2⟩ := fused_cases prims x top t p z hz
  refine ⟨?_, fun h => ?_⟩
  · rcases h1 with h | ⟨i, rfl, hacc, h⟩
    · rw [h]; exact hD
    · rw [h]; exact fun hi => hrev ⟨i, rfl, hacc, hi⟩
  · rcases h2 σ h with h | ⟨-, u, rfl, hs⟩
    · exact hσ h
    · exact hk u rfl hs

/-- A revealed key or a raised flag keeps `σ` out of the first hit keys. -/
theorem fused_ff_zero (σ : KeySlot C) {α : Type} (oa : OracleComp (LocalSpec C + TsigSpec C) α) (p : GState C)
    (h : Revealed p.1.1.1.corrupt σ ∨ p.1.1.2 = true) (hσ : σ ∉ p.1.2) :
    Pr{let z ← (simulateQ (fusedImpl prims x top) oa).run p}[σ ∈ z.2.1.2] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
  have := support_simulateQ_inv _ (fun s : GState C => (Revealed s.1.1.1.corrupt σ ∨ s.1.1.2 = true) ∧ σ ∉ s.1.2)
    (fun t s hs w hw => ?_) oa p ⟨h, hσ⟩ z hz
  · exact this.2
  · rcases hs.1 with hr | hf
    · obtain ⟨h1, h2⟩ := fused_revealed_stays prims x top σ t s hr hs.2 w hw
      exact ⟨Or.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := fused_frozen prims x top t s hf w hw
      exact ⟨Or.inr h1, h2 ▸ hs.2⟩

end Steps

/-! ## The sum over the values of one key -/

theorem hitT_iff (x : Keys3 C) (σ : KeySlot C) (k : HashOutput) (u : Query C) :
    (∃ s, slotKey s = σ ∧ slotInput (xk x σ k).2.1 (xk x σ k).2.2 s = u) ↔ HitQuery σ u k :=
  exists_slot_iff_hitQuery x.2.1 x.2.2 σ u k

/-! ## The calls of the dealer before the forger -/

/-! ## `ffAfter` in the split world -/

/-- The top tree of the dealer on the slots. -/
abbrev dealerSlot (P : PublicParameter) : ProbComp (Option TreeOutput × WState C) :=
  (referenceTree (m := StateT (WState C) ProbComp) (fun oa => simulateQ (hashC (C := C)) oa) prfC P emptyTop .top).run
    ((∅, ∅), 0)

/-- The run after the dealer, with the forger in the fused game. -/
def restOf (A : TsigAdversary C) (x : Keys3 C) :
    Option TreeOutput × WState C → ProbComp (((Bool × Bool) × Finset (KeySlot C)) × WState C)
  | (some (.top top), s) => (simulateQ (fusedImpl prims x top) (A ⟨top.root, x.1⟩ top)).run (((tsigInit, false), ∅), s) >>=
      fun z => (fun v => (((v.1.1, z.2.1.1.2), z.2.1.2), v.2)) <$>
        (simulateQ (splitWorld prims x.2.1 x.2.2) (tsigFinish (dealtOf x top) (z.1, z.2.1.1.1))).run z.2.2
  | (_, s) => pure (((false, false), ∅), s)

theorem split_ffAfter (A : TsigAdversary C) (x : Keys3 C) (hinj : Function.Injective (slotInput x.2.1 x.2.2)) :
    (simulateQ (splitWorld prims x.2.1 x.2.2) (ffAfter A x)).run ((∅, ∅), 0) =
      dealerSlot (C := C) x.1 >>= restOf prims A x := by
  unfold ffAfter
  rw [simulateQ_bind, StateT.run_bind, split_referenceTree prims x.2.1 x.2.2 hinj]
  refine bind_congr fun os => ?_
  rcases os with ⟨_ | (top | tree), s⟩
  · rfl
  · simp only [restOf, simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map]
    rw [fused_run prims x hinj top, bind_map_left]
    rfl
  · rfl

theorem probEvent_bind_le_of_imp {α β : Type} (m : ProbComp α) (g : α → ProbComp β) (E : β → Prop) (E' : α → Prop)
    (h : ∀ a ∈ support m, ∀ b ∈ support (g a), E b → E' a) : Pr{let z ← m >>= g}[E z] ≤ Pr{let z ← m}[E' z] := by
  classical
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support m
  · by_cases hE : E' a
    · rw [ite_eq_left hE]
      exact mul_le_of_le_one_right' (prEvent_le_one _)
    · rw [ite_eq_right hE, prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hb' => hE (h a ha b hb hb'), mul_zero]
  · rw [prEvent_eq_zero_of_not_mem_support _ ha, zero_mul]
    exact zero_le

theorem not_revealed_empty (σ : KeySlot C) : ¬Revealed (∅ : Finset C.Party) σ := by
  rcases σ with T | p <;> simp [Revealed]

end SeedHitProof

end ThresholdLeanXmssSecurity

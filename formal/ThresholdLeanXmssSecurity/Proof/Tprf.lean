import ThresholdLeanXmssSecurity.Proof.Execution
import ThresholdLeanXmssSecurity.Proof.Lemmas
import VCVio.ProgramLogic.Relational.SimulateQ

/-!
# The threshold PRF

The helpers of the threshold PRF of PRAWNS in the random-oracle model of
`ThresholdLeanXmss/Scheme.lean`, which the signing proofs use.

* `XorDigest` and `toXor` read a digest as an element of an additive group.
* The slots split the cache of `H` into the slots of the keys and the other inputs
  (`splitCache`, `slotOracle`). A key is `Revealed` when the adversary may read its slot.
* `StateMap` moves a computation between a cache and its split form.
* A collision of two seeds or two pair keys counts once.
-/

open OracleComp OracleSpec HashSig LeanXmss ENNReal Finset

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ThresholdLeanXmssSecurity

open ThresholdLeanXmss

/-! ## Correctness -/

namespace TprfCorrectnessProof

variable {C : Committee}

/-- `Digest` with `^^^` as the addition, so that a fold of `^^^` is a sum. -/
def XorDigest := Digest

instance : Zero XorDigest := ⟨(0 : Digest)⟩

instance : Add XorDigest := ⟨fun a b => BitVec.xor a b⟩

instance : Neg XorDigest := ⟨id⟩

instance : AddCommGroup XorDigest where
  add_assoc a b c := BitVec.xor_assoc a b c
  zero_add a := BitVec.zero_xor (x := a)
  add_zero a := BitVec.xor_zero (x := a)
  add_comm a b := BitVec.xor_comm a b
  neg_add_cancel a := BitVec.xor_self (x := a)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- A digest as an element of `XorDigest`. -/
def toXor (d : Digest) : XorDigest := d

theorem toXor_foldl {α : Type} [DecidableEq α] (f : α → Digest) (a : Digest) (l : List α) (hl : l.Nodup) :
    toXor (l.foldl (fun acc x => acc ^^^ f x) a) = toXor a + ∑ x ∈ l.toFinset, toXor (f x) := by
  rw [List.sum_toFinset _ hl]
  clear hl
  induction l generalizing a with
  | nil => exact (add_zero _).symm
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    exact add_assoc (toXor a) (toXor (f x)) _

theorem toXor_zero : toXor 0#digestBits = 0 := rfl

variable (prims : Primitives) (f : Query C → HashOutput)

theorem mem_holders_of_mem_L {J : C.Quorum} {i : C.Party} {T : C.Term} (h : T ∈ L J i) : i ∈ C.holders T := by
  simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at h
  have := Finset.mem_of_min h
  simp only [Finset.mem_sdiff] at this
  simpa [Committee.holders] using this.2

end TprfCorrectnessProof

namespace TprfSecurityProof

open TprfCorrectnessProof

variable {C : Committee}

/-! ## Basic facts -/

instance : Fintype Point :=
  Fintype.ofEquiv ((Layer × KeyIndex × ChainIndex × WinternitzDigit) ⊕ (Layer × KeyIndex))
    ⟨fun | .inl (lay, e, l, p) => .chain lay e l p | .inr (lay, e) => .randomizer lay e,
     fun | .chain lay e l p => .inl (lay, e, l, p) | .randomizer lay e => .inr (lay, e),
     fun x => by rcases x with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> rfl, fun x => by cases x <;> rfl⟩

theorem toXor_xor (a b : Digest) : toXor (a ^^^ b) = toXor a + toXor b := rfl

theorem XorDigest.add_self (a : XorDigest) : a + a = 0 := BitVec.xor_self (x := a)

/-! ## The world without the cost -/

variable (prims : Primitives)

/-! ## The game with the world -/

/-- A fused run of a simulation over a state. -/
theorem simulateQ_fused {S σ α : Type} {ι : Type} {spec : OracleSpec ι}
    (W : QueryImpl (WorldSpec C) (StateT σ ProbComp))
    (I : QueryImpl spec (StateT S (OracleComp (WorldSpec C)))) (G : QueryImpl spec (StateT (S × σ) ProbComp))
    (h : ∀ t s c, (simulateQ W ((I t).run s)).run c = (fun z => ((z.1, z.2.1), z.2.2)) <$> (G t).run (s, c))
    (oa : OracleComp spec α) (s : S) (c : σ) :
    (simulateQ W ((simulateQ I oa).run s)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ G oa).run (s, c) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, h, bind_map_left, map_bind]
    exact bind_congr fun z => ih _ _ _

/-- A run of an implementation through a map of its state. -/
theorem simulateQ_run_map {σ₁ σ₂ α : Type} {ι : Type} {spec : OracleSpec ι} (φ : σ₁ → σ₂)
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (h : ∀ t s, (impl₂ t).run (φ s) = Prod.map id φ <$> (impl₁ t).run s) (oa : OracleComp spec α) (s : σ₁) :
    (simulateQ impl₂ oa).run (φ s) = Prod.map id φ <$> (simulateQ impl₁ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, h, bind_map_left, map_bind]
    exact bind_congr fun z => ih _ _

/-! ## Slots -/

/-- A key of `prawnsKeyGen`, the seed of a term or the key of a pair. -/
abbrev KeySlot (C : Committee) := C.Term ⊕ C.Pair

/-- A hidden value of `H`, the PRF value of a term at a point or a mask. -/
abbrev Slot (C : Committee) := (C.Term × Point) ⊕ (C.Pair × Point × Message × C.Quorum)

instance : DecidableEq (Slot C) := Classical.decEq _

/-- The key of a slot. -/
def slotKey : Slot C → KeySlot C
  | .inl (T, _) => .inl T
  | .inr (p, _) => .inr p

/-- The input of `H` of a slot. -/
def slotInput (seeds : C.Term → HashOutput) (pairKeys : C.Pair → HashOutput) : Slot C → Query C
  | .inl (T, x) => .prf (seeds T) x
  | .inr (p, x, m, J) => .mask (pairKeys p) x m J

/-- The cache of the slots. -/
abbrev SlotCache (C : Committee) := (Slot C →ₒ HashOutput).QueryCache

/-- A key that the corrupt operators `D` hold. -/
def Revealed (D : Finset C.Party) : KeySlot C → Prop
  | .inl T => ∃ i ∈ D, i ∈ C.holders T
  | .inr p => p.1.1 ∈ D ∨ p.1.2 ∈ D

/-- A step on the cache of `H`. -/
def onCache {α : Type} (m : StateT (HashCache C) ProbComp α) : StateT (HashCache C × SlotCache C) ProbComp α :=
  StateT.mk fun p => (fun z => (z.1, (z.2, p.2))) <$> m.run p.1

/-- A step on the cache of the slots. -/
def onTable {α : Type} (m : StateT (SlotCache C) ProbComp α) : StateT (HashCache C × SlotCache C) ProbComp α :=
  StateT.mk fun p => (fun z => (z.1, (p.1, z.2))) <$> m.run p.2

/-- The lazy random oracle at a slot. -/
abbrev slotOracle (s : Slot C) : StateT (SlotCache C) ProbComp HashOutput := (Slot C →ₒ HashOutput).randomOracle s

variable (seeds : C.Term → HashOutput) (pairKeys : C.Pair → HashOutput)

open Classical in
/-- The local oracles with the slots in their own cache. -/
def routedAnswer : QueryImpl (LocalSpec C) (StateT (HashCache C × SlotCache C) ProbComp)
  | .inr (.inl u) => if h : ∃ s, slotInput seeds pairKeys s = u then onTable (slotOracle h.choose)
      else onCache (hashAnswer prims u)
  | t => onCache (localAnswer prims t)

open Classical in
/-- The cache of `H` as the cache off the slots and the cache of the slots. -/
def splitCache (g : HashCache C) : HashCache C × SlotCache C :=
  (QueryCache.ofFn fun u => if ∃ s, slotInput seeds pairKeys s = u then none else g u,
    QueryCache.ofFn fun s => g (slotInput seeds pairKeys s))

open Classical in
/-- The keys that a query of the adversary hits while they are not revealed. -/
def firedBy (D : Finset C.Party) : (LocalSpec C + TprfSpec C).Domain → Finset (KeySlot C)
  | .inl (.inr (.inl u)) => Finset.univ.filter fun σ =>
      ¬Revealed D σ ∧ ∃ s, slotKey s = σ ∧ slotInput seeds pairKeys s = u
  | _ => ∅

/-! ## The real game on split caches -/

/-- `m₂` runs as `m₁` through the map `φ` of the state. -/
def StateMap {σ₁ σ₂ α : Type} (φ : σ₁ → σ₂) (m₁ : StateT σ₁ ProbComp α) (m₂ : StateT σ₂ ProbComp α) : Prop :=
  ∀ s, m₂.run (φ s) = Prod.map id φ <$> m₁.run s

theorem StateMap.pure {σ₁ σ₂ α : Type} (φ : σ₁ → σ₂) (a : α) :
    StateMap φ (pure a : StateT σ₁ ProbComp α) (pure a) := fun s => by simp

theorem StateMap.bind {σ₁ σ₂ α β : Type} {φ : σ₁ → σ₂} {m₁ : StateT σ₁ ProbComp α} {m₂ : StateT σ₂ ProbComp α}
    {f₁ : α → StateT σ₁ ProbComp β} {f₂ : α → StateT σ₂ ProbComp β} (h : StateMap φ m₁ m₂)
    (hf : ∀ a, StateMap φ (f₁ a) (f₂ a)) : StateMap φ (m₁ >>= f₁) (m₂ >>= f₂) := fun s => by
  simp only [StateT.run_bind, h s, bind_map_left, map_bind, Prod.map_fst, id, Prod.map_snd]
  exact bind_congr fun z => hf z.1 z.2

theorem StateMap.map {σ₁ σ₂ α β : Type} {φ : σ₁ → σ₂} {m₁ : StateT σ₁ ProbComp α} {m₂ : StateT σ₂ ProbComp α}
    (f : α → β) (h : StateMap φ m₁ m₂) : StateMap φ (f <$> m₁) (f <$> m₂) := by
  simp only [map_eq_bind_pure_comp]
  exact h.bind fun a => StateMap.pure φ _

theorem StateMap.simulateQ {σ₁ σ₂ α : Type} {ι : Type} {spec : OracleSpec ι} {φ : σ₁ → σ₂}
    {impl₁ : QueryImpl spec (StateT σ₁ ProbComp)} {impl₂ : QueryImpl spec (StateT σ₂ ProbComp)}
    (h : ∀ t, StateMap φ (impl₁ t) (impl₂ t)) (oa : OracleComp spec α) :
    StateMap φ (simulateQ impl₁ oa) (simulateQ impl₂ oa) := fun s => simulateQ_run_map φ impl₁ impl₂ (fun t => h t) oa s

theorem onCache_run {α : Type} (m : StateT (HashCache C) ProbComp α) (c : HashCache C) (τ : SlotCache C) :
    (onCache m).run (c, τ) = (fun z => (z.1, (z.2, τ))) <$> m.run c := rfl

theorem onTable_run {α : Type} (m : StateT (SlotCache C) ProbComp α) (c : HashCache C) (τ : SlotCache C) :
    (onTable m).run (c, τ) = (fun z => (z.1, (c, z.2))) <$> m.run τ := rfl

theorem onCache_pure {α : Type} (a : α) : onCache (pure a : StateT (HashCache C) ProbComp α) = pure a := by
  ext p
  simp [onCache]

theorem onCache_bind {α β : Type} (m : StateT (HashCache C) ProbComp α) (f : α → StateT (HashCache C) ProbComp β) :
    onCache (m >>= f) = onCache m >>= fun a => onCache (f a) := by
  ext p
  simp [onCache, StateT.run_bind, map_bind, bind_map_left]

theorem hashAnswer_eq_randomOracle {u : Query C} (hu : ∀ input, u = .hash input → ¬MpcInput input) :
    hashAnswer prims u = (Query C →ₒ HashOutput).randomOracle u := by
  cases u with
  | hash input => simp only [hashAnswer, ite_eq_right (hu input rfl)]
  | _ => rfl

theorem slotInput_ne_hash (s : Slot C) (input : HashInput) : slotInput seeds pairKeys s ≠ .hash input := by
  rcases s with ⟨T, x⟩ | ⟨p, x, m, J⟩ <;> simp [slotInput]

theorem splitCache_fst_of_not_slot {u : Query C} (hu : ∀ s, slotInput seeds pairKeys s ≠ u) (g : HashCache C) :
    (splitCache seeds pairKeys g).1 u = g u := by
  simp only [splitCache, QueryCache.ofFn_apply]
  rw [ite_eq_right (fun ⟨s, h⟩ => hu s h)]

theorem splitCache_cacheQuery_of_not_slot {u : Query C} (hu : ∀ s, slotInput seeds pairKeys s ≠ u) (g : HashCache C)
    (v : HashOutput) : splitCache seeds pairKeys (g.cacheQuery u v) =
      ((splitCache seeds pairKeys g).1.cacheQuery u v, (splitCache seeds pairKeys g).2) := by
  refine Prod.ext (QueryCache.ext fun w => ?_) (QueryCache.ext fun s => ?_)
  · simp only [splitCache, QueryCache.ofFn_apply]
    by_cases hw : w = u
    · subst hw
      rw [ite_eq_right (fun ⟨s, h⟩ => hu s h), QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ hw, QueryCache.cacheQuery_of_ne _ _ hw, QueryCache.ofFn_apply]
  · simp only [splitCache, QueryCache.ofFn_apply]
    rw [QueryCache.cacheQuery_of_ne _ _ (hu s)]

theorem splitCache_cacheQuery_slot (hinj : Function.Injective (slotInput seeds pairKeys)) (s₀ : Slot C)
    (g : HashCache C) (v : HashOutput) : splitCache seeds pairKeys (g.cacheQuery (slotInput seeds pairKeys s₀) v) =
      ((splitCache seeds pairKeys g).1, (splitCache seeds pairKeys g).2.cacheQuery s₀ v) := by
  refine Prod.ext (QueryCache.ext fun w => ?_) (QueryCache.ext fun s => ?_)
  · simp only [splitCache, QueryCache.ofFn_apply]
    by_cases h : ∃ s, slotInput seeds pairKeys s = w
    · rw [ite_eq_left h, ite_eq_left h]
    · have hw : w ≠ slotInput seeds pairKeys s₀ := fun hw => h ⟨s₀, hw.symm⟩
      rw [ite_eq_right h, ite_eq_right h, QueryCache.cacheQuery_of_ne _ _ hw]
  · by_cases hs : s = s₀
    · subst hs; simp [splitCache]
    · simp [splitCache, QueryCache.cacheQuery_of_ne _ _ hs,
        QueryCache.cacheQuery_of_ne _ _ (fun h => hs (hinj h))]

theorem stateMap_hash_of_not_slot {u : Query C} (hu : ∀ s, slotInput seeds pairKeys s ≠ u) :
    StateMap (splitCache seeds pairKeys) (hashAnswer prims u) (onCache (hashAnswer prims u)) := by
  intro g
  rw [show splitCache seeds pairKeys g = ((splitCache seeds pairKeys g).1, (splitCache seeds pairKeys g).2) from rfl,
    onCache_run]
  by_cases hm : ∃ input, u = .hash input ∧ MpcInput input
  · obtain ⟨input, rfl, hmpc⟩ := hm
    simp [hashAnswer, hmpc]
  · have hu' : ∀ input, u = .hash input → ¬MpcInput input := fun input h hmpc => hm ⟨input, h, hmpc⟩
    rw [hashAnswer_eq_randomOracle prims hu']
    have hc := splitCache_fst_of_not_slot seeds pairKeys hu g
    cases hg : g u with
    | some v =>
      simp only [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hg,
        QueryImpl.withCaching_run_some _ (hc.trans hg), map_pure, Prod.map_apply, id, Prod.mk.eta]
    | none =>
      simp only [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hg,
        QueryImpl.withCaching_run_none _ (hc.trans hg), Functor.map_map, Prod.map_apply, id,
        splitCache_cacheQuery_of_not_slot seeds pairKeys hu]

theorem stateMap_hash_slot (hinj : Function.Injective (slotInput seeds pairKeys)) (s₀ : Slot C) :
    StateMap (splitCache seeds pairKeys) (hashAnswer prims (slotInput seeds pairKeys s₀))
      (onTable (slotOracle s₀)) := by
  intro g
  rw [show splitCache seeds pairKeys g = ((splitCache seeds pairKeys g).1, (splitCache seeds pairKeys g).2) from rfl,
    onTable_run, hashAnswer_eq_randomOracle prims fun input h => absurd h (slotInput_ne_hash seeds pairKeys s₀ input)]
  have he : (splitCache seeds pairKeys g).2 s₀ = g (slotInput seeds pairKeys s₀) := rfl
  cases hg : g (slotInput seeds pairKeys s₀) with
  | some v =>
    simp only [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hg,
      QueryImpl.withCaching_run_some _ (he.trans hg), map_pure, Prod.map_apply, id, Prod.mk.eta]
  | none =>
    simp only [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hg,
      QueryImpl.withCaching_run_none _ (he.trans hg), Functor.map_map, Prod.map_apply, id,
      splitCache_cacheQuery_slot seeds pairKeys hinj]
    rfl

theorem localAnswer_unif_run (n : ℕ) (c : HashCache C) :
    (localAnswer prims (.inl n)).run c = (fun x => (x, c)) <$> (liftM (unifSpec.query n) : ProbComp ((LocalSpec C).Range (.inl n))) := by
  simp [localAnswer, unifFwdImpl]

theorem stateMap_routedAnswer (hinj : Function.Injective (slotInput seeds pairKeys)) (t : (LocalSpec C).Domain) :
    StateMap (splitCache seeds pairKeys) (localAnswer prims t) (routedAnswer prims seeds pairKeys t) := by
  rcases t with n | u | x
  · intro g
    rw [show splitCache seeds pairKeys g = ((splitCache seeds pairKeys g).1, (splitCache seeds pairKeys g).2) from rfl]
    simp only [routedAnswer, onCache_run, localAnswer_unif_run]
    rw [Functor.map_map, Functor.map_map]
    simp only [Prod.map_apply, id, Prod.mk.eta]
  · by_cases h : ∃ s, slotInput seeds pairKeys s = u
    · obtain ⟨s₀, rfl⟩ := h
      have hc : (⟨s₀, rfl⟩ : ∃ s, slotInput seeds pairKeys s = slotInput seeds pairKeys s₀).choose = s₀ :=
        hinj (Exists.choose_spec (⟨s₀, rfl⟩ : ∃ s, slotInput seeds pairKeys s = slotInput seeds pairKeys s₀))
      have e : routedAnswer prims seeds pairKeys (.inr (.inl (slotInput seeds pairKeys s₀))) =
          onTable (slotOracle s₀) := by
        simp only [routedAnswer, dite_eq_left (⟨s₀, rfl⟩ : ∃ s, slotInput seeds pairKeys s = slotInput seeds pairKeys s₀), hc]
      rw [e]
      exact stateMap_hash_slot prims seeds pairKeys hinj s₀
    · have e : routedAnswer prims seeds pairKeys (.inr (.inl u)) = onCache (hashAnswer prims u) := by
        simp only [routedAnswer, dite_eq_right h]
      rw [e]
      exact stateMap_hash_of_not_slot prims seeds pairKeys fun s hs => h ⟨s, hs⟩
  · change StateMap _ (prgAnswer prims x) (onCache (prgAnswer prims x))
    simp only [prgAnswer, onCache_bind]
    refine (stateMap_hash_of_not_slot prims seeds pairKeys fun s hs => ?_).bind fun d => ?_
    · rcases s with ⟨T, y⟩ | ⟨p, y, m, J⟩ <;> simp [slotInput] at hs
    · rw [onCache_pure]
      exact StateMap.pure _ _

/-- The oracles `H` and `PRG` of local oracles. -/
def roPart {σ : Type} (W : QueryImpl (LocalSpec C) (StateT σ ProbComp)) : QueryImpl (RoSpec C) (StateT σ ProbComp) :=
  fun q => W (.inr q)

theorem simulateQ_liftComp_ro {σ α : Type} (W : QueryImpl (LocalSpec C) (StateT σ ProbComp))
    (oa : OracleComp (RoSpec C) α) :
    simulateQ W (liftComp oa (LocalSpec C)) = simulateQ (roPart W) oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => rw [liftComp_pure, simulateQ_pure, simulateQ_pure]
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, simulateQ_bind]
    simp only [ih]
    congr 1

theorem mapM_congr_mem {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f g : α → m β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem splitCache_empty : splitCache seeds pairKeys (∅ : HashCache C) = (∅, ∅) := by
  refine Prod.ext (QueryCache.ext fun u => ?_) (QueryCache.ext fun s => rfl)
  simp only [splitCache, QueryCache.ofFn_apply]
  split_ifs <;> rfl

/-! ## Presampling the slots -/

section Presample

variable {σ : Type} (getC : σ → SlotCache C) (setC : σ → SlotCache C → σ)

/-- A step keeps its distribution if the slot `x`, fresh in the state, is sampled before it. The
continuation must have the same property. -/
def Presampled (x : Slot C) {α : Type} (m : StateT σ ProbComp α) : Prop :=
  ∀ p, getC p x = none → ∀ {β : Type} (k : α × σ → ProbComp β),
    (∀ a p', getC p' x = none →
      (($ᵗ HashOutput) >>= fun v => k (a, setC p' ((getC p').cacheQuery x v))) =ᵈ k (a, p')) →
    (($ᵗ HashOutput) >>= fun v => m.run (setC p ((getC p).cacheQuery x v)) >>= k) =ᵈ (m.run p >>= k)

variable {getC setC}

theorem presampled_pure (x : Slot C) {α : Type} (a : α) :
    Presampled getC setC x (pure a : StateT σ ProbComp α) := by
  intro p hp β k hk
  simpa using hk a p hp

theorem presampled_bind (x : Slot C) {α γ : Type} {m : StateT σ ProbComp α}
    {f : α → StateT σ ProbComp γ} (hm : Presampled getC setC x m) (hf : ∀ a, Presampled getC setC x (f a)) :
    Presampled getC setC x (m >>= f) := by
  intro p hp β k hk
  simp only [StateT.run_bind, bind_assoc]
  exact hm p hp (fun z => (f z.1).run z.2 >>= k) fun a p' hp' => hf a p' hp' k hk

/-- A step through a map of the state, which reads and writes the slots only through `m`. -/
theorem presampled_transport {σ' : Type} {getC' : σ' → SlotCache C} {setC' : σ' → SlotCache C → σ'}
    (x : Slot C) {α β' : Type} (π : σ' → σ) (m : σ' → StateT σ ProbComp α) (out : σ' → α × σ → β' × σ')
    (hget : ∀ p, getC' p = getC (π p)) (hπ : ∀ p c, π (setC' p c) = setC (π p) c)
    (hm' : ∀ p c, m (setC' p c) = m p) (hout : ∀ p c, out (setC' p c) = out p)
    (hset : ∀ p a s c, out p (a, setC s c) = ((out p (a, s)).1, setC' (out p (a, s)).2 c))
    (hget' : ∀ p a s, getC' (out p (a, s)).2 = getC s)
    (hm : ∀ p, Presampled getC setC x (m p)) :
    Presampled getC' setC' x (StateT.mk fun p => out p <$> (m p).run (π p)) := by
  intro p hp γ k hk
  simp only [StateT.run_mk, hm', hout, hπ, hget, bind_map_left]
  rw [hget] at hp
  refine hm p (π p) hp (fun z => k (out p z)) fun a s hs => ?_
  simp only [hset]
  have h := hk (out p (a, s)).1 (out p (a, s)).2 (by rw [hget']; exact hs)
  rw [hget'] at h
  exact h

end Presample

theorem slotCache_cacheQuery_comm (c : SlotCache C) {s x : Slot C} (h : s ≠ x) (u v : HashOutput) :
    (c.cacheQuery x v).cacheQuery s u = (c.cacheQuery s u).cacheQuery x v :=
  QueryCache.cacheQuery_comm c (Ne.symm h) v u

theorem presampled_slotOracle (x s : Slot C) : Presampled id (fun _ c => c) x (slotOracle s) := by
  intro c hc β k hk
  simp only [id] at hc hk ⊢
  by_cases hsx : s = x
  · subst hsx
    simp only [QueryImpl.withCaching_run_none _ hc,
      QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self c s _), pure_bind, bind_map_left]
    rfl
  · cases hcs : c s with
    | some w =>
      have hcs' : ∀ v, (c.cacheQuery x v) s = some w := fun v => by
        rw [QueryCache.cacheQuery_of_ne _ _ hsx]; exact hcs
      simp only [QueryImpl.withCaching_run_some _ (hcs' _),
        QueryImpl.withCaching_run_some _ hcs, pure_bind]
      exact hk _ c hc
    | none =>
      have hcs' : ∀ v, (c.cacheQuery x v) s = none := fun v => by
        rw [QueryCache.cacheQuery_of_ne _ _ hsx]; exact hcs
      simp only [QueryImpl.withCaching_run_none _ (hcs' _),
        QueryImpl.withCaching_run_none _ hcs, bind_map_left]
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun w => ?_)
      simp only [slotCache_cacheQuery_comm c hsx]
      exact hk w (c.cacheQuery s w) (by rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hsx)]; exact hc)

/-- `Presampled` on the two caches. -/
abbrev Presampled₁ (x : Slot C) {α : Type} (m : StateT (HashCache C × SlotCache C) ProbComp α) : Prop :=
  Presampled Prod.snd (fun p c => (p.1, c)) x m

theorem presampled_onTable (x : Slot C) {α : Type} {m : StateT (SlotCache C) ProbComp α}
    (hm : Presampled id (fun _ c => c) x m) : Presampled₁ x (onTable m) :=
  presampled_transport x Prod.snd (fun _ => m) (fun p z => (z.1, (p.1, z.2))) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) fun _ => hm

theorem presampled_onCache (x : Slot C) {α : Type} (m : StateT (HashCache C) ProbComp α) :
    Presampled₁ x (onCache m) := by
  intro p hp β k hk
  simp only [onCache, StateT.run_mk, bind_map_left]
  exact (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun z => hk z.1 (z.2, p.2) hp)

/-- The slot cache `c` with the values of `ω` at the slots `l`. -/
def fillSlots (ω : Slot C → HashOutput) : List (Slot C) → SlotCache C → SlotCache C
  | [], c => c
  | s :: l, c => (fillSlots ω l c).cacheQuery s (ω s)

theorem fillSlots_of_not_mem (ω : Slot C → HashOutput) (l : List (Slot C)) (c : SlotCache C) {x : Slot C}
    (hx : x ∉ l) : fillSlots ω l c x = c x := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [fillSlots]
    rw [QueryCache.cacheQuery_of_ne _ _ (by rintro rfl; exact hx (List.mem_cons_self ..))]
    exact ih fun h => hx (List.mem_cons_of_mem _ h)

theorem fillSlots_update (ω : Slot C → HashOutput) (l : List (Slot C)) (c : SlotCache C) {x : Slot C} (hx : x ∉ l)
    (u : HashOutput) : fillSlots (Function.update ω x u) l c = fillSlots ω l c := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [fillSlots]
    rw [ih (fun h => hx (List.mem_cons_of_mem _ h)),
      Function.update_of_ne (by rintro rfl; exact hx (List.mem_cons_self ..))]

/-! ## The fiber balance of the symbolic game

A view fixes the `Eval` answers, the values that the adversary reads at revealed slots, and the
challenge answers. Each challenge answer splits the consistent tables into fibers of equal size. -/

section Fiber

/-- An `Eval` answer of the view. -/
structure EvalRecord (C : Committee) where
  i : C.Party
  J : C.Quorum
  x : Point
  ec : Message
  answer : XorDigest

/-- The PRF value at `x` for the table `ω`. -/
def prfSum (ω : Slot C → HashOutput) (x : Point) : XorDigest :=
  ∑ T, toXor (truncateHash (ω (.inl (T, x))))

/-- The operators with an `Eval` answer at `(x, ec)` in the view. -/
def recordQueriers (records : List (EvalRecord C)) (x : Point) (ec : Message) : Finset C.Party :=
  ((records.filter fun e => e.x = x ∧ e.ec = ec).map (·.i)).toFinset

theorem truncateHash_xor_setWidth (v : HashOutput) (d : Digest) :
    truncateHash (v ^^^ d.setWidth 256) = truncateHash v ^^^ d := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [truncateHash, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
  have : k < 256 := by simp [digestBits] at hk ⊢; omega
  simp [hk, this]

section Balance

open Classical

variable (records : List (EvalRecord C)) (D : Finset C.Party) (challenged : Finset Point) (Tstar : C.Term)

/-- An honest operator of the quorum, other than `i`, without an `Eval` answer at `(x, ec)`. -/
def IsPad (x : Point) (ec : Message) (J : C.Quorum) (i j : C.Party) : Prop :=
  j ∈ J.1 ∧ j ≠ i ∧ j ∉ D ∧ j ∉ recordQueriers records x ec

/-- The private pad of the answers of `i` at `(J, x, ec)`. -/
def pad (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) : C.Party :=
  if h : ∃ j, IsPad records D x ec J i j then Classical.choose h else i

/-- The answers of `i` at `(J, x, ec)` hold the hidden term `Tstar` at a challenged point. -/
def Shifted (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) : Prop :=
  i ∉ D ∧ Tstar ∈ L J i ∧ x ∈ challenged ∧ i ∈ recordQueriers records x ec

variable {records D challenged Tstar}

/-- The shift of each slot. -/
def shiftOf (δ : Point → XorDigest) : Slot C → Digest
  | .inl (T, x) => if T = Tstar ∧ x ∈ challenged then δ x else 0#digestBits
  | .inr (p, x, ec, J) => if ∃ i, Shifted records D challenged Tstar i J x ec ∧
      ∃ h : i ≠ pad records D i J x ec, p = C.pairOf i (pad records D i J x ec) h then δ x else 0#digestBits

variable (records D challenged Tstar) in
/-- The bijection of the tables. -/
def shiftTable (δ : Point → XorDigest) (ω : Slot C → HashOutput) : Slot C → HashOutput :=
  fun s => ω s ^^^ (shiftOf (records := records) (D := D) (challenged := challenged) (Tstar := Tstar) δ s).setWidth
    256

theorem shiftTable_shiftTable (δ : Point → XorDigest) (ω : Slot C → HashOutput) :
    shiftTable records D challenged Tstar δ (shiftTable records D challenged Tstar δ ω) = ω := by
  funext s
  simp [shiftTable, BitVec.xor_assoc]

theorem toXor_truncateHash_shiftTable (δ : Point → XorDigest) (ω : Slot C → HashOutput) (s : Slot C) :
    toXor (truncateHash (shiftTable records D challenged Tstar δ ω s)) =
      toXor (truncateHash (ω s)) + toXor (shiftOf (records := records) (D := D) (challenged := challenged)
        (Tstar := Tstar) δ s) := by
  rw [shiftTable, truncateHash_xor_setWidth, toXor_xor]

variable (hT : D ⊆ Tstar.1)
  (hinv : ∀ x ∈ challenged, ∀ ec, (D ∪ recordQueriers records x ec).card ≤ C.t - 1)
include hT hinv

omit hT hinv in
/-- The PRF value at a challenged point moves by `δ x`. -/
theorem prfSum_shiftTable (δ : Point → XorDigest) (ω : Slot C → HashOutput) {x : Point} (hx : x ∈ challenged) :
    prfSum (shiftTable records D challenged Tstar δ ω) x = prfSum ω x + δ x := by
  simp only [prfSum, toXor_truncateHash_shiftTable, Finset.sum_add_distrib]
  congr 1
  simp only [shiftOf, hx, and_true, apply_ite toXor, toXor_zero]
  rw [Finset.sum_ite_eq' Finset.univ Tstar, ite_eq_left (Finset.mem_univ _)]
  rfl

variable (reads : List (Slot C × HashOutput)) (hreads : ∀ r ∈ reads, Revealed D (slotKey r.1))
include hreads

end Balance

end Fiber

/-! ## The symbolic game on a full table is the same for both `b` -/

section Balanced

open Classical

variable (parameter : PublicParameter)

/-- The full slot cache of the table `ω`. -/
def fullTable (ω : Slot C → HashOutput) : SlotCache C := QueryCache.ofFn fun s => some (ω s)

theorem revealed_mono {D D' : Finset C.Party} (hD : D ⊆ D') {σ : KeySlot C} (h : Revealed D σ) : Revealed D' σ := by
  rcases σ with T | p
  · obtain ⟨i, hi, hT⟩ := h
    exact ⟨i, hD hi, hT⟩
  · rcases h with h | h
    · exact Or.inl (hD h)
    · exact Or.inr (hD h)

theorem fillSlots_of_mem (ω : Slot C → HashOutput) (l : List (Slot C)) (c : SlotCache C) {s : Slot C} (hs : s ∈ l) :
    fillSlots ω l c s = some (ω s) := by
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    simp only [fillSlots]
    by_cases hsa : s = a
    · subst hsa; rw [QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ hsa]
      exact ih ((List.mem_cons.mp hs).resolve_left hsa)

end Balanced

/-! ## The bad event of the symbolic game -/

section Bad

/-- The seeds with the key `σ` set to `k`. -/
def updSeeds (σ : KeySlot C) (k : HashOutput) (seeds : C.Term → HashOutput) : C.Term → HashOutput :=
  match σ with
  | .inl T => Function.update seeds T k
  | .inr _ => seeds

/-- The pair keys with the key `σ` set to `k`. -/
def updPairs (σ : KeySlot C) (k : HashOutput) (pairKeys : C.Pair → HashOutput) : C.Pair → HashOutput :=
  match σ with
  | .inl _ => pairKeys
  | .inr p => Function.update pairKeys p k

/-- A query of `H` with the key `k` in the domain of the key `σ`. -/
def HitQuery (σ : KeySlot C) (u : Query C) (k : HashOutput) : Prop :=
  match σ with
  | .inl _ => ∃ x, u = .prf k x
  | .inr _ => ∃ x m J, u = .mask k x m J

theorem slotInput_upd_of_ne {σ : KeySlot C} {s : Slot C} (h : slotKey s ≠ σ) (k : HashOutput) :
    slotInput (updSeeds σ k seeds) (updPairs σ k pairKeys) s = slotInput seeds pairKeys s := by
  rcases s with ⟨T, x⟩ | ⟨p, x, m, J⟩ <;> rcases σ with T' | p' <;>
    simp_all [slotInput, slotKey, updSeeds, updPairs, Function.update_of_ne]

theorem exists_slot_iff_hitQuery (σ : KeySlot C) (u : Query C) (k : HashOutput) :
    (∃ s, slotKey s = σ ∧ slotInput (updSeeds σ k seeds) (updPairs σ k pairKeys) s = u) ↔ HitQuery σ u k := by
  rcases σ with T | p
  · constructor
    · rintro ⟨⟨T', x⟩ | ⟨p, x, m, J⟩, hs, rfl⟩
      · simp only [slotKey, Sum.inl.injEq] at hs
        subst hs
        exact ⟨x, by simp [slotInput, updSeeds]⟩
      · simp [slotKey] at hs
    · rintro ⟨x, rfl⟩
      exact ⟨.inl (T, x), rfl, by simp [slotInput, updSeeds]⟩
  · constructor
    · rintro ⟨⟨T, x⟩ | ⟨p', x, m, J⟩, hs, rfl⟩
      · simp [slotKey] at hs
      · simp only [slotKey, Sum.inr.injEq] at hs
        subst hs
        exact ⟨x, m, J, by simp [slotInput, updPairs]⟩
    · rintro ⟨x, m, J, rfl⟩
      exact ⟨.inr (p, x, m, J), rfl, by simp [slotInput, updPairs]⟩

theorem hitQuery_unique {σ : KeySlot C} {u : Query C} {k k' : HashOutput} (h : HitQuery σ u k)
    (h' : HitQuery σ u k') : k = k' := by
  rcases σ with T | p
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨x', h'⟩ := h'
    simp only [Query.prf.injEq] at h'
    exact h'.1
  · obtain ⟨x, m, J, rfl⟩ := h
    obtain ⟨x', m', J', h'⟩ := h'
    simp only [Query.mask.injEq] at h'
    exact h'.1

theorem pairOf_self_mem {i j : C.Party} (h : i ≠ j) : (C.pairOf i j h).1.1 = i ∨ (C.pairOf i j h).1.2 = i := by
  unfold Committee.pairOf; split_ifs <;> simp

/-- The adversary hits the key `σ` with the value `k`. -/
def Hit (σ : KeySlot C) (t : (LocalSpec C + TprfSpec C).Domain) (k : HashOutput) : Prop :=
  ∃ u, t = .inl (.inr (.inl u)) ∧ HitQuery σ u k

theorem firedBy_upd (σ : KeySlot C) (D : Finset C.Party) (t : (LocalSpec C + TprfSpec C).Domain) {k k' : HashOutput}
    (hk : ¬Hit σ t k) (hk' : ¬Hit σ t k') :
    firedBy (updSeeds σ k seeds) (updPairs σ k pairKeys) D t = firedBy (updSeeds σ k' seeds) (updPairs σ k' pairKeys) D t := by
  rcases t with ((n | u | y) | q)
  · rfl
  · ext σ'
    simp only [firedBy, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    by_cases hσ : σ' = σ
    · subst hσ
      rw [exists_slot_iff_hitQuery, exists_slot_iff_hitQuery]
      exact ⟨fun h => absurd ⟨u, rfl, h⟩ hk, fun h => absurd ⟨u, rfl, h⟩ hk'⟩
    · refine exists_congr fun s => and_congr_right fun hs => ?_
      rw [slotInput_upd_of_ne seeds pairKeys (hs ▸ hσ : slotKey s ≠ σ),
        slotInput_upd_of_ne seeds pairKeys (hs ▸ hσ : slotKey s ≠ σ)]
  · rfl
  · rfl

theorem dealtKeys_upd (σ : KeySlot C) (parameter : PublicParameter) (i : C.Party) (hi : ¬Revealed {i} σ)
    (k : HashOutput) : dealtKeys parameter (updSeeds σ k seeds) (updPairs σ k pairKeys) i = dealtKeys parameter seeds pairKeys i := by
  rcases σ with T | p
  · simp only [dealtKeys, updSeeds, updPairs, Keys.mk.injEq, true_and, and_true]
    funext T'
    by_cases hT : T' = T
    · subst hT
      have : i ∉ C.holders T' := fun h => hi ⟨i, Finset.mem_singleton_self _, h⟩
      simp [this]
    · simp [Function.update_of_ne hT]
  · simp only [dealtKeys, updSeeds, updPairs, Keys.mk.injEq, true_and]
    funext j
    split_ifs with hj
    · rfl
    · refine Function.update_of_ne (fun hp => hi ?_) _ _
      subst hp
      rcases pairOf_self_mem (Ne.symm hj) with h | h
      · exact Or.inl (by rw [h]; exact Finset.mem_singleton_self _)
      · exact Or.inr (by rw [h]; exact Finset.mem_singleton_self _)

theorem probEvent_resample {D R β : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [SampleableType R]
    [SampleableType (D → R)] (d : D) (X : (D → R) → ProbComp β) (E : β → Prop) (c : ℝ≥0∞)
    (h : ∀ g, ∑ u : R, Pr{let z ← X (Function.update g d u)}[E z] ≤ c) :
    Pr{let z ← $ᵗ (D → R) >>= X}[E z] ≤ c / Fintype.card R := by
  have he : Pr{let z ← $ᵗ (D → R) >>= X}[E z] =
      Pr{let z ← ($ᵗ (D → R)) >>= fun g => ($ᵗ R) >>= fun u => X (Function.update g d u)}[E z] := by
    let : MeasurableSpace R := ⊤
    let : MeasurableSpace β := ⊤
    have hupd : (($ᵗ R) >>= fun u => ($ᵗ (D → R)) >>= fun g => X (Function.update g d u)) =ᵈ ($ᵗ (D → R) >>= X) :=
      EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update ($ᵗ R) ($ᵗ (D → R))
        SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample d X)
    exact ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans hupd).symm.prEvent_eq E
  rw [he]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun g _ => ?_
  rw [prEvent_bind_eq_sum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_left (h g) _

theorem sum_tsum_bind_le {β γ : Type} [SampleableType γ] (F : HashOutput → γ → ProbComp β) (E : β → Prop) (c : ℝ≥0∞)
    (h : ∀ y, ∑ u : HashOutput, Pr{let z ← F u y}[E z] ≤ c) : ∑ u : HashOutput, Pr{let z ← $ᵗ γ >>= F u}[E z] ≤ c := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  calc ∑' y, ∑ u : HashOutput, Pr{let z ← $ᵗ γ}[z = y] * Pr{let z ← F u y}[E z]
      = ∑' y, Pr{let z ← $ᵗ γ}[z = y] * ∑ u : HashOutput, Pr{let z ← F u y}[E z] := tsum_congr fun y => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑' y, Pr{let z ← $ᵗ γ}[z = y] * c := tsum_le_tsum fun y => mul_le_mul_right (h y) _
    _ ≤ c := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

end Bad

/-! ## Collisions of the keys -/

section Collision

theorem card_hashOutput : (Fintype.card HashOutput : ℝ≥0∞) = 2 ^ 256 := by
  simp
  norm_num

/-- The pairs are the 2-subsets of the operators. -/
theorem card_pair : Fintype.card C.Pair = C.n.choose 2 := by
  classical
  have hcard : Fintype.card (Finset.powersetCard 2 (Finset.univ : Finset C.Party)) = C.n.choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Fintype.card_congr ⟨fun p => ⟨{p.1.1, p.1.2}, by
      simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt p.2)]⟩,
    fun s => ⟨((s.1.min' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp s.2).2; omega))),
      (s.1.max' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp s.2).2; omega)))),
      Finset.min'_lt_max'_of_card _ (by have := (Finset.mem_powersetCard.mp s.2).2; omega)⟩, ?_, ?_⟩
  · intro p
    obtain ⟨⟨a, b⟩, hab⟩ := p
    apply Subtype.ext
    simp only
    ext
    · simp [Finset.min'_insert, min_eq_left hab.le]
    · simpa [Finset.max'_insert] using hab.le
  · intro s
    obtain ⟨s, hs⟩ := s
    apply Subtype.ext
    simp only
    have h2 := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rcases lt_or_gt_of_ne hab with h | h
    · simp [Finset.min'_insert, Finset.max'_insert, min_eq_left h.le, max_eq_right h.le]
    · simp [Finset.min'_insert, Finset.max'_insert, min_eq_left h.le, max_eq_right h.le,
        Finset.pair_comm]

theorem probEvent_bind_le_of_ite {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (p : α → Prop)
    (q : β → Prop) (h : ∀ a, ¬p a → Pr{let z ← f a}[q z] = 0) : Pr{let z ← mx >>= f}[q z] ≤ Pr{let z ← mx}[p z] := by
  classical
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : p a
  · rw [ite_eq_left ha]; exact mul_le_of_le_one_right' (prEvent_le_one _)
  · rw [ite_eq_right ha, h a ha, mul_zero]

theorem probEvent_update_le {Ω : Type} [Fintype Ω] [DecidableEq Ω] [SampleableType (Ω → HashOutput)]
    (E : (Ω → HashOutput) → Prop) (d : Ω)
    (h : ∀ g x y, E (Function.update g d x) → E (Function.update g d y) → x = y) :
    Pr{let z ← $ᵗ (Ω → HashOutput)}[E z] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  classical
  let : MeasurableSpace HashOutput := ⊤
  have hupd : (($ᵗ HashOutput) >>= fun u => ($ᵗ (Ω → HashOutput)) >>= fun g =>
      (pure (Function.update g d u) : ProbComp (Ω → HashOutput))) =ᵈ ($ᵗ (Ω → HashOutput) >>= pure) :=
    EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update ($ᵗ HashOutput) ($ᵗ (Ω → HashOutput))
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample d pure)
  rw [bind_pure] at hupd
  rw [← ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans hupd).prEvent_eq E]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun g _ => ?_
  rw [bind_pure_comp, prEvent_map, SampleableType.prEvent_uniformSample, card_hashOutput]
  have hcard : (Finset.univ.filter (E ∘ Function.update g d)).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy => h g x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  rw [ENNReal.div_eq_inv_mul]
  calc ((2 : ℝ≥0∞) ^ 256 : ℝ≥0∞)⁻¹ * ((Finset.univ.filter (E ∘ Function.update g d)).card : ℝ≥0∞)
      ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ * 1 := by gcongr; exact_mod_cast hcard
    _ = _ := mul_one _

/-- A uniform table has a collision with probability at most `C(|Ω|, 2) / 2 ^ 256`. -/
theorem probEvent_not_injective {Ω : Type} [Fintype Ω] [DecidableEq Ω] [SampleableType (Ω → HashOutput)] :
    Pr{let g ← $ᵗ (Ω → HashOutput)}[¬Function.Injective g] ≤
      (Fintype.card Ω).choose 2 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let E : Finset Ω → (Ω → HashOutput) → Prop := fun s g => ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ g a = g b
  calc Pr{let g ← $ᵗ (Ω → HashOutput)}[¬Function.Injective g]
      ≤ Pr{let g ← $ᵗ (Ω → HashOutput)}[∃ s ∈ powersetCard 2 (univ : Finset Ω), E s g] := by
        refine prEvent_mono_of_support _ _ _ fun g _ hg => ?_
        simp only [Function.Injective, not_forall] at hg
        obtain ⟨a, b, hab, hne⟩ := hg
        exact ⟨{a, b}, by simp [mem_powersetCard, Finset.card_pair hne], a, by simp, b, by simp, hne, hab⟩
    _ ≤ ∑ s ∈ powersetCard 2 (univ : Finset Ω), Pr{let z ← $ᵗ (Ω → HashOutput)}[E s z] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _s ∈ powersetCard 2 (univ : Finset Ω), (2 ^ 256 : ℝ≥0∞)⁻¹ := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
        refine (prEvent_mono_of_support _ _ _ fun g _ (hg : E {a, b} g) => (?_ : g a = g b)).trans
          (probEvent_update_le (fun g => g a = g b) a fun g x y hx hy => ?_)
        · obtain ⟨c, hc, d, hd, hcd, h⟩ := hg
          simp only [mem_insert, mem_singleton] at hc hd
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact absurd rfl hcd
          · exact h
          · exact h.symm
          · exact absurd rfl hcd
        · simp only [Function.update_self, Function.update_of_ne hab.symm] at hx hy
          rw [hx, hy]
    _ = (Fintype.card Ω).choose 2 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

theorem slotInput_injective {seeds : C.Term → HashOutput} {pairKeys : C.Pair → HashOutput}
    (hs : Function.Injective seeds) (hp : Function.Injective pairKeys) : Function.Injective (slotInput seeds pairKeys) := by
  rintro (⟨T, x⟩ | ⟨p, x, m, J⟩) (⟨T', x'⟩ | ⟨p', x', m', J'⟩) h <;> simp only [slotInput, Query.prf.injEq,
    Query.mask.injEq, reduceCtorEq] at h
  · rw [hs h.1, h.2]
  · rw [hp h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- Two seeds or two pair keys collide. -/
def KeyCollision (seeds : C.Term → HashOutput) (pairKeys : C.Pair → HashOutput) : Prop :=
  ¬Function.Injective seeds ∨ ¬Function.Injective pairKeys

theorem probEvent_keyCollision :
    Pr{let k ← (do
      let parameter ← $ᵗ PublicParameter
      let seeds ← $ᵗ (C.Term → HashOutput)
      let pairKeys ← $ᵗ (C.Pair → HashOutput)
      pure (parameter, seeds, pairKeys))}[KeyCollision k.2.1 k.2.2] ≤
      ((C.n.choose (C.t - 1)).choose 2 + (C.n.choose 2).choose 2 : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine (prEvent_or_le _ _ _).trans ?_
  rw [Nat.cast_add, add_mul]
  refine add_le_add ?_ ?_
  · refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun _ _ => ?_
    refine (probEvent_bind_le_of_ite _ _ (fun g => ¬Function.Injective g) _ fun g hg => ?_).trans ?_
    · simp [hg]
    · have h := probEvent_not_injective (Ω := C.Term)
      rwa [card_term] at h
  · refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun _ _ =>
      prEvent_bind_le_of_forall_le_of_support _ _ _ fun _ _ => ?_
    refine (probEvent_bind_le_of_ite _ _ (fun g => ¬Function.Injective g) _ fun g hg => ?_).trans ?_
    · simp [hg]
    · have h := probEvent_not_injective (Ω := C.Pair)
      rwa [card_pair] at h

end Collision

/-! ## Assembly -/

section Assembly

/-- The keys of `prawnsKeyGen` before the dealing. -/
def keyGen3 : ProbComp (PublicParameter × (C.Term → HashOutput) × (C.Pair → HashOutput)) := do
  let parameter ← $ᵗ PublicParameter
  let seeds ← $ᵗ (C.Term → HashOutput)
  let pairKeys ← $ᵗ (C.Pair → HashOutput)
  pure (parameter, seeds, pairKeys)

theorem bind_keyGen3 {β : Type} (X : PublicParameter → (C.Term → HashOutput) → (C.Pair → HashOutput) → ProbComp β) :
    (do
      let parameter ← $ᵗ PublicParameter
      let seeds ← $ᵗ (C.Term → HashOutput)
      let pairKeys ← $ᵗ (C.Pair → HashOutput)
      X parameter seeds pairKeys) = keyGen3 >>= fun x => X x.1 x.2.1 x.2.2 := by
  simp [keyGen3, bind_assoc]

end Assembly

section Final

theorem two_mul_choose_two_le (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  have h1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
  have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  nlinarith

theorem choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n ^ 2 := by
  have := two_mul_choose_two_le n
  omega

theorem toReal_le_div {e : ℝ≥0∞} {x : ℕ} (h : e ≤ (x : ℝ≥0∞) / 2 ^ 256) : e.toReal ≤ (x : ℝ) / 2 ^ 256 := by
  have := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top x) (by simp)) h
  simpa [ENNReal.toReal_div] using this

end Final

end TprfSecurityProof

end ThresholdLeanXmssSecurity


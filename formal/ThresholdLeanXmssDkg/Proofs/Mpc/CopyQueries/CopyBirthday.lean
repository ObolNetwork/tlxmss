module

public import ThresholdLeanXmssDkg.Proofs.Mpc.RunSteps
public import ThresholdLeanXmssDkg.Proofs.Mpc.QueryBounds
public import VCVio.OracleComp.QueryTracking.Birthday

/-!
# The birthday bound of the copy hash

A computation of the world that adds at most `n` cells of a domain of the hash cache gets a
collision in that domain with probability at most the birthday sum.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

section Birth

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- The cells of the domain `Pd` of a hash cache. -/
def regionCache (Pd : ι → Prop) (cache : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun t => if Pd t then cache t else none

/-- A cache has at most `k` cells. -/
def CacheBound (cache : hs.QueryCache) (k : ℕ) : Prop :=
  ∃ S : Finset ι, S.card ≤ k ∧ ∀ q, cache q ≠ none → q ∈ S

/-- **Birthday sum**. Each fresh uniform answer can hit any previous cell. Sum the number of
previous cells divided by the number of possible answers over the remaining draws. -/
def birthdaySum (k N : ℕ) : ℝ≥0∞ := ∑ j ∈ Finset.range (N - k), ((k + j : ℕ) : ℝ≥0∞) / 2 ^ 256

/-- From each world with no collision in `Pd` and at most `k` cells of `Pd`, with `k + L ≤ N`, the
computation `m` gives a collision in `Pd` with probability at most `birthdaySum k N`. -/
def WorldSafe (Pd : ι → Prop) (N L : ℕ) {β : Type} (m : StateT (World hs C) ProbComp β) : Prop :=
  ∀ (w : World hs C) k, ¬ CacheHasCollision (regionCache Pd w.1) → CacheBound (regionCache Pd w.1) k →
    k + L ≤ N → Pr{let z ← m.run w}[CacheHasCollision (regionCache Pd z.2.1)] ≤ birthdaySum k N

/-- A computation adds at most `n` cells if allowing that much extra room covers it and every
safe continuation. -/
def Adds (Pd : ι → Prop) (n : ℕ) {α : Type} (m : StateT (World hs C) ProbComp α) : Prop :=
  ∀ (N : ℕ) (β : Type) (F : α → StateT (World hs C) ProbComp β) (L : ℕ),
    (∀ a, WorldSafe Pd N L (F a)) → WorldSafe Pd N (n + L) (m >>= F)

variable {Pd : ι → Prop}

omit [∀ t, SampleableType (hs.Range t)] in
private theorem CacheBound.insert {cache : hs.QueryCache} {k : ℕ} (h : CacheBound cache k) (q : ι)
    (u : hs.Range q) : CacheBound (cache.cacheQuery q u) (k + 1) := by
  obtain ⟨S, hS, hc⟩ := h
  refine ⟨Insert.insert q S, (Finset.card_insert_le q S).trans (by omega), fun t ht => ?_⟩
  by_cases he : t = q
  · exact he ▸ Finset.mem_insert_self _ _
  · rw [QueryCache.cacheQuery_of_ne cache u he] at ht
    exact Finset.mem_insert_of_mem (hc t ht)

omit [∀ t, SampleableType (hs.Range t)] in
private theorem regionCache_insert (cache : hs.QueryCache) (q : ι) (u : hs.Range q) (hq : Pd q) :
    regionCache Pd (cache.cacheQuery q u) = (regionCache Pd cache).cacheQuery q u := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : t = q
  · subst t
    simp [regionCache, hq]
  · simp only [regionCache, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ ht]

omit [∀ t, SampleableType (hs.Range t)] in
private theorem regionCache_insert_irrelevant (cache : hs.QueryCache) (q : ι) (u : hs.Range q)
    (hq : ¬ Pd q) : regionCache Pd (cache.cacheQuery q u) = regionCache Pd cache := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : t = q
  · subst t
    simp [regionCache, hq]
  · simp only [regionCache, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ ht]

omit [DecidableEq ι] in
private theorem adds_mono
    {ι : Type} {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)] {C : Committee}
    {Pd : ι → Prop} {α : Type} {n n' : ℕ} {m : StateT (World hs C) ProbComp α} (h : Adds Pd n m)
    (hn : n ≤ n') : Adds Pd n' m := fun N β F L hF w k hno hk hkN =>
  h N β F L hF w k hno hk (by omega)

omit [DecidableEq ι] in
private theorem adds_pure
    {ι : Type} {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)] {C : Committee}
    {Pd : ι → Prop} {α : Type} (a : α) : Adds (hs := hs) (C := C) Pd 0 (pure a) := by
  intro N β F L hF
  rw [pure_bind, Nat.zero_add]
  exact hF a

omit [DecidableEq ι] in
private theorem adds_bind
    {ι : Type} {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)] {C : Committee}
    {Pd : ι → Prop} {α β : Type} {n l : ℕ} {m : StateT (World hs C) ProbComp α}
    {f : α → StateT (World hs C) ProbComp β} (hm : Adds Pd n m) (hf : ∀ a, Adds Pd l (f a)) :
    Adds Pd (n + l) (m >>= f) := by
  intro N γ F L hF
  rw [bind_assoc, Nat.add_assoc]
  exact hm N γ (fun a => f a >>= F) (l + L) fun a => hf a N γ F L hF

omit [DecidableEq ι] in
/-- A computation with at most `n` calls of `p` adds at most `n` cells when each call of `p` adds
at most one cell and each other call none. -/
private theorem adds_simulateQ {κ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT (World hs C) ProbComp)) (p : κ → Prop)
    (h : ∀ q, Adds Pd (if p q then 1 else 0) (impl q)) {α : Type} (oa : OracleComp spec α) :
    ∀ n, IsQueryBoundP oa p n → Adds Pd n (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _
    rw [simulateQ_pure]
    exact adds_mono (adds_pure _) (Nat.zero_le _)
  | query_bind q k ih =>
    intro n hn
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    refine adds_mono (adds_bind (h q) fun y => ih y _ (hn.2 y)) ?_
    split_ifs with hq
    · have := hn.1.resolve_left (not_not.2 hq)
      omega
    · omega

omit [DecidableEq ι] in
private theorem worldSafe_pure
    {ι : Type} {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)] {C : Committee}
    {Pd : ι → Prop} {β : Type} (N L : ℕ) (b : β) :
    WorldSafe (hs := hs) (C := C) Pd N L (pure b) := by
  intro w k hno _ _
  simp [hno]

/-- Only hash queries on inputs in `Pd` can add cells to that region of the cache. -/
def WorldCounted (Pd : ι → Prop) : (unifSpec + StreamWorld hs C).Domain → Prop
  | .inr (.inl x) => Pd x
  | _ => False

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem birthdaySum_step (k N : ℕ) (h : k < N) :
    (k : ℝ≥0∞) / 2 ^ 256 + birthdaySum (k + 1) N = birthdaySum k N := by
  unfold birthdaySum
  rw [show N - k = (N - (k + 1)) + 1 by omega, Finset.sum_range_succ', add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [show k + (j + 1) = k + 1 + j by omega]

/-- From an empty cache, summing the chance of matching each earlier answer gives a quadratic
bound. -/
theorem birthdaySum_zero_le (N : ℕ) : (birthdaySum 0 N).toReal ≤ ((N ^ 2 : ℕ) : ℝ) / 2 ^ 257 := by
  have hfin : ∀ j ∈ Finset.range N, ((0 + j : ℕ) : ℝ≥0∞) / 2 ^ 256 ≠ ⊤ := by
    intros; finiteness
  unfold birthdaySum
  rw [Nat.sub_zero, ENNReal.toReal_sum hfin]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ← Finset.sum_div, Nat.zero_add]
  have hsum : ∀ n : ℕ, 2 * (∑ j ∈ Finset.range n, (j : ℝ)) ≤ (n : ℝ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast at *
      nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h256 : (0 : ℝ) ≤ 2 ^ 256 := by positivity
  have e : (2 : ℝ) ^ 257 = 2 ^ 256 * 2 := pow_succ 2 256
  push_cast
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right (hsum N) h256]

/-- From an empty cache, the birthday sum is at most the square of the query budget divided by
the number of possible digests. -/
theorem birthdaySum_zero_le_ofReal (N : ℕ) :
    birthdaySum 0 N ≤ ENNReal.ofReal (((N ^ 2 : ℕ) : ℝ) / 2 ^ 256) := by
  have fin : birthdaySum 0 N ≠ ⊤ := by
    unfold birthdaySum
    exact ENNReal.sum_ne_top.2 fun _ _ => by finiteness
  rw [← ENNReal.ofReal_toReal fin]
  refine ENNReal.ofReal_le_ofReal ((birthdaySum_zero_le N).trans ?_)
  have : (0 : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  gcongr <;> norm_num

variable [∀ t, Fintype (hs.Range t)]

/-- Each cached value accounts for one possible uniform answer, so the collision probability is
at most the cache size divided by the answer space size. -/
private theorem collision_insert_le (hcard : ∀ t, Pd t → 2 ^ 256 ≤ Fintype.card (hs.Range t))
    (cache : hs.QueryCache) (q : ι) (hq : Pd q) (k : ℕ)
    (hno : ¬ CacheHasCollision (regionCache Pd cache)) (hk : CacheBound (regionCache Pd cache) k) :
    Pr{let u ← $ᵗ hs.Range q}[CacheHasCollision ((regionCache Pd cache).cacheQuery q u)] ≤
      (k : ℝ≥0∞) / 2 ^ 256 := by
  classical
  obtain ⟨S, hS, hc⟩ := hk
  rw [SampleableType.prEvent_uniformSample]
  have hcount := card_responses_creating_cacheCollision_le (t := q) hno hc
  calc _ ≤ (k : ℝ≥0∞) / (Fintype.card (hs.Range q) : ℝ≥0∞) := by
        refine ENNReal.div_le_div_right ?_ _
        exact_mod_cast (le_of_eq_of_le (by congr) hcount).trans hS
    _ ≤ (k : ℝ≥0∞) / 2 ^ 256 := by
        refine ENNReal.div_le_div_left ?_ _
        exact_mod_cast hcard q hq

/-- Each call of the world adds at most one cell of `Pd`, and only a call of `WorldCounted Pd`. -/
private theorem adds_worldImpl (hcard : ∀ t, Pd t → 2 ^ 256 ≤ Fintype.card (hs.Range t))
    (t : (unifSpec + StreamWorld hs C).Domain) :
    Adds Pd (if WorldCounted Pd t then 1 else 0) (worldImpl (hs := hs) (C := C) t) := by
  intro N β F L hF w k hno hk hkN
  rw [StateT.run_bind]
  rcases t with n | x | x
  · have hkN' : k + L ≤ N := by simpa [WorldCounted] using hkN
    show Pr{let z ← (StateT.lift (liftM (OracleSpec.query (spec := unifSpec) n)) :
      StateT (World hs C) ProbComp _).run w >>= _}[_] ≤ _
    rw [StateT.run_lift, bind_assoc]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun r _ => ?_
    rw [pure_bind]
    exact hF r w k hno hk hkN'
  · have e : (worldImpl (C := C) (.inr (.inl x))).run w =
        (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := rfl
    rw [e, bind_map_left]
    cases hc : w.1 x with
    | some v =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hc, pure_bind]
      exact hF v (w.1, w.2) k hno hk (by split_ifs at hkN <;> omega)
    | none =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hc, bind_map_left]
      by_cases hx : Pd x
      · have hkN' : k + (1 + L) ≤ N := by simpa [WorldCounted, hx] using hkN
        rw [← birthdaySum_step k N (by omega)]
        refine (prEvent_bind_le_prEvent_add_of_support (uniformSampleImpl x) _
          (fun u => CacheHasCollision (regionCache Pd (w.1.cacheQuery x u))) _
          fun u _ hu => ?_).trans (add_le_add ?_ le_rfl)
        · exact hF u _ (k + 1) hu (by rw [regionCache_insert _ _ _ hx]; exact hk.insert x u)
            (by omega)
        · simp only [regionCache_insert _ _ _ hx]
          exact collision_insert_le hcard _ x hx k hno hk
      · have hkN' : k + L ≤ N := by simpa [WorldCounted, hx] using hkN
        refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ => ?_
        exact hF u _ k (by rwa [regionCache_insert_irrelevant _ _ _ hx])
          (by rwa [regionCache_insert_irrelevant _ _ _ hx]) hkN'
  · have hkN' : k + L ≤ N := by simpa [WorldCounted] using hkN
    have e : (worldImpl (hs := hs) (.inr (.inr x))).run w =
        (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run w.2 := rfl
    rw [e, bind_map_left]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun r _ => ?_
    exact hF r.1 (w.1, r.2) k hno hk hkN'

/-- A computation of the world with at most `n` calls of the hash oracles on `Pd` adds at most `n`
cells of `Pd`. -/
theorem adds_simulateQ_worldImpl (hcard : ∀ t, Pd t → 2 ^ 256 ≤ Fintype.card (hs.Range t))
    {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α) (n : ℕ)
    (hn : IsQueryBoundP oa (WorldCounted (hs := hs) (C := C) Pd) n) : Adds Pd n (simulateQ worldImpl oa) :=
  adds_simulateQ worldImpl (WorldCounted Pd) (adds_worldImpl hcard) oa n hn

omit [DecidableEq ι] [∀ t, Fintype (hs.Range t)] in
/-- From a world with no cell of `Pd`, a computation that adds at most `n` cells of `Pd` gives a
collision in `Pd` with probability at most `birthdaySum 0 n`. -/
theorem collision_le_of_adds {α : Type} {m : StateT (World hs C) ProbComp α} {n : ℕ}
    (h : Adds Pd n m) (w : World hs C) (empty : ∀ q, Pd q → w.1 q = none) :
    Pr{let z ← m.run w}[CacheHasCollision (regionCache Pd z.2.1)] ≤ birthdaySum 0 n := by
  have none : ∀ q, regionCache Pd w.1 q = none := fun q => by
    by_cases hq : Pd q <;> simp [regionCache, hq, empty]
  have safe := h n α pure 0 (fun a => worldSafe_pure n 0 a) w 0
    (fun ⟨t₁, _, _, _, _, h1, _, _⟩ => by rw [none] at h1; cases h1)
    ⟨∅, by simp, fun q hq => absurd (none q) hq⟩ (by omega)
  rwa [bind_pure] at safe

end Birth

section Query

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem liftStreams_map_query {α : Type} (b : ι) (g : hs.Range b → α) :
    Dkg.liftStreams (C := C)
        (g <$> (query (spec := unifSpec + hs) (.inr b) : OracleComp (unifSpec + hs) _)) =
      liftM (OracleSpec.query (spec := unifSpec + StreamWorld hs C) (.inr (.inl b))) >>=
        fun v => pure (g v) := rfl

private theorem run_query_bind_eq {β : Type} (t : (unifSpec + StreamWorld hs C).Domain)
    (k : (unifSpec + StreamWorld hs C).Range t → OracleComp (unifSpec + StreamWorld hs C) β)
    (w : World hs C) :
    (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w =
      (worldImpl t).run w >>= fun p => (simulateQ worldImpl (k p.1)).run p.2 := by
  simp

/-- A cached cell settles one hash call on it. -/
private theorem settled_query_of_cached {α : Type} (b : ι) (g : hs.Range b → α) (w : World hs C)
    (v : hs.Range b) (hc : w.1 b = some v) :
    Settled w (Dkg.liftStreams (C := C)
      (g <$> (query (spec := unifSpec + hs) (.inr b) : OracleComp (unifSpec + hs) _))) (g v) := by
  unfold Settled
  have e : (worldImpl (hs := hs) (C := C) (.inr (.inl b))).run w =
      (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle b).run w.1 := rfl
  rw [liftStreams_map_query, run_query_bind_eq, e, QueryImpl.withCaching_run_some _ hc, map_pure,
    pure_bind, simulateQ_pure, StateT.run_pure]

/-- One hash call settles from the world at its end. -/
private theorem settles_query {α : Type} (b : ι) (g : hs.Range b → α) :
    Settles (Dkg.liftStreams (C := C)
      (g <$> (query (spec := unifSpec + hs) (.inr b) : OracleComp (unifSpec + hs) _))) := by
  intro w z h
  have e : (worldImpl (hs := hs) (C := C) (.inr (.inl b))).run w =
      (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle b).run w.1 := rfl
  rw [liftStreams_map_query, run_query_bind_eq, e] at h
  cases hc : w.1 b with
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc] at h
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff, exists_prop] at h
    obtain ⟨p, ⟨r, ⟨u, -, rfl⟩, rfl⟩, rfl⟩ := h
    exact settled_query_of_cached b g _ u (by simp)
  | some v =>
    rw [QueryImpl.withCaching_run_some _ hc, map_pure, pure_bind, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
    subst h
    exact settled_query_of_cached b g w v hc

end Query

section Rom

open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open EthLib.Base (listEquivByteArray)

variable {C : Committee} {E P : Type}

/-- **Copy cell**. A hash input in the image of the copy encoding. -/
def CopyCell (b : HashInput) : Prop := ∃ v : List Bit, b = listEquivByteArray.symm (copyInput v)

/-- The answer space of a copy cell contains all hash digests. -/
theorem copyCell_card (b : HashInput) (_ : CopyCell b) :
    2 ^ 256 ≤ Fintype.card (HashSpec.Range b) := by
  rw [Fintype.card_bitVec]
  exact le_of_eq rfl

/-- The bytes read as lanes determine the entire byte-oracle answer. -/
theorem read_digestEquiv_injective {a b : HashOutput}
    (h : Lanes4.read ⟨(digestEquiv a).toArray⟩ 0 = Lanes4.read ⟨(digestEquiv b).toArray⟩ 0) :
    a = b := by
  have ha := Lanes4.bytes_read_packBytes (digestEquiv a)
  have hb := Lanes4.bytes_read_packBytes (digestEquiv b)
  apply digestEquiv.injective
  rw [← ha, ← hb]
  exact congrArg Lanes4.bytes h

/-- A lifted copy hash reads the lanes of the answer at its encoded copy input. -/
theorem liftStreams_copy (aes : Aes) (x : List Bit) :
    Dkg.liftStreams (C := C) ((romHash C aes).copy x) =
      liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C)
        (.inr (.inl (listEquivByteArray.symm (copyInput x))))) >>=
        fun v => pure (Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) := by
  rw [romHash_copy_eq]
  rfl

/-- A call of the hash oracle with one result and no new cell reads a cached cell. -/
private theorem worldImpl_hash_cached {x : HashInput} {w : World HashSpec C}
    {p : HashOutput × World HashSpec C}
    (h : (worldImpl (hs := HashSpec) (C := C) (.inr (.inl x))).run w = pure p) (back : p.2 = w) :
    w.1 x = some p.1 := by
  have e : (worldImpl (hs := HashSpec) (C := C) (.inr (.inl x))).run w =
      (fun r => (r.1, (r.2, w.2))) <$> (HashSpec.randomOracle x).run w.1 := rfl
  cases hc : w.1 x with
  | none =>
    rw [e, QueryImpl.withCaching_run_none _ hc, map_eq_bind_pure_comp,
      map_eq_bind_pure_comp] at h
    obtain ⟨r, hr, hp⟩ := (bind_eq_pure_iff _ _ _).1 h
    obtain ⟨u, _, hu⟩ := (bind_eq_pure_iff _ _ _).1 hr
    obtain rfl : (u, w.1.cacheQuery x u) = r := (pure_inj _ _).1 hu
    obtain rfl : (u, (w.1.cacheQuery x u, w.2)) = p := (pure_inj _ _).1 hp
    have same : w.1.cacheQuery x u = w.1 := congrArg Prod.fst back
    rw [← same, QueryCache.cacheQuery_self] at hc
    cases hc
  | some v =>
    rw [e, QueryImpl.withCaching_run_some _ hc, map_pure] at h
    obtain rfl : (v, (w.1, w.2)) = p := (pure_inj _ _).1 h
    rfl

/-- A settled copy hash reads the cached cell of its copy input. -/
theorem settled_copy_cached (aes : Aes) (w : World HashSpec C) (x : List Bit) (d : Seed)
    (h : Settled w (Dkg.liftStreams (C := C) ((romHash C aes).copy x)) d) :
    ∃ v, w.1 (listEquivByteArray.symm (copyInput x)) = some v ∧
      Lanes4.read ⟨(digestEquiv v).toArray⟩ 0 = d := by
  unfold Settled at h
  rw [liftStreams_copy] at h
  obtain ⟨p, hp, hk⟩ := run_query_bind_pure h
  rw [simulateQ_pure, StateT.run_pure] at hk
  have e := (pure_inj _ _).1 hk
  exact ⟨p.1, worldImpl_hash_cached hp (congrArg Prod.snd e), congrArg Prod.fst e⟩

/-- A cached cell of a copy input settles the copy hash. -/
theorem settled_copy_of_cached (aes : Aes) (w : World HashSpec C) (x : List Bit) (v : HashOutput)
    (hc : w.1 (listEquivByteArray.symm (copyInput x)) = some v) :
    Settled w (Dkg.liftStreams (C := C) ((romHash C aes).copy x))
      (Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) := by
  rw [romHash_copy_eq]
  exact settled_query_of_cached _ _ w v hc

/-- After a copy hash call, its cached answer determines any repeat of the call. -/
theorem romHash_copies (aes : Aes) (x : List Bit) :
    Settles (Dkg.liftStreams (C := C) ((romHash C aes).copy x)) := by
  rw [romHash_copy_eq]
  exact settles_query _ _

/-- After a lane hash call, its cached answer determines any repeat of the call. -/
theorem romHash_lanes (aes : Aes) (input : Array UInt64) :
    Settles (Dkg.liftStreams (C := C) ((romHash C aes).lanes input)) := by
  rw [romHash_lanes_eq]
  exact settles_query _ _

/-- After a PRF call, its cached answer determines any repeat of the call. -/
theorem romHash_prfs (aes : Aes) (seed : Seed) (x : Tsig.Point) :
    Settles (Dkg.liftStreams (C := C) ((romHash C aes).prf seed x)) := by
  rw [romHash_prf_eq]
  exact settles_query _ _

/-- With no collision of the cells of the copy inputs, the copy hash of `romHash` has no
collision. -/
theorem noCopyCollision_of_region (aes : Aes) (w : World HashSpec C)
    (h : ¬ CacheHasCollision (regionCache CopyCell w.1)) : NoCopyCollision (romHash C aes) w := by
  intro x y d _ hx hy
  by_contra hne
  obtain ⟨vx, hcx, ex⟩ := settled_copy_cached aes w x d hx
  obtain ⟨vy, hcy, ey⟩ := settled_copy_cached aes w y d hy
  have hv : vx = vy := read_digestEquiv_injective (ex.trans ey.symm)
  refine h ⟨_, _, vx, vy, fun hb => hne (copyInput_injective
    (listEquivByteArray.symm.injective hb)), ?_, ?_, heq_of_eq hv⟩
  · simp only [regionCache, QueryCache.ofFn_apply, ite_eq_left (show CopyCell _ from ⟨x, rfl⟩), hcx]
  · simp only [regionCache, QueryCache.ofFn_apply, ite_eq_left (show CopyCell _ from ⟨y, rfl⟩), hcy]

end Rom

end ThresholdLeanXmss.Mpc

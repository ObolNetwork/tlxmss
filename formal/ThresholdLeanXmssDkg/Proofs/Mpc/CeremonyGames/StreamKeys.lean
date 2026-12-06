module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Stream
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-!
# The key world of the streams

In the byte world a stream under a key reads the cell `"rss-prss" | key` of the byte oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-! ## Domination from a step that maps or raises the flag -/

section Dominated

variable {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ : Type}

/-- A handler is dominated until `bad` by another handler when each step from a good state either
raises `bad` on each outcome or has the law of the step of the other handler after the map `f`. -/
theorem dominatedUntilBad_of_evalDistEq_or_bad (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp)) (f : σ₁ → σ₂) (inv bad : σ₁ → Prop)
    (h : ∀ t s, inv s → ¬ bad s → (∀ z ∈ support ((impl₁ t).run s), bad z.2) ∨
      (Prod.map id f <$> (impl₁ t).run s) =ᵈ (impl₂ t).run (f s)) :
    QueryImpl.DominatedUntilBad impl₁ impl₂ f inv bad := by
  intro t s hinv hbad Q
  rcases h t s hinv hbad with hall | heq
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2 (hall z hz)]
    exact zero_le
  · rw [← heq.prEvent_eq Q, prEvent_map]
    exact prEvent_mono_of_support _ _ _ fun z _ hz => hz.1

end Dominated

/-! ## Two handlers as one handler -/

section Fuse

variable {ι κ : Type} {spec : OracleSpec ι} {spec₂ : OracleSpec κ} {σ : Type}

/-- One handler into a state over the oracles of a stateless outer handler. -/
private def fuseStateless (inner : QueryImpl spec (StateT σ (OracleComp spec₂)))
    (outer : QueryImpl spec₂ ProbComp) :
    QueryImpl spec (StateT σ ProbComp) := fun q => StateT.mk fun s => simulateQ outer
        ((inner q).run s)

private theorem simulateQ_run_fuseStateless (inner : QueryImpl spec (StateT σ (OracleComp spec₂)))
    (outer : QueryImpl spec₂ ProbComp) {α : Type} (oa : OracleComp spec α) (s : σ) :
    simulateQ outer ((simulateQ inner oa).run s) = (simulateQ
        (fuseStateless inner outer) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      StateT.run_bind]
    simp only [fuseStateless, StateT.run_mk]
    exact bind_congr fun r => ih r.1 r.2

end Fuse

/-! ## The AES key of a fresh cell -/

private theorem lanes2_keyOfDigest (d : Digest) : Tsig.lanes2 (keyOfDigest d) = d := by
  rcases d with ⟨lo, hi⟩
  simp only [Tsig.lanes2, keyOfDigest]
  congr 1
  · apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  · apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]

private theorem keyOfDigest_lanes2 (v : BitVec 128) : keyOfDigest (Tsig.lanes2 v) = v := by
  simp only [Tsig.lanes2, keyOfDigest, UInt64.toBitVec_ofBitVec]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp [h]
  · simp only [h]
    rw [BitVec.getLsbD_extractLsb']
    have : i - 64 < 64 := by omega
    simp [this, show 64 + (i - 64) = i by omega]

/-- A seed as the AES keys of its two halves. -/
private def seedKeys : Seed ≃ BitVec 128 × BitVec 128 where
  toFun v := (keyOfDigest (halfOf 0 v), keyOfDigest (halfOf 1 v))
  invFun p := ⟨(Tsig.lanes2 p.1).lo, (Tsig.lanes2 p.1).hi, (Tsig.lanes2 p.2).lo,
    (Tsig.lanes2 p.2).hi⟩
  left_inv v := by
    rcases v with ⟨w0, w1, w2, w3⟩
    simp only [halfOf]
    simp [lanes2_keyOfDigest]
  right_inv p := by
    rcases p with ⟨a, b⟩
    exact Prod.ext (keyOfDigest_lanes2 a) (keyOfDigest_lanes2 b)

/-! ## The two worlds -/

/-- The cell of the byte oracle whose answer keys the AES of the streams under `key`. -/
abbrev streamCell (key : Seed) : HashInput := setupBytes (C := C) (.streamKey key)

/-- The AES key of a stream from the answer of its cell, as in `romHash`. -/
def aesKeyOf (v : HashOutput) : BitVec 128 := keyOfDigest (halfOf 0 (seedEquiv v))

/-- The AES key of a uniform answer of the byte oracle is uniform. -/
private theorem aesKeyOf_uniform (x : HashInput) :
    (aesKeyOf <$> ($ᵗ HashSpec.Range x : ProbComp HashOutput)) =ᵈ
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) := by
  have h2 : (aesKeyOf <$> ($ᵗ HashSpec.Range x : ProbComp HashOutput)) =
      Prod.fst <$> ((seedKeys ∘ seedEquiv) <$> ($ᵗ HashSpec.Range x : ProbComp HashOutput)) := by
    rw [Functor.map_map]
    rfl
  rw [h2]
  refine ((SampleableType.map_uniformSample_evalDistEq_of_bijective
    (seedKeys.bijective.comp seedEquiv.bijective)).map Prod.fst).trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [map_bind, map_pure]
  exact (EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_const _ _).trans
    (by rw [bind_pure])

/-- **Byte world state.** Keep the byte oracle cache, the first name to use each key and a flag.
-/
@[ext]
structure KeyState (C : Committee) where
  hash : HashSpec.QueryCache
  used : Seed → Option (KeyName C)
  bad : Bool

/-- The cache of a lazy table of AES keys, one for each key name and key value. -/
private abbrev KeyCache (C : Committee) := (KeyName C × Seed →ₒ BitVec 128).QueryCache

/-- The stream cell of a key that a stream used. -/
def KeyState.UsedCell (s : KeyState C) (x : HashInput) : Prop :=
  ∃ k, s.used k ≠ none ∧ x = streamCell (C := C) k

/-- A stream of `name` under `k` reads a cell with a public answer, or another name used `k`. -/
def KeyState.StreamRisk (s : KeyState C) (name : KeyName C) (k : Seed) : Prop :=
  (s.used k = none ∧ s.hash (streamCell (C := C) k) ≠ none) ∨ ∃ n, s.used k = some n ∧ n ≠ name

/-- The first use of `k` by `name`. -/
def markUsed (used : Seed → Option (KeyName C)) (k : Seed) (name : KeyName C) :
    Seed → Option (KeyName C) :=
  if used k = none then Function.update used k (some name) else used

/-- A call of the byte oracle in both worlds. The flag rises at the cell of a used key. -/
def keyHashStep (x : HashInput) : StateT (KeyState C) ProbComp HashOutput := StateT.mk fun s =>
  (fun r => (r.1, { s with hash := r.2, bad := s.bad || decide (s.UsedCell x) })) <$>
    (HashSpec.randomOracle x).run s.hash

/-- **Byte world.** Each stream reads the cell of its key in the byte oracle. -/
def byteKeyImpl (aes : Aes) :
    QueryImpl (unifSpec + StreamWorld HashSpec C) (StateT (KeyState C) ProbComp) := fun t =>
  match t with
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl x) => keyHashStep x
  | .inr (.inr x) => StateT.mk fun s =>
      (fun r => (aes.eval (aesKeyOf r.1) x.2,
          { s with
            hash := r.2
            used := markUsed s.used x.1.2 x.1.1
            bad := s.bad || decide (s.StreamRisk x.1.1 x.1.2) })) <$>
        (HashSpec.randomOracle (streamCell (C := C) x.1.2)).run s.hash

/-- **Key world.** Each key name and value has its own lazy AES key. -/
private def keyedKeyImpl (aes : Aes) : QueryImpl (unifSpec + StreamWorld HashSpec C)
    (StateT (HashSpec.QueryCache × KeyCache C) ProbComp) := fun t =>
  match t with
  | .inl n => StateT.mk fun st => (fun r => (r.1, (r.2, st.2))) <$>
      (StateT.lift (query (spec := unifSpec) n) : StateT HashSpec.QueryCache ProbComp _).run st.1
  | .inr (.inl x) => StateT.mk fun st =>
      (fun r => (r.1, (r.2, st.2))) <$> (HashSpec.randomOracle x).run st.1
  | .inr (.inr x) => StateT.mk fun st =>
      (fun r => (aes.eval r.1 x.2, (st.1, r.2))) <$>
        ((KeyName C × Seed →ₒ BitVec 128).randomOracle x.1).run st.2

/-- The world where each pair of a key name and a key value has its AES key in a fixed table. -/
def keyTableImpl (aes : Aes) (keys : KeyName C × Seed → BitVec 128) :
    QueryImpl (unifSpec + StreamWorld HashSpec C) (StateT HashSpec.QueryCache ProbComp) := fun t =>
  match t with
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl x) => HashSpec.randomOracle x
  | .inr (.inr x) => pure (aes.eval (keys x.1) x.2)

/-- Map the byte world to the key world by removing the used key cells from the cache and using
their contents as the AES keys of the corresponding names. -/
private def KeyState.toKeyed (s : KeyState C) : HashSpec.QueryCache × KeyCache C :=
  (QueryCache.ofFn fun x => if s.UsedCell x then none else s.hash x,
    QueryCache.ofFn fun p =>
      if s.used p.2 = some p.1 then (s.hash (streamCell (C := C) p.2)).map aesKeyOf else none)

/-- Each used key has its cell in the cache. -/
private def KeyState.Inv (s : KeyState C) : Prop :=
  ∀ k n, s.used k = some n → s.hash (streamCell (C := C) k) ≠ none

private theorem KeyState.toKeyed_hash (s : KeyState C) (x : HashInput) :
    s.toKeyed.1 x = if s.UsedCell x then none else s.hash x := rfl

private theorem KeyState.toKeyed_keys (s : KeyState C) (p : KeyName C × Seed) :
    s.toKeyed.2 p =
      if s.used p.2 = some p.1 then (s.hash (streamCell (C := C) p.2)).map aesKeyOf else none :=
  rfl

/-! ## The steps of the two worlds -/

/-- An outcome of the lazy oracle answers the asked cell and keeps each cached cell. -/
theorem randomOracle_run_support {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] (x : ι) (c : spec.QueryCache)
    (z : spec.Range x × spec.QueryCache) (hz : z ∈ support ((spec.randomOracle x).run c)) :
    z.2 x = some z.1 ∧ ∀ y, c y ≠ none → z.2 y = c y := by
  rw [randomOracle.run_eq] at hz
  cases h : c x with
  | some u =>
    rw [h] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨h, fun _ _ => rfl⟩
  | none =>
    rw [h] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨QueryCache.cacheQuery_self _ _ _, fun y hy => ?_⟩
    have hne : y ≠ x := fun e => hy (e ▸ h)
    exact QueryCache.cacheQuery_of_ne _ _ hne

/-- A key keeps the name of its first use. -/
theorem markUsed_of_ne_none {used : Seed → Option (KeyName C)} {k : Seed} (name : KeyName C)
    (h : used k ≠ none) : markUsed used k name = used := by
  simp [markUsed, h]

/-- The first use of a key records its name. -/
theorem markUsed_of_none {used : Seed → Option (KeyName C)} {k : Seed} (name : KeyName C)
    (h : used k = none) : markUsed used k name = Function.update used k (some name) := by
  simp [markUsed, h]

/-- The map of states commutes with a call of the byte oracle off the cells of the used keys. -/
private theorem toKeyed_cacheQuery (s : KeyState C) (x : HashInput) (v : HashOutput) (b : Bool)
    (hx : ¬ s.UsedCell x) :
    ({ s with hash := s.hash.cacheQuery x v, bad := b } : KeyState C).toKeyed =
      (s.toKeyed.1.cacheQuery x v, s.toKeyed.2) := by
  refine Prod.ext (QueryCache.ext fun y => ?_) (QueryCache.ext fun p => ?_)
  · show (if s.UsedCell y then none else (s.hash.cacheQuery x v) y) =
      (s.toKeyed.1.cacheQuery x v) y
    by_cases hy : y = x
    · subst hy
      simp [hx]
    · rw [QueryCache.cacheQuery_of_ne _ _ hy, QueryCache.cacheQuery_of_ne _ _ hy,
        KeyState.toKeyed_hash]
  · show (if s.used p.2 = some p.1 then
      ((s.hash.cacheQuery x v) (streamCell (C := C) p.2)).map aesKeyOf else none) = s.toKeyed.2 p
    rw [KeyState.toKeyed_keys]
    by_cases hp : s.used p.2 = some p.1
    · have hne : streamCell (C := C) p.2 ≠ x := fun e =>
        hx ⟨p.2, by rw [hp]; exact Option.some_ne_none _, e.symm⟩
      rw [ite_eq_left hp, ite_eq_left hp, QueryCache.cacheQuery_of_ne _ _ hne]
    · rw [ite_eq_right hp, ite_eq_right hp]

/-- A call of the byte oracle off the cells of the used keys is the call of the key world after
the map of states. -/
private theorem keyHashStep_map (aes : Aes) (s : KeyState C) (x : HashInput) (hx : ¬ s.UsedCell x) :
    Prod.map id KeyState.toKeyed <$> (keyHashStep x).run s =
      (keyedKeyImpl (C := C) aes (.inr (.inl x))).run s.toKeyed := by
  have hc : s.toKeyed.1 x = s.hash x := by rw [KeyState.toKeyed_hash, ite_eq_right hx]
  have hd : decide (s.UsedCell x) = false := decide_eq_false hx
  simp only [keyHashStep, keyedKeyImpl, StateT.run_mk, randomOracle.run_eq, hc, hd, Bool.or_false]
  cases h : s.hash x with
  | some u =>
    simp only [map_pure, Prod.map]
    rfl
  | none =>
    simp only [map_bind, map_pure, Prod.map, id]
    refine bind_congr fun v => ?_
    rw [toKeyed_cacheQuery s x v s.bad hx]

/-- At the first use of a fresh key, the state map takes the answer from the byte cell to the key
name. -/
private theorem toKeyed_fresh (s : KeyState C) (hinv : s.Inv) (name : KeyName C) (k : Seed)
    (o : HashOutput) (b : Bool) (hu : s.used k = none) (hc : s.hash (streamCell (C := C) k) = none) :
    ({ s with
        hash := s.hash.cacheQuery (streamCell (C := C) k) o
        used := markUsed s.used k name
        bad := b } : KeyState C).toKeyed =
      (s.toKeyed.1, s.toKeyed.2.cacheQuery (name, k) (aesKeyOf o)) := by
  rw [markUsed_of_none name hu]
  refine Prod.ext (QueryCache.ext fun y => ?_) (QueryCache.ext fun p => ?_)
  · rw [KeyState.toKeyed_hash]
    dsimp only
    rw [KeyState.toKeyed_hash]
    unfold KeyState.UsedCell
    dsimp only
    by_cases hy : y = streamCell (C := C) k
    · subst hy
      have hused : ∃ k', Function.update s.used k (some name) k' ≠ none ∧
          streamCell (C := C) k = streamCell (C := C) k' :=
        ⟨k, by simp, rfl⟩
      rw [ite_eq_left hused]
      split_ifs
      · rfl
      · exact hc.symm
    · have hiff : (∃ k', Function.update s.used k (some name) k' ≠ none ∧
          y = streamCell (C := C) k') ↔ ∃ k', s.used k' ≠ none ∧ y = streamCell (C := C) k' := by
        constructor
        · rintro ⟨k', h₁, h₂⟩
          have hk : k' ≠ k := fun e => hy (e ▸ h₂)
          exact ⟨k', by rwa [Function.update_of_ne hk] at h₁, h₂⟩
        · rintro ⟨k', h₁, h₂⟩
          have hk : k' ≠ k := fun e => h₁ (e ▸ hu)
          exact ⟨k', by rwa [Function.update_of_ne hk], h₂⟩
      simp only [hiff, QueryCache.cacheQuery_of_ne _ _ hy]
      split_ifs <;> rfl
  · rw [KeyState.toKeyed_keys]
    dsimp only
    by_cases hp : p = (name, k)
    · subst hp
      simp
    · rw [QueryCache.cacheQuery_of_ne _ _ hp, KeyState.toKeyed_keys]
      by_cases hk : p.2 = k
      · have h₁ : ¬ Function.update s.used k (some name) p.2 = some p.1 := by
          rw [hk, Function.update_self]
          intro e
          exact hp (Prod.ext (Option.some_inj.mp e).symm hk)
        have h₂ : ¬ s.used p.2 = some p.1 := by
          rw [hk, hu]
          simp
        simp only [h₁, h₂, ite_false]
      · simp only [Function.update_of_ne hk]
        by_cases hp' : s.used p.2 = some p.1
        · have hne : streamCell (C := C) p.2 ≠ streamCell (C := C) k := fun e =>
            hinv p.2 p.1 hp' (e ▸ hc)
          simp only [hp', ite_true, QueryCache.cacheQuery_of_ne _ _ hne]
        · simp only [hp', ite_false]

/-- A stream with no risk has the law of the stream of the key world after the map of states. -/
private theorem byteKeyImpl_stream_map (aes : Aes) (s : KeyState C) (hinv : s.Inv) (x : StreamInput C)
    (hx : ¬ s.StreamRisk x.1.1 x.1.2) :
    (Prod.map id KeyState.toKeyed <$> (byteKeyImpl (C := C) aes (.inr (.inr x))).run s) =ᵈ
      (keyedKeyImpl (C := C) aes (.inr (.inr x))).run s.toKeyed := by
  obtain ⟨⟨name, k⟩, pos⟩ := x
  have hcell : s.used k = none → s.hash (streamCell (C := C) k) = none := fun hu => by
    by_contra hne
    exact hx (Or.inl ⟨hu, hne⟩)
  have hd : decide (s.StreamRisk name k) = false := decide_eq_false hx
  simp only [byteKeyImpl, keyedKeyImpl, StateT.run_mk, randomOracle.run_eq, hd, Bool.or_false]
  cases hu : s.used k with
  | some n =>
    have hn : n = name := by
      by_contra hne
      exact hx (Or.inr ⟨n, hu, hne⟩)
    subst hn
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (hinv k n hu)
    have hk : s.toKeyed.2 (n, k) = some (aesKeyOf o) := by
      rw [KeyState.toKeyed_keys]
      simp [hu, ho]
    rw [ho, hk]
    have hm : markUsed s.used k n = s.used :=
      markUsed_of_ne_none n (by rw [hu]; exact Option.some_ne_none _)
    simp only [map_pure, Prod.map, id, hm]
    exact EvalDistEq.rfl
  | none =>
    have hc := hcell hu
    have hk : s.toKeyed.2 (name, k) = none := by
      rw [KeyState.toKeyed_keys]
      simp [hu]
    rw [hc, hk]
    simp only [map_bind, map_pure, Prod.map, id,
      fun o => toKeyed_fresh s hinv name k o s.bad hu hc]
    have h := EvalDistEq.bind_left (aesKeyOf_uniform (streamCell (C := C) k))
      (fun u : BitVec 128 =>
        (pure (aes.eval u pos, (s.toKeyed.1, s.toKeyed.2.cacheQuery (name, k) u)) :
          ProbComp (Bit × (HashSpec.QueryCache × KeyCache C))))
    rw [bind_map_left] at h
    exact h

/-- The byte world is dominated by the key world until the flag, through `KeyState.toKeyed`. -/
private theorem byteKeyImpl_dominated (aes : Aes) :
    QueryImpl.DominatedUntilBad (byteKeyImpl (C := C) aes) (keyedKeyImpl aes) KeyState.toKeyed
      KeyState.Inv (fun s => s.bad = true) := by
  have eqd : ∀ {β : Type} {a b : ProbComp β}, a = b → a =ᵈ b := fun h => h ▸ EvalDistEq.rfl
  refine dominatedUntilBad_of_evalDistEq_or_bad _ _ _ _ _ fun t s hinv hbad => ?_
  rcases t with n | x | x
  · right
    refine eqd ?_
    simp only [byteKeyImpl, keyedKeyImpl, StateT.run_lift, StateT.run_mk, map_bind, map_pure,
      Prod.map, id]
    rfl
  · by_cases hx : s.UsedCell x
    · left
      intro z hz
      simp only [byteKeyImpl, keyHashStep, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      simp [hx]
    · right
      exact eqd (keyHashStep_map aes s x hx)
  · by_cases hx : s.StreamRisk x.1.1 x.1.2
    · left
      intro z hz
      simp only [byteKeyImpl, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      simp [hx]
    · right
      exact byteKeyImpl_stream_map aes s hinv x hx

/-- The byte world keeps the cell of each used key in the cache. -/
private theorem byteKeyImpl_preservesInv (aes : Aes) :
    QueryImpl.PreservesInv (byteKeyImpl (C := C) aes) KeyState.Inv := by
  intro t s hinv z hz
  rcases t with n | x | x
  · simp only [byteKeyImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hinv
  · simp only [byteKeyImpl, keyHashStep, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have hr' := (randomOracle_run_support x s.hash r hr).2
    intro k n hk
    show r.2 (streamCell (C := C) k) ≠ none
    rw [hr' _ (hinv k n hk)]
    exact hinv k n hk
  · simp only [byteKeyImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have hr' := randomOracle_run_support (streamCell (C := C) x.1.2) s.hash r hr
    intro k n hk
    show r.2 (streamCell (C := C) k) ≠ none
    by_cases hkx : k = x.1.2
    · subst hkx
      rw [hr'.1]
      exact Option.some_ne_none _
    · have hk' : s.used k = some n := by
        change markUsed s.used x.1.2 x.1.1 k = some n at hk
        unfold markUsed at hk
        split_ifs at hk
        · rwa [Function.update_of_ne hkx] at hk
        · exact hk
      rw [hr'.2 _ (hinv k n hk')]
      exact hinv k n hk'

/-- The flag of the byte world never falls. -/
private theorem byteKeyImpl_preservesBad (aes : Aes) :
    QueryImpl.PreservesInv (byteKeyImpl (C := C) aes) (fun s => s.bad = true) := by
  intro t s hbad z hz
  rcases t with n | x | x
  · simp only [byteKeyImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hbad
  · simp only [byteKeyImpl, keyHashStep, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    simp [hbad]
  · simp only [byteKeyImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    simp [hbad]

/-- From a state that satisfies the invariant, the flag probability in the byte world bounds the
acceptance gap between the byte and key worlds. -/
private theorem abs_byteKey_sub_keyedKey_le (aes : Aes)
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) (s : KeyState C) (hs : s.Inv) :
    |(Pr{let z ← (simulateQ (byteKeyImpl aes) oa).run s}[z.1 = true]).toReal -
        (Pr{let z ← (simulateQ (keyedKeyImpl aes) oa).run s.toKeyed}[z.1 = true]).toReal| ≤
      (Pr{let z ← (simulateQ (byteKeyImpl aes) oa).run s}[z.2.bad = true]).toReal := by
  have core := fun (P : Bool × (HashSpec.QueryCache × KeyCache C) → Prop) =>
    (byteKeyImpl_dominated (C := C) aes).prEvent_simulateQ_run_map_and_not_bad_le
      (byteKeyImpl_preservesInv aes) (byteKeyImpl_preservesBad aes) oa s hs P
  have up := prEvent_le_prEvent_add_of_prEvent_and_not_le
    ((simulateQ (byteKeyImpl aes) oa).run s) ((simulateQ (keyedKeyImpl aes) oa).run s.toKeyed)
    (fun z => z.2.bad = true) (fun z => z.1 = true) (fun z => z.1 = true) (core fun z => z.1 = true)
  have down := prEvent_le_prEvent_add_of_prEvent_not_and_not_le
    ((simulateQ (byteKeyImpl aes) oa).run s) ((simulateQ (keyedKeyImpl aes) oa).run s.toKeyed)
    (fun z => z.2.bad = true) (fun z => z.1 = true) (fun z => z.1 = true)
    (by rw [prEvent_true_eq_one, prEvent_true_eq_one]) (core fun z => ¬ z.1 = true)
  have up' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩) up
  have down' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩) down
  rw [ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at up' down'
  rw [abs_le]
  constructor <;> linarith

/-! ## The two worlds from the start -/

/-- The byte world starts with no recorded key use and a clear flag. -/
def KeyState.init (cache : HashSpec.QueryCache) : KeyState C := ⟨cache, fun _ => none, false⟩

private theorem KeyState.init_inv (cache : HashSpec.QueryCache) : (KeyState.init (C := C) cache).Inv :=
  fun _ _ h => by simp [KeyState.init] at h

private theorem KeyState.toKeyed_init (cache : HashSpec.QueryCache) :
    (KeyState.init (C := C) cache).toKeyed = (cache, ∅) := by
  refine Prod.ext (QueryCache.ext fun x => ?_) (QueryCache.ext fun p => ?_)
  · rw [KeyState.toKeyed_hash]
    simp [KeyState.UsedCell, KeyState.init]
  · rw [KeyState.toKeyed_keys]
    simp [KeyState.init]

/-- A game on the byte oracle with the streams of `byteStreamImpl` accepts as the byte world. -/
private theorem accepts_byteStreamImpl (aes : Aes) (cache : HashSpec.QueryCache)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    accepts cache (simulateQ (byteStreamImpl aes) hidden) =
      (Pr{let z ← (simulateQ (byteKeyImpl aes) hidden).run (KeyState.init cache)}[z.1 =
        true]).toReal := by
  have hproj : ∀ t s, Prod.map id KeyState.hash <$> (byteKeyImpl (C := C) aes t).run s =
      ((HashSpec.romImpl ∘ₛ byteStreamImpl aes) t).run s.hash := by
    intro t s
    rcases t with n | x | x
    · have e := unifFwdImpl.simulateQ_run (hashSpec := HashSpec)
        (unifSpec.query n : ProbComp (Fin (n + 1))) s.hash
      simpa [byteKeyImpl, byteStreamImpl] using e.symm
    · simp [byteKeyImpl, byteStreamImpl, keyHashStep]
    · simp [byteKeyImpl, byteStreamImpl, romHash_stream_eq, aesKeyOf, Functor.map_map]
  have h := run'_simulateQ_eq_of_query_map_eq _ _ _ hproj hidden (KeyState.init cache)
  rw [QueryImpl.simulateQ_compose] at h
  show (Pr{let b ←
    (simulateQ HashSpec.romImpl (simulateQ (byteStreamImpl aes) hidden)).run' cache}[b =
      true]).toReal = _
  rw [← show (KeyState.init (C := C) cache).hash = cache from rfl, ← h, StateT.run'_eq,
    prEvent_map]
  rfl

/-- With a fixed table of AES keys, `prgReduction` runs its game in `keyTableImpl`. -/
theorem prfRealExperiment_prgReduction (aes : Aes) (cache : HashSpec.QueryCache)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    (hiddenStreams (C := C) aes).prfRealExperiment (prgReduction cache hidden) =
      (hiddenStreams (C := C) aes).keygen >>= fun keys =>
        (simulateQ (keyTableImpl aes keys) hidden).run' cache := by
  unfold PRFScheme.prfRealExperiment prgReduction
  refine bind_congr fun keys => ?_
  simp only [StateT.run'_eq, simulateQ_map, simulateQ_run_fuseStateless]
  rw [show fuseStateless _ (PRFScheme.prfRealQueryImpl _ keys) = keyTableImpl aes keys from ?_]
  funext t
  rcases t with n | x | x
  all_goals simp only [fuseStateless, keyTableImpl]
  all_goals refine StateT.ext fun s => ?_
  · simp only [StateT.run_mk, StateT.run_lift]
    simp [PRFScheme.prfRealQueryImpl]
  · simp only [StateT.run_mk]
    exact PRFScheme.simulateQ_prfRealQueryImpl_liftComp _ _ _
  · simp [StateT.run_lift, hiddenStreams]

/-- The lazy table of AES keys has the law of a uniform table. -/
private theorem evalDist_keyedKeyImpl (aes : Aes) {α : Type}
    (game : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    ∀ (s : HashSpec.QueryCache) (c : KeyCache C),
    (simulateQ (keyedKeyImpl aes) game).run' (s, c) =ᵈ
      (($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun g =>
        (simulateQ (keyTableImpl aes (tableExtending c g)) game).run' s) := by
  induction game using OracleComp.inductionOn with
  | pure a =>
    intro s c
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    intro s c
    have common : ∀ (m : StateT HashSpec.QueryCache ProbComp
        ((unifSpec + StreamWorld HashSpec C).Range t)),
        keyedKeyImpl aes t = (StateT.mk fun st => (fun r => (r.1, (r.2, st.2))) <$> m.run st.1) →
        (∀ g, keyTableImpl aes g t = m) →
        (simulateQ (keyedKeyImpl aes) ((liftM ((unifSpec + StreamWorld HashSpec C).query t) :
          OracleComp (unifSpec + StreamWorld HashSpec C) _) >>= k)).run' (s, c) =ᵈ
        (($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun g =>
          (simulateQ (keyTableImpl aes (tableExtending c g)) ((liftM
            ((unifSpec + StreamWorld HashSpec C).query t) :
              OracleComp (unifSpec + StreamWorld HashSpec C) _) >>= k)).run' s) := by
      intro m hl hk
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
        OracleQuery.input_query, id_map, StateT.run'_eq, StateT.run_bind, hl, hk, StateT.run_mk,
        bind_map_left, map_bind]
      refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
      refine EvalDistEq.bind_right _ fun r => ?_
      have := ih r.1 r.2 c
      simp only [StateT.run'_eq] at this
      exact this
    rcases t with n | x | x
    · exact common _ rfl fun _ => rfl
    · exact common _ rfl fun _ => rfl
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
        OracleQuery.input_query, id_map, StateT.run'_eq, StateT.run_bind]
      simp only [keyedKeyImpl, keyTableImpl, StateT.run_mk, bind_map_left, StateT.run_pure,
        pure_bind, randomOracle.run_eq]
      rcases hc : c x.1 with _ | u
      · simp only [bind_assoc, pure_bind]
        set y := x.1 with hy
        let Ψ : (KeyName C × Seed → BitVec 128) → ProbComp α := fun g =>
          (fun x => x.1) <$> (simulateQ (keyTableImpl aes (tableExtending c g))
            (k (aes.eval (tableExtending c g y) x.2))).run s
        have step : ∀ u, ((fun x => x.1) <$> (simulateQ (keyedKeyImpl aes)
            (k (aes.eval u x.2))).run (s, QueryCache.cacheQuery c y u)) =ᵈ
            (($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun g => Ψ (Function.update g y u)) := by
          intro u
          have := ih (aes.eval u x.2) s (QueryCache.cacheQuery c y u)
          simp only [StateT.run'_eq] at this
          refine this.trans ?_
          refine EvalDistEq.bind_right _ fun g => ?_
          simp only [Ψ]
          rw [tableExtending_cacheQuery, tableExtending_update_of_none c g hc]
          have e : tableExtending c (Function.update g y u) y = u := by simp [tableExtending, hc]
          rw [e]
        exact (EvalDistEq.bind_right _ step).trans (evalDistEq_uniformSample_bind_update y Ψ)
      · simp only [pure_bind]
        have := ih (aes.eval u x.2) s c
        simp only [StateT.run'_eq] at this
        refine this.trans ?_
        have e : ∀ g : KeyName C × Seed → BitVec 128, tableExtending c g x.1 = u := fun g => by
          simp [tableExtending, hc]
        simp only [e, EvalDistEq.refl]

/-- The game with an own AES key for each key name and key value accepts as the key world. -/
private theorem keyedAccepts_eq (aes : Aes) (cache : HashSpec.QueryCache)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    keyedAccepts aes cache hidden =
      (Pr{let z ← (simulateQ (keyedKeyImpl aes) hidden).run (cache, ∅)}[z.1 = true]).toReal := by
  have h := (evalDist_keyedKeyImpl aes hidden cache ∅).prEvent_eq (· = true)
  simp only [tableExtending_empty] at h
  rw [keyedAccepts, prfRealExperiment_prgReduction]
  rw [StateT.run'_eq, prEvent_map] at h
  simp only [hiddenStreams]
  refine congrArg ENNReal.toReal (Eq.trans ?_ h.symm)
  exact (EvalDistEq.bind_left (SampleableType.uniformSample_evalDistEq_of_inst _ _) _).prEvent_eq _

/-- From the initial state, the flag probability in the byte world bounds the key gap of a game
that uses the byte stream oracle. -/
theorem keyGap_byteStreamImpl_le (aes : Aes) (cache : HashSpec.QueryCache)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    keyGap aes cache (simulateQ (byteStreamImpl aes) hidden) hidden ≤
      (Pr{let z ← (simulateQ (byteKeyImpl aes) hidden).run (KeyState.init cache)}[z.2.bad =
        true]).toReal := by
  have h := abs_byteKey_sub_keyedKey_le aes hidden (KeyState.init cache) (KeyState.init_inv cache)
  rw [KeyState.toKeyed_init] at h
  rw [keyGap, accepts_byteStreamImpl, keyedAccepts_eq]
  exact h

end ThresholdLeanXmss.Mpc

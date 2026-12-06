module

import all VCVio.OracleComp.Constructions.SampleableType.Basic
public import ThresholdLeanXmssDkg.Proofs.Mpc.Draws

/-!
# The law of a block of fresh stream cells

Reading distinct fresh cells samples a uniform bit vector and records its bits in the cache.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- The stream cache after recording the bit at each indexed cell of a block. -/
private def fillCache (c : (StreamInput C →ₒ Bit).QueryCache) (x : ℕ → StreamInput C) (u : ℕ → Bit) :
    ℕ → (StreamInput C →ₒ Bit).QueryCache
  | 0 => c
  | m + 1 => (fillCache c x u m).cacheQuery (x m) (u m)

private theorem fillCache_congr (c : (StreamInput C →ₒ Bit).QueryCache) (x : ℕ → StreamInput C)
    {u u' : ℕ → Bit} : ∀ m, (∀ i < m, u i = u' i) → fillCache c x u m = fillCache c x u' m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [fillCache]
    rw [fillCache_congr c x m fun i hi => h i (by omega), h m (by omega)]

private theorem fillCache_of_ne (c : (StreamInput C →ₒ Bit).QueryCache) (x : ℕ → StreamInput C)
    (u : ℕ → Bit) (y : StreamInput C) : ∀ m, (∀ i < m, x i ≠ y) → fillCache c x u m y = c y
  | 0, _ => rfl
  | m + 1, h => by
    simp only [fillCache]
    rw [QueryCache.cacheQuery_of_ne _ _ (h m (by omega)).symm,
      fillCache_of_ne c x u y m fun i hi => h i (by omega)]

private theorem fillCache_at (c : (StreamInput C →ₒ Bit).QueryCache) (x : ℕ → StreamInput C)
    (u : ℕ → Bit) : ∀ m, (∀ i < m, ∀ j < m, x i = x j → i = j) → ∀ i < m,
      fillCache c x u m (x i) = some (u i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, inj, i, hi => by
    simp only [fillCache]
    by_cases e : i = m
    · subst e
      exact QueryCache.cacheQuery_self _ _ _
    · rw [QueryCache.cacheQuery_of_ne _ _ fun h => e (inj i hi m (by omega) h)]
      exact fillCache_at c x u m (fun a ha b hb => inj a (by omega) b (by omega)) i (by omega)

private theorem le_fillCache (c : (StreamInput C →ₒ Bit).QueryCache) (x : ℕ → StreamInput C)
    (u : ℕ → Bit) : ∀ m, (∀ i < m, ∀ j < m, x i = x j → i = j) → (∀ i < m, c (x i) = none) →
      c ≤ fillCache c x u m
  | 0, _, _ => le_rfl
  | m + 1, inj, fresh => by
    simp only [fillCache]
    refine (le_fillCache c x u m (fun a ha b hb => inj a (by omega) b (by omega))
      fun i hi => fresh i (by omega)).trans (QueryCache.le_cacheQuery _ ?_)
    rw [fillCache_of_ne c x u _ m fun i hi h => absurd (inj i (by omega) m (by omega) h) (by omega)]
    exact fresh m (by omega)

private theorem isSome_fillCache (c : (StreamInput C →ₒ Bit).QueryCache) (x : ℕ → StreamInput C)
    (u : ℕ → Bit) (y : StreamInput C) : ∀ m, (fillCache c x u m y).isSome →
      (∃ i < m, x i = y) ∨ (c y).isSome
  | 0, h => Or.inr h
  | m + 1, h => by
    simp only [fillCache] at h
    rcases (QueryCache.isSome_cacheQuery_apply_iff _ _).1 h with e | h
    · exact Or.inl ⟨m, by omega, e.symm⟩
    · rcases isSome_fillCache c x u y m h with ⟨i, hi, e⟩ | h
      · exact Or.inl ⟨i, by omega, e⟩
      · exact Or.inr h

/-- Reading past the end of the bit list returns the default zero bit. -/
private abbrev bitAt (l : List Bit) (i : ℕ) : Bit := l.getD i 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- **The law of a block.** The lazy reads of `m` distinct stream cells that are new in the cache
have the law of one uniform sample of `Vector Bit m`, with the cache filled by the sample. -/
private theorem blockLaw (x : ℕ → StreamInput C) (F : ℕ → StateT (World hs C) ProbComp Bit)
    (hF : ∀ b w, (F b).run w = (fun r => (r.1, (w.1, r.2))) <$>
      ((StreamInput C →ₒ Bit).randomOracle (x b)).run w.2) :
    ∀ (m : ℕ) (w : World hs C), (∀ i < m, ∀ j < m, x i = x j → i = j) →
      (∀ i < m, w.2 (x i) = none) →
      ((List.range m).mapM F).run w =
        (fun v : Vector Bit m => (v.toList, (w.1, fillCache w.2 x (bitAt v.toList) m))) <$>
          ($ᵗ (Vector Bit m))
  | 0, w, _, _ => by
    simp only [List.range_zero, List.mapM_nil, StateT.run_pure]
    rfl
  | m + 1, w, inj, fresh => by
    have ih := blockLaw x F hF m w (fun a ha b hb => inj a (by omega) b (by omega))
      fun i hi => fresh i (by omega)
    have last : ∀ v : Vector Bit m,
        fillCache w.2 x (bitAt v.toList) m (x m) = none := fun v => by
      rw [fillCache_of_ne _ _ _ _ m fun i hi h => absurd (inj i (by omega) m (by omega) h) (by omega)]
      exact fresh m (by omega)
    have e2 : ∀ (v : Vector Bit m) (b : Bit),
        fillCache w.2 x (bitAt (v.push b).toList) (m + 1) =
          (fillCache w.2 x (bitAt v.toList) m).cacheQuery (x m) b := fun v b => by
      simp only [fillCache, Vector.toList_push]
      rw [fillCache_congr w.2 x (u' := bitAt v.toList) m fun i hi => by
        simp [bitAt, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show i < v.toList.length by simpa using hi)]]
      simp [bitAt, List.getD_eq_getElem?_getD]
    rw [List.range_succ, List.mapM_append, StateT.run_bind, ih, bind_map_left,
      show ($ᵗ (Vector Bit (m + 1))) = Vector.push <$> ($ᵗ (Vector Bit m)) <*> ($ᵗ Bit) from rfl,
      seq_eq_bind_map, bind_map_left, map_bind]
    congr 1
    funext v
    simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, hF,
      QueryImpl.withCaching_run_none _ (last v)]
    simp only [StateT.run_pure, bind_pure_comp, Functor.map_map, map_pure]
    rw [← bind_pure_comp, map_eq_bind_pure_comp]
    refine congrArg (fun f => ($ᵗ Bit) >>= f) (funext fun u => ?_)
    show _ = pure ((v.push u).toList, w.1, fillCache w.2 x (bitAt (v.push u).toList) (m + 1))
    rw [e2 v u, Vector.toList_push]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The lazy reads of `m` cached stream cells give the cached values and keep the world. -/
private theorem blockSettled (x : ℕ → StreamInput C) (F : ℕ → StateT (World hs C) ProbComp Bit)
    (hF : ∀ b w, (F b).run w = (fun r => (r.1, (w.1, r.2))) <$>
      ((StreamInput C →ₒ Bit).randomOracle (x b)).run w.2) (u : ℕ → Bit) :
    ∀ (m : ℕ) (w : World hs C), (∀ i < m, w.2 (x i) = some (u i)) →
      ((List.range m).mapM F).run w = pure ((List.range m).map u, w)
  | 0, w, _ => by simp
  | m + 1, w, cached => by
    rw [List.range_succ, List.mapM_append, StateT.run_bind,
      blockSettled x F hF u m w fun i hi => cached i (by omega)]
    simp [hF, cached m (by omega)]

/-- A uniform value and its image under a bijection. -/
private theorem transports_uniform_equiv {α : Type} [SampleableType α] (φ : α ≃ α) :
    Transports 0 (fun a b : α => a = φ b) ($ᵗ α) ($ᵗ α) := by
  intro p q hpq
  rw [add_zero, ← SampleableType.prEvent_uniformSample_comp_of_bijective φ.bijective p]
  exact prEvent_mono _ _ _ fun b hb => hpq (φ b) b rfl hb

section Block

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)

/-- The element that a block of `elementBits` bits encodes. -/
private def blockEquiv : Vector Bit elementBits ≃ E :=
  (arrayVectorEquivFin Bit elementBits).trans K.encode.symm

/-- The element that a list of bits encodes in its first `elementBits` bits. -/
private abbrev blockValue (l : List Bit) : E := K.encode.symm fun b => bitAt l b

private theorem blockValue_toList (v : Vector Bit elementBits) : blockValue K v.toList = blockEquiv K v := by
  simp only [blockValue, blockEquiv, Equiv.trans_apply]
  congr 1
  funext b
  simp [bitAt, List.getD_eq_getElem?_getD, arrayVectorEquivFin]

private theorem encode_blockEquiv (v : Vector Bit elementBits) (b : Fin elementBits) :
    K.encode (blockEquiv K v) b = bitAt v.toList b := by
  simp [blockEquiv, bitAt, List.getD_eq_getElem?_getD, arrayVectorEquivFin]

private theorem blockValue_map (a : E) :
    blockValue K ((List.range elementBits).map fun i =>
      if h : i < elementBits then K.encode a ⟨i, h⟩ else 0) = a := by
  simp only [blockValue]
  rw [Equiv.symm_apply_eq]
  funext b
  simp [bitAt, List.getD_eq_getElem?_getD]

omit [Field E] [Algebra Bit E] in
private theorem cell_ne_block {n n' : KeyName C} {k k' : Seed} {ρ idx g g' : ℕ} {b b' : ℕ}
    (hb : b < elementBits) (hb' : b' < elementBits) (h : ¬ (n' = n ∧ g' = g)) :
    cell n' k' ρ (elementBits * g' + b') idx ≠ cell n k ρ (elementBits * g + b) idx := by
  intro e
  simp only [cell, Prod.mk.injEq] at e
  refine h ⟨e.1.1, ?_⟩
  have e2 := e.2.2.2
  simp only [elementBits] at hb hb' e2 ⊢
  omega

omit [Field E] [Algebra Bit E] in
private theorem cell_block_inj {n : KeyName C} {k : Seed} {ρ idx g : ℕ} :
    ∀ i < elementBits, ∀ j < elementBits,
      cell n k ρ (elementBits * g + i) idx = cell n k ρ (elementBits * g + j) idx → i = j := by
  intro i _ j _ e
  simp only [cell, Prod.mk.injEq] at e
  omega

/-- The hidden blocks of the round label `ρ` and the index `idx` in the two worlds. The block of
`elementBits` stream inputs of element `g` of a hidden name is new in the two worlds, or it encodes
in the real world the element of the emulated world plus `δ n g`. -/
abbrev BlockCells (D : Coalition C) (keyL keyR : KeyName C → Seed) (ρ idx : ℕ)
    (δ : KeyName C → ℕ → E) (wL wR : World hs C) : Prop :=
  ∀ n g, Hidden D n →
    (∀ b : Fin elementBits, wL.2 (cell n (keyL n) ρ (elementBits * g + b) idx) = none ∧
      wR.2 (cell n (keyR n) ρ (elementBits * g + b) idx) = none) ∨
    ∃ aL aR : E,
      (∀ b : Fin elementBits,
        wL.2 (cell n (keyL n) ρ (elementBits * g + b) idx) = some (K.encode aL b)) ∧
      (∀ b : Fin elementBits,
        wR.2 (cell n (keyR n) ρ (elementBits * g + b) idx) = some (K.encode aR b)) ∧
      aL = aR + δ n g

/-- **Block invariant**. The hash caches agree and the stream caches grow only at the current
label. Each hidden block satisfies the specified shift relation. -/
structure BlockInv (D : Coalition C) (keyL keyR : KeyName C → Seed) (ρ idx : ℕ)
    (δ : KeyName C → ℕ → E) (cL cR wL wR : World hs C) : Prop where
  hash : wL.1 = wR.1
  leL : cL ≤ wL
  leR : cR ≤ wR
  newL : ∀ x, (wL.2 x).isSome → (cL.2 x).isSome ∨ x.2.1 = ρ
  newR : ∀ x, (wR.2 x).isSome → (cR.2 x).isSome ∨ x.2.1 = ρ
  blocks : BlockCells K D keyL keyR ρ idx δ wL wR

omit [Field E] [Algebra Bit E] in
private theorem hiddenStream_run (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (n : KeyName C) (h : Hidden D n) (k : Seed) (ρ idx pos : ℕ) (w : World hs C) :
    (simulateQ worldImpl ((hiddenHash real D).stream n k ρ idx pos)).run w =
      (fun r => (r.1, (w.1, r.2))) <$>
        ((StreamInput C →ₒ Bit).randomOracle (cell n k ρ pos idx)).run w.2 := by
  simp [hiddenHash, h, worldImpl, cell]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem aligned_eq {γ α : Type} (l : List γ) (a b : List α)
    (h : Aligned (fun _ x y => x = y) l a b) : a = b := by
  obtain ⟨la, lb, hk⟩ := h
  refine List.ext_getElem? fun k => ?_
  by_cases hk' : k < l.length
  · obtain ⟨x, y, hx, hy, rfl⟩ := hk k (l[k]'hk') (List.getElem?_eq_getElem hk')
    rw [hx, hy]
  · rw [List.getElem?_eq_none_iff.2 (by omega), List.getElem?_eq_none_iff.2 (by omega)]

/-- The reads of the block of element `g` of one stream in the two runs. Under a known key the two
runs read one block. Under a hidden key the real block encodes the emulated element plus `δ n g`. -/
private theorem blockRead_transports (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (keyL keyR : KeyName C → Seed) (ρ idx : ℕ) (δ : KeyName C → ℕ → E) (cL cR : World hs C)
    (n : KeyName C) (kL kR : Seed) (g : ℕ)
    (hidden : Hidden D n → kL = keyL n ∧ kR = keyR n) (known : ¬ Hidden D n → kL = kR)
    (wL wR : World hs C) (inv : BlockInv K D keyL keyR ρ idx δ cL cR wL wR) :
    Transports 0
      (fun a b : List Bit × World hs C =>
        a.1.length = elementBits ∧ b.1.length = elementBits ∧
          blockValue K a.1 = blockValue K b.1 + (if Hidden D n then δ n g else 0) ∧
          BlockInv K D keyL keyR ρ idx δ cL cR a.2 b.2)
      (((List.range elementBits).mapM fun b =>
        simulateQ worldImpl ((hiddenHash real D).stream n kL ρ idx (elementBits * g + b))).run wL)
      (((List.range elementBits).mapM fun b =>
        simulateQ worldImpl ((hiddenHash real D).stream n kR ρ idx (elementBits * g + b))).run
          wR) := by
  by_cases h : Hidden D n
  · obtain ⟨rfl, rfl⟩ := hidden h
    simp only [h, ite_true]
    have hFL := fun b w => hiddenStream_run real D n h (keyL n) ρ idx (elementBits * g + b) w
    have hFR := fun b w => hiddenStream_run real D n h (keyR n) ρ idx (elementBits * g + b) w
    rcases inv.blocks n g h with fresh | ⟨aL, aR, hL, hR, hδ⟩
    · rw [blockLaw (fun b => cell n (keyL n) ρ (elementBits * g + b) idx) _ hFL elementBits wL
          cell_block_inj fun i hi => (fresh ⟨i, hi⟩).1,
        blockLaw (fun b => cell n (keyR n) ρ (elementBits * g + b) idx) _ hFR elementBits wR
          cell_block_inj fun i hi => (fresh ⟨i, hi⟩).2]
      refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
        (transports_map_map (transports_uniform_equiv
          (((blockEquiv K).trans (Equiv.addRight (δ n g))).trans (blockEquiv K).symm)) _ _)
      rintro a b ⟨u, v, huv, rfl, rfl⟩
      have hu : blockEquiv K u = blockEquiv K v + δ n g := by
        rw [huv]
        simp
      refine ⟨by simp, by simp, by
        rw [blockValue_toList, blockValue_toList, hu], ?_⟩
      exact
        { hash := inv.hash
          leL := ⟨inv.leL.1, inv.leL.2.trans (le_fillCache _ _ _ _ cell_block_inj
            fun i hi => (fresh ⟨i, hi⟩).1)⟩
          leR := ⟨inv.leR.1, inv.leR.2.trans (le_fillCache _ _ _ _ cell_block_inj
            fun i hi => (fresh ⟨i, hi⟩).2)⟩
          newL := fun x hx => by
            rcases isSome_fillCache _ _ _ x _ hx with ⟨i, -, rfl⟩ | hx
            · exact Or.inr rfl
            · exact inv.newL x hx
          newR := fun x hx => by
            rcases isSome_fillCache _ _ _ x _ hx with ⟨i, -, rfl⟩ | hx
            · exact Or.inr rfl
            · exact inv.newR x hx
          blocks := fun n' g' h' => by
            by_cases same : n' = n ∧ g' = g
            · obtain ⟨rfl, rfl⟩ := same
              refine Or.inr ⟨blockEquiv K u, blockEquiv K v, fun b => ?_, fun b => ?_, hu⟩
              · show fillCache _ (fun b => cell n' (keyL n') ρ (elementBits * g' + b) idx) _ _
                  (cell n' (keyL n') ρ (elementBits * g' + b) idx) = _
                rw [fillCache_at _ _ _ _ cell_block_inj b b.2, encode_blockEquiv]
              · show fillCache _ (fun b => cell n' (keyR n') ρ (elementBits * g' + b) idx) _ _
                  (cell n' (keyR n') ρ (elementBits * g' + b) idx) = _
                rw [fillCache_at _ _ _ _ cell_block_inj b b.2, encode_blockEquiv]
            · have eL := fun b : Fin elementBits => fillCache_of_ne wL.2
                (fun b => cell n (keyL n) ρ (elementBits * g + b) idx) (bitAt u.toList)
                (cell n' (keyL n') ρ (elementBits * g' + b) idx) elementBits
                fun i hi => (cell_ne_block hi b.2 same).symm
              have eR := fun b : Fin elementBits => fillCache_of_ne wR.2
                (fun b => cell n (keyR n) ρ (elementBits * g + b) idx) (bitAt v.toList)
                (cell n' (keyR n') ρ (elementBits * g' + b) idx) elementBits
                fun i hi => (cell_ne_block hi b.2 same).symm
              show (∀ b : Fin elementBits, fillCache _ _ _ _ _ = none ∧ fillCache _ _ _ _ _ = none) ∨
                ∃ aL aR : E, (∀ b : Fin elementBits, fillCache _ _ _ _ _ = _) ∧
                  (∀ b : Fin elementBits, fillCache _ _ _ _ _ = _) ∧ aL = aR + δ n' g'
              simp only [eL, eR]
              exact inv.blocks n' g' h' }
    · have hu : ∀ (k : Seed) (w : World hs C) (a : E),
          (∀ b : Fin elementBits, w.2 (cell n k ρ (elementBits * g + b) idx) = some (K.encode a b)) →
          ∀ i < elementBits, w.2 (cell n k ρ (elementBits * g + i) idx) =
            some (if h : i < elementBits then K.encode a ⟨i, h⟩ else 0) := fun k w a hc i hi => by
        simp only [hi, ↓reduceDIte]
        exact hc ⟨i, hi⟩
      rw [blockSettled _ _ hFL _ elementBits wL (hu _ wL aL hL),
        blockSettled _ _ hFR _ elementBits wR (hu _ wR aR hR)]
      exact transports_pure _ _ _ ⟨by simp, by simp, by rw [blockValue_map, blockValue_map, hδ], inv⟩
  · obtain rfl := known h
    simp only [h, ite_false, add_zero]
    have e : ∀ pos (w : World hs C),
        (simulateQ worldImpl ((hiddenHash real D).stream n kL ρ idx pos)).run w =
          (simulateQ worldImpl (Dkg.liftStreams (C := C) (real.stream n kL ρ idx pos))).run w :=
      fun pos w => by simp [hiddenHash, h]
    refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
      (transports_mapM (BlockInv K D keyL keyR ρ idx δ cL cR) (fun (_ : ℕ) (x y : Bit) => x = y)
        (List.range elementBits) _ _ (fun pos _ wL' wR' inv' => by
          rw [e, e]
          refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
            (transports_liftStreams (real.stream n kL ρ idx (elementBits * g + pos)) wL' wR'
              inv'.hash)
          rintro a b ⟨e1, e2, e3, e4, e5⟩
          refine ⟨e1, ?_⟩
          exact
            { hash := e2
              leL := ⟨inv'.leL.1.trans e5, by rw [e3]; exact inv'.leL.2⟩
              leR := ⟨inv'.leR.1.trans (by rw [← e2, ← inv'.hash]; exact e5), by
                rw [e4]; exact inv'.leR.2⟩
              newL := fun x hx => inv'.newL x (by rw [← e3]; exact hx)
              newR := fun x hx => inv'.newR x (by rw [← e4]; exact hx)
              blocks := fun n' g' h' => by rw [e3, e4]; exact inv'.blocks n' g' h' })
        wL wR inv)
    rintro a b ⟨al, inv'⟩
    refine ⟨by simp [al.1], by simp [al.2.1], by rw [aligned_eq _ _ _ al], inv'⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem bitAt_append_left (l l' : List Bit) {i : ℕ} (h : i < l.length) :
    bitAt (l ++ l') i = bitAt l i := by
  simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem bitAt_append_right (l l' : List Bit) (i : ℕ) : bitAt (l ++ l') (l.length + i) = bitAt l' i := by
  simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

/-- Element `g` of the elements that a list of bits encodes. -/
private abbrev valueAt (l : List Bit) (g : ℕ) : E :=
  K.encode.symm fun b => bitAt l (elementBits * g + b)

/-- The reads of the first `count` blocks of one stream in the two runs. -/
private theorem blocks_transports (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (keyL keyR : KeyName C → Seed) (ρ idx : ℕ) (δ : KeyName C → ℕ → E) (cL cR : World hs C)
    (n : KeyName C) (kL kR : Seed)
    (hidden : Hidden D n → kL = keyL n ∧ kR = keyR n) (known : ¬ Hidden D n → kL = kR) :
    ∀ (count : ℕ) (wL wR : World hs C), BlockInv K D keyL keyR ρ idx δ cL cR wL wR →
      Transports 0
        (fun a b : List Bit × World hs C =>
          a.1.length = elementBits * count ∧ b.1.length = elementBits * count ∧
            (∀ g < count, valueAt K a.1 g = valueAt K b.1 g + (if Hidden D n then δ n g else 0)) ∧
            BlockInv K D keyL keyR ρ idx δ cL cR a.2 b.2)
        (((List.range (elementBits * count)).mapM fun pos =>
          simulateQ worldImpl ((hiddenHash real D).stream n kL ρ idx pos)).run wL)
        (((List.range (elementBits * count)).mapM fun pos =>
          simulateQ worldImpl ((hiddenHash real D).stream n kR ρ idx pos)).run wR)
  | 0, wL, wR, inv => by
    simp only [Nat.mul_zero, List.range_zero, List.mapM_nil, StateT.run_pure]
    exact transports_pure _ _ _ ⟨rfl, rfl, fun g hg => absurd hg (Nat.not_lt_zero _), inv⟩
  | c + 1, wL, wR, inv => by
    rw [show elementBits * (c + 1) = elementBits * c + elementBits by ring, List.range_add,
      List.mapM_append, List.mapM_append, List.mapM_map, List.mapM_map]
    have step := transports_bind_run (ε' := 0)
      (S := fun (a b : List Bit × World hs C) =>
        a.1.length = elementBits * c + elementBits ∧ b.1.length = elementBits * c + elementBits ∧
          (∀ g < c + 1, valueAt K a.1 g = valueAt K b.1 g + (if Hidden D n then δ n g else 0)) ∧
          BlockInv K D keyL keyR ρ idx δ cL cR a.2 b.2)
      (f := fun xs => (List.range elementBits).mapM (fun b => simulateQ worldImpl
        ((hiddenHash real D).stream n kL ρ idx (elementBits * c + b))) >>= fun ys => pure (xs ++ ys))
      (g := fun xs => (List.range elementBits).mapM (fun b => simulateQ worldImpl
        ((hiddenHash real D).stream n kR ρ idx (elementBits * c + b))) >>= fun ys => pure (xs ++ ys))
      (blocks_transports real D keyL keyR ρ idx δ cL cR n kL kR hidden known c wL wR inv)
      fun a b hab => by
        obtain ⟨la, lb, va, inv'⟩ := hab
        have rest := transports_bind_run (ε := 0) (ε' := 0)
          (S := fun (a' b' : List Bit × World hs C) =>
            a'.1.length = elementBits * c + elementBits ∧
              b'.1.length = elementBits * c + elementBits ∧
              (∀ g < c + 1, valueAt K a'.1 g = valueAt K b'.1 g +
                (if Hidden D n then δ n g else 0)) ∧
              BlockInv K D keyL keyR ρ idx δ cL cR a'.2 b'.2)
          (f := fun ys => pure (a.1 ++ ys)) (g := fun ys => pure (b.1 ++ ys))
          (blockRead_transports K real D keyL keyR ρ idx δ cL cR n kL kR c hidden known a.2 b.2
            inv')
          fun a' b' hab' => by
            obtain ⟨la', lb', va', inv''⟩ := hab'
            simp only [StateT.run_pure]
            refine transports_pure _ _ _ ⟨by simp [la, la'], by simp [lb, lb'], fun g hg => ?_,
              inv''⟩
            by_cases hgc : g < c
            · have e : ∀ (l l' : List Bit), l.length = elementBits * c →
                  valueAt K (l ++ l') g = valueAt K l g := fun l l' hl => by
                simp only [valueAt]
                congr 1
                funext b
                refine bitAt_append_left l l' ?_
                rw [hl]
                have hb := b.2
                calc elementBits * g + b < elementBits * g + elementBits := by omega
                  _ = elementBits * (g + 1) := by ring
                  _ ≤ elementBits * c := Nat.mul_le_mul_left _ hgc
              rw [e a.1 a'.1 la, e b.1 b'.1 lb]
              exact va g hgc
            · obtain rfl : g = c := by omega
              have e : ∀ (l l' : List Bit), l.length = elementBits * g →
                  valueAt K (l ++ l') g = blockValue K l' := fun l l' hl => by
                simp only [valueAt, blockValue]
                congr 1
                funext b
                rw [← hl, bitAt_append_right]
              rw [e a.1 a'.1 la, e b.1 b'.1 lb]
              exact va'
        rw [zero_add] at rest
        exact rest
    rw [zero_add] at step
    exact step

/-- One stream of elements is equal in the two runs under a known key, and under a hidden key the
real element is the emulated element plus `δ n g`. -/
theorem elementDraw_shift (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (keyL keyR : KeyName C → Seed) (ρ idx : ℕ) (δ : KeyName C → ℕ → E) (cL cR : World hs C)
    (n : KeyName C) (kL kR : Seed) (count : ℕ)
    (hidden : Hidden D n → kL = keyL n ∧ kR = keyR n) (known : ¬ Hidden D n → kL = kR)
    (wL wR : World hs C) (inv : BlockInv K D keyL keyR ρ idx δ cL cR wL wR) :
    Transports 0
      (fun a b : (ℕ → E) × World hs C =>
        (∀ g < count, a.1 g = b.1 g + (if Hidden D n then δ n g else 0)) ∧
          BlockInv K D keyL keyR ρ idx δ cL cR a.2 b.2)
      ((simulateQ worldImpl ((elementCodec (hiddenHash real D) K).draw n kL ρ idx count)).run wL)
      ((simulateQ worldImpl ((elementCodec (hiddenHash real D) K).draw n kR ρ idx count)).run
        wR) := by
  have form : ∀ (k : Seed) (w : World hs C),
      (simulateQ worldImpl ((elementCodec (hiddenHash real D) K).draw n k ρ idx count)).run w =
        (fun p : List Bit × World hs C => ((fun g => valueAt K p.1 g : ℕ → E), p.2)) <$>
          ((List.range (elementBits * count)).mapM fun pos =>
            simulateQ worldImpl ((hiddenHash real D).stream n k ρ idx pos)).run w := by
    intro k w
    simp only [elementCodec, prgBits, simulateQ_bind, simulateQ_pure, simulateQ_mapM,
      StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind]
  rw [form, form]
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (transports_map_map (blocks_transports K real D keyL keyR ρ idx δ cL cR n kL kR hidden known
      count wL wR inv) _ _)
  rintro a b ⟨a₀, b₀, ⟨-, -, h1, h2⟩, rfl, rfl⟩
  exact ⟨h1, h2⟩

end Block

section Prss

variable {E P : Type} [Field E] [Algebra Bit E]

omit [Field E] [Algebra Bit E] in
/-- If each named draw preserves the world relation and couples the codec outputs, the full PRSS
draw couples the operator's term and pair outputs. -/
theorem prssDraws_transports_of {Rv : Type} [Zero Rv]
    (R : Run C P) (ρ idx : ℕ) (J : World hs C → World hs C → Prop) (i : C.Party)
    (count : ℕ) (codec : Codec (StreamWorld hs C) C E Rv)
    (Q : KeyName C → (ℕ → Rv) → (ℕ → Rv) → Prop)
    (draw : ∀ n kL kR, (Hidden R.D n → kL = R.keyL n ∧ kR = R.keyR n) → (¬ Hidden R.D n → kL = kR) →
      ∀ wL wR, J wL wR →
        Transports 0
          (fun a b : (ℕ → Rv) × World hs C =>
            Q n a.1 b.1 ∧ J a.2 b.2)
          ((simulateQ worldImpl (codec.draw n kL ρ idx count)).run wL)
          ((simulateQ worldImpl (codec.draw n kR ρ idx count)).run wR))
    (wL wR : World hs C) (inv : J wL wR) :
    Transports 0
      (fun a b : PrssOutput C Rv × World hs C =>
        ((∀ T, if i ∈ C.holders T then Q (.term T) (a.1.1 T) (b.1.1 T)
            else a.1.1 T = 0 ∧ b.1.1 T = 0) ∧
          ∀ j, if h : j = i then a.1.2 j = 0 ∧ b.1.2 j = 0
            else Q (.pair (C.pairOf i j (Ne.symm h))) (a.1.2 j) (b.1.2 j)) ∧
        J a.2 b.2)
      ((simulateQ worldImpl (prssDraws codec
        (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)) ρ idx count)).run wL)
      ((simulateQ worldImpl (prssDraws codec
        (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)) ρ idx count)).run wR) := by
  have terms : ∀ T ∈ C.terms, ∀ wL' wR', J wL' wR' →
      Transports 0
        (fun a b : (ℕ → Rv) × World hs C =>
          (if i ∈ C.holders T then Q (.term T) a.1 b.1 else a.1 = 0 ∧ b.1 = 0) ∧
            J a.2 b.2)
        ((simulateQ worldImpl (if (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).self ∈
            C.holders T then codec.draw (.term T)
              ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.term T) ρ idx count
          else pure fun _ => 0)).run wL')
        ((simulateQ worldImpl (if (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).self ∈
            C.holders T then codec.draw (.term T)
              ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.term T) ρ idx count
          else pure fun _ => 0)).run wR') := by
    intro T _ wL' wR' inv'
    by_cases hT : i ∈ C.holders T
    · have kL : (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.term T =
          R.dealing.seed T := by simp [contextOf, prssOf, keysOn, hT]
      have kR : (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.term T =
          R.emuSeeds T := by simp [contextOf, prssOf, keysOn, hT]
      simp only [contextOf, hT, ite_true] at kL kR ⊢
      rw [kL, kR]
      refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
        (draw (.term T) (R.dealing.seed T) (R.emuSeeds T) (fun _ => ⟨rfl, rfl⟩) (fun h => ?_)
          wL' wR' inv')
      · rintro a b ⟨h1, h2⟩
        exact ⟨h1, h2⟩
      · have known : KnownTo R.D.1 T := by
          by_contra no
          exact h no
        simp [Run.emuSeeds, Dealing.emuSeeds, known]
    · simp only [contextOf, hT, ite_false, simulateQ_pure, StateT.run_pure]
      exact transports_pure _ _ _ ⟨⟨rfl, rfl⟩, inv'⟩
  have pairs : ∀ j ∈ C.parties, ∀ wL' wR', J wL' wR' →
      Transports 0
        (fun a b : (ℕ → Rv) × World hs C =>
          (if h : j = i then a.1 = 0 ∧ b.1 = 0
            else Q (.pair (C.pairOf i j (Ne.symm h))) a.1 b.1) ∧
            J a.2 b.2)
        ((simulateQ worldImpl (if h : j = (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair
            i)).self then pure fun _ => 0
          else codec.draw
            (.pair (C.pairOf (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).self j
              (Ne.symm h)))
            ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j) ρ idx count)).run
          wL')
        ((simulateQ worldImpl (if h : j = (contextOf i (keysOn R.param R.emuSeeds R.emuPairs
            i)).self then pure fun _ => 0
          else codec.draw
            (.pair (C.pairOf (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).self j
              (Ne.symm h)))
            ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j) ρ idx count)).run
          wR') := by
    intro j _ wL' wR' inv'
    by_cases hj : j = i
    · show Transports 0 _
        ((simulateQ worldImpl (if h : j = i then pure fun _ => 0
          else codec.draw (.pair (C.pairOf i j (Ne.symm h)))
            ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j) ρ idx count)).run
          wL')
        ((simulateQ worldImpl (if h : j = i then pure fun _ => 0
          else codec.draw (.pair (C.pairOf i j (Ne.symm h)))
            ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j) ρ idx count)).run
          wR')
      rw [dite_eq_left hj, dite_eq_left hj]
      simp only [simulateQ_pure, StateT.run_pure]
      exact transports_pure _ _ _ ⟨by rw [dite_eq_left hj]; exact ⟨rfl, rfl⟩, inv'⟩
    · have kL : (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j =
          R.dealing.pair (C.pairOf i j (Ne.symm hj)) := by simp [contextOf, prssOf, keysOn, hj]
      have kR : (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j =
          R.emuPairs (C.pairOf i j (Ne.symm hj)) := by simp [contextOf, prssOf, keysOn, hj]
      show Transports 0 _
        ((simulateQ worldImpl (if h : j = i then pure fun _ => 0
          else codec.draw (.pair (C.pairOf i j (Ne.symm h)))
            ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j) ρ idx count)).run
          wL')
        ((simulateQ worldImpl (if h : j = i then pure fun _ => 0
          else codec.draw (.pair (C.pairOf i j (Ne.symm h)))
            ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j) ρ idx count)).run
          wR')
      rw [dite_eq_right hj, dite_eq_right hj, kL, kR]
      refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
        (draw (.pair (C.pairOf i j (Ne.symm hj))) (R.dealing.pair (C.pairOf i j (Ne.symm hj)))
          (R.emuPairs (C.pairOf i j (Ne.symm hj))) (fun _ => ⟨rfl, rfl⟩)
          (fun h => by unfold Run.emuPairs; exact (ite_eq_right h).symm) wL' wR' inv')
      rintro a b ⟨h1, h2⟩
      exact ⟨by rw [dite_eq_right hj]; exact h1, h2⟩
  unfold prssDraws
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_mapM]
  have step := transports_bind_run (ε' := 0)
    (S := fun (a b : PrssOutput C Rv × World hs C) =>
      ((∀ T, if i ∈ C.holders T then Q (.term T) (a.1.1 T) (b.1.1 T)
          else a.1.1 T = 0 ∧ b.1.1 T = 0) ∧
        ∀ j, if h : j = i then a.1.2 j = 0 ∧ b.1.2 j = 0
          else Q (.pair (C.pairOf i j (Ne.symm h))) (a.1.2 j) (b.1.2 j)) ∧
      J a.2 b.2)
    (transports_mapM (J)
      (fun (T : C.Term) (x y : ℕ → Rv) =>
        if i ∈ C.holders T then Q (.term T) x y else x = 0 ∧ y = 0)
      C.terms _ _ terms wL wR inv)
    (f := fun r => C.parties.mapM (fun j => simulateQ worldImpl
        (if h : j = (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).self then
          pure fun _ => 0
        else codec.draw
          (.pair (C.pairOf (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).self j
            (Ne.symm h)))
          ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j) ρ idx count)) >>=
      fun Z => pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0,
        fun j => Z.getD j.val fun _ => 0))
    (g := fun r => C.parties.mapM (fun j => simulateQ worldImpl
        (if h : j = (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).self then
          pure fun _ => 0
        else codec.draw
          (.pair (C.pairOf (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).self j
            (Ne.symm h)))
          ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j) ρ idx count)) >>=
      fun Z => pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0,
        fun j => Z.getD j.val fun _ => 0))
    fun a b hab => by
      obtain ⟨⟨_, _, hk⟩, inv'⟩ := hab
      have rest := transports_bind_run (ε := 0) (ε' := 0)
        (S := fun (a' b' : PrssOutput C Rv × World hs C) =>
          ((∀ T, if i ∈ C.holders T then Q (.term T) (a'.1.1 T) (b'.1.1 T)
              else a'.1.1 T = 0 ∧ b'.1.1 T = 0) ∧
            ∀ j, if h : j = i then a'.1.2 j = 0 ∧ b'.1.2 j = 0
              else Q (.pair (C.pairOf i j (Ne.symm h))) (a'.1.2 j) (b'.1.2 j)) ∧
          J a'.2 b'.2)
        (transports_mapM (J)
          (fun (j : C.Party) (x y : ℕ → Rv) =>
            if h : j = i then x = 0 ∧ y = 0 else Q (.pair (C.pairOf i j (Ne.symm h))) x y)
          C.parties _ _ pairs a.2 b.2 inv')
        (f := fun Z => pure (fun T => a.1.getD (C.terms.idxOf T) fun _ => 0,
          fun j => Z.getD j.val fun _ => 0))
        (g := fun Z => pure (fun T => b.1.getD (C.terms.idxOf T) fun _ => 0,
          fun j => Z.getD j.val fun _ => 0))
        fun a' b' hab' => by
          obtain ⟨⟨_, _, hk'⟩, inv''⟩ := hab'
          simp only [StateT.run_pure]
          refine transports_pure _ _ _ ⟨⟨fun T => ?_, fun j => ?_⟩, inv''⟩
          · obtain ⟨x, y, hx, hy, hq⟩ := hk (C.terms.idxOf T) T
              (List.getElem?_idxOf (ThresholdLeanXmss.Dkg.mem_terms T))
            show if i ∈ C.holders T then Q (.term T) (a.1.getD (C.terms.idxOf T) fun _ => 0)
                (b.1.getD (C.terms.idxOf T) fun _ => 0)
              else (a.1.getD (C.terms.idxOf T) fun _ => 0) = 0 ∧
                (b.1.getD (C.terms.idxOf T) fun _ => 0) = 0
            simp only [List.getD_eq_getElem?_getD, hx, hy, Option.getD_some]
            exact hq
          · obtain ⟨x, y, hx, hy, hq⟩ := hk' j.val j (by simp [Committee.parties])
            show if h : j = i then (a'.1.getD j.val fun _ => 0) = 0 ∧ (b'.1.getD j.val fun _ => 0) = 0
              else Q (.pair (C.pairOf i j (Ne.symm h))) (a'.1.getD j.val fun _ => 0)
                (b'.1.getD j.val fun _ => 0)
            simp only [List.getD_eq_getElem?_getD, hx, hy, Option.getD_some]
            exact hq
      rw [zero_add] at rest
      exact rest
  rw [zero_add] at step
  exact step

end Prss

end ThresholdLeanXmss.Mpc

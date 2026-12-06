module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckSlice

/-!
# The halving steps of the check in an honest run

With no corrupt operator and all operators live, a halving step reshares the two inner products,
opens one common coin and folds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal Finset

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E P : Type}

section Forms

variable [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (K : Constants C E) (N : ℕ)

/-- The reshare of halving step `j` at one entry is a program of one round. -/
private theorem halvingReshareAt_eq (j : ℕ) (e : HeadEntry C P E) :
    halvingReshareAt hash K N j e =
      oneRound (checkDraws hash K e.1.ctx 0 2 e.2.2.label)
        (reshareOut hash K e.1.ctx (productValues K e.1.ctx (halvingProducts N j e.2.1)) 2)
        (fun rz inbox => pure (some ((e.1, e.2.1, reshareRun hash K e.1.ctx 2
            (reshareZ hash K e.1.ctx (productValues K e.1.ctx (halvingProducts N j e.2.1)) 2
              rz inbox) e.2.2),
          reshareZ hash K e.1.ctx (productValues K e.1.ctx (halvingProducts N j e.2.1)) 2
            rz inbox))) := by
  unfold halvingReshareAt
  rw [extendMult_run, map_oneRound]
  rfl

/-- The coin of halving step `j` at one entry is a program of one round. -/
private theorem halvingCoinAt_eq (j : ℕ) (x : HeadEntry C P E × Shares C E) :
    halvingCoinAt hash K N j x =
      oneRound (checkDraws hash K x.1.1.ctx 1 1 x.1.2.2.label)
        (fun rz => openShOut x.1.1.ctx (conv K x.1.1.ctx rz.1) 1)
        (fun rz inbox => pure (if openShOk K x.1.1.ctx (conv K x.1.1.ctx rz.1) 1 inbox then
          (fun τ : List E => some (x.1.1, halvingNext K N x.1.1.ctx j x.1.2.1 x.2 (τ.getD 0 0),
            ({ x.1.2.2 with label := x.1.2.2.label + 1 } : RunState C)))
            (vector 1 (openShValue K x.1.1.ctx (conv K x.1.1.ctx rz.1) inbox))
          else none)) := by
  unfold halvingCoinAt
  rw [coin_run, map_oneRound]
  congr 1
  funext rz inbox
  by_cases ok : openShOk K x.1.1.ctx (conv K x.1.1.ctx rz.1) 1 inbox <;> simp [ok]

end Forms

section Claim

variable [Field E] [Algebra Bit E] (K : Constants C E) (N : ℕ)

variable {K} in
private theorem _root_.ThresholdLeanXmss.Dkg.IsShamir.ite {f : C.Party → E} {a : E} (hf : IsShamir K f a) (c : Prop) [Decidable c] :
    IsShamir K (fun i => if c then f i else 0) (if c then a else 0) := by
  split_ifs
  · exact hf
  · exact IsShamir.const K 0

/-- The high half of a vector of `length` elements, with zeros past the end. -/
private def highHalf (length : ℕ) (v : ℕ → E) : ℕ → E := fun k =>
  if k + halvedLength length < length then v (k + halvedLength length) else 0

/-- If the Shamir shares encode the inner product and the reshared values sum to the required
products, the folded shares encode the inner product after halving. -/
private theorem halvingNext_claim [CharP E 2] (ctx : C.Party → Context C) (self : ∀ i, (ctx i).self = i)
    (j : ℕ) (acc : C.Party → (ℕ → E) × (ℕ → E) × E) (p : C.Party → Shares C E) (r : E)
    (a b : ℕ → E) (hA : ∀ k, IsShamir K (fun i => (acc i).1 k) (a k))
    (hB : ∀ k, IsShamir K (fun i => (acc i).2.1 k) (b k))
    (claim : IsShamir K (fun i => (acc i).2.2)
      (∑ k ∈ range (halvedLength^[j] (sliceWidth N)), a k * b k))
    (pAgree : ∀ T i k, i ∈ C.holders T → k ∈ C.holders T → ∀ g, p i T g = p k T g)
    (pTotal : ∀ g < 2, ∑ T, p (K.owner T) T g =
      ∑ i, productValues K (ctx i) (halvingProducts N j (acc i)) g) :
    let length := halvedLength^[j] (sliceWidth N)
    let a' := fun k => a k + r * (a k + highHalf length a k)
    let b' := fun k => b k + r * (b k + highHalf length b k)
    (∀ k, IsShamir K (fun i => (halvingNext K N (ctx i) j (acc i) (p i) r).1 k) (a' k)) ∧
      (∀ k, IsShamir K (fun i => (halvingNext K N (ctx i) j (acc i) (p i) r).2.1 k) (b' k)) ∧
      IsShamir K (fun i => (halvingNext K N (ctx i) j (acc i) (p i) r).2.2)
        (∑ k ∈ range (halvedLength^[j + 1] (sliceWidth N)), a' k * b' k) := by
  intro length a' b'
  set half := halvedLength length with hhalf
  have hiA : ∀ k, IsShamir K (fun i => highHalf length (acc i).1 k) (highHalf length a k) :=
    fun k => (hA (k + half)).ite _
  have hiB : ∀ k, IsShamir K (fun i => highHalf length (acc i).2.1 k) (highHalf length b k) :=
    fun k => (hB (k + half)).ite _
  have foldA : ∀ k, IsShamir K (fun i => (acc i).1 k + r * ((acc i).1 k +
      highHalf length (acc i).1 k)) (a' k) := fun k =>
    (hA k).add (((hA k).add (hiA k)).mul_left r)
  have foldB : ∀ k, IsShamir K (fun i => (acc i).2.1 k + r * ((acc i).2.1 k +
      highHalf length (acc i).2.1 k)) (b' k) := fun k =>
    (hB k).add (((hB k).add (hiB k)).mul_left r)
  refine ⟨foldA, foldB, ?_⟩
  set pc : Shares C E := fun T => p (K.owner T) T with hpc
  have convP : ∀ i g, conv K (ctx i) (p i) g = conv K (ctx i) pc g := fun i g =>
    conv_congr_held K (ctx i) _ _ g fun T hT => pAgree T i (K.owner T) ((self i) ▸ hT)
      (K.owner_held T) g
  have t0 : ∑ T, pc T 0 = ∑ k ∈ range half, a k * b k := by
    rw [pTotal 0 (by omega)]
    simp only [productValues, halvingProducts, List.getElem?_cons_zero]
    exact sum_productShare_shamir K ctx self _ _ a b half hA hB
  have t1 : ∑ T, pc T 1 = ∑ k ∈ range half,
      (a k + highHalf length a k) * (b k + highHalf length b k) := by
    rw [pTotal 1 (by omega)]
    simp only [productValues, halvingProducts, List.getElem?_cons_succ, List.getElem?_cons_zero]
    exact sum_productShare_shamir K ctx self _ _ _ _ half (fun k => (hA k).add (hiA k))
      (fun k => (hB k).add (hiB k))
  have share0 := isShamir_conv K pc 0 ctx self
  have share1 := isShamir_conv K pc 1 ctx self
  rw [t0] at share0
  rw [t1] at share1
  have next := (share0.add ((claim.add share1).mul_right r)).add (share1.mul_right (r ^ 2))
  refine next.congr (fun i => ?_) ?_
  · simp only [halvingNext, convP]
  · have padded := sum_range_padded a b length
    simp only at padded
    rw [padded, Function.iterate_succ_apply', sum_range_halving_fold]
    simp only [highHalf]
    ring

end Claim

section Step

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E) (N : ℕ)

/-- **Honest halving entries.** Each operator has its dealt keys and the expected label. Holders
agree on their views. The vectors and their inner product have Shamir sharings. -/
def HalvingClean (seeds : C.Term → Seed) (pairSeed : C.Pair → Seed) (ρ j : ℕ)
    (ent : C.Party → HeadEntry C P E) : Prop :=
  (∀ i, (ent i).1.ctx.self = i) ∧
  (∀ i T, i ∈ C.holders T → (ent i).1.ctx.prss.term T = seeds T) ∧
  (∀ i k (h : k ≠ i), (ent i).1.ctx.prss.pair k = pairSeed (C.pairOf i k (Ne.symm h))) ∧
  (∀ i, (ent i).2.2.label = ρ) ∧ (∀ i, (ent i).2.2.tag = (ent i).1.run.tag) ∧
  (∀ T i k, i ∈ C.holders T → k ∈ C.holders T →
    (ent i).2.2.history T = (ent k).2.2.history T) ∧
  ∃ a b : ℕ → E, (∀ k, IsShamir K (fun i => (ent i).2.1.1 k) (a k)) ∧
    (∀ k, IsShamir K (fun i => (ent i).2.1.2.1 k) (b k)) ∧
    IsShamir K (fun i => (ent i).2.1.2.2) (∑ k ∈ range (halvedLength^[j] (sliceWidth N)), a k * b k)

/-- Halving step `j` of an honest run with all operators live keeps `HalvingClean`, with no
abort. -/
theorem halvingStep_clean [CharP E 2] (seeds : C.Term → Seed) (pairSeed : C.Pair → Seed)
    (ρ j : ℕ) (ent : C.Party → HeadEntry C P E) (clean : HalvingClean K N seeds pairSeed ρ j ent)
    (c : ((liftNet (honestNet : NetAdversary hs C E)).State ×
      (C.Party → Option (HeadEntry C P E))) × World hs C)
    (hc : ∀ i, c.1.2 i = some (ent i))
    (y : ((liftNet (honestNet : NetAdversary hs C E)).State ×
      (C.Party → Option (HeadEntry C P E))) × World hs C)
    (hy : y ∈ support (cutPhase noCoalition (liftNet honestNet) 2
      (halvingStepAt (hiddenHash real noCoalition) K N j) c)) :
    c.2 ≤ y.2 ∧ (∀ v, (y.2.2 v).isSome → (c.2.2 v).isSome ∨ v.2.1 = ρ ∨ v.2.1 = ρ + 1) ∧
      ∃ ent' : C.Party → HeadEntry C P E, (∀ i, y.1.2 i = some (ent' i)) ∧
      (∀ i, (ent' i).1 = (ent i).1) ∧ HalvingClean K N seeds pairSeed (ρ + 2) (j + 1) ent' := by
  obtain ⟨self, keys, pairKeys, label, tag, agree, a, b, hA, hB, claim⟩ := clean
  rw [support_eq_of_evalDistEq (cutPhase_halvingStepAt (hiddenHash real noCoalition) K N
    noCoalition (liftNet honestNet) j c)] at hy
  simp only [support_bind, Set.mem_iUnion] at hy
  obtain ⟨x, hx, hy⟩ := hy
  have uniq : ∀ i e, c.1.2 i = some e → e = ent i := fun i e he =>
    Option.some.inj (he.symm.trans (hc i))
  let vOf : HeadEntry C P E → ℕ → E := fun e =>
    productValues K e.1.ctx (halvingProducts N j e.2.1)
  obtain ⟨le₁, rz, inbox, hxent, same, total⟩ := reshareRound_common real K 2 0
    (fun e : HeadEntry C P E => e.1.ctx) (fun e => e.2.2.label) vOf
    (fun e rz inbox => ((e.1, e.2.1, reshareRun (hiddenHash real noCoalition) K e.1.ctx 2
        (reshareZ (hiddenHash real noCoalition) K e.1.ctx (vOf e) 2 rz inbox) e.2.2),
      reshareZ (hiddenHash real noCoalition) K e.1.ctx (vOf e) 2 rz inbox))
    (halvingReshareAt (hiddenHash real noCoalition) K N j)
    (fun e => halvingReshareAt_eq (hiddenHash real noCoalition) K N j e) c x hx
    (fun i => ⟨_, hc i⟩) (fun i e he => by rw [uniq i e he]; exact self i) ρ
    (fun i e he => by rw [uniq i e he]; exact label i) seeds pairSeed
    (fun i e T he hT => by rw [uniq i e he]; exact keys i T hT)
    (fun i e k h he => by rw [uniq i e he]; exact pairKeys i k h)
  let p : C.Party → Shares C E := fun i =>
    reshareZ (hiddenHash real noCoalition) K (ent i).1.ctx (vOf (ent i)) 2 (rz i) (inbox i)
  let run' : C.Party → RunState C := fun i =>
    reshareRun (hiddenHash real noCoalition) K (ent i).1.ctx 2 (p i) (ent i).2.2
  have hx' : ∀ i, x.1.2 i = some (((ent i).1, (ent i).2.1, run' i), p i) :=
    fun i => hxent i _ (hc i)
  have xuniq : ∀ i e, x.1.2 i = some e → e = (((ent i).1, (ent i).2.1, run' i), p i) :=
    fun i e he => Option.some.inj (he.symm.trans (hx' i))
  obtain ⟨le₂, value, hyent⟩ := coinRound_common real K 1 0
    (fun x : HeadEntry C P E × Shares C E => x.1.1.ctx) (fun x => x.1.2.2.label)
    (fun x τ' => some (x.1.1, halvingNext K N x.1.1.ctx j x.1.2.1 x.2 (τ'.getD 0 0),
      ({ x.1.2.2 with label := x.1.2.2.label + 1 } : RunState C)))
    (halvingCoinAt (hiddenHash real noCoalition) K N j)
    (fun x => halvingCoinAt_eq (hiddenHash real noCoalition) K N j x) x y hy
    (fun i => ⟨_, hx' i⟩) (fun i e he => by rw [xuniq i e he]; exact self i) (ρ + 1)
    (fun i e he => by rw [xuniq i e he]; show (ent i).2.2.label + 1 = ρ + 1; rw [label i]) seeds
    (fun i e T he hT => by rw [xuniq i e he]; exact keys i T hT)
  let r : E := (vector 1 value).getD 0 0
  let ent' : C.Party → HeadEntry C P E := fun i =>
    ((ent i).1, halvingNext K N (ent i).1.ctx j (ent i).2.1 (p i) r,
      ({ run' i with label := (run' i).label + 1 } : RunState C))
  have pAgree : ∀ T i k, i ∈ C.holders T → k ∈ C.holders T → ∀ g, p i T g = p k T g :=
    fun T i k hi hk g => same T i k (ent i) (ent k) (hc i) (hc k) hi hk g
  obtain ⟨foldA, foldB, claim'⟩ := halvingNext_claim K N (fun i => (ent i).1.ctx) self j
    (fun i => (ent i).2.1) p r a b hA hB claim pAgree (fun g hg => total ent hc g hg)
  have grow₁ : Grow ρ c.2 x.2 := checkRound_grow real K 0 2 0 _ _ _ _ _ c x
    (fun e => halvingReshareAt_eq (hiddenHash real noCoalition) K N j e) hx ρ
    (fun i e he => by rw [uniq i e he]; exact label i)
  have grow : ∀ v, (y.2.2 v).isSome → (c.2.2 v).isSome ∨ v.2.1 = ρ ∨ v.2.1 = ρ + 1 := fun v hv =>
    (le₂.2 v hv).elim (fun h => (grow₁.2 v h).elim Or.inl fun h => Or.inr (Or.inl h))
      fun h => Or.inr (Or.inr h)
  refine ⟨le₁.trans le₂.1, grow, ent', fun i => hyent i _ (hx' i), fun i => rfl, self, keys, pairKeys,
    fun i => ?_, tag, fun T i k hi hk => ?_, _, _, foldA, foldB, claim'⟩
  · show (ent i).2.2.label + 1 + 1 = ρ + 2
    rw [label i]
  · show (run' i).history T = (run' k).history T
    simp only [run', reshareRun, self, hi, hk, ite_true, agree T i k hi hk]
    congr 1
    refine List.flatMap_congr fun g _ => ?_
    simp only [Function.comp_apply]
    rw [pAgree T i k hi hk g]

/-- The local `Conv` after the last slice step turns `SliceClean` into `HalvingClean` at the first
halving step. -/
theorem convAt_clean [CharP E 2] (seeds : C.Term → Seed) (pairSeed : C.Pair → Seed) (τ : List E)
    (ρ : ℕ) (ent : C.Party → SliceEntry C P E)
    (clean : SliceClean K N seeds pairSeed τ ρ sliceBits ent) :
    HalvingClean K N seeds pairSeed ρ 0 (fun i => convAt K (ent i)) := by
  obtain ⟨self, keys, pairKeys, label, tag, -, -, agree, claim⟩ := clean
  have shares : ∀ (part : SliceEntry C P E → Shares C E),
      (∀ T i k, i ∈ C.holders T → k ∈ C.holders T → part (ent i) T = part (ent k) T) → ∀ k,
      IsShamir K (fun i => conv K (ent i).1.ctx (part (ent i)) k)
        (∑ T, part (ent (K.owner T)) T k) := fun part hpart k =>
    (isShamir_conv K (fun T => part (ent (K.owner T)) T) k (fun i => (ent i).1.ctx) self).congr
      (fun i => conv_congr_held K _ _ _ k fun T hT =>
        congrFun (hpart T (K.owner T) i (K.owner_held T) ((self i) ▸ hT)) k) rfl
  refine ⟨self, keys, pairKeys, label, tag, fun T i k hi hk => (agree T i k hi hk).1, _, _,
    shares (fun e => e.2.2.1.1) fun T i k hi hk => (agree T i k hi hk).2.1,
    shares (fun e => e.2.2.1.2.1) fun T i k hi hk => (agree T i k hi hk).2.2, ?_⟩
  refine claim.congr (fun i => rfl) ?_
  simp [coinProduct]

end Step

end ThresholdLeanXmss.Mpc

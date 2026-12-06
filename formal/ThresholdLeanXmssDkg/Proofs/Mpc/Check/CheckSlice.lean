module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckReshare
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckFold

/-!
# The slice steps of the check in an honest run

With no corrupt operator and all operators live, a slice step reshares the two products, opens one
common coin and folds.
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

/-- The reshare of slice step `j` at one entry is a program of one round. -/
private theorem sliceReshareAt_eq (j : ℕ) (e : SliceEntry C P E) :
    sliceReshareAt hash K N j e =
      oneRound (checkDraws hash K e.1.ctx 0 2 e.2.2.2.label)
        (reshareOut hash K e.1.ctx (productValues K e.1.ctx (sliceProducts N e.2.1 j e.2.2.1)) 2)
        (fun rz inbox => pure (some ((e.1, e.2.1, e.2.2.1, reshareRun hash K e.1.ctx 2
            (reshareZ hash K e.1.ctx (productValues K e.1.ctx (sliceProducts N e.2.1 j e.2.2.1)) 2
              rz inbox) e.2.2.2),
          reshareZ hash K e.1.ctx (productValues K e.1.ctx (sliceProducts N e.2.1 j e.2.2.1)) 2
            rz inbox))) := by
  unfold sliceReshareAt
  rw [extendMult_run, map_oneRound]
  rfl

/-- The reshare of the first slice step with the comparison of the views at one entry is a program of one
round. -/
private theorem sliceCompareAt_eq (e : SliceEntry C P E) :
    sliceCompareAt hash K N e =
      oneRound (checkDraws hash K e.1.ctx 0 2 e.2.2.2.label)
        (reshareExtraOut hash K e.1.ctx (productValues K e.1.ctx (sliceProducts N e.2.1 0 e.2.2.1)) 2
          (compareOut e.1.ctx (fun b : Fin (Nat.clog 2 (viewBitsOf N)) => e.2.1.getD (coins N + b) 0)
            e.2.2.2.history))
        (fun rz inbox => pure (if compareOk e.1.ctx
            (fun b : Fin (Nat.clog 2 (viewBitsOf N)) => e.2.1.getD (coins N + b) 0) e.2.2.2.history
            (fun j => Msg.part (inbox j) 0) then
          some ((e.1, e.2.1, e.2.2.1, reshareRun hash K e.1.ctx 2
              (reshareZ hash K e.1.ctx (productValues K e.1.ctx (sliceProducts N e.2.1 0 e.2.2.1)) 2
                rz (fun j => Msg.part (inbox j) 1)) e.2.2.2),
            reshareZ hash K e.1.ctx (productValues K e.1.ctx (sliceProducts N e.2.1 0 e.2.2.1)) 2
              rz (fun j => Msg.part (inbox j) 1))
          else none)) := by
  unfold sliceCompareAt
  rw [compareMult_run, map_oneRound]
  congr 1
  funext rz inbox
  split_ifs <;> rfl

/-- The coin of slice step `j` at one entry is a program of one round. -/
private theorem sliceCoinAt_eq (j : ℕ) (x : SliceEntry C P E × Shares C E) :
    sliceCoinAt hash K N j x =
      oneRound (checkDraws hash K x.1.1.ctx 1 1 x.1.2.2.2.label)
        (fun rz => openShOut x.1.1.ctx (conv K x.1.1.ctx rz.1) 1)
        (fun rz inbox => pure (if openShOk K x.1.1.ctx (conv K x.1.1.ctx rz.1) 1 inbox then
          (fun τ : List E => some (x.1.1, x.1.2.1,
            sliceNext K N x.1.1.ctx x.1.2.1 j x.1.2.2.1 x.2 (τ.getD 0 0),
            ({ x.1.2.2.2 with label := x.1.2.2.2.label + 1 } : RunState C)))
            (vector 1 (openShValue K x.1.1.ctx (conv K x.1.1.ctx rz.1) inbox))
          else none)) := by
  unfold sliceCoinAt
  rw [coin_run, map_oneRound]
  congr 1
  funext rz inbox
  by_cases ok : openShOk K x.1.1.ctx (conv K x.1.1.ctx rz.1) 1 inbox <;> simp [ok]

end Forms

section Claim

variable [Field E] [Algebra Bit E] (K : Constants C E) (N : ℕ)

omit [Algebra Bit E] in
/-- A sum over the terms of a coin weight times shares is the coin weight times the sum. -/
private theorem sum_terms_weight (a : E) (X : Shares C E) (k : ℕ) :
    ∑ T, a * X T k = a * ∑ T, X T k := (Finset.mul_sum _ _ _).symm

/-- The `Conv` share of a replicated sharing depends only on the held terms. -/
theorem conv_congr_held (ctx : Context C) (X X' : Shares C E) (k : ℕ)
    (h : ∀ T, ctx.self ∈ C.holders T → X T k = X' T k) : conv K ctx X k = conv K ctx X' k := by
  unfold conv
  exact Finset.sum_congr rfl fun T hT => by rw [h T (Finset.mem_filter.1 hT).2]

/-- If the replicated vectors and the Shamir claim encode the weighted inner product, and the
reshared values sum to the required products, the folded claim shares encode the weighted inner
product of the folded vectors. -/
private theorem sliceNext_claim [CharP E 2] (ctx : C.Party → Context C) (self : ∀ i, (ctx i).self = i)
    (τ : List E) (j : ℕ) (hj : j < sliceBits) (acc : C.Party → Shares C E × Shares C E × E)
    (t : C.Party → Shares C E) (r : E) (hτ : τ.getD (sliceBits - 1 - j) 0 ≠ 0)
    (agree : ∀ T i k, i ∈ C.holders T → k ∈ C.holders T →
      (acc i).1 T = (acc k).1 T ∧ (acc i).2.1 T = (acc k).2.1 T)
    (claim : IsShamir K (fun i => (acc i).2.2)
      (∑ k ∈ range (sliceWidth N * 2 ^ (sliceBits - j)),
        coinProduct τ 0 (sliceBits - j) (k / sliceWidth N) *
          (∑ T, (acc (K.owner T)).1 T k) * ∑ T, (acc (K.owner T)).2.1 T k))
    (tAgree : ∀ T i k, i ∈ C.holders T → k ∈ C.holders T → ∀ g, t i T g = t k T g)
    (tTotal : ∀ g < 2, ∑ T, t (K.owner T) T g =
      ∑ i, productValues K (ctx i) (sliceProducts N τ j (acc i)) g) :
    IsShamir K (fun i => (sliceNext K N (ctx i) τ j (acc i) (t i) r).2.2)
      (∑ k ∈ range (sliceWidth N * 2 ^ (sliceBits - (j + 1))),
        coinProduct τ 0 (sliceBits - (j + 1)) (k / sliceWidth N) *
          (∑ T, (sliceNext K N (ctx (K.owner T)) τ j (acc (K.owner T)) (t (K.owner T)) r).1 T k) *
          ∑ T, (sliceNext K N (ctx (K.owner T)) τ j (acc (K.owner T)) (t (K.owner T)) r).2.1 T k) := by
  set w := sliceBits - 1 - j with hw
  set h := sliceWidth N * 2 ^ w with hh
  set cp : ℕ → E := fun k => coinProduct τ 0 w (k / sliceWidth N) with hcp
  set X : ℕ → E := fun k => ∑ T, (acc (K.owner T)).1 T k with hX
  set Y : ℕ → E := fun k => ∑ T, (acc (K.owner T)).2.1 T k with hY
  set tc : Shares C E := fun T => t (K.owner T) T with htc
  have convT : ∀ i g, conv K (ctx i) (t i) g = conv K (ctx i) tc g := fun i g =>
    conv_congr_held K (ctx i) _ _ g fun T hT => tAgree T i (K.owner T) ((self i) ▸ hT)
      (K.owner_held T) g
  have accX : ∀ i T, i ∈ C.holders T → (acc i).1 T = (acc (K.owner T)).1 T := fun i T hi =>
    (agree T i (K.owner T) hi (K.owner_held T)).1
  have accY : ∀ i T, i ∈ C.holders T → (acc i).2.1 T = (acc (K.owner T)).2.1 T := fun i T hi =>
    (agree T i (K.owner T) hi (K.owner_held T)).2
  have t0 : ∑ T, tc T 0 = ∑ k ∈ range h, cp k * X k * Y k := by
    rw [tTotal 0 (by omega)]
    simp only [productValues, sliceProducts, List.getElem?_cons_zero]
    rw [sum_productShare_replicated K ctx self _ _
      (fun T k => cp k * (acc (K.owner T)).1 T k) (fun T => (acc (K.owner T)).2.1 T) h
      (fun i T hi => by funext k; rw [accX i T hi]) (fun i T hi => accY i T hi)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_terms_weight]
  have t1 : ∑ T, tc T 1 = ∑ k ∈ range h, cp k * (X k + X (k + h)) * (Y k + Y (k + h)) := by
    rw [tTotal 1 (by omega)]
    simp only [productValues, sliceProducts, List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [sum_productShare_replicated K ctx self _ _
      (fun T k => cp k * ((acc (K.owner T)).1 T k + (acc (K.owner T)).1 T (k + h)))
      (fun T k => (acc (K.owner T)).2.1 T k + (acc (K.owner T)).2.1 T (k + h)) h
      (fun i T hi => by funext k; rw [accX i T hi]) (fun i T hi => by funext k; rw [accY i T hi])]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, hX, hY]
  have split : sliceWidth N * 2 ^ (sliceBits - j) = sliceWidth N * 2 ^ (w + 1) := by
    rw [hw]; congr 2; omega
  have hD : (∑ k ∈ range (sliceWidth N * 2 ^ (sliceBits - j)),
      coinProduct τ 0 (sliceBits - j) (k / sliceWidth N) * X k * Y k) =
      ∑ k ∈ range h, cp k * X k * Y k + τ.getD w 0 * ∑ k ∈ range h, cp k * X (k + h) * Y (k + h) := by
    rw [split, show sliceBits - j = w + 1 by omega]
    rcases Nat.eq_zero_or_pos (sliceWidth N) with h0 | hpos
    · simp [hh, h0]
    · exact slice_sum_split τ (sliceWidth N) w hpos X Y
  have share0 := isShamir_conv K tc 0 ctx self
  have share1 := isShamir_conv K tc 1 ctx self
  rw [t0] at share0
  rw [t1] at share1
  have next := ((share0.mul_left (1 + r)).add (((claim.add share0).div (τ.getD w 0)).mul_left r)).add
    (share1.mul_left (r * (1 + r)))
  refine next.congr (fun i => ?_) ?_
  · simp only [sliceNext, convT]
    ring
  · rw [hD] at *
    rw [show sliceBits - (j + 1) = w by omega]
    rw [sum_range_slice_fold cp X Y h r (τ.getD w 0) _ hτ rfl]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sliceNext, Finset.sum_add_distrib, ← Finset.mul_sum, hX, hY, hcp]
    ring

end Claim

section Step

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E) (N : ℕ)

/-- **Honest slice entries.** The operators have their dealt keys, the expected label and a common
coin. Holders agree on their views and vectors. The claim shares encode the weighted inner
product. -/
def SliceClean (seeds : C.Term → Seed) (pairSeed : C.Pair → Seed) (τ : List E) (ρ j : ℕ)
    (ent : C.Party → SliceEntry C P E) : Prop :=
  (∀ i, (ent i).1.ctx.self = i) ∧
  (∀ i T, i ∈ C.holders T → (ent i).1.ctx.prss.term T = seeds T) ∧
  (∀ i k (h : k ≠ i), (ent i).1.ctx.prss.pair k = pairSeed (C.pairOf i k (Ne.symm h))) ∧
  (∀ i, (ent i).2.2.2.label = ρ) ∧ (∀ i, (ent i).2.2.2.tag = (ent i).1.run.tag) ∧
  (∀ i, (ent i).2.1 = τ) ∧
  (∀ b < sliceBits, τ.getD b 0 ≠ 0) ∧
  (∀ T i k, i ∈ C.holders T → k ∈ C.holders T →
    (ent i).2.2.2.history T = (ent k).2.2.2.history T ∧
      (ent i).2.2.1.1 T = (ent k).2.2.1.1 T ∧ (ent i).2.2.1.2.1 T = (ent k).2.2.1.2.1 T) ∧
  IsShamir K (fun i => (ent i).2.2.1.2.2)
    (∑ k ∈ range (sliceWidth N * 2 ^ (sliceBits - j)),
      coinProduct τ 0 (sliceBits - j) (k / sliceWidth N) *
        (∑ T, (ent (K.owner T)).2.2.1.1 T k) * ∑ T, (ent (K.owner T)).2.2.1.2.1 T k)

/-- Slice step `j` of an honest run with all operators live keeps `SliceClean`, with no abort. -/
theorem sliceStep_clean [CharP E 2] (seeds : C.Term → Seed) (pairSeed : C.Pair → Seed)
    (τ : List E) (ρ j : ℕ) (hj : j < sliceBits) (ent : C.Party → SliceEntry C P E)
    (clean : SliceClean K N seeds pairSeed τ ρ j ent)
    (c : ((liftNet (honestNet : NetAdversary hs C E)).State ×
      (C.Party → Option (SliceEntry C P E))) × World hs C)
    (hc : ∀ i, c.1.2 i = some (ent i))
    (y : ((liftNet (honestNet : NetAdversary hs C E)).State ×
      (C.Party → Option (SliceEntry C P E))) × World hs C)
    (hy : y ∈ support (cutPhase noCoalition (liftNet honestNet) 2
      (sliceStepAt (hiddenHash real noCoalition) K N j) c)) :
    c.2 ≤ y.2 ∧ (∀ v, (y.2.2 v).isSome → (c.2.2 v).isSome ∨ v.2.1 = ρ ∨ v.2.1 = ρ + 1) ∧
      ∃ ent' : C.Party → SliceEntry C P E, (∀ i, y.1.2 i = some (ent' i)) ∧
      (∀ i, (ent' i).1 = (ent i).1) ∧ SliceClean K N seeds pairSeed τ (ρ + 2) (j + 1) ent' := by
  obtain ⟨self, keys, pairKeys, label, tag, coin, test, agree, claim⟩ := clean
  have uniq : ∀ i e, c.1.2 i = some e → e = ent i := fun i e he =>
    Option.some.inj (he.symm.trans (hc i))
  let vOf : SliceEntry C P E → ℕ → E := fun e =>
    productValues K e.1.ctx (sliceProducts N e.2.1 j e.2.2.1)
  let kOf : SliceEntry C P E → PrssOutput C E → Mail C E → SliceEntry C P E × Shares C E :=
    fun e rz inbox => ((e.1, e.2.1, e.2.2.1, reshareRun (hiddenHash real noCoalition) K e.1.ctx 2
        (reshareZ (hiddenHash real noCoalition) K e.1.ctx (vOf e) 2 rz inbox) e.2.2.2),
      reshareZ (hiddenHash real noCoalition) K e.1.ctx (vOf e) 2 rz inbox)
  obtain ⟨x, hy, le₁, grow₁, rz, inbox, hxent, same, total⟩ : ∃ x,
      y ∈ support (cutPhase noCoalition (liftNet honestNet) 1
        (sliceCoinAt (hiddenHash real noCoalition) K N j) x) ∧ c.2 ≤ x.2 ∧ Grow ρ c.2 x.2 ∧
      ∃ (rz : C.Party → PrssOutput C E) (inbox : C.Party → Mail C E),
      (∀ j e, c.1.2 j = some e → x.1.2 j = some (kOf e (rz j) (inbox j))) ∧
      (∀ T i j ei ej, c.1.2 i = some ei → c.1.2 j = some ej → i ∈ C.holders T →
        j ∈ C.holders T → ∀ g,
          reshareZ (hiddenHash real noCoalition) K ei.1.ctx (vOf ei) 2 (rz i) (inbox i) T g =
            reshareZ (hiddenHash real noCoalition) K ej.1.ctx (vOf ej) 2 (rz j) (inbox j) T g) ∧
      ∀ ent : C.Party → SliceEntry C P E, (∀ i, c.1.2 i = some (ent i)) → ∀ g < 2,
        ∑ T, reshareZ (hiddenHash real noCoalition) K (ent (K.owner T)).1.ctx
          (vOf (ent (K.owner T))) 2 (rz (K.owner T)) (inbox (K.owner T)) T g =
          ∑ i, vOf (ent i) g := by
    by_cases hj0 : j = 0
    · subst hj0
      rw [support_eq_of_evalDistEq (cutPhase_sliceStepAt_zero (hiddenHash real noCoalition) K N
        noCoalition (liftNet honestNet) c)] at hy
      simp only [support_bind, Set.mem_iUnion] at hy
      obtain ⟨x, hx, hy⟩ := hy
      let wOf : SliceEntry C P E → Fin (Nat.clog 2 (viewBitsOf N)) → E :=
        fun e b => e.2.1.getD (coins N + b) 0
      obtain ⟨le₁, rest⟩ := reshareExtraRound_common real K 2 0
        (fun e : SliceEntry C P E => e.1.ctx) (fun e => e.2.2.2.label) vOf
        (fun e => compareOut e.1.ctx (wOf e) e.2.2.2.history)
        (fun e => compareOk e.1.ctx (wOf e) e.2.2.2.history) kOf
        (sliceCompareAt (hiddenHash real noCoalition) K N)
        (fun e => sliceCompareAt_eq (hiddenHash real noCoalition) K N e) c x hx
        (fun i => ⟨_, hc i⟩) (fun i e he => by rw [uniq i e he]; exact self i)
        (fun i e j he hji => by
          rw [uniq i e he]
          unfold compareOut
          rw [ite_eq_right (by rw [self i]; exact hji)]
          exact ⟨_, rfl⟩)
        (fun ent' hent' j inbox' hin => by
          have e' : ∀ i, ent' i = ent i := fun i => uniq i _ (hent' i)
          refine compareOk_honest N c.1.2 (fun i => by rw [hc i]; rfl)
            (fun i z hz => by rw [uniq i z hz]; exact self i)
            (fun i k zi zk hi hk => by
              rw [uniq i zi hi, uniq k zk hk]
              exact ⟨(coin i).trans (coin k).symm, fun T hiT hkT => (agree T i k hiT hkT).1⟩)
            (hent' j) inbox' fun k zk hk hzk => by
              rw [hin k hk, uniq k zk hzk, e' k])
        ρ (fun i e he => by rw [uniq i e he]; exact label i) seeds pairSeed
        (fun i e T he hT => by rw [uniq i e he]; exact keys i T hT)
        (fun i e k h he => by rw [uniq i e he]; exact pairKeys i k h)
      exact ⟨x, hy, le₁, checkRound_grow real K 0 2 0 _ _ _ _ _ c x
        (fun e => sliceCompareAt_eq (hiddenHash real noCoalition) K N e) hx ρ
        (fun i e he => by rw [uniq i e he]; exact label i), rest⟩
    · rw [support_eq_of_evalDistEq (cutPhase_sliceStepAt (hiddenHash real noCoalition) K N
        noCoalition (liftNet honestNet) j hj0 c)] at hy
      simp only [support_bind, Set.mem_iUnion] at hy
      obtain ⟨x, hx, hy⟩ := hy
      obtain ⟨le₁, rest⟩ := reshareRound_common real K 2 0
        (fun e : SliceEntry C P E => e.1.ctx) (fun e => e.2.2.2.label) vOf kOf
        (sliceReshareAt (hiddenHash real noCoalition) K N j)
        (fun e => sliceReshareAt_eq (hiddenHash real noCoalition) K N j e) c x hx
        (fun i => ⟨_, hc i⟩) (fun i e he => by rw [uniq i e he]; exact self i) ρ
        (fun i e he => by rw [uniq i e he]; exact label i) seeds pairSeed
        (fun i e T he hT => by rw [uniq i e he]; exact keys i T hT)
        (fun i e k h he => by rw [uniq i e he]; exact pairKeys i k h)
      exact ⟨x, hy, le₁, checkRound_grow real K 0 2 0 _ _ _ _ _ c x
        (fun e => sliceReshareAt_eq (hiddenHash real noCoalition) K N j e) hx ρ
        (fun i e he => by rw [uniq i e he]; exact label i), rest⟩
  let t : C.Party → Shares C E := fun i =>
    reshareZ (hiddenHash real noCoalition) K (ent i).1.ctx (vOf (ent i)) 2 (rz i) (inbox i)
  let run' : C.Party → RunState C := fun i =>
    reshareRun (hiddenHash real noCoalition) K (ent i).1.ctx 2 (t i) (ent i).2.2.2
  have hx' : ∀ i, x.1.2 i = some (((ent i).1, (ent i).2.1, (ent i).2.2.1, run' i), t i) :=
    fun i => hxent i _ (hc i)
  have xuniq : ∀ i e, x.1.2 i = some e → e = (((ent i).1, (ent i).2.1, (ent i).2.2.1, run' i), t i) :=
    fun i e he => Option.some.inj (he.symm.trans (hx' i))
  obtain ⟨le₂, value, hyent⟩ := coinRound_common real K 1 0
    (fun x : SliceEntry C P E × Shares C E => x.1.1.ctx) (fun x => x.1.2.2.2.label)
    (fun x τ' => some (x.1.1, x.1.2.1, sliceNext K N x.1.1.ctx x.1.2.1 j x.1.2.2.1 x.2 (τ'.getD 0 0),
      ({ x.1.2.2.2 with label := x.1.2.2.2.label + 1 } : RunState C)))
    (sliceCoinAt (hiddenHash real noCoalition) K N j)
    (fun x => sliceCoinAt_eq (hiddenHash real noCoalition) K N j x) x y hy
    (fun i => ⟨_, hx' i⟩) (fun i e he => by rw [xuniq i e he]; exact self i) (ρ + 1)
    (fun i e he => by rw [xuniq i e he]; show (ent i).2.2.2.label + 1 = ρ + 1; rw [label i]) seeds
    (fun i e T he hT => by rw [xuniq i e he]; exact keys i T hT)
  let r : E := (vector 1 value).getD 0 0
  let ent' : C.Party → SliceEntry C P E := fun i =>
    ((ent i).1, (ent i).2.1, sliceNext K N (ent i).1.ctx (ent i).2.1 j (ent i).2.2.1 (t i) r,
      ({ run' i with label := (run' i).label + 1 } : RunState C))
  have tAgree : ∀ T i k, i ∈ C.holders T → k ∈ C.holders T → ∀ g, t i T g = t k T g :=
    fun T i k hi hk g => same T i k (ent i) (ent k) (hc i) (hc k) hi hk g
  have grow : ∀ v, (y.2.2 v).isSome → (c.2.2 v).isSome ∨ v.2.1 = ρ ∨ v.2.1 = ρ + 1 := fun v hv =>
    (le₂.2 v hv).elim (fun h => (grow₁.2 v h).elim Or.inl fun h => Or.inr (Or.inl h))
      fun h => Or.inr (Or.inr h)
  refine ⟨le₁.trans le₂.1, grow, ent', fun i => hyent i _ (hx' i), fun i => rfl, self, keys, pairKeys,
    fun i => ?_, tag, coin, test, fun T i k hi hk => ?_, ?_⟩
  · show (ent i).2.2.2.label + 1 + 1 = ρ + 2
    rw [label i]
  · obtain ⟨hist, xs, ys⟩ := agree T i k hi hk
    refine ⟨?_, ?_, ?_⟩
    · show (run' i).history T = (run' k).history T
      simp only [run', reshareRun, self, hi, hk, ite_true, hist]
      congr 1
      refine List.flatMap_congr fun g _ => ?_
      simp only [Function.comp_apply]
      rw [tAgree T i k hi hk g]
    · show (fun k' => (ent i).2.2.1.1 T k' + r * ((ent i).2.2.1.1 T k' +
          (ent i).2.2.1.1 T (k' + sliceWidth N * 2 ^ (sliceBits - 1 - j)))) =
        fun k' => (ent k).2.2.1.1 T k' + r * ((ent k).2.2.1.1 T k' +
          (ent k).2.2.1.1 T (k' + sliceWidth N * 2 ^ (sliceBits - 1 - j)))
      rw [xs]
    · show (fun k' => (ent i).2.2.1.2.1 T k' + r * ((ent i).2.2.1.2.1 T k' +
          (ent i).2.2.1.2.1 T (k' + sliceWidth N * 2 ^ (sliceBits - 1 - j)))) =
        fun k' => (ent k).2.2.1.2.1 T k' + r * ((ent k).2.2.1.2.1 T k' +
          (ent k).2.2.1.2.1 T (k' + sliceWidth N * 2 ^ (sliceBits - 1 - j)))
      rw [ys]
  · have hcoin : ∀ i, (ent i).2.1 = τ := coin
    have claim' := sliceNext_claim K N (fun i => (ent i).1.ctx) self τ j hj (fun i => (ent i).2.2.1)
      t r (test _ (by omega)) (fun T i k hi hk => ⟨(agree T i k hi hk).2.1, (agree T i k hi hk).2.2⟩)
      claim tAgree (fun g hg => by
        rw [total ent hc g hg]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [vOf, hcoin i])
    simp only [ent', hcoin]
    exact claim'

/-- The entries after the first coin with the common coin `τ` satisfy `SliceClean` at the first
slice step, when the states have the dealt contexts, one label and one view, and the lifted
tuples are replicated sharings `LX`, `LY`, `LZ` with `LZ = LX · LY` at each position. -/
theorem sliceInit_clean [CharP E 2] {param : PublicParam} (seeds : C.Term → Seed)
    (pairSeed : C.Pair → Seed)
    (τ : List E) (ρ : ℕ) (e : C.Party → ExecState C P)
    (ctx : ∀ i, (e i).ctx = contextOf i (keysOn param seeds pairSeed i))
    (label : ∀ i, (e i).run.label = ρ)
    (hist : ∀ T i k, i ∈ C.holders T → k ∈ C.holders T →
      (e i).run.history T = (e k).run.history T)
    (LX LY LZ : Shares C E)
    (hag : ∀ i T, i ∈ C.holders T → liftedPart (E := E) (e i).tuples (·.x) T = LX T ∧
      liftedPart (E := E) (e i).tuples (·.y) T = LY T ∧
        liftedPart (E := E) (e i).tuples (·.z) T = LZ T)
    (hprod : ∀ k, ∑ T, LZ T k = (∑ T, LX T k) * ∑ T, LY T k)
    (test : ∀ b < sliceBits, τ.getD b 0 ≠ 0) :
    SliceClean K N seeds pairSeed τ (ρ + 1) 0 (fun i => (e i, τ, sliceInit K N (e i) τ,
      ({ (e i).run with label := (e i).run.label + 1 } : RunState C))) := by
  have self : ∀ i, (e i).ctx.self = i := fun i => by rw [ctx i]; rfl
  refine ⟨self, fun i T hT => by simp [ctx i, contextOf, prssOf, keysOn, hT],
    fun i k h => by simp [ctx i, contextOf, prssOf, keysOn, h], fun i => by simp [label i],
    fun i => rfl, fun i => rfl, test, fun T i k hi hk => ⟨hist T i k hi hk, ?_, ?_⟩, ?_⟩
  · funext g
    simp only [sliceInit, (hag i T hi).1, (hag k T hk).1]
  · simp only [sliceInit, (hag i T hi).2.1, (hag k T hk).2.1]
  · have claimAgree : ∀ i T, i ∈ C.holders T →
        claimOf K τ N (liftedPart (e i).tuples (·.z)) T = claimOf K τ N LZ T := by
      intro i T hi
      funext g
      simp only [claimOf, (hag i T hi).2.2]
    have share := isShamir_conv K (claimOf K τ N LZ) 0 (fun i => (e i).ctx) self
    refine share.congr (fun i => ?_) ?_
    · exact (conv_congr_held K _ _ _ 0 fun T hT => congrFun (claimAgree i T ((self i) ▸ hT)).symm 0)
    · simp only [claimOf]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hprod, Nat.sub_zero, sliceOf, mul_comm (2 ^ sliceBits)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [sliceInit]
      simp only [(hag _ _ (K.owner_held _)).1, (hag _ _ (K.owner_held _)).2.1, ← Finset.mul_sum]
      ring

end Step

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckComplete
public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestRound
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckBack

/-!
# The final opening of an honest check

The CDI05 conversion gives Shamir shares of the same values. The final opening of a true product
passes when all operators reach it with consistent shares.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E P : Type}

section Entries

variable [Field E] [Algebra Bit E] (K : Constants C E) (N : ℕ)

/-- The state after `check` of an entry after the front. -/
def frontState (z : FrontEntry C P E) : ExecState C P := { z.1.1 with run := z.2.2 }

/-- The weights of the comparison of the views of an entry after the front. -/
def backWeights (z : FrontEntry C P E) : Fin (Nat.clog 2 (viewBitsOf N)) → E :=
  fun b => z.2.1.2.getD (b + 1) 0

/-- The three shares that the last `OpenSh` opens at an entry after the front. -/
def backValues (z : FrontEntry C P E) : ℕ → E := fun k => match k with
  | 0 => z.2.1.1.1 + backChallenge z * (z.2.1.1.1 + z.1.2.1.1 0)
  | 1 => z.2.1.1.2.1 + backChallenge z * (z.2.1.1.2.1 + z.1.2.1.2.1 0)
  | _ => z.2.1.1.2.2.1 + (z.1.2.1.2.2 + z.2.1.1.2.2.1 + z.2.1.1.2.2.2) * backChallenge z +
      z.2.1.1.2.2.2 * backChallenge z ^ 2

/-- The test of the last `OpenSh` and of the product at an entry. -/
private def backOk (z : FrontEntry C P E) (inbox : Mail C E) : Prop :=
  openShOk K z.1.1.ctx (backValues z) 3 inbox ∧
    openShValue K z.1.1.ctx (backValues z) inbox 0 * openShValue K z.1.1.ctx (backValues z) inbox 1 =
      openShValue K z.1.1.ctx (backValues z) inbox 2

/-- The round of the last `OpenSh` at an entry after the front. -/
private def backOpen (z : FrontEntry C P E) : PartyM (StreamWorld hs C) C E RealSpec (ExecState C P) :=
  oneRound (pure ()) (fun _ => openShOut z.1.1.ctx (backValues z) 3)
    (fun _ inbox => pure (if backOk K z inbox then some (frontState z) else none))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
private theorem backValues_eq (z : FrontEntry C P E) : backValues z = tailOpened z := by
  funext k
  rcases k with _ | _ | _ <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The last `OpenSh` of the back is the round `backOpen`. -/
private theorem openAt_eq_backOpen : (openAt (hs := hs) K : FrontEntry C P E → PartyM (StreamWorld hs C) C E
    RealSpec (ExecState C P)) = backOpen K := funext fun z' => by
  unfold openAt openOutAt openNext backOpen backOk frontState
  rw [backValues_eq]
  congr 1
  funext _ inbox
  congr 1
  split_ifs <;> rfl

omit [Field E] [Algebra Bit E] in
/-- Every outcome of a pure computation has the initial oracle world. -/
theorem world_eq_of_mem_support_pure {α : Type} (w : World hs C) (a : α) (p : α × World hs C)
    (h : p ∈ support ((simulateQ worldImpl
      (pure a : OracleComp (unifSpec + StreamWorld hs C) α)).run w)) : w = p.2 := by
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  rw [h]

omit [Field E] [Algebra Bit E] in
/-- The adversary that sends nothing keeps the world. -/
theorem honestNet_world (state : (liftNet (honestNet : NetAdversary hs C E)).State)
    (sent : C.Party → C.Party → Option (Msg E)) (w : World hs C)
    (y : _ × World hs C) (hy : y ∈ support ((simulateQ worldImpl
      ((liftNet (honestNet : NetAdversary hs C E)).round state sent)).run w)) : w = y.2 := by
  simp only [liftNet, honestNet, liftStreams_pure] at hy
  exact world_eq_of_mem_support_pure w _ y hy

/-- Each live entry is the entry of its operator. -/
private def SelfAt (st : C.Party → Option (FrontEntry C P E)) : Prop :=
  ∀ i z, st i = some z → z.1.1.ctx.self = i

/-- Each live entry of a slice cut is the entry of its operator. -/
def SliceSelfAt (st : C.Party → Option (SliceEntry C P E)) : Prop :=
  ∀ i z, st i = some z → z.1.ctx.self = i

/-- Two live entries of a slice cut have the same first coin and the same views of each term that
both hold. -/
def SliceViewsAgree (st : C.Party → Option (SliceEntry C P E)) : Prop :=
  ∀ i j zi zj, st i = some zi → st j = some zj → zi.2.1 = zj.2.1 ∧
    ∀ T, i ∈ C.holders T → j ∈ C.holders T → zi.2.2.2.history T = zj.2.2.2.history T

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the honest messages of all live entries, the comparison of the views passes. -/
theorem compareOk_honest (st : C.Party → Option (SliceEntry C P E))
    (live : ∀ k, (st k).isSome) (self : SliceSelfAt st) (agree : SliceViewsAgree st) {j : C.Party}
    {zj : SliceEntry C P E} (hj : st j = some zj) (inbox : Mail C E)
    (hin : ∀ k zk, k ≠ j → st k = some zk →
      inbox k = compareOut zk.1.ctx (fun b : Fin (Nat.clog 2 (viewBitsOf N)) =>
        zk.2.1.getD (coins N + b) 0) zk.2.2.2.history j) :
    compareOk zj.1.ctx (fun b : Fin (Nat.clog 2 (viewBitsOf N)) => zj.2.1.getD (coins N + b) 0)
      zj.2.2.2.history inbox := by
  have hjs := self j zj hj
  unfold compareOk
  rw [hjs]
  intro T hjT k hkT hk
  obtain ⟨zk, hzk⟩ := Option.isSome_iff_exists.1 (live k)
  obtain ⟨hw, hh⟩ := agree k j zk zj hzk hj
  rw [hin k zk hk hzk]
  unfold compareOut
  rw [self k zk hzk, ite_eq_right (Ne.symm hk)]
  have mem : T ∈ C.terms.filter fun T' => decide (j ∈ C.holders T' ∧ k ∈ C.holders T') := by
    simp [mem_terms, hjT, hkT]
  rw [List.filter_congr (p := fun T' => decide (k ∈ C.holders T' ∧ j ∈ C.holders T'))
    (q := fun T' => decide (j ∈ C.holders T' ∧ k ∈ C.holders T')) (fun a _ => by simp [and_comm])]
  simp only [Msg.elementAt, List.getD_eq_getElem?_getD, getElem?_map_idxOf _ mem,
    Option.getD_some]
  rw [hw, hh T hkT hjT]

/-- The share of the last `OpenSh` of operator `l`, or zero for an operator with no entry. -/
def backShare (st : C.Party → Option (FrontEntry C P E)) (l : C.Party) : ℕ → E :=
  ((st l).map backValues).getD 0

/-- The shares of the last `OpenSh` lie on the polynomial of the first `t` shares, and the opened
values are a true product. -/
def SharesReady (st : C.Party → Option (FrontEntry C P E)) : Prop :=
  (∀ l, ∀ g < 3, backShare st l g = ∑ l' ∈ Finset.univ.filter (fun l' : C.Party => l'.val < C.t),
    lagrangeFirst K (K.point l) l' * backShare st l' g) ∧
  (∑ l ∈ Finset.univ.filter (fun l : C.Party => l.val < C.t), lagrangeFirst K 0 l * backShare st l 0) *
      (∑ l ∈ Finset.univ.filter (fun l : C.Party => l.val < C.t),
        lagrangeFirst K 0 l * backShare st l 1) =
    ∑ l ∈ Finset.univ.filter (fun l : C.Party => l.val < C.t), lagrangeFirst K 0 l * backShare st l 2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- With the honest messages of all live entries, each share of the last `OpenSh` is the share of
its operator. -/
private theorem openShShare_honest (st : C.Party → Option (FrontEntry C P E)) (live : ∀ k, (st k).isSome)
    (self : SelfAt st) {j : C.Party} {zj : FrontEntry C P E} (hj : st j = some zj)
    (inbox : Mail C E)
    (hin : ∀ k zk, k ≠ j → st k = some zk → inbox k = openShOut zk.1.1.ctx (backValues zk) 3 j)
    (l : C.Party) {g : ℕ} (hg : g < 3) :
    openShShare zj.1.1.ctx (backValues zj) inbox l g = backShare st l g := by
  unfold openShShare
  rw [self j zj hj]
  split_ifs with hl
  · subst hl
    simp [backShare, hj]
  · obtain ⟨zl, hzl⟩ := Option.isSome_iff_exists.1 (live l)
    rw [hin l zl hl hzl]
    unfold openShOut
    rw [self l zl hzl, ite_eq_right (Ne.symm hl)]
    simp [Msg.elementAt, vector, List.getD_eq_getElem?_getD, hg, backShare, hzl]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the honest messages of all live entries and shares of a true product, the last `OpenSh`
and the test of the product pass. -/
private theorem backOk_honest (st : C.Party → Option (FrontEntry C P E)) (live : ∀ k, (st k).isSome)
    (self : SelfAt st) (ready : SharesReady K st) {j : C.Party} {zj : FrontEntry C P E}
    (hj : st j = some zj) (inbox : Mail C E)
    (hin : ∀ k zk, k ≠ j → st k = some zk → inbox k = openShOut zk.1.1.ctx (backValues zk) 3 j) :
    backOk K zj inbox := by
  have share := fun l g (hg : g < 3) => openShShare_honest st live self hj inbox hin l hg
  refine ⟨fun l g hg => ?_, ?_⟩
  · rw [share l g hg, Finset.sum_congr rfl fun l' _ => by rw [share l' g hg]]
    exact ready.1 l g hg
  · unfold openShValue
    have s0 : ∀ l, openShShare zj.1.1.ctx (backValues zj) inbox l 0 = backShare st l 0 :=
      fun l => share l 0 (by norm_num)
    have s1 : ∀ l, openShShare zj.1.1.ctx (backValues zj) inbox l 1 = backShare st l 1 :=
      fun l => share l 1 (by norm_num)
    have s2 : ∀ l, openShShare zj.1.1.ctx (backValues zj) inbox l 2 = backShare st l 2 :=
      fun l => share l 2 (by norm_num)
    simp only [s0, s1, s2]
    exact ready.2

/-- The final Shamir opening preserves the world. Each surviving operator reaches its state
after the check, and no honest operator aborts on live, correctly indexed shares of a true
product. -/
private theorem openRound_facts (D : Coalition C) (honest : ∀ i : C.Party, i ∉ D.1) (k : ℕ)
    (x : ((liftNet (honestNet : NetAdversary hs C E)).State ×
      (C.Party → Option (FrontEntry C P E))) × World hs C)
    (y : ((liftNet (honestNet : NetAdversary hs C E)).State ×
      (C.Party → Option (ExecState C P))) × World hs C)
    (hy : y ∈ support (cutPhase D (liftNet honestNet) (k + 1) (backOpen K) x)) :
    y.2 = x.2 ∧ (∀ j, y.1.2 j = none ∨ y.1.2 j = (x.1.2 j).map frontState) ∧
      ((∀ j, (x.1.2 j).isSome) → SelfAt x.1.2 → SharesReady K x.1.2 →
        ∀ j, y.1.2 j = (x.1.2 j).map frontState) := by
  have form : ∀ z : FrontEntry C P E, backOpen (hs := hs) K z =
      oneRound (pure ()) (fun _ => openShOut z.1.1.ctx (backValues z) 3)
        (fun _ inbox => pure (if backOk K z inbox then some (frontState z) else none)) :=
    fun _ => rfl
  have adv : ∀ (state : (liftNet (honestNet : NetAdversary hs C E)).State)
      (sent : C.Party → C.Party → Option (Msg E)) (w : World hs C) y,
      y ∈ support ((simulateQ worldImpl ((liftNet honestNet).round state sent)).run w) →
        w = y.2 := honestNet_world
  have hloc : ∀ (e : FrontEntry C P E) (w : World hs C) p,
      p ∈ support ((simulateQ worldImpl ((fun _ => pure ()) e :
        OracleComp (unifSpec + StreamWorld hs C) Unit)).run w) → w = p.2 :=
    fun _ w p hp => world_eq_of_mem_support_pure w _ p hp
  have hpost : ∀ (e : FrontEntry C P E) (r : Unit) (inbox : Mail C E) (w : World hs C) p,
      p ∈ support ((simulateQ worldImpl (pure (if backOk K e inbox then some (frontState e)
        else none) : OracleComp (unifSpec + StreamWorld hs C) _)).run w) → w = p.2 :=
    fun _ _ _ w p hp => world_eq_of_mem_support_pure w _ p hp
  have world : x.2 = y.2 := by
    refine cutPhase_oneRound_world (ρ := Unit) D (fun _ => pure ())
      (fun z _ => openShOut z.1.1.ctx (backValues z) 3)
      (fun z _ inbox => pure (if backOk K z inbox then some (frontState z) else none))
      Eq (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2)
      (liftNet honestNet) k (backOpen K) x y ?_ ?_ ?_ ?_ ?_
    · exact form
    · exact adv
    · exact fun _ e _ => hloc e
    · exact fun _ e _ => hpost e
    · exact hy
  obtain ⟨-, rs, sent, -, locs, each⟩ := cutPhase_oneRound_facts (ρ := Unit) D (fun _ => pure ())
    (fun z _ => openShOut z.1.1.ctx (backValues z) 3)
    (fun z _ inbox => pure (if backOk K z inbox then some (frontState z) else none)) honest
    (liftNet honestNet) k (backOpen K) (by exact form) x y (by exact hy)
  refine ⟨world.symm, fun j => ?_, fun live self ready j => ?_⟩
  · rcases (each j).1 with h | ⟨e, r, he, _, reached⟩
    · exact Or.inl h
    · rw [reached.eq_of_settled (Settled.of_pure _ _), he]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (live j)
    obtain ⟨r, hr, -⟩ := locs j e he
    have hin : ∀ k' zk, k' ≠ j → x.1.2 k' = some zk →
        entryInbox D (fun _ => pure ()) (fun z _ => openShOut z.1.1.ctx (backValues z) 3)
          (fun z _ inbox => (pure (if backOk K z inbox then some (frontState z) else none) :
            OracleComp (unifSpec + StreamWorld hs C) _)) x.1.2 rs sent j k' =
          openShOut zk.1.1.ctx (backValues zk) 3 j := by
      intro k' zk _ hzk
      obtain ⟨rk, hrk, -⟩ := locs k' zk hzk
      exact entryInbox_live D _ _ _ (honest k') hzk hrk
    have noAbort : (C.parties.any fun k' => Msg.isAbort (entryInbox D (fun _ => pure ())
        (fun z _ => openShOut z.1.1.ctx (backValues z) 3)
        (fun z _ inbox => (pure (if backOk K z inbox then some (frontState z) else none) :
          OracleComp (unifSpec + StreamWorld hs C) _)) x.1.2 rs sent j k')) = false := by
      simp only [List.any_eq_false]
      intro k' _
      obtain ⟨zk, hzk⟩ := Option.isSome_iff_exists.1 (live k')
      obtain ⟨rk, hrk, -⟩ := locs k' zk hzk
      rw [entryInbox_live D _ _ _ (honest k') hzk hrk]
      unfold openShOut
      split_ifs <;> simp [Msg.isAbort]
    rw [((each j).2 e r he hr noAbort).eq_of_settled (Settled.of_pure _ _),
      ite_eq_left (backOk_honest K x.1.2 live self ready he _ hin), he]
    rfl

private theorem card_first : (Finset.univ.filter fun l : C.Party => l.val < C.t).card = C.t := by
  have ht : C.t ≤ C.n := by have := C.one_le_t; simp only [Committee.n]; omega
  rw [Fin.card_filter_val_lt]
  omega

open Polynomial in
/-- A polynomial of degree below the threshold is determined by its values at the first
threshold of evaluation points. -/
private theorem sum_lagrangeFirst_mul_eval (V : Polynomial E) (hV : V.natDegree ≤ C.t - 1) (x : E) :
    ∑ l ∈ Finset.univ.filter (fun l : C.Party => l.val < C.t), lagrangeFirst K x l *
      V.eval (K.point l) = V.eval x := by
  set S := Finset.univ.filter (fun l : C.Party => l.val < C.t)
  have ht := C.one_le_t
  have hdeg : V.degree < S.card := by
    rw [card_first]
    exact (degree_le_of_natDegree_le hV).trans_lt (by exact_mod_cast (by omega : C.t - 1 < C.t))
  conv_rhs => rw [Lagrange.eq_interpolate K.point.injective.injOn hdeg]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
      Lagrange.eval_basis_eq_prod, lagrangeFirst]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

variable {K} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Linear combinations of Shamir shares represent the same linear combinations of their
secrets. -/
theorem _root_.ThresholdLeanXmss.Dkg.IsShamir.lin {f g : C.Party → E} {a b : E} (hf : IsShamir K f a) (hg : IsShamir K g b)
    (c d : E) :
    IsShamir K (fun i => c * f i + d * g i) (c * a + d * b) := by
  obtain ⟨P, hP, hP0, hPi⟩ := hf
  obtain ⟨Q, hQ, hQ0, hQi⟩ := hg
  refine ⟨Polynomial.C c * P + Polynomial.C d * Q, ?_, by simp [hP0, hQ0], fun i => by simp [hPi,
      hQi]⟩
  exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hP)
      ((Polynomial.natDegree_C_mul_le _ _).trans hQ))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The constant polynomial shares its constant value. -/
theorem _root_.ThresholdLeanXmss.Dkg.IsShamir.const (c : E) : IsShamir K (fun _ => c) c :=
  ⟨Polynomial.C c, by simp, by simp, fun i => by simp⟩

variable {K} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Equal share functions and equal secrets preserve the Shamir sharing condition. -/
theorem _root_.ThresholdLeanXmss.Dkg.IsShamir.congr {f g : C.Party → E} {a b : E} (hf : IsShamir K f a) (hfg : ∀ i, f i = g i)
    (hab : a = b) :
    IsShamir K g b := by
  obtain ⟨P, hP, hP0, hPi⟩ := hf
  exact ⟨P, hP, hab ▸ hP0, fun i => (hfg i) ▸ hPi i⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Three Shamir sharings of `a`, `b` and `a * b` are shares of a true product for the last
`OpenSh`. -/
theorem sharesReady_of_isShamir (st : C.Party → Option (FrontEntry C P E)) {a b : E}
    (h0 : IsShamir K (fun l => backShare st l 0) a) (h1 : IsShamir K (fun l => backShare st l 1) b)
    (h2 : IsShamir K (fun l => backShare st l 2) (a * b)) : SharesReady K st := by
  have consistent : ∀ g v, IsShamir K (fun l => backShare st l g) v → ∀ l,
      backShare st l g = ∑ l' ∈ Finset.univ.filter (fun l' : C.Party => l'.val < C.t),
        lagrangeFirst K (K.point l) l' * backShare st l' g := by
    rintro g v ⟨V, hV, -, hVi⟩ l
    simp only [hVi]
    exact (sum_lagrangeFirst_mul_eval K V hV (K.point l)).symm
  have value : ∀ g v, IsShamir K (fun l => backShare st l g) v →
      ∑ l ∈ Finset.univ.filter (fun l : C.Party => l.val < C.t),
        lagrangeFirst K 0 l * backShare st l g = v := by
    rintro g v ⟨V, hV, hV0, hVi⟩
    simp only [hVi]
    rw [sum_lagrangeFirst_mul_eval K V hV 0, hV0]
  refine ⟨fun l g hg => ?_, ?_⟩
  · interval_cases g
    · exact consistent 0 a h0 l
    · exact consistent 1 b h1 l
    · exact consistent 2 _ h2 l
  · rw [value 0 a h0, value 1 b h1, value 2 _ h2]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
open Polynomial in
/-- The CDI05 conversion gives Shamir shares of the replicated value with polynomial degree
below the threshold. -/
theorem isShamir_conv [CharP E 2] (X : Shares C E) (k : ℕ) (ctxOf : C.Party → Context C)
    (self : ∀ i, (ctxOf i).self = i) :
    IsShamir K (fun i => conv K (ctxOf i) X k) (∑ T, X T k) := by
  classical
  refine ⟨∑ T, Polynomial.C (X T k) *
      ∏ j ∈ T.1, (Polynomial.X + Polynomial.C (K.point j)) * Polynomial.C (K.point j)⁻¹,
    ?_, ?_, fun i => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun T _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    calc ∑ j ∈ T.1, ((Polynomial.X + Polynomial.C (K.point j)) * Polynomial.C (K.point j)⁻¹).natDegree
        ≤ ∑ _j ∈ T.1, 1 := Finset.sum_le_sum (f := fun j =>
          ((Polynomial.X + Polynomial.C (K.point j)) * Polynomial.C (K.point j)⁻¹).natDegree)
          fun j _ => (natDegree_mul_C_le _ _).trans (natDegree_X_add_C _).le
      _ = C.t - 1 := by simp [T.2]
  · simp [eval_finsetSum, eval_prod, K.point_ne_zero]
  · simp only [conv, psi, self i, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add,
      eval_X, ← div_eq_mul_inv]
    refine (Finset.sum_filter (fun T : C.Term => i ∈ C.holders T) _).trans ?_
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with hi
    · ring
    · have hiT : i ∈ T.1 := by simpa [Committee.holders] using hi
      rw [Finset.prod_eq_zero hiT (by rw [CharTwo.add_self_eq_zero, zero_div]), mul_zero]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `OpenSh` passes and opens the values of Shamir sharings when each other operator sends its
share. -/
theorem openSh_honest (ctx : Context C) (v : ℕ → E) (count : ℕ) (inbox : Mail C E)
    (shares : C.Party → ℕ → E) (value : ℕ → E) (hself : ∀ g < count, shares ctx.self g = v g)
    (hin : ∀ l, l ≠ ctx.self → inbox l = some (.elements (vector count (shares l))))
    (h : ∀ g < count, IsShamir K (fun l => shares l g) (value g)) :
    openShOk K ctx v count inbox ∧ ∀ g < count, openShValue K ctx v inbox g = value g := by
  have share : ∀ l, ∀ g < count, openShShare ctx v inbox l g = shares l g := by
    intro l g hg
    unfold openShShare
    split_ifs with hl
    · rw [hl, hself g hg]
    · rw [hin l hl]
      simp [Msg.elementAt, vector, List.getD_eq_getElem?_getD, hg]
  refine ⟨fun l g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨V, hV, -, hVi⟩ := h g hg
    rw [share l g hg, Finset.sum_congr rfl fun l' _ => by rw [share l' g hg]]
    simp only [hVi]
    exact (sum_lagrangeFirst_mul_eval K V hV _).symm
  · obtain ⟨V, hV, hV0, hVi⟩ := h g hg
    unfold openShValue
    rw [Finset.sum_congr rfl fun l' _ => by rw [share l' g hg]]
    simp only [hVi]
    rw [sum_lagrangeFirst_mul_eval K V hV 0, hV0]

end Entries

section Step

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (N : ℕ)

omit [Field E] [Algebra Bit E] in
/-- The completeness invariant holds for a cut in the same world whose entries each stay or abort,
and in which no entry aborts when the first cut is clean. -/
private theorem Run.completeInv_sub (R : Run C P) {σ : Type} {pre : Program P}
    {c c' : Cut C P (World hs C) σ} (inv : R.CompleteInv real σ pre c) (world : c'.2 = c.2)
    (sub : ∀ j, c'.1.2 j = none ∨ c'.1.2 j = c.1.2 j) (full : Clean R.D c.1.2 → c'.1.2 = c.1.2) :
    R.CompleteInv real σ pre c' := by
  obtain ⟨corrupt, s, hs, sched, fresh, cs, hcs, good⟩ := inv
  refine ⟨fun i hi => (sub i).elim id fun h => h.trans (corrupt i hi), s, hs,
    fun j a ha => sched j a ((sub j).elim (fun h => by rw [h] at ha; cases ha) fun h => h.symm.trans ha),
    by rw [world]; exact fresh, cs, by rw [world]; exact hcs, fun hf => ?_⟩
  obtain ⟨clean, rest⟩ := good hf
  rw [full clean]
  exact ⟨clean, rest⟩

/-- **Readiness for the final opening**. The states satisfy the completeness invariant and the
challenge passes. Clean states also have equal weights and shares of a true product. -/
def BackReady (R : Run C P) (pre : Program P)
    (f : FrontCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State) : Prop :=
  R.CompleteInv real _ (pre ++ [.check]) ((f.1.1, fun i => (f.1.2 i).map frontState), f.2) ∧
  (∀ i z, f.1.2 i = some z → backChallenge z ≠ 0 ∧ backChallenge z ≠ 1) ∧
  (Clean R.D (fun i => (f.1.2 i).map frontState) →
    (∀ i j zi zj, f.1.2 i = some zi → f.1.2 j = some zj → backWeights N zi = backWeights N zj) ∧
      SharesReady K f.1.2)

/-- In an honest run, the back of the tail keeps the completeness invariant after `check` with no
error from a cut after the front with the facts that it needs. -/
private theorem backPhase_complete (R : Run C P) (empty : R.D = noCoalition) (pre : Program P) (b : ℕ)
    (hb : 1 ≤ b)
    (f : FrontCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (ready : BackReady real K N R pre f) :
    Pr{let c' ← (backPhase K R.D (liftNet honestNet) N b f)}[
      ¬ R.CompleteInv real _ (pre ++ [.check]) c'] ≤ 0 := by
  obtain ⟨inv, hr, ready⟩ := ready
  have self : SelfAt f.1.2 := fun i z hz => by
    obtain ⟨-, s, -, sched, -⟩ := inv
    exact congrArg Context.self (sched i (frontState z) (by simp [hz])).1
  have honest : ∀ i : C.Party, i ∉ R.D.1 := fun i => by simp [empty, noCoalition]
  have test : testCut R.D (liftNet honestNet) f = f := by
    unfold testCut
    refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl
    simp only [honest i, ite_false]
    cases hf : f.1.2 i with
    | none => rfl
    | some z => simp [Option.filter, hr i z hf]
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [(backPhase_eq K N R.D (liftNet honestNet) (k + 1) f).prEvent_eq, test, openAt_eq_backOpen]
  refine le_of_eq ((prEvent_eq_zero_iff _ _).2 fun y hy => not_not.2 ?_)
  obtain ⟨wy, suby, fully⟩ := openRound_facts K R.D honest k f y hy
  refine R.completeInv_sub real inv wy suby fun clean => funext fun j => ?_
  have flive : ∀ j, (f.1.2 j).isSome := fun j => by simpa using clean.1 j (honest j)
  exact fully flive self (ready clean).2 j

variable (E) [Fintype E] in
/-- The steps through the front of the check establish the invariant that its final opening
requires. -/
def CheckCompleteFront (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → R.D = noCoalition → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized →
      ∃ (SliceInv : ℕ → ((liftNet (honestNet : NetAdversary hs C E)).State ×
            (C.Party → Option (SliceEntry C P E))) × World hs C → Prop)
        (HalvingInv : ℕ → HeadCut C P E (World hs C)
          (liftNet (honestNet : NetAdversary hs C E)).State → Prop),
        (∀ c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State,
          R.CompleteInv real _ pre c →
          Pr{let x ← (cutPhase R.D (liftNet honestNet) 1
              (firstCoinAt (hiddenHash real R.D) K s.tupleBits) c)}[¬ SliceInv 0 x] ≤
            ENNReal.ofReal (coinFailure (E := E) (halvings s.tupleBits))) ∧
        (∀ j < sliceBits, ∀ x, SliceInv j x →
          Pr{let y ← (cutPhase R.D (liftNet honestNet) 2
              (sliceStepAt (hiddenHash real R.D) K s.tupleBits j) x)}[¬ SliceInv (j + 1) y] ≤ 0) ∧
        (∀ x, SliceInv sliceBits x → HalvingInv 0 (mapEntries R.D (liftNet honestNet) (convAt K) x)) ∧
        (∀ j < halvings s.tupleBits - sliceBits, ∀ x, HalvingInv j x →
          Pr{let y ← (cutPhase R.D (liftNet honestNet) 2
              (halvingStepAt (hiddenHash real R.D) K s.tupleBits j) x)}[¬ HalvingInv (j + 1) y] ≤
            0) ∧
        ∀ h, HalvingInv (halvings s.tupleBits - sliceBits) h →
          Pr{let f ← (frontPhase (hiddenHash real R.D) K R.D (liftNet honestNet) s.tupleBits h)}[
            ¬ BackReady real K s.tupleBits R pre f] ≤ ENNReal.ofReal (2 / Fintype.card E)

/-- The steps up to the front of the tail give the steps of the completeness of `check`. -/
private theorem checkCompleteSteps_of_front [Fintype E] (front : CheckCompleteFront E real K (P := P)) :
    CheckCompleteSteps E real K (P := P) := by
  intro R proper empty s pre isPrefix symPre stage
  obtain ⟨SliceInv, HalvingInv, first, slice, conv, halving, fr⟩ :=
    front R proper empty s pre isPrefix symPre stage
  exact ⟨SliceInv, HalvingInv, BackReady real K s.tupleBits R pre, first, slice, conv, halving, fr,
    fun b hb f hf => backPhase_complete real K s.tupleBits R empty pre b hb f hf⟩

/-- The completeness of the real run of the program of a proper run with the empty coalition,
from the steps of the completeness of `check` up to the front of the tail. -/
theorem Run.complete_of_front [Fintype E] (mode : ReshareMode)
    (prfs : ∀ seed x, Settles (Dkg.liftStreams (C := C) (real.prf seed x)))
    (lanes : ∀ input, Settles (Dkg.liftStreams (C := C) (real.lanes input)))
    (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (front : CheckCompleteFront E real K (P := P)) (R : Run C P) (proper : R.Proper)
    (empty : R.D = noCoalition) :
    (R.completeFrame real (E := E)).Keeps (hiddenHash real R.D) K mode Sym.start [] R.program
      (Program.sumFrom (fun s i => i.completeError (fun s => Instr.abortError (P := P) E s .check) s)
        Sym.start R.program) :=
  Run.complete_of_checkSteps real K mode prfs lanes copies (checkCompleteSteps_of_front real K front)
    R proper empty

end Step

end ThresholdLeanXmss.Mpc

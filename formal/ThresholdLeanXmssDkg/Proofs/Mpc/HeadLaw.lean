module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CoinLaw
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckHalving
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckStart
public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyBirthday

/-!
# The head of the check in an honest run

Before a `check` of a proper honest run, the cut is clean with all operators live.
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
  {C : Committee} {E : Type} [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) {P : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem mem_foldlM_range_succ {α : Type} (f : ℕ → α → ProbComp α) (n : ℕ) (x y y' : α)
    (hy : y ∈ support ((List.range n).foldlM (fun c j => f j c) x)) (hy' : y' ∈ support (f n y)) :
    y' ∈ support ((List.range (n + 1)).foldlM (fun c j => f j c) x) := by
  rw [List.range_succ, List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, support_bind, Set.mem_iUnion]
  exact ⟨y, hy, hy'⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem all_of_dropWhile {α : Type} (q r : α → Bool) :
    ∀ (a b : List α), (∃ x ∈ a, q x = false) → ((a ++ b).dropWhile q).all r = true →
      b.all r = true
  | [], _, ⟨_, hx, _⟩, _ => absurd hx (List.not_mem_nil)
  | y :: a, b, ⟨x, hx, hqx⟩, h => by
    cases hq : q y with
    | true =>
      rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using hq)] at h
      refine all_of_dropWhile q r a b ⟨x, ?_, hqx⟩ h
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hq] at hqx; cases hqx
      · exact hx
    | false =>
      rw [List.cons_append, List.dropWhile_cons_of_neg (by simpa using hq)] at h
      simp only [List.all_cons, List.all_append, Bool.and_eq_true] at h
      exact h.2.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- In a proper run, no instruction before a `check` is a public step. -/
private theorem not_public_of_check (R : Run C P) (proper : R.Proper) (pre : Program P)
    (isPrefix : pre ++ [.check] <+: R.program) : ∀ i ∈ pre, ∀ step, i ≠ .public step := by
  rintro i hi step rfl
  obtain ⟨t, ht⟩ := isPrefix
  have pl := proper.2.2.1
  unfold Program.publicLast at pl
  rw [← ht, List.append_assoc] at pl
  have := all_of_dropWhile _ _ pre _ ⟨_, hi, rfl⟩ pl
  simp at this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- With no public step, the clear evaluation does not abort. -/
theorem clearFrom_not_failed {κ : Type} {hs' : OracleSpec κ}
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs'))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) :
    ∀ (p : Program P), (∀ i ∈ p, ∀ step, i ≠ .public step) → ∀ (st : ClearState P),
      st.failed = false → ∀ cs ∈ support (p.clearFrom hash seeds second st), cs.failed = false
  | [], _, st, hst, cs, hcs => by
    simp only [Program.clearFrom, List.foldlM_nil, support_pure, Set.mem_singleton_iff] at hcs
    rw [hcs]; exact hst
  | i :: p, hp, st, hst, cs, hcs => by
    simp only [Program.clearFrom, List.foldlM_cons, support_bind, Set.mem_iUnion] at hcs
    obtain ⟨st', hst', hcs⟩ := hcs
    refine clearFrom_not_failed hash seeds second p (fun j hj => hp j (by simp [hj])) st' ?_ cs hcs
    have hi : ∀ step, i ≠ .public step := hp i (by simp)
    simp only [Instr.clearStep, hst, Bool.false_eq_true, ite_false, support_bind,
      Set.mem_iUnion] at hst'
    obtain ⟨o, ho, hst'⟩ := hst'
    have some : ∀ s', o = some s' → s'.failed = false := by
      intro s' rfl
      cases i with
      | input block select =>
        cases second <;> simp [Instr.clear] at ho <;> aesop
      | and =>
        simp only [Instr.clear, support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
        rw [ho]
        split_ifs <;> exact hst
      | out =>
        simp only [Instr.clear, support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
        rw [ho]; exact hst
      | rerand =>
        simp only [Instr.clear, support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
        rw [ho]; exact hst
      | check =>
        simp only [Instr.clear, support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
        rw [ho]; exact hst
      | «open» store =>
        simp only [Instr.clear, support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
        rw [ho]
      | «public» step => exact absurd rfl (hi step)
    have none : o ≠ none := by
      rintro rfl
      cases i with
      | input block select =>
        cases second <;> simp [Instr.clear] at ho
      | «public» step => exact absurd rfl (hi step)
      | _ => simp [Instr.clear] at ho
    obtain ⟨s', rfl⟩ := Option.ne_none_iff_exists'.1 none
    simp only [support_pure, Set.mem_singleton_iff] at hst'
    rw [hst']
    exact some s' rfl

/-- In a proper honest run, a cut before a `check` with the completeness invariant is clean and has
all operators live. -/
private theorem completeInv_live (R : Run C P) (proper : R.Proper) (empty : R.D = noCoalition)
    (pre : Program P) (isPrefix : pre ++ [.check] <+: R.program) {σ : Type}
    (c : Cut C P (World hs C) σ) (inv : R.CompleteInv real σ pre c) :
    (∃ e : C.Party → ExecState C P, ∀ i, c.1.2 i = some (e i)) ∧ Clean R.D c.1.2 := by
  obtain ⟨_, s, _, _, _, cs, hcs, good⟩ := inv
  have mem : cs ∈ support (R.clearReal real pre) := by
    apply support_simulateQ_run'_subset worldImpl _ c.2
    rw [StateT.run'_eq, hcs]
    simp
  have clean := (good (clearFrom_not_failed _ _ _ pre (not_public_of_check R proper pre isPrefix)
    _ rfl cs mem)).1
  refine ⟨⟨fun i => (c.1.2 i).get (clean.1 i (by simp [empty, noCoalition])), fun i => by simp⟩,
    clean⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- New cells below a larger label keep the stream inputs of the next draws new. -/
theorem freshFrom_of_grow {R : Run C P} {ρ ρ' : ℕ} {w w' : World hs C} (fresh : FreshFrom R ρ w)
    (le : ρ ≤ ρ') (grow : ∀ v, (w'.2 v).isSome → (w.2 v).isSome ∨ v.2.1 < ρ') :
    FreshFrom R ρ' w' := fun v hv win =>
  (grow v hv).elim (fun h => lt_of_lt_of_le (fresh v h win) le) id

/-- A start cut of the check with the completeness invariant, all operators live and a clean
state. -/
def LiveStart (R : Run C P) (pre : Program P)
    (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (e : C.Party → ExecState C P) : Prop :=
  R.CompleteInv real _ pre c ∧ (∀ i, c.1.2 i = some (e i)) ∧ Clean R.D c.1.2

/-- The first coin and the first `j` slice steps of the head. -/
def slicePrefix (R : Run C P) (N j : ℕ)
    (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State) :
    ProbComp (((liftNet (honestNet : NetAdversary hs C E)).State ×
      (C.Party → Option (SliceEntry C P E))) × World hs C) :=
  cutPhase R.D (liftNet honestNet) 1 (firstCoinAt (hiddenHash real R.D) K N) c >>= fun c₀ =>
    (List.range j).foldlM
      (fun c j => cutPhase R.D (liftNet honestNet) 2 (sliceStepAt (hiddenHash real R.D) K N j) c) c₀

/-- The head up to halving step `j`. -/
def halvingPrefix (R : Run C P) (N j : ℕ)
    (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State) :
    ProbComp (HeadCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State) :=
  slicePrefix real K R N sliceBits c >>= fun c₂ =>
    (List.range j).foldlM
      (fun c j => cutPhase R.D (liftNet honestNet) 2 (halvingStepAt (hiddenHash real R.D) K N j) c)
      (mapEntries R.D (liftNet honestNet) (convAt K) c₂)

/-- **Live slice step**. The cut is reachable from a live start and satisfies the freshness and
clean-cut conditions of that slice step. -/
private def SliceLive (R : Run C P) (pre : Program P) (N j : ℕ)
    (x : ((liftNet (honestNet : NetAdversary hs C E)).State ×
      (C.Party → Option (SliceEntry C P E))) × World hs C) : Prop :=
  ∃ (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (e : C.Party → ExecState C P) (τ : List E),
    LiveStart (E := E) real R pre c e ∧ x ∈ support (slicePrefix real K R N j c) ∧
    FreshFrom R (R.label pre + 1 + 2 * j) x.2 ∧ ∃ ent : C.Party → SliceEntry C P E,
    (∀ i, x.1.2 i = some (ent i)) ∧ (∀ i, (ent i).1 = e i) ∧
    SliceClean K N R.dealing.seed R.dealing.pair τ (R.label pre + 1 + 2 * j) j ent

/-- **Live halving step**. The cut is reachable from a live start and satisfies the freshness
and clean-cut conditions of that halving step. -/
def HalvingLive (R : Run C P) (pre : Program P) (N j : ℕ)
    (z : HeadCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State) : Prop :=
  ∃ (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (e : C.Party → ExecState C P), LiveStart (E := E) real R pre c e ∧
    z ∈ support (halvingPrefix real K R N j c) ∧
    FreshFrom R (R.label pre + 1 + 2 * sliceBits + 2 * j) z.2 ∧ ∃ ent : C.Party → HeadEntry C P E,
    (∀ i, z.1.2 i = some (ent i)) ∧ (∀ i, (ent i).1 = e i) ∧
    HalvingClean K N R.dealing.seed R.dealing.pair (R.label pre + 1 + 2 * sliceBits + 2 * j) j ent

variable (E) [Fintype E] in
/-- After a live head, the front establishes `BackReady` except for a forbidden last challenge.
-/
private def FrontLiveLaw (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → R.D = noCoalition → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ h, HalvingLive real K R pre s.tupleBits
      (halvings s.tupleBits - sliceBits) h →
      Pr{let f ← (frontPhase (hiddenHash real R.D) K R.D (liftNet honestNet) s.tupleBits h)}[
        ¬ BackReady real K s.tupleBits R pre f] ≤ ENNReal.ofReal (2 / Fintype.card E)

/-- The label of the last coin of the front of the tail, after the labels of the masks and of the
last reshare. -/
def frontLabel (R : Run C P) (pre : Program P) (N : ℕ) : ℕ :=
  R.label pre + 1 + 2 * sliceBits + 2 * (halvings N - sliceBits) + 2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The last coin of the front of a `check` of a proper run has its label in the window of the
session. -/
private theorem window_frontLabel (R : Run C P) (proper : R.Proper) {pre : Program P} {s : Sym}
    (symPre : pre.symFrom Sym.start = some s) (isPrefix : pre ++ [.check] <+: R.program) :
    R.window (frontLabel R pre s.tupleBits) := by
  obtain ⟨t, ht⟩ := isPrefix
  have total := proper.2.2.2
  have le := sumFrom_le_append (fun s i => i.labels s) (pre ++ [.check]) t Sym.start
  rw [ht, sumFrom_append_single _ symPre] at le
  have half : sliceBits ≤ halvings s.tupleBits := Nat.le_add_right _ _
  have check : Instr.labels (P := P) s .check = 2 * halvings s.tupleBits + 4 := rfl
  simp only [check] at le
  unfold Run.window frontLabel Run.label
  unfold Program.labels at total ⊢
  rw [add_mul, one_mul]
  omega

/-- The cells of the last challenge are new after a live head. -/
private theorem halvingLive_fresh {R : Run C P} {pre : Program P} {N : ℕ}
    {h : HeadCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State}
    (hh : HalvingLive real K R pre N (halvings N - sliceBits) h) (win : R.window (frontLabel R pre N))
    (T : C.Term) (j : Fin elementBits) :
    h.2.2 (coinCell R.dealing.seed (frontLabel R pre N) T 0 j) = none := by
  obtain ⟨-, -, -, -, fresh, -⟩ := hh
  by_contra hc
  have lt := fresh _ (Option.ne_none_iff_isSome.1 hc) win
  simp only [coinCell, frontLabel] at lt
  omega

variable (E) in
/-- **Front support**. After a live head, each live operator's challenge sums the cached
challenge cells. A passing challenge at every live operator gives `BackReady`. -/
def FrontSupport (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → R.D = noCoalition → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ h, HalvingLive real K R pre s.tupleBits
      (halvings s.tupleBits - sliceBits) h →
      ∀ f ∈ support (frontPhase (hiddenHash real R.D) K R.D (liftNet honestNet) s.tupleBits h),
        (∀ T j, (f.2.2 (coinCell R.dealing.seed (frontLabel R pre s.tupleBits) T 0 j)).isSome) ∧
        (∀ i z, f.1.2 i = some z → backChallenge z =
          coinValue K R.dealing.seed (frontLabel R pre s.tupleBits) (fun x => (f.2.2 x).getD 0) 0) ∧
        ((∀ i z, f.1.2 i = some z → backChallenge z ≠ 0 ∧ backChallenge z ≠ 1) →
          BackReady real K s.tupleBits R pre f)

/-- A fresh term bounds the probability of each last challenge value by the reciprocal of the
field size. Summing over the two forbidden values gives the failure bound. -/
private theorem frontLiveLaw_of_support [Fintype E] (facts : FrontSupport E real K P) :
    FrontLiveLaw E real K P := by
  intro R proper empty s pre isPrefix symPre stage h hh
  have after := facts R proper empty s pre isPrefix symPre stage h hh
  have fresh := halvingLive_fresh real K hh (window_frontLabel R proper symPre isPrefix)
  let S : Finset (StreamInput C) := Finset.univ.biUnion fun T =>
    Finset.univ.image fun j : Fin elementBits =>
      coinCell R.dealing.seed (frontLabel R pre s.tupleBits) T 0 j
  let Ev : (StreamInput C → Bit) → Prop := fun f =>
    coinValue K R.dealing.seed (frontLabel R pre s.tupleBits) f 0 = 0 ∨
      coinValue K R.dealing.seed (frontLabel R pre s.tupleBits) f 0 = 1
  have cellMem : ∀ T j, coinCell R.dealing.seed (frontLabel R pre s.tupleBits) T 0 j ∈ S :=
    fun T j => Finset.mem_biUnion.2 ⟨T, Finset.mem_univ _,
      Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩
  have same : ∀ f g, (∀ x ∈ S, f x = g x) →
      coinValue K R.dealing.seed (frontLabel R pre s.tupleBits) f 0 =
        coinValue K R.dealing.seed (frontLabel R pre s.tupleBits) g 0 := fun f g hfg => by
    unfold coinValue
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    funext j
    exact hfg _ (cellMem T j)
  have local_ : ∀ f g, (∀ x ∈ S, f x = g x) → Ev f → Ev g := fun f g hfg hf => by
    simp only [Ev, ← same f g hfg]
    exact hf
  refine le_trans (prEvent_mono_of_support _ _ (fun f => (∀ x ∈ S, (f.2.2 x).isSome) ∧
    Ev (fun x => (f.2.2 x).getD 0)) fun f hf notReady => ?_) ?_
  · obtain ⟨cached, chall, ready⟩ := after f hf
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨T, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact cached T j
    · by_contra hEv
      refine notReady (ready fun i z hz => ?_)
      rw [chall i z hz]
      exact not_or.1 hEv
  · unfold frontPhase
    refine le_trans (prEvent_cached_le_potential (keepsPotential_executePhase local_ _ _ _ _ _)
      local_ h.2) ?_
    obtain ⟨T₀⟩ := term_nonempty (C := C)
    have each : ∀ a : E, Pr{let f ← fillOf S h.2}[
        coinValue K R.dealing.seed (frontLabel R pre s.tupleBits) f 0 = a] ≤
          1 / Fintype.card E := fun a => by
      rw [fillOf, prEvent_map]
      exact prEvent_coinValue_le K S h.2.2 R.dealing.seed _ 0 a T₀ (fun j => cellMem T₀ j)
        (fun j => fresh T₀ j)
    have hE : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    calc potential S Ev h.2 ≤ 1 / Fintype.card E + 1 / Fintype.card E :=
          (prEvent_or_le _ _ _).trans (add_le_add (each 0) (each 1))
      _ = ENNReal.ofReal (2 / Fintype.card E) := by
          rw [ENNReal.ofReal_div_of_pos hE, ENNReal.ofReal_natCast, ENNReal.div_add_div_same,
            one_add_one_eq_two, ENNReal.ofReal_ofNat]

/-- The law of the front gives the steps of the completeness of `check` up to the front. -/
private theorem checkCompleteFront_of_frontLaw [CharP E 2] [Fintype E] (frontLive : FrontLiveLaw E real K P) :
    CheckCompleteFront E real K (P := P) := by
  intro R proper empty s pre isPrefix symPre stage
  obtain ⟨hN, -⟩ := check_counts R proper pre s isPrefix symPre stage
  have honest : ∀ i : C.Party, i ∉ R.D.1 := fun i => by simp [empty, noCoalition]
  refine ⟨SliceLive real K R pre s.tupleBits,
    HalvingLive real K R pre s.tupleBits, fun c inv => ?_, fun j hj x hx => ?_,
    fun x hx => ?_, fun j hj z hz => ?_,
    frontLive R proper empty s pre isPrefix symPre stage⟩
  · obtain ⟨⟨e, hc⟩, clean⟩ := completeInv_live real R proper empty pre isPrefix c inv
    refine le_trans (prEvent_mono_of_support _ _
      (fun x => ¬ FirstCoinReady K s.tupleBits (R.label pre) c x) fun x hx h ready => h ?_)
      (firstCoin_complete real K s.tupleBits (firstCoinLaw real K) R empty pre c inv
        (fun i => ⟨e i, hc i⟩) (R.window_of_path proper symPre isPrefix) (sliceBits_le_coins hN))
    obtain ⟨grow, τ, test, hxe⟩ := ready
    refine ⟨c, e, τ, ⟨inv, hc, clean⟩, ?_, ?_, _, fun i => hxe i (e i) (hc i), fun i => rfl, ?_⟩
    · unfold slicePrefix
      simp only [List.range_zero, List.foldlM_nil, bind_pure]
      exact hx
    · rw [Nat.mul_zero, Nat.add_zero]
      exact freshFrom_of_grow inv.2.choose_spec.2.2.1 (by omega) fun v hv =>
        (grow.2 v hv).imp_right fun h => by omega
    rw [Nat.mul_zero, Nat.add_zero]
    exact sliceClean_start real K s.tupleBits R empty pre c inv e hc clean τ test
  · refine le_of_eq ((prEvent_eq_zero_iff _ _).2 fun y hy => not_not.2 ?_)
    obtain ⟨c, e, τ, start, reach, fresh, ent, hx, he, cl⟩ := hx
    have hy' := hy
    rw [empty] at hy'
    obtain ⟨-, grow, ent', hy'', he', cl'⟩ := sliceStep_clean real K s.tupleBits R.dealing.seed
      R.dealing.pair τ _ j hj ent cl x hx y hy'
    refine ⟨c, e, τ, start, ?_, freshFrom_of_grow fresh (by omega) fun v hv =>
      (grow v hv).imp_right fun h => by omega, ent', hy'', fun i => (he' i).trans (he i), ?_⟩
    · unfold slicePrefix at reach ⊢
      simp only [support_bind, Set.mem_iUnion] at reach ⊢
      obtain ⟨c₀, h₀, reach⟩ := reach
      exact ⟨c₀, h₀, mem_foldlM_range_succ (fun j c => cutPhase R.D (liftNet honestNet) 2
        (sliceStepAt (hiddenHash real R.D) K s.tupleBits j) c) j c₀ x y reach hy⟩
    rw [show R.label pre + 1 + 2 * (j + 1) = R.label pre + 1 + 2 * j + 2 by ring]
    exact cl'
  · obtain ⟨c, e, τ, start, reach, fresh, ent, hx, he, cl⟩ := hx
    refine ⟨c, e, start, ?_, by simpa [mapEntries] using fresh, fun i => convAt K (ent i),
      fun i => by simp [mapEntries, honest i, hx i], fun i => he i, ?_⟩
    · unfold halvingPrefix
      simp only [List.range_zero, List.foldlM_nil, support_bind, Set.mem_iUnion, support_pure,
        Set.mem_singleton_iff]
      exact ⟨x, reach, rfl⟩
    rw [Nat.mul_zero, Nat.add_zero]
    exact convAt_clean K s.tupleBits R.dealing.seed R.dealing.pair τ _ ent cl
  · refine le_of_eq ((prEvent_eq_zero_iff _ _).2 fun y hy => not_not.2 ?_)
    obtain ⟨c, e, start, reach, fresh, ent, hz, he, cl⟩ := hz
    have hy' := hy
    rw [empty] at hy'
    obtain ⟨-, grow, ent', hy'', he', cl'⟩ := halvingStep_clean real K s.tupleBits R.dealing.seed
      R.dealing.pair _ j ent cl z hz y hy'
    refine ⟨c, e, start, ?_, freshFrom_of_grow fresh (by omega) fun v hv =>
      (grow v hv).imp_right fun h => by omega, ent', hy'', fun i => (he' i).trans (he i), ?_⟩
    · unfold halvingPrefix at reach ⊢
      simp only [support_bind, Set.mem_iUnion] at reach ⊢
      obtain ⟨c₂, h₂, reach⟩ := reach
      exact ⟨c₂, h₂, mem_foldlM_range_succ (fun j c => cutPhase R.D (liftNet honestNet) 2
        (halvingStepAt (hiddenHash real R.D) K s.tupleBits j) c) j _ z y reach hy⟩
    rw [show R.label pre + 1 + 2 * sliceBits + 2 * (j + 1) =
      R.label pre + 1 + 2 * sliceBits + 2 * j + 2 by ring]
    exact cl'

/-- The completeness of the real run of the program of a proper run with the empty coalition,
from the law of the front of the tail. -/
private theorem Run.complete_of_frontLaw [CharP E 2] [Fintype E] (mode : ReshareMode)
    (prfs : ∀ seed x, Settles (Dkg.liftStreams (C := C) (real.prf seed x)))
    (lanes : ∀ input, Settles (Dkg.liftStreams (C := C) (real.lanes input)))
    (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (frontLive : FrontLiveLaw E real K P) (R : Run C P)
    (proper : R.Proper) (empty : R.D = noCoalition) :
    (R.completeFrame real (E := E)).Keeps (hiddenHash real R.D) K mode Sym.start [] R.program
      (Program.sumFrom (fun s i => i.completeError (fun s => Instr.abortError (P := P) E s .check) s)
        Sym.start R.program) :=
  Run.complete_of_front real K mode prfs lanes copies
    (checkCompleteFront_of_frontLaw real K frontLive) R proper empty

open EthLib.Cryptography.HashSig (HashSpec) in
/-- The completeness of the real run of `romHash` from the support facts of the front of the
tail. -/
theorem Run.complete_romHash_of_support {C : Committee} {E P : Type} [Field E] [Algebra Bit E]
    [CharP E 2] [Fintype E] (K : Constants C E) (aes : Aes) (mode : ReshareMode)
    (facts : FrontSupport E (romHash C aes) K P) (R : Run C P) (proper : R.Proper)
    (empty : R.D = noCoalition) :
    (R.completeFrame (romHash C aes) (E := E)).Keeps (hiddenHash (romHash C aes) R.D) K mode
      Sym.start [] R.program
      (Program.sumFrom (fun s i => i.completeError (fun s => Instr.abortError (P := P) E s .check) s)
        Sym.start R.program) :=
  Run.complete_of_frontLaw (romHash C aes) K mode (romHash_prfs aes) (romHash_lanes aes)
    (romHash_copies aes) (frontLiveLaw_of_support (romHash C aes) K facts) R proper empty

end ThresholdLeanXmss.Mpc

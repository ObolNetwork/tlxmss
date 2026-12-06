module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteInput

/-!
# The completeness step of `rerand`

In an honest run each operator reads the PRSS streams of its terms and pairs.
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
  {C : Committee} {E P : Type}

/-! ## Facts of each result of a computation -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each result of the left computation of a transport with no error has a partner. -/
theorem transports_zero_support {α β : Type} {R : α → β → Prop} {x : ProbComp α}
    {y : ProbComp β} (h : Transports 0 R x y) : ∀ a ∈ support x, ∃ b ∈ support y, R a b := by
  have h0 := transports_left h
  intro a ha
  by_contra no
  exact (prEvent_eq_zero_iff _ _).1 (le_antisymm h0 zero_le) a ha no

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A list of steps that each move the world along `Le` moves it along `Le`. -/
theorem mapM_grow {W α γ : Type} (Le : W → W → Prop) (refl : ∀ w, Le w w)
    (trans : ∀ a b c, Le a b → Le b c → Le a c) :
    ∀ (l : List γ) (X : γ → StateT W ProbComp α),
      (∀ c ∈ l, ∀ w z, z ∈ support ((X c).run w) → Le w z.2) →
      ∀ w z, z ∈ support ((l.mapM X).run w) → Le w z.2
  | [], X, _, w, z, h => by
      simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
      subst h
      exact refl w
  | c :: l, X, step, w, z, h => by
      simp only [List.mapM_cons, StateT.run_bind, support_bind, Set.mem_iUnion, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at h
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      exact trans _ _ _ (step c List.mem_cons_self w p hp)
        (mapM_grow Le refl trans l X (fun c' hc' => step c' (List.mem_cons_of_mem c hc')) p.2 q hq)

/-! ## The growth of the cache of the streams -/

/-- The world grows, and each new stream input has the round label `ρ`. -/
def Grow (ρ : ℕ) (w w' : World hs C) : Prop :=
  w ≤ w' ∧ ∀ x, (w'.2 x).isSome → (w.2 x).isSome ∨ x.2.1 = ρ

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An unchanged world satisfies the growth condition for any label. -/
theorem grow_refl (ρ : ℕ) (w : World hs C) : Grow ρ w w := ⟨le_rfl, fun _ h => Or.inl h⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Successive cache extensions at the same label satisfy the same growth condition. -/
theorem grow_trans (ρ : ℕ) (a b c : World hs C) (h1 : Grow ρ a b) (h2 : Grow ρ b c) :
    Grow ρ a c :=
  ⟨h1.1.trans h2.1, fun x hx => (h2.2 x hx).elim (fun hb => h1.2 x hb) Or.inr⟩

/-- One stream bit adds at most its stream input, with the label `ρ`. -/
private theorem streamBit_grow (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (n : KeyName C) (k : Seed) (ρ pos : ℕ) (w : World hs C) (z : Bit × World hs C)
    (h : z ∈ support ((simulateQ worldImpl ((hiddenHash real D).stream n k ρ 0 pos)).run w)) :
    Grow ρ w z.2 := by
  refine ⟨run_support_le _ _ _ h, fun x hx => ?_⟩
  by_cases hid : Hidden D n
  · have e : (simulateQ worldImpl ((hiddenHash real D).stream n k ρ 0 pos)).run w =
        (fun r => (r.1, (w.1, r.2))) <$>
          ((StreamInput C →ₒ Bit).randomOracle (cell n k ρ pos)).run w.2 := by
      simp [hiddenHash, hid, worldImpl, cell]
    rw [e] at h
    cases hc : w.2 (cell n k ρ pos) with
    | none =>
      rw [QueryImpl.withCaching_run_none _ hc] at h
      simp only [support_map, Set.mem_image] at h
      obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
      have hx' : ((w.2.cacheQuery (cell n k ρ pos) u) x).isSome := hx
      rw [QueryCache.isSome_cacheQuery_apply_iff] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inr rfl
      · exact Or.inl hx'
    | some v =>
      rw [QueryImpl.withCaching_run_some _ hc] at h
      simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
      subst h
      exact Or.inl hx
  · have e : (simulateQ worldImpl ((hiddenHash real D).stream n k ρ 0 pos)).run w =
        (simulateQ worldImpl (Dkg.liftStreams (C := C) (real.stream n k ρ 0 pos))).run w := by
      simp [hiddenHash, hid]
    rw [e] at h
    rw [liftStreams_support_snd _ w z h] at hx
    exact Or.inl hx

/-- The bits of one stream add at most their stream inputs, with the label `ρ`. -/
private theorem prgBits_grow (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (n : KeyName C) (k : Seed) (ρ count : ℕ) (w : World hs C) (z : (ℕ → Bit) × World hs C)
    (h : z ∈ support ((simulateQ worldImpl (prgBits (hiddenHash real D) n k ρ 0 count)).run w)) :
    Grow ρ w z.2 := by
  unfold prgBits at h
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_mapM, StateT.run_bind, support_bind,
    Set.mem_iUnion, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact mapM_grow (Grow ρ) (grow_refl ρ) (grow_trans ρ) (List.range count) _
    (fun pos _ w' z' hz' => streamBit_grow real D n k ρ pos w' z' hz') w p hp

section Draws

variable [Field E] [Algebra Bit E]

/-- An operator's PRSS draws extend the stream cache only at the specified label and return its
cached hidden term and pair values. -/
private theorem rerandDraws_facts (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    {param : PublicParam} (seeds : C.Term → Seed) (pair : C.Pair → Seed) (i : C.Party) (ρ count : ℕ) (w : World hs C)
    (z : PrssOutput C Bit × World hs C)
    (h : z ∈ support ((simulateQ worldImpl (rerandDraws (E := E) (hiddenHash real D)
      (contextOf i (keysOn param seeds pair i)) ρ count)).run w)) :
    Grow ρ w z.2 ∧
    (∀ T, i ∈ C.holders T → Hidden D (.term T) → ∀ g < count,
      z.2.2 (cell (.term T) (seeds T) ρ g) = some (z.1.1 T g)) ∧
    ∀ j (hj : j ≠ i), Hidden D (.pair (C.pairOf i j (Ne.symm hj))) → ∀ g < count,
      z.2.2 (cell (.pair (C.pairOf i j (Ne.symm hj))) (pair (C.pairOf i j (Ne.symm hj))) ρ g) =
        some (z.1.2 j g) := by
  have terms := (rerandDraws_record (E := E) real D seeds pair i ρ count w z h).1
  unfold rerandDraws at h
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind, Set.mem_iUnion,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  rw [simulateQ_mapM] at hp hq
  have g1 : Grow ρ w p.2 := mapM_grow (Grow ρ) (grow_refl ρ) (grow_trans ρ) C.terms _
    (fun T _ w' z' hz' => by
      by_cases hT : i ∈ C.holders T
      · have held : (contextOf i (keysOn param seeds pair i)).self ∈ C.holders T := hT
        rw [ite_eq_left held] at hz'
        exact prgBits_grow real D _ _ ρ count w' z' hz'
      · have lacks : (contextOf i (keysOn param seeds pair i)).self ∉ C.holders T := hT
        rw [ite_eq_right lacks] at hz'
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        subst hz'
        exact grow_refl ρ w') w p hp
  have g2 : Grow ρ p.2 q.2 := mapM_grow (Grow ρ) (grow_refl ρ) (grow_trans ρ) C.parties _
    (fun j _ w' z' hz' => by
      by_cases hj : j = (contextOf i (keysOn param seeds pair i)).self
      · rw [dite_eq_left hj] at hz'
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        subst hz'
        exact grow_refl ρ w'
      · rw [dite_eq_right hj] at hz'
        exact prgBits_grow real D _ _ ρ count w' z' hz') p.2 q hq
  obtain ⟨⟨_, hk⟩, _⟩ := mapM_record
    (fun (j : C.Party) (f : ℕ → Bit) (w' : World hs C) => ∀ (hj : j ≠ i),
      Hidden D (.pair (C.pairOf i j (Ne.symm hj))) → ∀ g < count,
        w'.2 (cell (.pair (C.pairOf i j (Ne.symm hj))) (pair (C.pairOf i j (Ne.symm hj))) ρ g) =
          some (f g))
    (fun j f w' w'' hq hw hj hid g hg => cached_mono hw (hq hj hid g hg)) C.parties _
    (fun j _ w' z' hz' => by
      by_cases hj : j = (contextOf i (keysOn param seeds pair i)).self
      · rw [dite_eq_left hj] at hz'
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        subst hz'
        exact ⟨fun hj' => absurd hj hj', le_rfl⟩
      · rw [dite_eq_right hj] at hz'
        have key : (contextOf i (keysOn param seeds pair i)).prss.pair j =
            pair (C.pairOf i j (Ne.symm hj)) := by
          have hj' : j ≠ i := hj
          simp [contextOf, prssOf, keysOn, hj']
        rw [key] at hz'
        obtain ⟨h1, h2⟩ := prgBits_record real D _ _ ρ count w' z' hz'
        exact ⟨fun _ hid g hg => h1 hid g hg, h2⟩) p.2 q hq
  refine ⟨grow_trans ρ _ _ _ g1 g2, terms, fun j hj hid g hg => ?_⟩
  obtain ⟨x, hx, hq'⟩ := hk j.val j (by simp [Committee.parties])
  show q.2.2 _ = some ((q.1.getD j.val fun _ => 0) g)
  rw [List.getD_eq_getElem?_getD, hx]
  exact hq' hj hid g hg

end Draws

/-! ## The PRSS draws of all operators -/

section Locals

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)

/-- Each hidden term or pair drawn by the operator agrees with its stream cache entry. -/
def DrawsCached (D : Coalition C) (seeds : C.Term → Seed) (pair : C.Pair → Seed) (ρ count : ℕ)
    (i : C.Party) (rz : PrssOutput C Bit) (w : World hs C) : Prop :=
  (∀ T, i ∈ C.holders T → Hidden D (.term T) → ∀ g < count,
      w.2 (cell (.term T) (seeds T) ρ g) = some (rz.1 T g)) ∧
    ∀ j (hj : j ≠ i), Hidden D (.pair (C.pairOf i j (Ne.symm hj))) → ∀ g < count,
      w.2 (cell (.pair (C.pairOf i j (Ne.symm hj))) (pair (C.pairOf i j (Ne.symm hj))) ρ g) =
        some (rz.2 j g)

private theorem DrawsCached.mono {D : Coalition C} {seeds : C.Term → Seed} {pair : C.Pair → Seed}
    {ρ count : ℕ} {i : C.Party} {rz : PrssOutput C Bit} {w w' : World hs C}
    (h : DrawsCached D seeds pair ρ count i rz w) (hw : w ≤ w') :
    DrawsCached D seeds pair ρ count i rz w' :=
  ⟨fun T hT hid g hg => cached_mono hw (h.1 T hT hid g hg),
    fun j hj hid g hg => cached_mono hw (h.2 j hj hid g hg)⟩

/-- Each live honest operator draws the cached values. Other operators have no draw, and any
added stream cells have the specified label. -/
theorem drawLocals_facts (D : Coalition C) {param : PublicParam} (seeds : C.Term → Seed)
    (pair : C.Pair → Seed) (ρ count : ℕ) (cnt : ExecState C P → ℕ)
    (st : C.Party → Option (ExecState C P))
    (hsched : ∀ i x, st i = some x →
      x.ctx = contextOf i (keysOn param seeds pair i) ∧ x.run.label = ρ ∧ cnt x = count)
    (w : World hs C) (z : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (h : z ∈ support ((OverPermutation.sequenceFin (roundLocal worldRoles D (fun i => (st i).map
      (fun s => rerandDraws (E := E) (hiddenHash real D) s.ctx s.run.label (cnt s))))).run w)) :
    Grow ρ w z.2 ∧ ∀ i, ((i ∈ D.1 ∨ st i = none) → z.1 i = none) ∧
      ∀ x, st i = some x → i ∉ D.1 → ∃ rz, z.1 i = some rz ∧
        DrawsCached D seeds pair ρ count i rz z.2 := by
  refine support_sequenceFin (Grow ρ) (grow_refl ρ) (grow_trans ρ)
    (fun (i : C.Party) (o : Option (PrssOutput C Bit)) (w' : World hs C) =>
      ((i ∈ D.1 ∨ st i = none) → o = none) ∧
        ∀ x, st i = some x → i ∉ D.1 → ∃ rz, o = some rz ∧
          DrawsCached D seeds pair ρ count i rz w')
    (fun i o w' w'' hq hw => ⟨hq.1, fun x hx hi => (hq.2 x hx hi).imp fun rz h =>
      ⟨h.1, h.2.mono hw.1⟩⟩) _ (fun i w' z' hz' => ?_) w z h
  unfold roundLocal at hz'
  by_cases hi : i ∈ D.1
  · simp only [hi, ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨grow_refl ρ w', fun _ => rfl, fun x _ hi' => absurd hi hi'⟩
  · simp only [hi, ite_false] at hz'
    cases hx : st i with
    | none =>
      simp only [hx, Option.map_none, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨grow_refl ρ w', fun _ => rfl, fun x h => by cases h⟩
    | some x =>
      obtain ⟨c1, c2, c3⟩ := hsched i x hx
      simp only [hx, Option.map_some, worldRoles, StateT.run_map, support_map, Set.mem_image,
        c1, c2, c3] at hz'
      obtain ⟨r, hr, rfl⟩ := hz'
      obtain ⟨h1, h2, h3⟩ := rerandDraws_facts (E := E) real D seeds pair i ρ count w' r hr
      refine ⟨h1, fun h => by simp [hi] at h, fun x' hx' _ => ⟨r.1, rfl, h2, h3⟩⟩

end Locals

/-! ## The sum of the new output sharing in an honest run -/

section Sum

variable [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Over a field of characteristic two, symmetric contributions from distinct ordered pairs
cancel because each pair occurs in both orders. -/
theorem sum_offDiag_symm {R : Type} [Ring R] [CharP R 2] (f : C.Party → C.Party → R)
    (symm : ∀ k j, k ≠ j → f k j = f j k) :
    ∑ k, ∑ j ∈ Finset.univ.erase k, f k j = 0 := by
  have two : ∀ x : R, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have split : ∀ k, ∑ j ∈ Finset.univ.erase k, f k j =
      ∑ j, ((if k < j then f k j else 0) + if j < k then f k j else 0) := by
    intro k
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp only [lt_self_iff_false, ite_false, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have ne : j ≠ k := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne ne with h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, not_lt.2 h.le]
  simp only [split, Finset.sum_add_distrib]
  have swap : ∑ k : C.Party, ∑ j : C.Party, (if j < k then f k j else 0) =
      ∑ k : C.Party, ∑ j : C.Party, (if k < j then f k j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : k < j
    · rw [ite_eq_left h, ite_eq_left h, symm j k (ne_of_gt h)]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [swap, two]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Exchanging two distinct operators preserves their pair key index. -/
theorem pairOf_comm' (i j : C.Party) (h : i ≠ j) :
    C.pairOf i j h = C.pairOf j i (Ne.symm h) := by
  unfold Committee.pairOf
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · rfl
  · rfl
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With cached stream values and agreeing copies, pair and term pads cancel, so honest
rerandomization preserves the reconstructed output. -/
private theorem rerand_total (D : Coalition C) (honest : ∀ i : C.Party, i ∉ D.1)
    (st st' : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (inbox : C.Party → Mail C E) (seeds : C.Term → Seed) (pair : C.Pair → Seed) (ρ count : ℕ)
    (w : World hs C) (self : ∀ k x, st k = some x → x.ctx.self = k ∧ x.pending.2 = count)
    (live : ∀ k, ∃ x rz, st k = some x ∧ rs k = some rz)
    (inH : ∀ j k x rz, st k = some x → rs k = some rz → inbox j k = rerandOut hash K x rz j)
    (cached : ∀ k rz, rs k = some rz → DrawsCached D seeds pair ρ count k rz w)
    (nosplit : NoSplit st)
    (new : ∀ j x rz, st j = some x → rs j = some rz →
      st' j = some (rerandState hash K x rz (inbox j)))
    (g : ℕ) (hg : g < count) :
    total D st' (fun a T => a.pending.1 T g) = total D st (fun a T => a.pending.1 T g) := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  choose x rz hx hr using live
  have notKnown : ∀ T, ¬ KnownTo D.1 T := fun T ⟨i, hi, _⟩ => honest i hi
  have same : ∀ i j T, i ∈ C.holders T → j ∈ C.holders T →
      rerandZ hash K (x i) (rz i) (inbox i) T = rerandZ hash K (x j) (rz j) (inbox j) T :=
    fun i j T hi hj => rerandZ_same hash K D st rs inbox seeds ρ count w.2 self
      (fun k _ => ⟨x k, rz k, hx k, hr k⟩) (fun j k x' rz' _ hx' hr' => inH j k x' rz' hx' hr')
      (fun k rz' hr' T hT hid g hg => (cached k rz' hr').1 T hT hid g hg) i j (x i) (x j) (rz i)
      (rz j) (hx i) (hx j) (hr i) (hr j) T (notKnown T) hi hj
  have pend : ∀ k, (x k).pending.2 = count := fun k => (self k (x k) (hx k)).2
  have selfK : ∀ k, (x k).ctx.self = k := fun k => (self k (x k) (hx k)).1
  have lhs : total D st' (fun a T => a.pending.1 T g) =
      ∑ T, rerandZ hash K (x (K.owner T)) (rz (K.owner T)) (inbox (K.owner T)) T g := by
    unfold total
    refine Finset.sum_congr rfl fun T _ => ?_
    obtain ⟨i, hs⟩ := supplier_some D T
    rw [hs, Option.bind_some, new i _ _ (hx i) (hr i)]
    show rerandZ hash K (x i) (rz i) (inbox i) T g = _
    rw [same i (K.owner T) T (supplier_holds hs) (K.owner_held T)]
  have rhs : total D st (fun a T => a.pending.1 T g) = ∑ T, (x (K.owner T)).pending.1 T g := by
    unfold total
    refine Finset.sum_congr rfl fun T _ => ?_
    obtain ⟨i, hs⟩ := supplier_some D T
    rw [hs, Option.bind_some, hx i]
    show (x i).pending.1 T g = _
    rw [(nosplit i (K.owner T) _ _ (hx i) (hx _) T (supplier_holds hs) (K.owner_held T)).2.2.1]
  have filled : ∀ k, rerandZ hash K (x (K.owner (K.filled k))) (rz (K.owner (K.filled k)))
      (inbox (K.owner (K.filled k))) (K.filled k) g = rerandU K (x k) (rz k) g := by
    intro k
    rw [same _ k _ (K.owner_held _) (K.filled_held k)]
    unfold rerandZ
    have held : ¬ ((x k).ctx.self ∉ C.holders (K.filled k) ∨ (x k).pending.2 ≤ g) := by
      rw [selfK, pend]
      simp [K.filled_held k, hg]
    have single : Finset.univ.filter (fun j : C.Party => K.filled j = K.filled k) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => K.filled.injective h, fun h => h ▸ rfl⟩
    have hmem : K.filled k ∈ filledTerms K := Finset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩
    rw [ite_eq_right held, ite_eq_left hmem, single,
      Finset.sum_singleton, selfK, ite_eq_left rfl]
  have unfilled : ∀ T, T ∉ filledTerms K →
      rerandZ hash K (x (K.owner T)) (rz (K.owner T)) (inbox (K.owner T)) T g =
        (rz (K.owner T)).1 T g := by
    intro T hf
    unfold rerandZ
    have held : ¬ ((x (K.owner T)).ctx.self ∉ C.holders T ∨ (x (K.owner T)).pending.2 ≤ g) := by
      rw [selfK, pend]
      simp [K.owner_held T, hg]
    rw [ite_eq_right held, ite_eq_right hf]
  have splitSum := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ filledTerms K)
    (fun T => rerandZ hash K (x (K.owner T)) (rz (K.owner T)) (inbox (K.owner T)) T g)
  have filt : Finset.univ.filter (· ∈ filledTerms K) = filledTerms K := by
    ext T
    simp
  have fsum : ∑ T ∈ filledTerms K,
      rerandZ hash K (x (K.owner T)) (rz (K.owner T)) (inbox (K.owner T)) T g =
      ∑ k, rerandZ hash K (x (K.owner (K.filled k))) (rz (K.owner (K.filled k)))
        (inbox (K.owner (K.filled k))) (K.filled k) g := by
    unfold filledTerms
    exact Finset.sum_map _ _ _
  rw [filt, fsum] at splitSum
  rw [lhs, rhs, ← splitSum]
  simp only [filled]
  rw [Finset.sum_congr rfl fun T hT => unfilled T (Finset.mem_filter.1 hT).2]
  unfold rerandU ownerSum
  simp only [selfK, Finset.sum_add_distrib]
  have own : ∑ k : C.Party, ∑ T ∈ Finset.univ.filter (fun T => K.owner T = k),
      (x k).pending.1 T g = ∑ T, (x (K.owner T)).pending.1 T g := by
    rw [← Finset.sum_fiberwise Finset.univ K.owner (fun T => (x (K.owner T)).pending.1 T g)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.1 hT).2]
  have pairs : ∑ k : C.Party, ∑ j ∈ Finset.univ.erase k, (rz k).2 j g = 0 := by
    refine sum_offDiag_symm _ fun k j hkj => ?_
    have h1 := (cached k (rz k) (hr k)).2 j (Ne.symm hkj) ⟨honest _, honest _⟩ g hg
    have h2 := (cached j (rz j) (hr j)).2 k hkj ⟨honest _, honest _⟩ g hg
    rw [pairOf_comm' k j hkj] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have terms : ∑ k : C.Party, ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧
      K.owner T = k), (rz k).1 T g =
      ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K), (rz (K.owner T)).1 T g := by
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun T => T ∉ filledTerms K)) K.owner
      (fun T => (rz (K.owner T)).1 T g)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.1 hT).2.2]
  rw [own, pairs, terms, add_zero, add_assoc, two, add_zero]

end Sum

/-! ## The step -/

section Step

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

/-- The lemma of `rerand` for completeness, with no error. -/
theorem completeStep_rerand : CompleteStep real K mode (P := P) .rerand fun _ => 0 := by
  intro R _ empty s s' pre next _ hsym net hnet (c : Cut C P (World hs C) net.State)
    ⟨corrupt, s₀, hs₀, sched, fresh, cs, hcs, good⟩ fuel hfuel
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : s₀.stage = .selected ∧ ({ s₀ with stage := Stage.rerandomized } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  have one : 1 ≤ fuel := by
    have h := hfuel
    simp only [Program.rounds, Program.sumFrom, Instr.rounds, next] at h
    simpa using h
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  have honest : ∀ i : C.Party, i ∉ R.D.1 := fun i => by simp [empty, noCoalition]
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  show Pr{let c' ← (phase worldRoles R.D net (k + 1)
      (Program.exec (hiddenHash real R.D) K mode none [.rerand]) c)}[
        ¬ R.CompleteInv real net.State (pre ++ [.rerand]) c'] ≤ 0
  rw [phase_rerand]
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_)
  subst hnet
  unfold roundForm at hz
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨a, ha, hz⟩ := hz
  have schedOf : ∀ i x, c.1.2 i = some x →
      x.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧
        x.run.label = R.label pre ∧ x.pending.2 = s₀.pendingWidth := fun i x hx =>
    ⟨(sched i x hx).1, (sched i x hx).2.2.2.2.2.2.2.1, (sched i x hx).2.2.2.2.2.1⟩
  obtain ⟨grow, draws⟩ := drawLocals_facts (E := E) real R.D R.dealing.seed R.dealing.pair
    (R.label pre) s₀.pendingWidth (·.pending.2) c.1.2 schedOf c.2 a ha
  have old : RerandOld c.1.2 s₀.pendingWidth s₀.tupleCounts.length := by
    intro j x hx
    obtain ⟨h1, _, _, _, h5, h6, _, _, _, h10⟩ := sched j x hx
    refine ⟨by rw [h1]; rfl, h6, by rw [← h5, List.length_map], fun T g hg => h10 T g ?_⟩
    rw [h6]
    exact hg
  have selfOf : ∀ k x, c.1.2 k = some x → x.ctx.self = k ∧ x.pending.2 = s₀.pendingWidth :=
    fun k x hx => ⟨(old k x hx).1, (old k x hx).2.1⟩
  have tr := roundRest_transports (E := E) R.D honestNet
    (fun s => rerandDraws (E := E) (hiddenHash real R.D) s.ctx s.run.label s.pending.2)
    (rerandOut (hiddenHash real R.D) K)
    (fun s rz inbox => some (rerandState (hiddenHash real R.D) K s rz inbox)) c.1.1 c.1.2 c.1.2
    a.1 a.1 a.2 a.2 Iff.rfl rfl rfl
  obtain ⟨_, _, hcase⟩ := transports_zero_support tr z hz
  have label := R.label_rerand (P := P) hs₀
  have settled : ∀ w : World hs C, a.2 ≤ w →
      Settled w (R.clearReal real (pre ++ [.rerand])) cs := fun w hw => by
    rw [Run.clearReal_append]
    exact (hcs.mono (grow.1.trans hw)).bind (by rw [clearStep_rerand]; exact Settled.of_pure _ _)
  have freshAfter : ∀ h' : hs.QueryCache,
      FreshFrom R (R.label (pre ++ [.rerand])) ((h', a.2.2) : World hs C) := by
    intro h' x hx win
    rw [label]
    rcases grow.2 x hx with h | h
    · have := fresh x h win
      omega
    · omega
  rcases hcase with ⟨dead, rfl, -⟩ | ⟨state', sent, h', hle, rfl, -⟩
  · refine ⟨fun _ _ => rfl, _, symFrom_append_single hs₀ next, (fun _ _ h => by cases h),
      freshAfter a.2.1, cs, settled a.2 le_rfl, fun hf => ?_⟩
    obtain ⟨clean, -⟩ := good hf
    obtain ⟨i₀, hi₀⟩ := exists_honest R.D
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (clean.1 i₀ hi₀)
    obtain ⟨rz, hrz, -⟩ := (draws i₀).2 x hx hi₀
    rw [dead i₀ hi₀] at hrz
    cases hrz
  have hw : a.2 ≤ ((h', a.2.2) : World hs C) := ⟨hle, le_rfl⟩
  refine ⟨fun i hi => absurd hi (honest i), _, symFrom_append_single hs₀ next,
    fun j a' h => ?_, freshAfter h', cs, settled _ hw, fun hf => ?_⟩
  · obtain ⟨_, x, rz, hx, _, _, rfl⟩ := rerandNew_some h
    rw [label]
    exact (sched j x hx).rerand _ K hst rz _
  obtain ⟨clean, hcirc, hcorr, hpub⟩ := good hf
  have live : ∀ k, ∃ x rz, c.1.2 k = some x ∧ a.1 k = some rz := fun k => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (clean.1 k (honest k))
    obtain ⟨rz, hrz, -⟩ := (draws k).2 x hx (honest k)
    exact ⟨x, rz, hx, hrz⟩
  have cached : ∀ k rz, a.1 k = some rz →
      DrawsCached R.D R.dealing.seed R.dealing.pair (R.label pre) s₀.pendingWidth k rz a.2 := by
    intro k rz hrz
    obtain ⟨x, rz', hx, hrz'⟩ := live k
    obtain ⟨rz'', h1, h2⟩ := (draws k).2 x hx (honest k)
    rw [hrz] at h1
    obtain rfl := Option.some.inj h1
    exact h2
  have inH : ∀ j k x rz, c.1.2 k = some x → a.1 k = some rz →
      rerandInbox (hiddenHash real R.D) K R.D c.1.2 a.1 sent j k =
        rerandOut (hiddenHash real R.D) K x rz j := fun j k x rz hx hr =>
    rerandInbox_honest (honest k) hx hr
  have newOf : ∀ j x rz, c.1.2 j = some x → a.1 j = some rz →
      rerandNew (hiddenHash real R.D) K R.D c.1.2 a.1 sent j =
        some (rerandState (hiddenHash real R.D) K x rz
          (rerandInbox (hiddenHash real R.D) K R.D c.1.2 a.1 sent j)) := by
    intro j x rz hx hr
    refine rerandNew_of (honest j) hx hr (List.any_eq_false.2 fun k _ => ?_)
    obtain ⟨xk, rzk, hxk, hrk⟩ := live k
    rw [inH j k xk rzk hxk hrk, rerandOut_isAbort]
    simp
  set st' := rerandNew (hiddenHash real R.D) K R.D c.1.2 a.1 sent
  have new : RerandNew (hiddenHash real R.D) K R.D c.1.2 st' := rerandNew.new
  have liveNew : AllLive R.D st' := fun j _ => by
    obtain ⟨x, rz, hx, hr⟩ := live j
    rw [newOf j x rz hx hr]
    rfl
  have nosplit : NoSplit st' := by
    intro i j a' b' ha' hb' T hiT hjT
    obtain ⟨xi, rzi, hxi, hri⟩ := live i
    obtain ⟨xj, rzj, hxj, hrj⟩ := live j
    rw [newOf i xi rzi hxi hri] at ha'
    rw [newOf j xj rzj hxj hrj] at hb'
    obtain rfl := Option.some.inj ha'
    obtain rfl := Option.some.inj hb'
    refine sameAt_rerand _ K (clean.2.2.1 i j xi xj hxi hxj T hiT hjT)
      (by rw [(selfOf i xi hxi).1, (selfOf j xj hxj).1]; exact ⟨fun _ => hjT, fun _ => hiT⟩)
      (by rw [(selfOf i xi hxi).2, (selfOf j xj hxj).2]) rzi rzj _ _ ?_
    exact rerandZ_same (hiddenHash real R.D) K R.D c.1.2 a.1
      (rerandInbox (hiddenHash real R.D) K R.D c.1.2 a.1 sent) R.dealing.seed (R.label pre)
      s₀.pendingWidth a.2.2 selfOf (fun k _ => live k) (fun j k x rz _ hx hr => inH j k x rz hx hr)
      (fun k rz hr T hT hid g hg => (cached k rz hr).1 T hT hid g hg) i j xi xj rzi rzj hxi hxj
      hri hrj T (fun ⟨l, hl, _⟩ => honest l hl) hiT hjT
  have pendingSum : ∀ g, total R.D st' (fun a T => a.pending.1 T g) =
      total R.D c.1.2 (fun a T => a.pending.1 T g) := by
    intro g
    by_cases hg : g < s₀.pendingWidth
    · exact rerand_total (hiddenHash real R.D) K R.D honest c.1.2 st' a.1
        (rerandInbox (hiddenHash real R.D) K R.D c.1.2 a.1 sent) R.dealing.seed R.dealing.pair
        (R.label pre) s₀.pendingWidth a.2 selfOf live inH cached clean.2.2.1
        (fun j x rz hx hr => newOf j x rz hx hr) g hg
    · rw [total_eq_zero R.D st' fun j a' ha' T => ?_, total_eq_zero R.D c.1.2 fun j x hx T =>
        (old j x hx).2.2.2 T g (by omega)]
      obtain ⟨_, x, rz, inbox, hx, rfl⟩ := new j a' ha'
      show rerandZ (hiddenHash real R.D) K x rz inbox T g = 0
      unfold rerandZ
      rw [(old j x hx).2.1]
      simp [show s₀.pendingWidth ≤ g by omega]
  have clean' : Clean R.D st' := by
    refine ⟨liveNew, supplied_of_live liveNew, nosplit, fun k g => ?_⟩
    rcases lt_trichotomy k s₀.tupleCounts.length with hk | rfl | hk
    · rw [new.deviation_lt old liveNew hk g]
      exact clean.2.2.2 k g
    · unfold deviation
      rw [new.total_one old liveNew, new.total_first old liveNew, new.total_last old liveNew,
        pendingSum, mul_one, two]
    · exact new.deviation_gt old hk g
  refine ⟨clean', hcirc, new.correct old (fun i hi => absurd hi (honest i)) hst hcorr,
    fun j a' h => ?_⟩
  obtain ⟨_, x, rz, inbox, hx, rfl⟩ := new j a' h
  exact hpub j x hx

end Step

end ThresholdLeanXmss.Mpc

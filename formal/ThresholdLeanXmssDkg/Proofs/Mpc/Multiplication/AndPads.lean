module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndSkip

/-!
# The pads of `and`

The PRSS draws of `and` are the draws of `rerand` with the count of the layer.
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

section Pads

variable [Field E] [Algebra Bit E] (K : Constants C E) (D : Coalition C)
  (stL stR : C.Party → Option (ExecState C P))

/-- The difference of the products `v_i` of operator `i` in the two runs. -/
def dvOf (i : C.Party) (g : ℕ) : Bit :=
  match stL i, stR i with
  | some a, some b => andV K a g + andV K b g
  | _, _ => 0

/-- The sum of the differences of the products of the honest operators. -/
def dvSum (g : ℕ) : Bit :=
  ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1), dvOf K stL stR i g

/-- At a gate, the first hidden term uses the total product offset as its pad unless the
collector fills it. Other term pads vanish. -/
def andPadTermOf (T : C.Term) (g : ℕ) : Bit :=
  if lackedTerm D.1 = some T ∧ T ≠ (K.collector g).1 then dvSum K D stL stR g else 0

/-- The target of the sum of the pair pads of operator `i` at gate `g`. -/
def andPadE (i : C.Party) (g : ℕ) : Bit :=
  match lackedTerm D.1 with
  | some T₀ =>
      if T₀ ≠ (K.collector g).1 then
        dvOf K stL stR i g + if K.owner T₀ = i then dvSum K D stL stR g else 0
      else 0
  | none => 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- At each gate, the honest operators' pair-pad targets sum to zero. -/
theorem andPadE_sum (g : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1), andPadE K D stL stR i g = 0 := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  cases hl : lackedTerm D.1 with
  | none => simp [andPadE, hl]
  | some T₀ =>
    by_cases hs : T₀ ≠ (K.collector g).1
    · simp only [andPadE, hl, ite_eq_left hs]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      have own : K.owner T₀ ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1) := by
        simpa using owner_honest K D (lackedTerm_not_known hl)
      rw [ite_eq_left own]
      exact two _
    · simp [andPadE, hl, hs]

/-- The pads of the pair streams at gate `g`. -/
def andPadPairOf (g : ℕ) : C.Party → C.Party → Bit :=
  Classical.choose (exists_pad (fun x : Bit => CharTwo.add_self_eq_zero x)
    (Finset.univ.filter (fun i : C.Party => i ∉ D.1)) (fun i => andPadE K D stL stR i g)
    (andPadE_sum K D stL stR g))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem andPadPairOf_symm (g : ℕ) (i j : C.Party) :
    andPadPairOf K D stL stR g i j = andPadPairOf K D stL stR g j i :=
  (Classical.choose_spec (exists_pad (fun x : Bit => CharTwo.add_self_eq_zero x)
    (Finset.univ.filter (fun i : C.Party => i ∉ D.1)) (fun i => andPadE K D stL stR i g)
    (andPadE_sum K D stL stR g))).1 i j

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- At each gate, the pair pads with honest peers sum to the honest operator's target. -/
theorem andPadPairOf_sum (g : ℕ) (i : C.Party) (hi : i ∉ D.1) :
    ∑ j ∈ (Finset.univ.filter (fun j : C.Party => j ∉ D.1)).erase i,
      andPadPairOf K D stL stR g i j = andPadE K D stL stR i g :=
  (Classical.choose_spec (exists_pad (fun x : Bit => CharTwo.add_self_eq_zero x)
    (Finset.univ.filter (fun i : C.Party => i ∉ D.1)) (fun i => andPadE K D stL stR i g)
    (andPadE_sum K D stL stR g))).2 i (by simpa using hi)

/-- The pads of the phase of `and` in the collector mode, for each name of a key. -/
def andPad : KeyName C → ℕ → Bit
  | .term T, g => andPadTermOf K D stL stR T g
  | .pair p, g => andPadPairOf K D stL stR g p.1.1 p.1.2
  | .parameter, _ => 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Within the gate count, an honest operator uses the symmetric pair pad for an honest peer and
zero for a corrupt peer. -/
theorem padPair_andPad (i : C.Party) (hi : i ∉ D.1) (count g : ℕ) (hg : g < count)
    (j : C.Party) (hj : j ≠ i) :
    padPair D (andPad K D stL stR) i count j g =
      if j ∉ D.1 then andPadPairOf K D stL stR g i j else 0 := by
  unfold padPair
  rw [dite_eq_right hj]
  unfold Committee.pairOf
  by_cases hij : i < j
  · simp [hij, hg, Hidden, andPad, hi]
  · simp [hij, hg, Hidden, andPad, hi, andPadPairOf_symm K D stL stR g j i]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Within the gate count, only holders of the first hidden term can receive the term offset,
and only if the collector fills a different term. -/
theorem padTerm_andPad (i : C.Party) (count g : ℕ) (T : C.Term) :
    padTerm D (andPad K D stL stR) i count T g =
      if i ∈ C.holders T ∧ g < count then
        (if lackedTerm D.1 = some T ∧ T ≠ (K.collector g).1 then dvSum K D stL stR g else 0)
      else 0 := by
  unfold padTerm
  by_cases h : i ∈ C.holders T ∧ g < count
  · rw [ite_eq_left h]
    by_cases hk : KnownTo D.1 T
    · have : ¬ (lackedTerm D.1 = some T) := fun e => lackedTerm_not_known e hk
      simp [h, Hidden, hk, this]
    · simp [h, Hidden, hk, andPad, andPadTermOf]
  · rw [ite_eq_right h, ite_eq_right (fun h' : i ∈ C.holders T ∧ g < count ∧ Hidden D (.term T) =>
      h ⟨h'.1, h'.2.1⟩)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the pads of `and`, the value `u_i` of an honest operator at a gate whose filled term is
not the first lacked term is the same in the two runs. -/
theorem andU_add (i : C.Party) (hi : i ∉ D.1) (a b : ExecState C P) (ha : stL i = some a)
    (hb : stR i = some b) (sa : a.ctx.self = i) (sb : b.ctx.self = i) (count : ℕ)
    (rzL rzR : PrssOutput C Bit) (rel : DrawRel D (andPad K D stL stR) count i rzL rzR)
    (g : ℕ) (hg : g < count) (hstar : lackedTerm D.1 ≠ some (K.collector g).1)
    (hnone : lackedTerm D.1 = none → andV K a g = andV K b g) :
    andU K a rzL g = andU K b rzR g := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have hdv : dvOf K stL stR i g = andV K a g + andV K b g := by simp [dvOf, ha, hb]
  have hB : ∑ j ∈ Finset.univ.erase i, rzL.2 j g =
      ∑ j ∈ Finset.univ.erase i, rzR.2 j g + andPadE K D stL stR i g := by
    rw [← andPadPairOf_sum K D stL stR g i hi]
    have pads : ∑ j ∈ Finset.univ.erase i, padPair D (andPad K D stL stR) i count j g =
        ∑ j ∈ (Finset.univ.filter (fun j : C.Party => j ∉ D.1)).erase i,
          andPadPairOf K D stL stR g i j := by
      have e : (Finset.univ.filter (fun j : C.Party => j ∉ D.1)).erase i =
          (Finset.univ.erase i).filter (fun j : C.Party => j ∉ D.1) := by
        ext j
        simp [and_comm]
      rw [e, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact padPair_andPad K D stL stR i hi count g hg j (Finset.ne_of_mem_erase hj)
    rw [← pads, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => rel.2 j g
  have hC : ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ≠ (K.collector g).1 ∧ K.owner T = i),
        rzL.1 T g =
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ≠ (K.collector g).1 ∧ K.owner T = i),
        rzR.1 T g +
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ≠ (K.collector g).1 ∧ K.owner T = i),
        (if lackedTerm D.1 = some T then dvSum K D stL stR g else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨ne, own⟩ := (Finset.mem_filter.1 hT).2
    have held : i ∈ C.holders T := own ▸ K.owner_held T
    rw [rel.1 T g, padTerm_andPad K D stL stR i count g T]
    simp [held, hg, ne]
  have hD : ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ≠ (K.collector g).1 ∧ K.owner T = i),
        (if lackedTerm D.1 = some T then dvSum K D stL stR g else 0) =
      match lackedTerm D.1 with
      | some T₀ => if K.owner T₀ = i then dvSum K D stL stR g else 0
      | none => 0 := by
    cases hl : lackedTerm D.1 with
    | none => simp
    | some T₀ =>
      have ne : T₀ ≠ (K.collector g).1 := fun e => hstar (by rw [hl, e])
      simp only [Option.some.injEq]
      rw [Finset.sum_ite_eq]
      simp [ne]
  unfold andU
  rw [sa, sb, hB, hC, hD]
  cases hl : lackedTerm D.1 with
  | none =>
    simp only [andPadE, hl, add_zero]
    rw [hnone hl]
  | some T₀ =>
    have ne : T₀ ≠ (K.collector g).1 := fun e => hstar (by rw [hl, e])
    simp only [andPadE, hl, ite_eq_left ne, hdv]
    by_cases ho : K.owner T₀ = i
    · simp only [ho, ite_true]
      linear_combination two (andV K a g) + two (dvSum K D stL stR g)
    · simp only [ho, ite_false, add_zero]
      linear_combination two (andV K a g)

end Pads

/-! ## The PRSS draws of `and` -/

section Draws

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The PRSS draws of each honest operator of a cut in the phase of `and`. -/
def andLocals (D : Coalition C) (st : C.Party → Option (ExecState C P)) :
    StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C Bit)) :=
  OverPermutation.sequenceFin (roundLocal worldRoles D (cutTwo
    (fun s => rerandDraws (E := E) (hiddenHash real D) s.ctx s.run.label (andCount s))
    (andOut1 (E := E) K) st).1)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The number of gates of the next layer is a function of the schedule. -/
theorem Scheduled.andCount {s : Sym} {label : ℕ} {ctx : Context C} {a : ExecState C P}
    (h : Scheduled s label ctx a) : andCount a = (layerGates s.circuits s.layers).length := by
  simp [Mpc.andCount, andGates, h.circuits, h.2.2.2.1]

/-- The coupling of the PRSS draws of `and`, for each choice of the pads. -/
theorem andLocals_transports (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ}
    (rel : Related real R pre s cL cR) (window : R.window (R.label pre))
    (pad : KeyName C → ℕ → Bit) :
    Transports 0 (DrawsMid R pad (R.label pre) (layerGates s.circuits s.layers).length cL cR)
      ((andLocals (E := E) real K R.D cL.1.2).run cL.2)
      ((andLocals (E := E) real K R.D cR.1.2).run cR.2) := by
  have start : DrawInv R.D R.keyL R.keyR (R.label pre) 0 pad cL.2 cR.2 cL.2 cR.2 :=
    { hash := rel.hash
      leL := le_rfl
      leR := le_rfl
      newL := fun x hx => Or.inl hx
      newR := fun x hx => Or.inl hx
      cells := fun n pos _ => by
        refine Or.inl ⟨?_, ?_⟩
        · by_contra no
          exact lt_irrefl _ (rel.freshL _ (Option.isSome_iff_ne_none.2 no) window)
        · by_contra no
          exact lt_irrefl _ (rel.freshR _ (Option.isSome_iff_ne_none.2 no) window) }
  unfold andLocals
  refine transports_sequenceFin (DrawInv R.D R.keyL R.keyR (R.label pre) 0 pad cL.2 cR.2) _ _
    (fun i (x y : Option (PrssOutput C Bit)) =>
      (x = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none)) ∧ (y = none ↔ x = none) ∧
        ∀ rzL rzR, x = some rzL → y = some rzR →
          DrawRel R.D pad (layerGates s.circuits s.layers).length i rzL rzR)
    (fun i wL wR inv => ?_) cL.2 cR.2 start
  unfold roundLocal cutTwo
  by_cases hi : i ∈ R.D.1
  · simp only [hi, ite_true, StateT.run_pure]
    exact transports_pure _ _ _ ⟨⟨by simp , Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
  · simp only [hi, ite_false]
    have hlive := rel.live i
    cases ha : cL.1.2 i with
    | none =>
      rw [ha] at hlive
      cases hb : cR.1.2 i with
      | none =>
        simp only [Option.map_none, StateT.run_pure]
        exact transports_pure _ _ _ ⟨⟨by simp, Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
      | some b => rw [hb] at hlive; cases hlive
    | some a =>
      rw [ha] at hlive
      cases hb : cR.1.2 i with
      | none => rw [hb] at hlive; cases hlive
      | some b =>
        have sa := rel.scheduleL i a ha
        have sb := rel.scheduleR i b hb
        simp only [Option.map_some, worldRoles, StateT.run_map, sa.1, sb.1,
          sa.2.2.2.2.2.2.2.1, sb.2.2.2.2.2.2.2.1, sa.andCount, sb.andCount]
        refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
          (transports_map_map (rerandDraws_transports (E := E) real R (R.label pre) pad cL.2 cR.2
            i (layerGates s.circuits s.layers).length wL wR inv) _ _)
        rintro x y ⟨x₀, y₀, ⟨h1, h2⟩, rfl, rfl⟩
        refine ⟨⟨by simp , by simp, fun rzL rzR hL hR => ?_⟩, h2⟩
        obtain rfl : x₀.1 = rzL := Option.some.inj hL
        obtain rfl : y₀.1 = rzR := Option.some.inj hR
        exact h1

/-- The stream values of the held hidden terms in the draws of `and` are the cached values, on
each path. -/
theorem andLocals_record (D : Coalition C) {param : PublicParam} (seeds : C.Term → Seed) (pair : C.Pair → Seed)
    (ρ count : ℕ) (st : C.Party → Option (ExecState C P))
    (hsched : ∀ i x, st i = some x →
      x.ctx = contextOf i (keysOn param seeds pair i) ∧ x.run.label = ρ ∧ andCount x = count)
    (w : World hs C) (z : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (h : z ∈ support ((andLocals (E := E) real K D st).run w)) :
    (∀ i rz, z.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden D (.term T) → ∀ g < count,
      z.2.2 (cell (.term T) (seeds T) ρ g) = some (rz.1 T g)) ∧ w ≤ z.2 := by
  unfold andLocals at h
  refine sequenceFin_record
    (fun (i : C.Party) (o : Option (PrssOutput C Bit)) (w' : World hs C) =>
      ∀ rz, o = some rz → ∀ T, i ∈ C.holders T → Hidden D (.term T) → ∀ g < count,
        w'.2 (cell (.term T) (seeds T) ρ g) = some (rz.1 T g))
    (fun i o w' w'' hq hw rz ho T hT hid g hg => cached_mono hw (hq rz ho T hT hid g hg)) _
    (fun i w' z' hz' => ?_) w z h
  unfold roundLocal cutTwo at hz'
  by_cases hi : i ∈ D.1
  · simp only [hi, ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨fun rz ho => (by cases ho), le_rfl⟩
  · simp only [hi, ite_false] at hz'
    cases hx : st i with
    | none =>
      simp only [hx, Option.map_none, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨fun rz ho => (by cases ho), le_rfl⟩
    | some x =>
      obtain ⟨c1, c2, c3⟩ := hsched i x hx
      simp only [hx, Option.map_some, worldRoles, StateT.run_map, support_map, Set.mem_image,
        c1, c2, c3] at hz'
      obtain ⟨r, hr, rfl⟩ := hz'
      obtain ⟨h1, h2⟩ := rerandDraws_record (E := E) real D seeds pair i ρ count w' r hr
      refine ⟨fun rz ho => ?_, h2⟩
      obtain rfl : r.1 = rz := Option.some.inj ho
      exact h1

end Draws

end ThresholdLeanXmss.Mpc
